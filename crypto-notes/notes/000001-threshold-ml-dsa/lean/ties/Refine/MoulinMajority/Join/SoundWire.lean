import Refine.MoulinMajority.Join.LinkedWire
import Refine.MoulinMajority.Join.SoundCore
import Refine.MoulinMajority.Join.TakePre
open MoulinMajority
/-! # Each move of the game on bytes but the start of an online phase keeps the steps sound -/
noncomputable section
namespace Refine.Moulin.Cored
open Classical Finset Shared.Games Moulin.Proof Common Refine.Moulin.Msg
variable {G : Setup} {α β : Type} {k : Kit G} {X : Tables} {ch : Pick}

def Calm : Vault G → Prop | .sign .. => False | .step _ r _ => r.request.1 = [] | _ => True
theorem vault_quiet (v : Vault G) (hv : Calm v) : Asks (Sum.elim Quiet fun _ => True) (v.answer false) := by
  let A : StepCall G ⊕ SecretCall G → Prop := Sum.elim Quiet fun _ => True
  have sec (x : SecretCall G) : Asks A (safely x) := .ask trivial fun _ => .ret
  have arc (l : Link G) (o i j) : Asks A (l.streamsFor o i j) := by
    refine (asks_mapM (fun u => Asks.seq (Asks.map ?_ _) ?_) _).bind fun _ => .ret <;> dsimp only <;> split_ifs <;> first | exact sec _ | exact .ret
  cases v
  case sign => exact hv.elim
  case step l r p =>
    simp only [Vault.answer]
    rcases e : l.runBelow with e' | e'
    · refine (asks_mapM (fun j => ((arc ..).map _).seq (arc ..)) _).bind fun _ => ?_
      split_ifs <;> refine Asks.bind (by first | exact .ret | exact asks_mapM (fun _ => by apply sec) _) fun _ =>
        Asks.bind (by first | exact .ret | exact sec _) fun _ => Asks.ask (by exact hv) fun _ => .ret
    · exact .ask hv fun _ => .ret
  case abort l =>
    simp only [Vault.answer]
    split
    · refine Asks.bind (.ask trivial fun _ => .ret) fun y => ?_
      split
      exacts [(((asks_mapM (fun _ => by apply sec) _).map _).map _).seq ((asks_mapM (fun _ => by apply sec) _).map _), .ret]
    · exact .ret
  case audit l b => exact (asks_mapM (fun _ => by apply sec) _).map _
  case sec => exact sec _
  all_goals first | exact .ask trivial fun _ => .ret | exact Asks.map (.ask trivial fun _ => .ret) _
theorem vault_sound (z : GameState G) (v : Vault G) (b : Under G) (f : Feed) (hv : Calm v) (h : Sound X b.1 ∧ Later z b.1) :
    Sound X (vaultAt k X ch v b f).2.1.1 ∧ Later z (vaultAt k X ch v b f).2.1.1 := by
  refine (vault_quiet v hv).keeps (I := fun b' : Under G => Sound X b'.1 ∧ Later z b'.1) ?_ b f h
  rintro (x | x) s f a ⟨i, m⟩
  · exact ((core_sound x a s.1 i).run ch f).imp_right m.trans
  · exact ⟨i, m⟩

/-- Each call that x makes below the wire meets A. -/
def Obeys (A : Vault G → Prop) (x : W G α) : Prop := ∀ w, Asks A (x.run.run w)
variable {A : Vault G → Prop}
theorem ob_pure {a : α} : Obeys A (pure a : W G α) := fun _ => .ret
theorem ob_fail : Obeys A (failure : W G α) := fun _ => .ret
theorem ob_bind {x : W G α} {g : α → W G β} (hx : Obeys A x) (hg : ∀ a, Obeys A (g a)) : Obeys A (x >>= g) := fun w => by
  rw [show (x >>= g).run.run w = (x.run.run w >>= fun y => match y.1 with
      | some a => (g a).run.run y.2 | none => pure (none, y.2)) from by
    simp only [OptionT.run_bind, Option.elimM, StateT.run_bind]; congr 1; funext y; rcases y with ⟨_ | a, w'⟩ <;> rfl]
  refine (hx w).bind fun ⟨y, w'⟩ => ?_
  cases y
  exacts [.ret, hg _ _]
theorem ob_down (v : Vault G) (h : A v) : Obeys A (MoulinMajority.down v) := fun _ => .ask h fun _ => .ret
theorem ob_need (p : Prop) : Obeys A (need' p : W G Unit) := by unfold need'; split; exacts [ob_pure, ob_fail]
theorem ob_map {x : W G α} (g : α → β) (hx : Obeys A x) : Obeys A (g <$> x) := by
  rw [map_eq_pure_bind]; exact ob_bind hx fun _ => ob_pure
theorem ob_modify {g : Wires G → Wires G} : Obeys A (modify g : W G PUnit) := fun _ => .ret
theorem ob_get : Obeys A (get : W G (Wires G)) := fun _ => .ret
theorem ob_set (w : Wires G) : Obeys A (set w : W G PUnit) := fun _ => .ret
theorem ob_mapM {l : List α} {g : α → W G β} (hg : ∀ x, Obeys A (g x)) : Obeys A (l.mapM g) := by
  induction l with
  | nil => exact ob_pure
  | cons a l ih => rw [List.mapM_cons]; exact ob_bind (hg a) fun _ => ob_bind ih fun _ => ob_pure
theorem ob_filterM {l : List α} {g : α → W G Bool} (hg : ∀ x, Obeys A (g x)) : Obeys A (l.filterM g) := by
  have aux : ∀ (l accept : List α), Obeys A (List.filterAuxM g l accept) := by
    intro l
    induction l with
    | nil => exact fun _ => ob_pure
    | cons a l ih => exact fun _ => ob_bind (hg a) fun _ => ih _
  exact ob_bind (aux _ _) fun _ => ob_pure
theorem calm_hash (s p) : Obeys Calm (Hash s p : W G Bytes) := ob_down _ trivial
theorem calm_entry (l : Link G) (b : Message G) (f : MoulinMajority.Field G) : Obeys Calm (l.entry b f) := by
  cases f <;> try exact ob_pure
  simp only [Link.entry]
  split
  exacts [ob_map _ (ob_mapM fun _ => ob_down _ trivial), ob_map _ (ob_mapM fun _ => ob_down _ trivial), ob_down _ trivial]
theorem calm_message (l : Link G) (b : Message G) : Obeys Calm (l.message b) := by
  refine ob_map _ (ob_mapM fun f => ob_bind (calm_entry l b f) fun x => ?_)
  split
  exacts [ob_map _ (ob_mapM fun _ => ob_down _ trivial), ob_map _ (ob_mapM fun _ => ob_down _ trivial), ob_pure]
theorem calm_spoiled (l : Link G) (x : Cut G) : Obeys Calm (l.spoiled x) := by
  refine ob_map _ (ob_filterM fun ⟨⟨f, j⟩, y⟩ => ?_)
  dsimp only
  split
  exacts [ob_map _ (ob_down _ trivial), ob_map _ (ob_down _ trivial), ob_pure]
theorem calm_keyed (l : Link G) (x : Cut G) (s : Wires G) : Obeys Calm (l.keyed k x s) := by
  unfold Link.keyed
  dsimp only
  split <;> refine ob_bind (by first | exact ob_pure | exact calm_hash _ _) fun y =>
    ob_bind (ob_mapM fun ⟨⟨_, _⟩, _⟩ => ob_bind (ob_need _) fun _ => ob_map _ (ob_down _ trivial)) fun _ =>
      ob_bind (ob_mapM fun _ => ob_map _ (ob_down _ trivial)) fun _ => ob_pure
theorem calm_put (l : Link G) (c : ℕ) (said : Response G) : Obeys Calm (l.put c said) := by
  cases said
  case sent b => exact ob_bind ob_modify fun _ => calm_message _ _
  all_goals exact ob_bind ob_modify fun _ => ob_pure
theorem calm_reply (l : Link G) (c common private') : Obeys Calm (l.reply k c common private') := by
  rw [reply_pre_post, replyPre_eq]
  unfold wTests
  have sec (g : Fun) : Obeys Calm (MoulinMajority.down (.sec (.ask g)) : W G _) := ob_down _ trivial
  have rest (w x bad) : Obeys Calm (wRest k l common (replyPost c) w x bad) := by
    have post (l₁ : Link G) (r) (hr : r.request.1 = []) : Obeys Calm (replyPost c l.task l₁ x r bad) := by
      unfold replyPost
      refine ob_bind (ob_down _ trivial) fun _ => ob_bind (ob_down _ hr) fun _ => ob_bind (ob_down _ trivial) fun _ => ?_
      dsimp only
      split
      exacts [ob_bind ob_modify fun _ => calm_put _ _ _, ob_bind ob_pure fun _ => calm_put _ _ _]
    unfold wRest
    dsimp only
    repeat' first
      | ((with_reducible refine post _ _ ?_); exact rfl)
      | rw [pure_bind] | with_reducible refine ob_bind (calm_keyed _ _ _) fun _ => ?_
      | with_reducible refine ob_bind (calm_hash _ _) fun _ => ?_
      | (with_reducible refine ob_bind (sec _) fun _ => ?_) | split
  refine ob_bind ob_get fun _ => ob_bind (ob_need _) fun _ => ob_bind ob_modify fun _ => ?_
  split
  · split
    · exact ob_bind (calm_entry _ _ _) fun _ => ob_bind (ob_need _) fun _ => ob_bind (calm_spoiled _ _) fun _ => rest _ _ _
    · exact ob_bind (calm_spoiled _ _) fun _ => rest _ _ _
  · exact ob_fail
theorem calm_keyHash (key : KeyInfo) : Obeys Calm (keyHash key : W G Bytes) :=
  ob_bind (ob_down _ trivial) fun _ => ob_bind (calm_hash _ _) fun _ => calm_hash _ _
theorem calm_opening (j data) : Obeys Calm (MoulinMajority.startRun k j data) := by
  unfold MoulinMajority.startRun
  repeat' first
      | with_reducible refine ob_bind ?_ fun _ => ?_ | with_reducible refine ob_mapM fun _ => ?_
      | with_reducible exact ob_fail | with_reducible exact ob_pure | with_reducible exact calm_put _ _ _
      | with_reducible exact calm_hash _ _ | with_reducible exact ob_need _ | with_reducible exact calm_keyHash _
      | with_reducible refine ob_down _ ?_ | with_reducible exact ob_get | with_reducible exact ob_set _
      | with_reducible exact ob_modify | split | exact trivial | dsimp only
theorem calm_act (x : ByteMove G) (hx : ¬ x matches .sign ..) : Obeys Calm (act k x) := by
  cases x <;> simp only [act]
  case sign => exact absurd rfl hx
  case start => exact calm_opening _ _
  case reply => refine ob_bind ob_get fun _ => ?_; split; exacts [calm_reply _ _ _ _, ob_fail]
  case outside h ct y i j lo hi =>
    cases y <;> repeat' first
      | with_reducible refine ob_bind ?_ fun _ => ?_ | with_reducible exact ob_pure
      | with_reducible exact calm_hash _ _ | with_reducible exact ob_need _
      | with_reducible refine ob_down _ ?_ | with_reducible exact ob_get | with_reducible exact ob_set _ | exact trivial | exact calm_hash _ _
  all_goals
    repeat' first
      | with_reducible refine ob_bind ?_ fun _ => ?_ | with_reducible refine ob_mapM fun _ => ?_
      | with_reducible exact ob_fail | with_reducible exact ob_pure
      | with_reducible exact calm_hash _ _ | with_reducible exact ob_need _
      | with_reducible refine ob_down _ ?_ | with_reducible exact ob_get | with_reducible exact ob_set _
      | with_reducible exact ob_modify | with_reducible refine ob_map _ ?_ | split | exact trivial
/-- A move that starts no online phase keeps the steps sound, and adds dull tags alone. -/
theorem wire_sound (x : ByteMove G) (hx : ¬ x matches .sign ..) (w : Wires G) (b : Under G) (f : Feed) (h : Sound X b.1) :
    Sound X (wireAt k X ch x w b f).2.1.2.1 ∧ Later b.1 (wireAt k X ch x w b f).2.1.2.1 := by
  have keep {γ : Type} {p : Prog (Vault G) Vault.Reply γ} (hp : Asks Calm p) :
      Sound X (runC ch (vaultAt k X ch) p b f).2.1.1 ∧ Later b.1 (runC ch (vaultAt k X ch) p b f).2.1.1 :=
    hp.keeps (I := fun b' : Under G => Sound X b'.1 ∧ Later b.1 b'.1) (fun v s f a i => vault_sound b.1 v s f a i) b f ⟨h, .refl _⟩
  cases x
  case ora => exact keep (.ask trivial fun _ => .ret)
  case fn g =>
    refine keep (Asks.map ?_ _)
    cases g
    case g => exact .ask trivial fun _ => by split; exacts [.ask trivial fun _ => .ret, .ret]
    all_goals exact .ask trivial fun _ => .ret
  case committee a c => exact keep (calm_act (k := k) (.committee a c) hx w)
  case outside a c d e g i j => exact keep (calm_act (k := k) (.outside a c d e g i j) hx w)
  case start a c => exact keep (calm_act (k := k) (.start a c) hx w)
  case reply a c d => exact keep (calm_act (k := k) (.reply a c d) hx w)
  case abort a => exact keep (calm_act (k := k) (.abort a) hx w)
  case sign => exact absurd rfl hx
  case hedge a c => exact keep (calm_act (k := k) (.hedge a c) hx w)
  case refused a c => exact keep (calm_act (k := k) (.refused a c) hx w)
end Refine.Moulin.Cored
