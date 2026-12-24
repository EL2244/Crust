import Refine.MoulinHelped.Join.LinkedWire
import Refine.MoulinHelped.Join.SoundCore
open MoulinHelped
/-! # Each move of the game on bytes but the start of an online phase keeps the steps sound -/
noncomputable section
namespace Refine.Helped.Cored
open Classical Finset Shared.Games Moulin.Proof Common Refine.Helped.Msg
variable {G : Setup} {α β : Type} {k : Kit G} {X : Tables} {ch : Pick}

def Calm : Vault G → Prop | .sign .. | .fastSign .. => False | .step _ r _ => r.request.1 = [] | _ => True
theorem vault_quiet (v : Vault G) (hv : Calm v) : Asks (Sum.elim Quiet fun _ => True) (v.answer false) := by
  let A : StepCall G ⊕ SecretCall G → Prop := Sum.elim Quiet fun _ => True
  have sec (x : SecretCall G) : Asks A (safely x) := .ask trivial fun _ => .ret
  have arc (l : Link G) (o i j) : Asks A (l.streamsFor o i j) := by
    refine (asks_mapM (fun u => Asks.seq (Asks.map ?_ _) ?_) _).bind fun _ => .ret <;> dsimp only <;> split_ifs <;> first | exact sec _ | exact .ret
  cases v
  case sign | fastSign => exact hv.elim
  case step l r p =>
    simp only [Vault.answer]
    rcases e : l.runBelow with e' | e'
    · refine (asks_mapM (fun j => ((arc ..).map _).seq (arc ..)) _).bind fun _ => ?_
      split_ifs <;> refine Asks.bind (by first | exact .ret | exact asks_mapM (fun _ => by apply sec) _) fun _ =>
        Asks.bind (by first | exact .ret | exact sec _) fun _ => Asks.ask (by exact hv) fun _ => .ret
    · simp only [Sum.elim]
      split
      exacts [(asks_pads (A := A) (fun _ _ _ => trivial) l).bind fun _ => .ask hv fun _ => .ret, .ask hv fun _ => .ret]
  case abort l =>
    simp only [Vault.answer]
    split
    · refine Asks.bind (.ask trivial fun _ => .ret) fun y => ?_
      split
      exacts [(((asks_mapM (fun _ => by apply sec) _).map _).map _).seq ((asks_mapM (fun _ => by apply sec) _).map _), .ret]
    · exact .ret
  case audit l b => exact (asks_mapM (fun _ => by apply sec) _).map _
  case sec => exact sec _
  case owed l => exact asks_repad (A := A) (fun _ _ _ => trivial) l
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
theorem ob_down (v : Vault G) (h : A v) : Obeys A (MoulinHelped.down v) := fun _ => .ask h fun _ => .ret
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
/-- Each value of x meets V. -/
def Ends (x : W G α) (V : α → Prop) : Prop := ∀ w, All (fun y => ∀ a, y.1 = some a → V a) (x.run.run w)
theorem run_bindW (x : W G α) (g : α → W G β) (w) : (x >>= g).run.run w = (x.run.run w >>= fun y => match y.1 with
    | some a => (g a).run.run y.2 | none => pure (none, y.2)) := by
  simp only [OptionT.run_bind, Option.elimM, StateT.run_bind]; congr 1; funext y; rcases y with ⟨_ | a, w'⟩ <;> rfl
theorem ends_bind {x : W G α} {g : α → W G β} {V} (hg : ∀ a, Ends (g a) V) : Ends (x >>= g) V := fun w => by
  rw [run_bindW]
  refine (all_true _).bind fun ⟨y, w'⟩ _ => ?_
  cases y
  exacts [.ret nofun, hg _ _]
theorem ends_keyed (l : Link G) (x : Cut G) (s : Wires G) : Ends (l.keyed k x s) fun l' => l'.fast = l.fast := by
  unfold Link.keyed
  dsimp only
  split <;> exact ends_bind fun _ => ends_bind fun _ => ends_bind fun _ _ => .ret fun _ e => Option.some.inj e ▸ rfl
theorem Asks.bindV {Q : Type} {R : Q → Type} {B : Q → Prop} {p : Prog Q R α} (h : Asks B p) {V} (hv : All V p) {g : α → Prog Q R β}
    (hg : ∀ a, V a → Asks B (g a)) : Asks B (p >>= g) := by
  induction h with
  | ret => cases hv; exact hg _ ‹_›
  | ask a _ ih => cases hv with | ask u => exact .ask a fun y => ih y (u y)
  | draw _ ih => cases hv with | draw u => exact .draw fun y => ih y (u y)
theorem ob_bindV {x : W G α} {g : α → W G β} {V} (hx : Obeys A x) (hv : Ends x V) (hg : ∀ a, V a → Obeys A (g a)) : Obeys A (x >>= g) := fun w => by
  rw [run_bindW]
  refine (hx w).bindV (hv w) fun ⟨y, w'⟩ u => ?_
  cases y
  exacts [.ret, hg _ (u _ rfl) _]
/-- The calls that move the steps past a start. -/
def Stirs : Vault G → Prop | .sign .. | .fastSign .. | .step .. => True | _ => False
section
variable (hA : ∀ v, ¬ Stirs v → A v)
include hA
theorem calm_hash (s p) : Obeys A (Hash s p : W G Bytes) := ob_down _ (hA _ id)
theorem calm_entry (l : Link G) (b : Message G) (f : MoulinHelped.Field G) : Obeys A (l.entry b f) := by
  cases f <;> try exact ob_pure
  simp only [Link.entry]
  split
  exacts [ob_map _ (ob_mapM fun _ => ob_down _ (hA _ id)), ob_map _ (ob_mapM fun _ => ob_down _ (hA _ id)), ob_down _ (hA _ id)]
theorem calm_message (l : Link G) (b : Message G) : Obeys A (l.message b) := by
  refine ob_map _ (ob_mapM fun f => ob_bind (calm_entry hA l b f) fun x => ?_)
  split
  exacts [ob_map _ (ob_mapM fun _ => ob_down _ (hA _ id)), ob_map _ (ob_mapM fun _ => ob_down _ (hA _ id)), ob_pure]
theorem calm_spoiled (l : Link G) (x : Cut G) : Obeys A (l.spoiled x) := by
  refine ob_map _ (ob_filterM fun ⟨⟨f, j⟩, y⟩ => ?_)
  dsimp only
  split
  exacts [ob_map _ (ob_down _ (hA _ id)), ob_map _ (ob_down _ (hA _ id)), ob_pure]
theorem calm_keyed (l : Link G) (x : Cut G) (s : Wires G) : Obeys A (l.keyed k x s) := by
  unfold Link.keyed
  dsimp only
  split <;> refine ob_bind (by first | exact ob_pure | exact calm_hash hA _ _) fun y =>
    ob_bind (ob_mapM fun ⟨⟨_, _⟩, _⟩ => ob_bind (ob_need _) fun _ => ob_map _ (ob_down _ (hA _ id))) fun _ =>
      ob_bind (ob_mapM fun _ => ob_map _ (ob_down _ (hA _ id))) fun _ => ob_pure
theorem calm_facts (l : Link G) (x s common) : Obeys A (l.facts x s common) := by
  unfold Link.facts
  split_ifs
  exacts [ob_map _ (ob_down _ (hA _ id)), ob_pure, ob_pure]
theorem calm_owing (l : Link G) (r) : Obeys A (l.owing r) ∧ Ends (l.owing r) fun l' => l'.fast = l.fast := by
  unfold Link.owing
  split_ifs
  · exact ⟨ob_bind (calm_hash hA _ _) fun _ => ob_map _ (ob_down _ (hA _ id)), ends_bind fun _ => by
      rw [map_eq_pure_bind]; exact ends_bind fun _ _ => .ret fun _ e => Option.some.inj e ▸ rfl⟩
  · exact ⟨ob_pure, fun _ => .ret fun _ e => Option.some.inj e ▸ rfl⟩
  · exact ⟨ob_map _ (ob_down _ (hA _ id)), by rw [map_eq_pure_bind]; exact ends_bind fun _ _ => .ret fun _ e => Option.some.inj e ▸ rfl⟩
  · exact ⟨ob_pure, fun _ => .ret fun _ e => Option.some.inj e ▸ rfl⟩
theorem calm_put (l : Link G) (c : ℕ) (said : Response G) : Obeys A (l.put c said) := by
  cases said
  case sent b => exact ob_bind ob_modify fun _ => calm_message hA _ _
  all_goals exact ob_bind ob_modify fun _ => ob_pure
theorem calm_reply (l : Link G) (hs : ∀ l₁ r p, l₁.fast = l.fast → r.request.1 = [] → A (.step l₁ r p)) (c common private') : Obeys A (l.reply k c common private') := by
  rw [reply_pre_post, replyPre_eq]
  unfold wTests
  have sec (g : Fun) : Obeys A (MoulinHelped.down (.sec (.ask g)) : W G _) := ob_down _ (hA _ id)
  have rest (w x bad) : Obeys A (wRest k l common (replyOwe c) w x bad) := by
    have post (l₁ : Link G) (r) (hr : r.request.1 = []) (h : l₁.fast = l.fast) : Obeys A (replyPost c l.task l₁ x r bad) := by
      unfold replyPost
      refine ob_bind (ob_down _ (hA _ id)) fun _ => ob_bind (ob_down _ (hs _ _ _ h hr)) fun _ => ob_bind (ob_down _ (hA _ id)) fun _ => ?_
      dsimp only
      split
      exacts [ob_bind ob_modify fun _ => calm_put hA _ _ _, ob_bind ob_pure fun _ => calm_put hA _ _ _]
    have owe (l₁ : Link G) (m r) (hr : r.request.1 = []) (h : l₁.fast = l.fast) : Obeys A (replyOwe c l.task l₁ x (marked m r) bad) :=
      ob_bindV (calm_owing hA _ _).1 (calm_owing hA _ _).2 fun _ e => post _ _ (by rw [marked_online]; exact hr) (e.trans h)
    unfold wRest
    dsimp only
    repeat' first
      | ((with_reducible refine owe _ _ _ ?_ ?_); exact rfl; first | exact rfl | assumption)
      | rw [pure_bind] | with_reducible refine ob_bindV (calm_keyed hA _ _ _) (ends_keyed _ _ _) fun _ _ => ?_
      | with_reducible refine ob_bind (calm_facts hA _ _ _ _) fun _ => ?_
      | with_reducible refine ob_bind (calm_hash hA _ _) fun _ => ?_
      | (with_reducible refine ob_bind (sec _) fun _ => ?_) | split
  refine ob_bind ob_get fun _ => ob_bind (ob_need _) fun _ => ob_bind ob_modify fun _ => ?_
  split
  · split
    · exact ob_bind (calm_entry hA _ _ _) fun _ => ob_bind (ob_need _) fun _ => ob_bind (calm_spoiled hA _ _) fun _ => rest _ _ _
    · exact ob_bind (calm_spoiled hA _ _) fun _ => rest _ _ _
  · exact ob_fail
theorem calm_keyHash (key : KeyInfo) : Obeys A (keyHash key : W G Bytes) :=
  ob_bind (ob_down _ (hA _ id)) fun _ => ob_bind (calm_hash hA _ _) fun _ => calm_hash hA _ _
theorem calm_opening (j data) : Obeys A (MoulinHelped.startRun k j data) := by
  unfold MoulinHelped.startRun
  repeat' first
      | with_reducible refine ob_bind ?_ fun _ => ?_ | with_reducible refine ob_mapM fun _ => ?_
      | with_reducible exact ob_fail | with_reducible exact ob_pure | with_reducible exact calm_put hA _ _ _
      | with_reducible exact calm_hash hA _ _ | with_reducible exact ob_need _ | with_reducible exact calm_keyHash hA _
      | with_reducible refine ob_down _ ?_ | with_reducible exact ob_get | with_reducible exact ob_set _
      | with_reducible exact ob_modify | split | exact hA _ id | dsimp only
theorem calm_act (x : ByteMove G) (hx : ¬ x matches .sign .. | .reply ..) : Obeys A (act k x) := by
  cases x <;> simp only [act]
  case sign | reply => exact absurd rfl hx
  case start => exact calm_opening hA _ _
  case outside h ct y i j lo hi =>
    cases y <;> repeat' first
      | with_reducible refine ob_bind ?_ fun _ => ?_ | with_reducible exact ob_pure
      | with_reducible exact calm_hash hA _ _ | with_reducible exact ob_need _
      | with_reducible refine ob_down _ ?_ | with_reducible exact ob_get | with_reducible exact ob_set _ | exact hA _ id | exact calm_hash hA _ _
  all_goals
    repeat' first
      | with_reducible refine ob_bind ?_ fun _ => ?_ | with_reducible refine ob_mapM fun _ => ?_
      | with_reducible exact ob_fail | with_reducible exact ob_pure
      | with_reducible exact calm_hash hA _ _ | with_reducible exact ob_need _
      | with_reducible refine ob_down _ ?_ | with_reducible exact ob_get | with_reducible exact ob_set _
      | with_reducible exact ob_modify | with_reducible refine ob_map _ ?_ | split | exact hA _ id
/-- The calls of a move that is no online phase. -/
theorem wire_asks (x : ByteMove G) (hx : ¬ x matches .sign ..) (w : Wires G)
    (hs : ∀ c y z l, x = .reply c y z → w.links[c]? = some l → ∀ l₁ r p, l₁.fast = l.fast → r.request.1 = [] → A (.step l₁ r p)) :
    Asks A (Wires.answer k x w) := by
  cases x
  case ora => exact .ask (hA _ id) fun _ => .ret
  case fn g =>
    refine Asks.map ?_ _
    cases g
    case g => exact .ask (hA _ id) fun _ => by split; exacts [.ask (hA _ id) fun _ => .ret, .ret]
    all_goals exact .ask (hA _ id) fun _ => .ret
  case sign => exact absurd rfl hx
  case reply c y z =>
    show Asks A ((act k (.reply c y z)).run.run w)
    simp only [act]
    rw [run_bindW]
    show Asks A (OptionT.run (match w.links[c]? with | some l => l.reply k c y z | _ => failure : W G Bytes) |>.run w)
    split
    exacts [calm_reply hA _ (hs _ _ _ _ rfl ‹_›) _ _ _ w, .ret]
  all_goals exact calm_act hA _ (by simp) w
end
/-- A move that starts no online phase keeps the steps sound, and adds dull tags alone. -/
theorem wire_sound (x : ByteMove G) (hx : ¬ x matches .sign ..) (w : Wires G) (b : Under G) (f : Feed) (h : Sound X b.1) :
    Sound X (wireAt k X ch x w b f).2.1.2.1 ∧ Later b.1 (wireAt k X ch x w b f).2.1.2.1 :=
  (wire_asks (A := Calm) (fun v u => by cases v <;> first | trivial | exact absurd trivial u) x hx w fun _ _ _ _ _ _ _ _ _ _ u => u).keeps
    (I := fun b' : Under G => Sound X b'.1 ∧ Later b.1 b'.1) (fun v s f a i => vault_sound b.1 v s f a i) b f ⟨h, .refl _⟩
def Sideless : Vault G → Prop | .fastSign .. => False | .step l .. => l.fast = false | _ => True
theorem vault_side (v : Vault G) (hv : Sideless v) (b : Under G) (f : Feed) : (vaultAt k X ch v b f).2.1.1.2.fast = b.1.2.fast := by
  have asks : Asks (fun q => Below (LateStep v) q ∧ ∀ x, q = .inl x → ¬ OfShort x) (v.answer false) := by
    have both {γ} {B B' : StepCall G ⊕ SecretCall G → Prop} {p : Low G γ} (h : Asks B p) (h' : Asks B' p) : Asks (fun q => B q ∧ B' q) p := by
      induction h with
      | ret => exact .ret
      | ask a _ ih => cases h' with | ask a' u => exact .ask ⟨a, a'⟩ fun y => ih y (u y)
      | draw _ ih => cases h' with | draw u => exact .draw fun y => ih y (u y)
    refine both (vault_asks v) ?_
    have sec (x : SecretCall G) : Asks (fun q => ∀ x, q = .inl x → ¬ OfShort x) (safely x : Low G _) := .ask nofun fun _ => .ret
    have one (x : StepCall G) (h : ¬ OfShort x) : Asks (fun q => ∀ x, q = .inl x → ¬ OfShort x) (bare x : Low G _) :=
      .ask (fun _ e => Sum.inl.inj e ▸ h) fun _ => .ret
    have arc (l : Link G) (o i j) : Asks (fun q => ∀ x, q = .inl x → ¬ OfShort x) (l.streamsFor o i j) := by
      refine (asks_mapM (fun u => Asks.seq (Asks.map ?_ _) ?_) _).bind fun _ => .ret <;> dsimp only <;> split_ifs <;> first | exact sec _ | exact .ret
    cases v
    case fastSign => exact hv.elim
    case step l r p =>
      simp only [Vault.answer]
      rcases l.runBelow with e' | e'
      · refine (asks_mapM (fun j => ((arc ..).map _).seq (arc ..)) _).bind fun _ => ?_
        split_ifs <;> refine Asks.bind (by first | exact .ret | exact asks_mapM (fun _ => by apply sec) _) fun _ =>
          Asks.bind (by first | exact .ret | exact sec _) fun _ => one _ id
      · simp only [Sum.elim, show l.fast = false from hv]; exact one _ id
    case abort l =>
      simp only [Vault.answer]
      split
      · refine Asks.bind (one _ id) fun y => ?_
        split
        exacts [(((asks_mapM (fun _ => by apply sec) _).map _).map _).seq ((asks_mapM (fun _ => by apply sec) _).map _), .ret]
      · exact .ret
    case audit l b => exact (asks_mapM (fun _ => by apply sec) _).map _
    case sec => exact sec _
    case owed l => exact asks_repad (fun _ _ _ => nofun) l
    all_goals first | exact one _ id | exact Asks.map (one _ id) _
  refine asks.keeps (I := fun b' : Under G => b'.1.2.fast = b.1.2.fast) ?_ b f rfl
  rintro (x | x) s f a i
  exacts [((core_side x a.1.1 (a.2 x rfl) s.1).run ch (fun (q : Box.Ora) (_ : Unit) (f : Feed) => (X.ora q, (), f)) () f).trans i, i]
/-- A move that is no online phase, and no reply at the link of a short phase, leaves what the steps keep of short phases. -/
theorem wire_side (x : ByteMove G) (hx : ¬ x matches .sign ..) (w : Wires G) (hs : ∀ c y z l, x = .reply c y z → w.links[c]? = some l → l.fast = false)
    (b : Under G) (f : Feed) : (wireAt k X ch x w b f).2.1.2.1.2.fast = b.1.2.fast :=
  (wire_asks (A := Sideless) (fun v u => by cases v <;> first | trivial | exact absurd trivial u) x hx w
    fun _ _ _ _ e u _ _ _ v _ => v.trans (hs _ _ _ _ e u)).keeps
    (I := fun b' : Under G => b'.1.2.fast = b.1.2.fast) (fun v s f a i => (vault_side v a s f).trans i) b f rfl
end Refine.Helped.Cored
