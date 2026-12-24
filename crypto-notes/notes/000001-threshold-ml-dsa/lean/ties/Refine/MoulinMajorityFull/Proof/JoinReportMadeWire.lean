import Refine.MoulinMajorityFull.Proof.JoinLinkedWire
import Refine.MoulinMajorityFull.Proof.JoinReportMade
import Moulin.Proof.Chain.GateInst
open Moulin.Proof.Box MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Rooting
open Classical Finset Shared.Games Moulin.Proof Common Refine.MoulinMajorityFull.Msg Refine.MoulinMajorityFull.Cored
variable {G : Setup} {α β : Type} {k : Kit G} {X : Tables} {ch : Pick} {L : List KeyInfo}

def Starts (L : List KeyInfo) : Vault G → Prop | .start _ (.reshare _ key _) => key ∈ L | _ => True
theorem vault_made (v : Vault G) (b : Cored.Under G) (f : Feed) (h : CoreMade b.1) (hL : ∀ key ∈ L, Rooted b.1 key) (hv : Starts L v) :
    Next b.1 (vaultAt k X ch v b f).2.1.1 := by
  by_cases st : ∃ j t, v = .start j t
  · obtain ⟨j, t, rfl⟩ := st
    exact (core_made (.move (.start j t)) trivial b.1 h fun _ _ key _ e => by cases e; exact hL key hv).run ch
      (fun (q : Ora) (_ : Unit) (f : Feed) => (X.ora q, (), f)) () f
  have asks : Asks (fun q => Cored.Below (LateStep v) q ∧ ∀ j t, q ≠ .inl (.move (.start j t))) (v.answer false) := by
    have sec (x : SecretCall G) : Asks (fun q => Cored.Below (LateStep v) q ∧ ∀ j t, q ≠ .inl (.move (.start j t))) (safely x) :=
      .ask ⟨trivial, nofun⟩ fun _ => .ret
    have arc (l : Link G) (o i j) : Asks (fun q => Cored.Below (LateStep v) q ∧ ∀ j t, q ≠ .inl (.move (.start j t))) (l.streamsFor o i j) := by
      refine (asks_mapM (fun u => Asks.seq (Asks.map ?_ _) ?_) _).bind fun _ => .ret <;> dsimp only <;> split_ifs <;>
        first | exact sec _ | exact .ret
    cases v
    case start => exact absurd ⟨_, _, rfl⟩ st
    case step l r p =>
      simp only [Vault.answer]
      rcases e : l.runBelow with e' | e'
      · refine (asks_mapM (fun j => ((arc ..).map _).seq (arc ..)) _).bind fun _ => ?_
        split_ifs <;> refine Asks.bind (by first | exact .ret | exact asks_mapM (fun _ => by apply sec) _) fun _ =>
          Asks.bind (by first | exact .ret | exact sec _) fun _ => Asks.ask (by exact ⟨⟨trivial, nofun⟩, nofun⟩) fun _ => .ret
      · exact .ask ⟨⟨trivial, fun _ => ⟨_, e⟩⟩, nofun⟩ fun _ => .ret
    case abort l =>
      simp only [Vault.answer]
      split
      · refine Asks.bind (.ask ⟨⟨trivial, nofun⟩, nofun⟩ fun _ => .ret) fun y => ?_
        split
        exacts [(((asks_mapM (fun _ => by apply sec) _).map _).map _).seq ((asks_mapM (fun _ => by apply sec) _).map _), .ret]
      · exact .ret
    case audit l b => exact (asks_mapM (fun _ => by apply sec) _).map _
    case sec => exact sec _
    all_goals exact .ask ⟨⟨trivial, nofun⟩, nofun⟩ fun _ => .ret
  refine asks.keeps (I := fun b' : Cored.Under G => Next b.1 b'.1) ?_ b f ⟨h, .refl _⟩
  rintro (x | x) s f a i
  · exact i.trans ((core_made x a.1.1 s.1 i.1 fun j _ _ _ e => absurd (congrArg Sum.inl e) (a.2 j _)).run ch
      (fun (q : Ora) (_ : Unit) (f : Feed) => (X.ora q, (), f)) () f)
  · exact i

def Sound (L : List KeyInfo) (w : Wires G) (b : Cored.Under G) : Prop :=
  CoreMade b.1 ∧ (∀ key ∈ L, Rooted b.1 key) ∧ ∀ x ∈ w.stored, Rooted b.1 x.2.2.1
variable (k X ch L) in
def Kp (x : W G α) : Prop := ∀ w b f, Sound L w b → Sound L (runW k X ch x w b f).1.2 (runW k X ch x w b f).2.1
theorem kp_pure {a : α} : Kp k X ch L (pure a) := fun _ _ _ h => h
theorem kp_fail : Kp k X ch L (failure : W G α) := fun _ _ _ h => h
theorem kp_fail_bind {g : α → W G β} : Kp k X ch L (failure >>= g) := fun _ _ _ h => h
theorem kp_bind {x : W G α} {g : α → W G β} (hx : Kp k X ch L x) (hg : ∀ a, Kp k X ch L (g a)) : Kp k X ch L (x >>= g) := by
  intro w b f h
  have := hx w b f h
  rw [runW_bind]
  rcases e : runW k X ch x w b f with ⟨⟨_ | a, w'⟩, b', f'⟩ <;> rw [e] at this
  exacts [this, hg a w' b' f' this]
theorem Sound.vault {w : Wires G} {b : Cored.Under G} (h : Sound L w b) (v : Vault G) (hv : Starts L v) (f : Feed) :
    Sound L w (vaultAt k X ch v b f).2.1 :=
  have u := vault_made (k := k) (X := X) (ch := ch) v b f h.1 h.2.1 hv
  ⟨u.1, fun key a => u.2.rooted (h.2.1 key a), fun x a => u.2.rooted (h.2.2 x a)⟩
theorem kp_down (v : Vault G) (hv : Starts L v := by trivial) : Kp k X ch L (MoulinMajority.down v) := fun _ _ f h => h.vault v hv f
theorem kp_sec (g : Fun) : Kp k X ch L (MoulinMajority.down (.sec (.ask g))) := kp_down _
theorem kp_hash (s p) : Kp k X ch L (Hash s p) := kp_down _
theorem kp_read {g : Wires G → W G β} (hg : ∀ s, Kp k X ch (L ++ s.stored.map (·.2.2.1)) (g s)) : Kp k X ch L (get >>= g) := by
  intro w b f h
  rw [runW_bind, runW_get]
  have := hg w w b f ⟨h.1, fun key a => (List.mem_append.1 a).elim (h.2.1 key) fun u => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 u; exact h.2.2 x hx, h.2.2⟩
  exact ⟨this.1, fun key a => this.2.1 key (List.mem_append_left _ a), this.2.2⟩
theorem kp_look {g : _ → W G β} (hg : ∀ v, Kp k X ch (L ++ v.2.map (·.2)) (g v)) : Kp k X ch L (MoulinMajority.down .look >>= g) := by
  intro w b f h
  rw [runW_bind, runW_down]
  have := hg (vaultAt k X ch .look b f).1 w b f ⟨h.1, fun key a => (List.mem_append.1 a).elim (h.2.1 key) fun u => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 u
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (show x ∈ b.1.2.stored.map fun y => (y.1, y.2.1) from hx)
    exact h.1.1 y hy, h.2.2⟩
  exact ⟨this.1, fun key a => this.2.1 key (List.mem_append_left _ a), this.2.2⟩
theorem kp_set {s s' : Wires G} (e : s'.stored = s.stored) : Kp k X ch (L ++ s.stored.map (·.2.2.1)) (set s' : W G PUnit) :=
  fun _ _ _ h => ⟨h.1, h.2.1, fun x hx => h.2.1 _ (List.mem_append_right _ (List.mem_map_of_mem (e ▸ hx)))⟩
theorem kp_need (p : Prop) : Kp k X ch L (need' p) := by
  unfold need'; split
  exacts [kp_pure, kp_fail]
theorem kp_map {x : W G α} (g : α → β) (hx : Kp k X ch L x) : Kp k X ch L (g <$> x) := by
  rw [map_eq_pure_bind]; exact kp_bind hx fun _ => kp_pure
theorem kp_modify {g : Wires G → Wires G} (e : ∀ w, (g w).stored = w.stored) :
    Kp k X ch L (modify g : W G PUnit) := fun w _ _ h => ⟨h.1, h.2.1, e w ▸ h.2.2⟩
theorem kp_get : Kp k X ch L (get : W G (Wires G)) := fun _ _ _ h => h
theorem kp_mapM {l : List α} {g : α → W G β} (hg : ∀ x, Kp k X ch L (g x)) : Kp k X ch L (l.mapM g) := by
  induction l with
  | nil => exact kp_pure
  | cons a l ih => rw [List.mapM_cons]; exact kp_bind (hg a) fun _ => kp_bind ih fun _ => kp_pure
theorem kp_filterM {l : List α} {g : α → W G Bool} (hg : ∀ x, Kp k X ch L (g x)) : Kp k X ch L (l.filterM g) := by
  have aux : ∀ (l acc : List α), Kp k X ch L (List.filterAuxM g l acc) := by
    intro l
    induction l with
    | nil => exact fun _ => kp_pure
    | cons a l ih => exact fun _ => kp_bind (hg a) fun _ => ih _
  exact kp_bind (aux _ _) fun _ => kp_pure
theorem kp_entry (l : Link G) (b : Message G) (f : MoulinMajority.Field G) : Kp k X ch L (l.entry b f) := by
  cases f <;> try exact kp_pure
  simp only [Link.entry]
  split
  exacts [kp_map _ (kp_mapM fun _ => kp_down _), kp_map _ (kp_mapM fun _ => kp_down _), kp_down _]
theorem kp_message (l : Link G) (b : Message G) : Kp k X ch L (l.message b) := by
  refine kp_map _ (kp_mapM fun f => kp_bind (kp_entry l b f) fun x => ?_)
  split
  exacts [kp_map _ (kp_mapM fun _ => kp_down _), kp_map _ (kp_mapM fun _ => kp_down _), kp_pure]
theorem kp_spoiled (l : Link G) (x : Cut G) : Kp k X ch L (l.spoiled x) := by
  refine kp_map _ (kp_filterM fun ⟨⟨f, j⟩, y⟩ => ?_)
  dsimp only
  split
  exacts [kp_map _ (kp_down _), kp_map _ (kp_down _), kp_pure]
theorem kp_keyed (l : Link G) (x : Cut G) (s : Wires G) : Kp k X ch L (l.keyed k x s) := by
  unfold Link.keyed
  dsimp only
  split <;> refine kp_bind (by first | exact kp_pure | exact kp_hash _ _) fun y =>
    kp_bind (kp_mapM fun ⟨⟨_, _⟩, _⟩ => kp_bind (kp_need _) fun _ => kp_map _ (kp_down _)) fun _ =>
      kp_bind (kp_mapM fun _ => kp_map _ (kp_down _)) fun _ => kp_pure
theorem kp_put (l : Link G) (c : ℕ) (said : Response G) : Kp k X ch L (l.put c said) := by
  cases said
  case sent b => exact kp_bind (kp_modify fun _ => rfl) fun _ => kp_message _ _
  all_goals exact kp_bind (kp_modify fun _ => rfl) fun _ => kp_pure
theorem kp_file (new : List (Party G × Bytes × KeyInfo × (Party G → ℕ))) (h : ∀ x ∈ new, x.2.2.1 ∈ L) :
    Kp k X ch L (modify fun s => { s with stored := new ++ s.stored } : W G PUnit) :=
  fun _ _ _ u => ⟨u.1, u.2.1, fun x hx => (List.mem_append.1 hx).elim (fun z => u.2.1 _ (h x z)) (u.2.2 x)⟩
theorem kp_post (c t) (l₁ : Link G) (x r bad) : Kp k X ch L (replyPost c t l₁ x r bad) := by
  unfold replyPost
  refine kp_bind (kp_down _) fun _ => kp_bind (kp_down _) fun _ => kp_look fun v => ?_
  dsimp only
  split
  · refine kp_bind (kp_file _ fun x u => ?_) fun _ => kp_put _ _ _
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 u
    exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_of_mem_take hy))
  · exact kp_bind kp_pure fun _ => kp_put _ _ _
theorem kp_ite {p : Prop} [Decidable p] {x y : W G α} (hx : Kp k X ch L x) (hy : Kp k X ch L y) : Kp k X ch L (if p then x else y) := by
  split; exacts [hx, hy]
theorem kp_wRest (l : Link G) (common w x bad) {κ : MoulinMajority.Task G → Link G → Cut G → Broadcast G → Finset (Party G) → W G β}
    (post : ∀ l₁ r, Kp k X ch L (κ l.task l₁ x r bad)) : Kp k X ch L (wRest k l common κ w x bad) := by
  unfold wRest
  dsimp only
  repeat' with_reducible first
    | exact post _ _ | refine kp_ite ?_ ?_ | refine kp_bind ?_ fun _ => ?_
    | exact kp_pure | exact kp_keyed _ _ _ | exact kp_sec _ | exact kp_hash _ _
theorem kp_reply (l : Link G) (c common private') : Kp k X ch L (l.reply k c common private') := by
  rw [reply_pre_post, replyPre_eq]
  unfold wTests
  have rest (w x bad) := kp_wRest (k := k) (X := X) (ch := ch) (L := L) l common w x bad fun l₁ r => kp_post c l.task l₁ x r bad
  refine kp_bind kp_get fun _ => kp_bind (kp_need _) fun _ => kp_bind (kp_modify fun _ => rfl) fun _ => ?_
  split
  · split
    · exact kp_bind (kp_entry _ _ _) fun _ => kp_bind (kp_need _) fun _ => kp_bind (kp_spoiled _ _) fun _ => rest _ _ _
    · exact kp_bind (kp_spoiled _ _) fun _ => rest _ _ _
  · exact kp_fail
theorem kp_keyHash (key : KeyInfo) : Kp k X ch L (keyHash key : W G Bytes) :=
  kp_bind (kp_down _) fun _ => kp_bind (kp_hash _ _) fun _ => kp_hash _ _
theorem kp_rest (s : Wires G) (j parts t keys) (ht : Starts L (.start j t)) : Kp k X ch L (openRest k s j parts t keys) := by
  unfold openRest
  refine kp_bind (kp_down _) fun _ => kp_bind (kp_down _ ht) fun _ => ?_
  split
  swap
  · exact kp_fail
  refine kp_bind (kp_down _) fun _ => kp_bind (kp_mapM fun _ => kp_bind (kp_need _) fun _ => kp_bind (kp_down _) fun _ => ?_) fun _ => ?_
  · split
    exacts [kp_pure, kp_fail]
  dsimp only
  split
  on_goal 1 => refine kp_bind (kp_down _) fun _ => ?_
  all_goals
    exact kp_bind (kp_down _) fun _ => kp_bind (kp_mapM fun _ => kp_down _) fun _ => kp_bind (kp_modify fun _ => rfl) fun _ => kp_put _ _ _
theorem kp_opening (j : Party G) (data) : Kp k X ch L (MoulinMajority.startRun k j data) := by
  rw [opening_eq]
  refine kp_read fun s => ?_
  have hand {x : Party G × Bytes × KeyInfo × (Party G → ℕ)} {P} (e : s.stored.find? P = some x) (parts S ρ keys) :
      Kp k X ch (L ++ s.stored.map (·.2.2.1)) (openRest k s j parts (.reshare S x.2.2.1 ρ) keys) :=
    kp_rest _ _ _ _ _ (List.mem_append_right _ (List.mem_map_of_mem (f := (·.2.2.1)) (List.mem_of_find?_eq_some e)))
  have make (parts ρ keys) : Kp k X ch (L ++ s.stored.map (·.2.2.1)) (openRest k s j parts (.keygen ρ) keys) := kp_rest _ _ _ _ _ trivial
  have batch (parts S key n keys) : Kp k X ch (L ++ s.stored.map (·.2.2.1)) (openRest k s j parts (.batch S key n) keys) :=
    kp_rest _ _ _ _ _ trivial
  unfold openWith
  dsimp only
  repeat' first
    | with_reducible first | exact kp_fail | exact kp_fail_bind | exact make _ _ _ | exact batch _ _ _ _ _ | exact hand ‹_› _ _ _ _
    | (with_reducible refine kp_bind ?_ fun _ => ?_
       focus with_reducible first | exact kp_need _ | exact kp_keyHash _)
    | rw [pure_bind]; dsimp only
    | split
theorem kp_act (x : ByteMove G) : Kp k X ch L (act k x) := by
  cases x <;> simp only [act]
  case ora | fn => exact kp_fail
  case start j data => exact kp_opening j data
  case committee => exact kp_read fun s => kp_bind (kp_hash _ _) fun _ => kp_bind (kp_need _) fun _ => kp_bind (kp_set rfl) fun _ => kp_pure
  case outside h ct y i j lo hi =>
    exact kp_read fun s => kp_bind (by cases y <;> exact kp_hash _ _) fun _ => kp_bind (kp_need _) fun _ =>
      kp_bind (kp_set rfl) fun _ => kp_down _
  case hedge => exact kp_bind (kp_down _) fun _ => kp_pure
  case reply => exact kp_bind kp_get fun _ => by split; exacts [kp_reply _ _ _ _, kp_fail]
  case abort =>
    refine kp_bind kp_get fun _ => ?_
    split
    · refine kp_bind (kp_need _) fun _ => kp_bind (kp_modify fun _ => rfl) fun _ => kp_bind (kp_down _) fun _ => ?_
      split
      exacts [kp_pure, kp_fail]
    · exact kp_fail
  case sign =>
    refine kp_read fun s => ?_
    split
    swap
    · exact kp_fail
    split
    swap
    · exact kp_fail
    refine kp_bind (kp_need _) fun _ => kp_bind (kp_down _) fun _ => kp_bind (kp_down _) fun _ => ?_
    split
    exacts [kp_bind (kp_hash _ _) fun _ => kp_bind (kp_set rfl) fun _ => kp_put _ _ _, kp_fail]
  case refused =>
    refine kp_bind kp_get fun _ => ?_
    split
    exacts [kp_bind (kp_need _) fun _ => kp_map _ (kp_mapM fun _ => kp_down _), kp_fail]

theorem wire_made (x : ByteMove G) (w : Wires G) (b : Cored.Under G) (f : Feed) (h : Sound [] w b) :
    Sound [] (wireAt k X ch x w b f).2.1.1 (wireAt k X ch x w b f).2.1.2 := by
  cases x
  case ora z => exact h.vault (k := k) (.ora z) trivial f
  case fn g =>
    simp only [wireAt, Wires.answer]
    rw [map_eq_pure_bind, runC_bind]
    show Sound [] w (runC ch (vaultAt k X ch) (callFun g) b f).2.1
    cases g with
    | g s y =>
      simp only [callFun, runC]
      split
      exacts [(h.vault (.sec _) trivial _).vault (k := k) (.ora _) trivial _, h.vault (.sec _) trivial _]
    | _ => exact h.vault (.sec _) trivial _
  all_goals exact kp_act _ w b f h
end Refine.MoulinMajorityFull.Rooting
