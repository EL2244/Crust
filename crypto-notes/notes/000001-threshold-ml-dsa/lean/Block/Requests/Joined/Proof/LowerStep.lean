import Block.Requests.Joined.Proof.State
import Block.Requests.Joined.Proof.Quiet
/-! # Honest steps neither name a session nor ask for a coin, so they do not read the list of coins -/
noncomputable section
namespace Block.Listed.Toss
open Block.Joined
open Block.Requests (τ' rounds' State lists model' protocol' forgery' unlist)
open Block.Joined.Toss
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Classical
variable [p : Params] {Q : Caps}
abbrev Held (Q : Caps) := (lists Q).Shared
def bare (z : Held Q) : Held Q := (({ z.1.1 with coins := [] }, z.1.2), z.2)
def Grows (z z' : Held Q) : Prop := z'.1.1.coins = z.1.1.coins ∧ z.1.1.joined ⊆ z'.1.1.joined
theorem Grows.refl (z : Held Q) : Grows z z := ⟨rfl, subset_rfl⟩
theorem Grows.trans (s t v : Held Q) (h : Grows s t) (h' : Grows t v) : Grows s v := ⟨h'.1.trans h.1, h.2.trans h'.2⟩
/-- The calls of the resources that do not read the list of coins. -/
def Blind : (lists Q).Ask → Prop
  | .inl (.name ..) => False
  | .inl (.coin _) => False
  | _ => True
variable (bad : ℕ → Prop) (c : Option ℕ) {y : (lists Q).Ask}
theorem ideal_bare (hy : Blind y) (z : Held Q) :
    (fun r => (r.1, bare r.2)) <$> (lists Q).ideal bad c y z = (lists Q).ideal bad c y (bare z) := by
  obtain ⟨⟨b, s⟩, B⟩ := z
  rcases y with (_ | ⟨sid, t, new⟩ | sid | _) | y | y
  · exact hy.elim
  · cases c with
    | none => rfl
    | some i =>
      have e : Prep.may { b with coins := [] } bad i sid t new = b.may bad i sid t new := rfl
      simp only [bare, Prep.answer, e]
      cases b.may bad i sid t new with
      | none => rfl
      | some N => cases b.drawn sid <;> rfl
  · simp only [bare, Prep.answer]
    split_ifs <;> rfl
  · exact hy.elim
  · cases c with
    | none => rfl
    | some i => dsimp only; split_ifs <;> rfl
  · rfl
theorem ideal_grows (hy : Blind y) (z : Held Q) : Leaves (fun r => Grows z r.2) ((lists Q).ideal bad c y z) := by
  obtain ⟨⟨b, s⟩, B⟩ := z
  rcases y with (_ | ⟨sid, t, new⟩ | sid | _) | y | y
  · exact hy.elim
  · cases c with
    | none => exact .refl _
    | some i =>
      simp only [Prep.answer]
      cases b.may bad i sid t new with
      | none => exact .refl _
      | some N => exact leaves_map (leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ => ⟨rfl, subset_rfl⟩)
  · simp only [Prep.answer]
    split_ifs
    exacts [⟨rfl, Set.subset_insert _ _⟩, .refl _]
  · exact hy.elim
  · cases c with
    | none => exact .refl _
    | some i => dsimp only; split_ifs <;> exact ⟨rfl, subset_rfl⟩
  · exact ⟨rfl, subset_rfl⟩
variable (i n : ℕ) (x) (u) (m : State) (z : Held Q)
theorem step_bare : (fun r => (r.1, bare r.2)) <$> ((lists Q).step i n x u m).serve ((lists Q).link bad i) z =
    ((lists Q).step i n x u m).serve ((lists Q).link bad i) (bare z) := by
  show _ <$> ((Requests.step i n m x).via (protocol' Q).route).serve _ z = ((Requests.step i n m x).via (protocol' Q).route).serve _ _
  rw [serve_via, serve_via]
  refine serve_abs_calls bare (fun y z hy => ?_) (noName i n x m) z
  rcases y with (y | y) | y
  · rfl
  · refine Eq.trans (congrArg _ (serve_call ..)) (.trans (ideal_bare bad _ (y := .inl y) ?_ z) (serve_call ..).symm)
    cases y <;> first | trivial | cases hy
  · exact Eq.trans (congrArg _ (serve_call ..)) (.trans (ideal_bare bad _ (y := .inr (.inl y)) trivial z) (serve_call ..).symm)
theorem step_grows : Leaves (fun r => Grows z r.2) (((lists Q).step i n x u m).serve ((lists Q).link bad i) z) := by
  show Leaves _ (((Requests.step i n m x).via (protocol' Q).route).serve _ z)
  rw [serve_via]
  refine serve_keeps_calls Grows.refl Grows.trans (fun y z hy => ?_) (noName i n x m) z
  rcases y with (y | y) | y
  · exact fun _ => .refl _
  · refine leaves_bind (ideal_grows bad _ (y := .inl y) ?_ z) fun _ h => h
    cases y <;> first | trivial | cases hy
  · exact leaves_bind (ideal_grows bad _ (y := .inr (.inl y)) trivial z) fun _ h => h
end Block.Listed.Toss
