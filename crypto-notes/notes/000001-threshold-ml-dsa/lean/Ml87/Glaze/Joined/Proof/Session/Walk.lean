import Ml87.Glaze.Joined.Proof.Session.Sane
-- A copy of `Glaze.Joined.Proof.Session.Walk` at the constants of ML-DSA-87.
/-! # Sessions: walks in a table -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly MeasureTheory Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {t t' : Table Γ} {id : Sid} {B : Order Γ} {b n : ℕ} {S : Finset (Party Γ.ρ)} {e root : Dig} {cms cms' : Party Γ.ρ → Option Dig}
  {seeds seeds' : Party Γ.ρ → B32} {sum sum' : Pad 11}

/-- The string is a part of a point in the table. -/
def HeldIn (t : Table Γ) (v : Dig) : Prop := ∃ z w, t z = some w ∧ Holds z v
/-- The second table keeps the points of the first. `Stable`: it has no new preimage of a string that the first holds. -/
def Keeps (t t' : Table Γ) : Prop := ∀ z w, t z = some w → t' z = some w
def Stable (t t' : Table Γ) : Prop := ∀ v, HeldIn t v → ∀ z w, t' z = some w → out z w = some v → t z = some w
/-- A digest has one preimage. -/
def OneWay (t : Table Γ) : Prop := ∀ z w z' w' v, t z = some w → t z' = some w' → out z w = some v → out z' w' = some v → z = z'
theorem Keeps.refl (t : Table Γ) : Keeps t t := fun _ _ h => h
theorem Stable.refl (t : Table Γ) : Stable t t := fun _ _ _ _ h _ => h
theorem anyOf_some {α : Type} {P : α → Prop} {x} (h : anyOf P = some x) : P x := by
  unfold anyOf at h; split_ifs at h with c; exact Option.some.inj h ▸ c.choose_spec
theorem anyOf_eq {α : Type} {P : α → Prop} {x} (h : P x) (u : ∀ y, P y → y = x) : anyOf P = some x := by
  unfold anyOf; rw [dif_pos ⟨x, h⟩]; exact congrArg some (u _ (Exists.choose_spec _))
theorem anyOf_ne {α : Type} {P : α → Prop} {x} (h : P x) : anyOf P ≠ none := by unfold anyOf; rw [dif_pos ⟨x, h⟩]; nofun

/-! ## What a larger table keeps -/
theorem Lists.mono (k : Keeps t t') (h : Lists t e cms root) : Lists t' e cms root := let ⟨l, h1, h2⟩ := h; ⟨l, k _ _ h1, k _ _ h2⟩
theorem Way.mono (k : Keeps t t') {d p x leaf} (h : Way t d p x leaf) : Way t' d p x leaf := by
  induction d generalizing p x with
  | zero => exact h
  | succ d ih => obtain ⟨l, r, h1, h2⟩ := h; refine ⟨l, r, k _ _ h1, ?_⟩; split_ifs at h2 ⊢ <;> exact ih h2
theorem Summed.mono (k : Keeps t t') (h : Summed t id B b root n sum) : Summed t' id B b root n sum := let ⟨l, h1, h2⟩ := h; ⟨l, h1.mono k, k _ _ h2⟩
theorem Opens.mono (k : Keeps t t') (h : Opens t id b S cms seeds) : Opens t' id b S cms seeds := fun l hl => by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 (h l hl).1
  exact ⟨(h l hl).1, (k _ _ ((h l hl).2.trans hc)).trans hc.symm⟩
theorem Pads.mono (k : Keeps t t') {pads} (h : Pads t id b S seeds n pads) : Pads t' id b S seeds n pads := fun l hl => k _ _ (h l hl)

/-! ## No new walk from a string that is held -/
theorem Lists.old (s : Stable t t') (he : HeldIn t e) (h : Lists t' e cms root) : Lists t e cms root :=
  let ⟨l, h1, h2⟩ := h; have h1 := s e he _ _ h1 rfl; ⟨l, h1, s l ⟨_, _, h1, .inl rfl⟩ _ _ h2 rfl⟩
theorem Lists.held_root (h : Lists t e cms root) : HeldIn t root := let ⟨_, h1, _⟩ := h; ⟨_, _, h1, .inr rfl⟩
theorem Lists.held_cm (h : Lists t e cms root) {l c} (hc : cms l = some c) : HeldIn t c := let ⟨_, _, h2⟩ := h; ⟨_, _, h2, l, hc⟩
theorem Opens.old (s : Stable t t') (hl : Lists t e cms root) (h : Opens t' id b S cms seeds) : Opens t id b S cms seeds := fun l m => by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 (h l m).1
  exact ⟨(h l m).1, (s c (hl.held_cm hc) _ _ ((h l m).2.trans hc) rfl).trans hc.symm⟩
theorem Way.old (s : Stable t t') {d p x leaf} (hx : HeldIn t x) (h : Way t' d p x leaf) : Way t d p x leaf ∧ HeldIn t leaf := by
  induction d generalizing p x with
  | zero => exact ⟨h, h ▸ hx⟩
  | succ d ih =>
    obtain ⟨l, r, h1, h2⟩ := h
    have h1 := s x hx _ _ h1 rfl
    split_ifs at h2 with c
    · have := ih ⟨_, _, h1, .inl rfl⟩ h2; exact ⟨⟨l, r, h1, by rw [if_pos c]; exact this.1⟩, this.2⟩
    · have := ih ⟨_, _, h1, .inr rfl⟩ h2; exact ⟨⟨l, r, h1, by rw [if_neg c]; exact this.1⟩, this.2⟩
theorem Summed.old (s : Stable t t') (hr : HeldIn t root) (h : Summed t' id B b root n sum) : Summed t id B b root n sum :=
  let ⟨l, h1, h2⟩ := h; let ⟨h1, h3⟩ := h1.old s hr; ⟨l, h1, s l h3 _ _ h2 rfl⟩

/-! ## One walk from each string -/
variable (u : OneWay t)
include u
theorem Lists.unique {root'} (h : Lists t e cms root) (h' : Lists t e cms' root') : cms = cms' ∧ root = root' := by
  obtain ⟨l, h1, h2⟩ := h; obtain ⟨l', h1', h2'⟩ := h'
  obtain ⟨rfl, rfl⟩ : l = l' ∧ root = root' := by simpa using u _ _ _ _ e h1 h1' rfl rfl
  exact ⟨by simpa using u _ _ _ _ l h2 h2' rfl rfl, rfl⟩
theorem Way.unique {d p x leaf leaf'} (h : Way t d p x leaf) (h' : Way t d p x leaf') : leaf = leaf' := by
  induction d generalizing p x with
  | zero => exact h.symm.trans h'
  | succ d ih =>
    obtain ⟨l, r, h1, h2⟩ := h; obtain ⟨l', r', h1', h2'⟩ := h'
    obtain ⟨rfl, rfl⟩ : l = l' ∧ r = r' := by simpa using u _ _ _ _ x h1 h1' rfl rfl
    split_ifs at h2 h2' <;> exact ih h2 h2'
theorem Summed.unique (h : Summed t id B b root n sum) (h' : Summed t id B b root n sum') : sum = sum' := by
  obtain ⟨l, h1, h2⟩ := h; obtain ⟨l', h1', h2'⟩ := h'
  obtain rfl := h1.unique u h1'
  simpa using u _ _ _ _ l h2 h2' rfl rfl
theorem Opens.unique (h : Opens t id b S cms seeds) (h' : Opens t id b S cms seeds') {l} (hl : l ∈ S) : seeds l = seeds' l := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 (h l hl).1
  simpa using u _ _ _ _ c ((h l hl).2.trans hc) ((h' l hl).2.trans hc) rfl rfl

/-! ## The look-ups of the simulator -/
omit u in
theorem walk_way {d p x leaf} (h : HashTree.walk (fun x => anyOf fun y : Dig × Dig => t (.sumTree y.1 y.2) = some x) d p x = some leaf) : Way t d p x leaf := by
  induction d generalizing p x with
  | zero => exact Option.some.inj h
  | succ d ih =>
    obtain ⟨y, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    refine ⟨y.1, y.2, (anyOf_some h1 :), ?_⟩
    split_ifs at h2 ⊢ <;> exact ih h2
theorem Way.walk {d p x leaf} (h : Way t d p x leaf) : HashTree.walk (fun x => anyOf fun y : Dig × Dig => t (.sumTree y.1 y.2) = some x) d p x = some leaf := by
  induction d generalizing p x with
  | zero => exact congrArg some h
  | succ d ih =>
    obtain ⟨l, r, h1, h2⟩ := h
    have : (anyOf fun y : Dig × Dig => t (.sumTree y.1 y.2) = some x) = some (l, r) :=
      anyOf_eq h1 fun y hy => Prod.ext_iff.2 (by simpa using u _ _ _ _ x hy h1 rfl rfl)
    simp only [HashTree.walk, this, Option.bind_some]
    split_ifs at h2 ⊢ <;> exact ih h2
omit u in
theorem sumAt_summed (h : sumAt t id B b root n = some sum) : Summed t id B b root n sum :=
  let ⟨l, h1, h2⟩ := Option.bind_eq_some_iff.1 h; ⟨l, walk_way h1, (anyOf_some h2 :)⟩
theorem Summed.sumAt (h : Summed t id B b root n sum) : sumAt t id B b root n = some sum := by
  obtain ⟨l, h1, h2⟩ := h
  refine Option.bind_eq_some_iff.2 ⟨l, h1.walk u, anyOf_eq h2 fun y hy => ?_⟩
  simpa using u _ _ _ _ l hy h2 rfl rfl
omit u in
theorem behind_some {i cm} (h : behind t id b S i cm e = some (root, seeds)) :
    ∃ cms, Lists t e cms root ∧ cms i = some cm ∧ Opens t id b (S.erase i) cms seeds := by
  obtain ⟨y, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨cms, h2, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨sd, h3, h⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact ⟨cms, ⟨y.1, (anyOf_some h1 :), (anyOf_some h2 :)⟩, (anyOf_some h3).1, (anyOf_some h3).2⟩
theorem behind_ne {i cm} (h : Lists t e cms root) (hi : cms i = some cm) (o : Opens t id b (S.erase i) cms seeds) : behind t id b S i cm e ≠ none := by
  obtain ⟨l, h1, h2⟩ := h
  have e1 : (anyOf fun y : Dig × Dig => t (.bound y.1 y.2) = some e) = some (l, root) :=
    anyOf_eq h1 fun y hy => Prod.ext_iff.2 (by simpa using u _ _ _ _ e hy h1 rfl rfl)
  have e2 : (anyOf fun c => t (.padsListed c) = some l) = some cms := anyOf_eq h2 fun y hy => by simpa using u _ _ _ _ l hy h2 rfl rfl
  obtain ⟨sd, e3⟩ := Option.ne_none_iff_exists'.1 (anyOf_ne (P := fun sd : Party Γ.ρ → B32 =>
    cms i = some cm ∧ ∀ l ∈ S.erase i, cms l ≠ none ∧ t (.padCommit id l b (sd l)) = cms l) ⟨hi, o⟩)
  simp only [behind, e1, e2, e3, Option.bind_eq_bind, Option.bind_some]; nofun
omit u in
/-- The look-ups read points whose answers are digests alone. -/
theorem closing_congr (h : ∀ z, Digest z → t z = t' z) (U : PieceSet Γ.ρ) (j view closed i cm) :
    closing U j t view closed id b S B i cm = closing U j t' view closed id b S B i cm := by
  have e1 : sumAt t id B b = sumAt t' id B b := by funext r n; simp only [sumAt, h (.sumTree ..) trivial, h (.sumLeaf ..) trivial]
  have e2 : behind t id b S i cm = behind t' id b S i cm := by
    funext e; simp only [behind, h (.bound ..) trivial, h (.padsListed _) trivial, h (.padCommit ..) trivial]
  simp only [closing, e1, e2]

end Glaze.Game.Joined.Sess
