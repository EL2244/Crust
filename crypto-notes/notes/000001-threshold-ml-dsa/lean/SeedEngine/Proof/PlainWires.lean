import SeedEngine.Statement.Plain
import SeedEngine.Proof.SharingTools

/-! What the constructors of wires hold, and where they stand. -/
noncomputable section
namespace SeedEngine.Proof.Plain
open Finset Function Classical Common Setting Setting.Program

/-! ## Points and maps -/
section Points
variable {H σ : Type} [Fintype H] {f : ℕ}

theorem at_none {R : Type} [CommRing R] (π : Points H R) (a : R) (p : Sets H f → R) : π.at a none p = ∑ U, p U := rfl

theorem at_add {R : Type} [CommRing R] (π : Points H R) (a : R) (o : Option H) (p p' : Sets H f → R) :
    π.at a o (fun U => p U + p' U) = π.at a o p + π.at a o p' := by
  cases o <;> simp [Points.at, Points.point, sum_add_distrib, add_mul]

theorem at_zero {R : Type} [CommRing R] (π : Points H R) (a : R) (o : Option H) :
    π.at a o (fun _ : Sets H f => 0) = 0 := by
  cases o <;> simp [Points.at, Points.point]

omit [Fintype H] in
theorem map_phi {k k' : Kind H σ} (m : k.Map k') (s : σ) (j : H) (U : Finset H) (y : k.P) :
    m.map (y * k.pts.phi (k.slot s) U (k.pts.x j)) = m.map y * k'.pts.phi (k'.slot s) U (k'.pts.x j) := by
  have sub (u : H) (z : k.P) : m.map ((k.slot s - k.pts.x u) * z) = (k'.slot s - k'.pts.x u) * m.map z := by
    rw [sub_mul, map_sub, m.slot, m.point, sub_mul]
  have inv (u : H) (z : k.P) :
      m.map (Ring.inverse (k.slot s - k.pts.x u) * z) = Ring.inverse (k'.slot s - k'.pts.x u) * m.map z := by
    have h := sub u (Ring.inverse (k.slot s - k.pts.x u) * z)
    rw [Ring.mul_inverse_cancel_left _ _ (k.isSlot s u)] at h
    rw [h, Ring.inverse_mul_cancel_left _ _ (k'.isSlot s u)]
  unfold Points.phi
  induction U using Finset.induction_on generalizing y with
  | empty => simp
  | insert u U hu ih =>
    rw [prod_insert hu, prod_insert hu, ← mul_assoc y, ih, ← mul_assoc (m.map y)]
    congr 1
    rw [show y * ((k.pts.x j - k.pts.x u) * Ring.inverse (k.slot s - k.pts.x u)) =
      k.pts.x j * (Ring.inverse (k.slot s - k.pts.x u) * y) - k.pts.x u * (Ring.inverse (k.slot s - k.pts.x u) * y) by ring,
      map_sub, m.point, m.point, inv]
    ring

theorem map_at {k k' : Kind H σ} (m : k.Map k') (s : σ) (o : Option H) (p : Sets H f → k.P) :
    m.map (k.pts.at (k.slot s) o p) = k'.pts.at (k'.slot s) o fun U => m.map (p U) := by
  cases o with
  | none => exact map_sum _ _ _
  | some j => simp only [Points.at, Points.point, map_sum, map_phi]

omit [Fintype H] in
theorem respects_of_into {k : Kind H σ} {c : CheckRing H σ} (ι : k.Into c) : k.Respects := fun w hw w' hw' e => by
  rw [← ι.zero _ (k.W.mul_mem hw hw'), map_mul, ← mul_assoc, (ι.zero w hw).2 e, zero_mul]
omit [Fintype H] in
theorem respects_of_exact {k : Kind H σ} (h : k.Exact) : k.Respects := fun w hw w' _ e => by
  rw [h w hw e, zero_mul, map_zero]
omit [Fintype H] in
theorem map_respects_of_exact {k k' : Kind H σ} (h : k.Exact) (m : k.Map k') : m.Respects := fun w hw e => by
  rw [h w hw e, map_zero, map_zero]
omit [Fintype H] in
theorem eq_of_exact {k : Kind H σ} (h : k.Exact) {w w' : k.P} (hw : w ∈ k.W) (hw' : w' ∈ k.W) (e : k.pr w = k.pr w') :
    w = w' := sub_eq_zero.1 (h _ (k.W.sub_mem hw hw') (by rw [map_sub, e, sub_self]))
omit [Fintype H] in
theorem pr_map_congr {k k' : Kind H σ} {m : k.Map k'} (h : m.Respects) {w w' : k.P} (hw : w ∈ k.W) (hw' : w' ∈ k.W)
    (e : k.pr w = k.pr w') : k'.pr (m.map w) = k'.pr (m.map w') := by
  have := h _ (k.W.sub_mem hw hw') (by rw [map_sub, e, sub_self])
  rwa [map_sub, map_sub, sub_eq_zero] at this
omit [Fintype H] in
theorem pr_mul_congr {k : Kind H σ} (h : k.Respects) {a a' b b' : k.P} (ha : a ∈ k.W) (ha' : a' ∈ k.W) (hb : b ∈ k.W)
    (hb' : b' ∈ k.W) (e : k.pr a = k.pr a') (e' : k.pr b = k.pr b') : k.pr (a * b) = k.pr (a' * b') := by
  have h1 := h _ (k.W.sub_mem ha ha') b hb (by rw [map_sub, e, sub_self])
  have h2 := h _ (k.W.sub_mem hb hb') a' ha' (by rw [map_sub, e', sub_self])
  rw [← sub_eq_zero, ← map_sub, show a * b - a' * b' = (a - a') * b + (b - b') * a' by ring, map_add, h1, h2, add_zero]
end Points

variable {G : Setting} (P : G.Program) {k k' : Kind G.H G.σ}

theorem respects_of_checks {s : G.S} (h : P.Checks s) : (G.kind s).Respects :=
  let ⟨_, h⟩ := h
  respects_of_into (Option.get _ h)

/-! ## Slots -/
@[simp] theorem slot_seeds (s) (g : G.Sets → G.Stream → G.Vals → G.Replies → k.W) : (Wire.seeds s g).slot = s := rfl
@[simp] theorem slot_family (s F) (g : G.Stream → k.W) : (Wire.family s F g).slot = s := rfl
@[simp] theorem slot_drawn (s) (g : G.Stream → k.W) : (Wire.drawn s g).slot = s := rfl
@[simp] theorem slot_known (s j) (g : G.Stream → k.W) : (Wire.known s j g).slot = s := rfl
@[simp] theorem slot_ofSet (s U) (g : G.Stream → G.Vals → G.Replies → k.W) : (Wire.ofSet s U g).slot = s := rfl
@[simp] theorem slot_mask (s o) (m : G.Stream → k.V) : (Wire.mask s o m).slot = s := rfl
@[simp] theorem slot_public (s) (c : G.Replies → k.W) : (Wire.public' s c).slot = s := rfl
@[simp] theorem slot_carry (slot s) (c : G.Car s) : (Wire.carry slot s c).slot = slot := rfl
@[simp] theorem slot_last (s) (l : G.Las s) : (Wire.last s l).slot = G.lasSlot s l := rfl
@[simp] theorem slot_add (w w' : G.Wire k) : (w.add w').slot = w.slot := rfl
@[simp] theorem slot_map (w : G.Wire k) (m : G.Replies → k.Map k') : (w.map m).slot = w.slot := rfl
@[simp] theorem slot_held (p : G.Place) (s o m) : (Wire.held p s o m).slot = s := rfl

/-! ## Points and values -/
section Laws
variable (o : Option G.H) (h : G.Hand) (e : G.Replies)

theorem wire_seeds (s) (g : G.Sets → G.Stream → G.Vals → G.Replies → k.W) :
    P.wire (.seeds s g) o h e = k.pts.at (k.slot s) o fun U => g U (h.t U) (P.within U.1 h.vals) e := by
  simp [Program.wire, Wire.seeds]
theorem wire_family (s F) (g : G.Stream → k.W) :
    P.wire (.family s F g) o h e = k.pts.at (k.slot s) o fun U => if F U then g (h.t U) else 0 := by
  rw [Wire.family, wire_seeds]
  congr 1; funext U; split_ifs <;> rfl
theorem wire_drawn (s) (g : G.Stream → k.W) : P.wire (.drawn s g) o h e = k.pts.at (k.slot s) o fun U => g (h.t U) := by
  rw [Wire.drawn, wire_family]; simp
theorem wire_known (s j) (g : G.Stream → k.W) :
    P.wire (.known s j g) o h e = k.pts.at (k.slot s) o (without j fun U => g (h.t U)) := by
  rw [Wire.known, wire_family]
  congr 1; funext U; simp [without]
theorem wire_ofSet (s U₀) (g : G.Stream → G.Vals → G.Replies → k.W) : P.wire (.ofSet s U₀ g) o h e =
    k.pts.at (k.slot s) o fun U => if U = U₀ then g (h.t U) (P.within U.1 h.vals) e else 0 := by
  rw [Wire.ofSet, wire_seeds]
  congr 1; funext U; split_ifs <;> rfl
theorem wire_mask (s) (m : G.Stream → k.V) : P.wire (.mask s none m) o h e = k.pts.at (k.slot s) o fun U => k.up (m (h.t U)) := by
  rw [Wire.mask, wire_family]; simp
theorem wire_mask_some (s j) (m : G.Stream → k.V) :
    P.wire (.mask s (some j) m) o h e = k.pts.at (k.slot s) o (without j fun U => k.up (m (h.t U))) := by
  rw [Wire.mask, wire_family]
  congr 1; funext U; simp [without]
theorem wire_public (s) (c : G.Replies → k.W) : P.wire (.public' s c) o h e = c e := by
  simp [Program.wire, Wire.public', at_zero]
theorem sum_single {N : G.S → Type} [∀ s, Fintype (N s)] (s : G.S) (c : N s) (y : (s : G.S) → N s → (G.kind s).P) :
    ∑ s', ∑ c', ((Wire.single s c s' c' e).map fun m => m.map (y s' c')).getD 0 = y s c := by
  rw [sum_eq_single s (fun s' _ hs => by simp [Wire.single, update_of_ne hs]) (by simp),
    sum_eq_single c (fun c' _ hc => by simp [Wire.single, hc]) (by simp)]
  simp [Wire.single, Kind.Map.refl]
theorem wire_carry (slot s) (c : G.Car s) : P.wire (.carry slot s c) o h e = h.car s c := by
  simp [Program.wire, Wire.carry, at_zero, sum_single]
theorem wire_last (s) (l : G.Las s) : P.wire (.last s l) o h e = h.las s l := by
  simp [Program.wire, Wire.last, at_zero, sum_single]
theorem merge_add {k₀ : Kind G.H G.σ} (a b : Option (k₀.Map k)) (y : k₀.P) :
    ((Option.merge Kind.Map.add a b).map fun m => m.map y).getD 0 =
      (a.map fun m => m.map y).getD 0 + (b.map fun m => m.map y).getD 0 := by
  cases a <;> cases b <;> simp [Option.merge, Kind.Map.add]
theorem wire_add {w w' : G.Wire k} (hs : w.slot = w'.slot) :
    P.wire (w.add w') o h e = P.wire w o h e + P.wire w' o h e := by
  simp only [Program.wire, Wire.add, merge_add, sum_add_distrib, Pi.add_apply, at_add, ← hs]
  abel
theorem map_trans {k₀ : Kind G.H G.σ} (a : Option (k₀.Map k)) (m : k.Map k') (y : k₀.P) :
    ((a.map (·.trans m)).map fun n => n.map y).getD 0 = m.map ((a.map fun n => n.map y).getD 0) := by
  cases a <;> simp [Kind.Map.trans]
theorem wire_map (w : G.Wire k) (m : G.Replies → k.Map k') : P.wire (w.map m) o h e = (m e).map (P.wire w o h e) := by
  simp only [Program.wire, Wire.map, map_trans, map_add, map_sum, map_at]
theorem wire_held (p : G.Place) (s owner m) :
    P.wire (.held p s owner m) o h e = P.wire (.mask s owner m) o h e + (G.kind _).up (e p) := by
  rw [Wire.held, wire_add P o h e (by rfl), wire_public]
theorem masked_input {p j value} (hp : P.role p = .input j value) : P.masked p o h =
    (G.kind _).pts.at ((G.kind _).slot (P.maskSlot p)) o (without j fun U => (G.kind _).up (P.mask p (h.t U))) := by
  simp only [Program.masked, hp]
theorem masked_kept {p S φ} (hp : P.role p = .kept S φ) : P.masked p o h =
    (G.kind _).pts.at ((G.kind _).slot (P.maskSlot p)) o fun U => (G.kind _).up (P.mask p (h.t U)) := by
  simp only [Program.masked, hp]
theorem masked_loose {p S φ j} (hp : P.role p = .loose S φ j) : P.masked p o h =
    (G.kind _).pts.at ((G.kind _).slot (P.maskSlot p)) o fun U => (G.kind _).up (P.mask p (h.t U)) := by
  simp only [Program.masked, hp]
theorem masked_other {p} (hp : ¬ P.Masked p) : P.masked p o h = 0 := by
  unfold Program.Masked at hp
  unfold Program.masked
  split <;> simp_all
theorem wire_input {p j value} (hp : P.role p = .input j value) :
    P.wire (.held p (P.maskSlot p) (some j) (P.mask p)) o h e = P.masked p o h + (G.kind _).up (e p) := by
  rw [wire_held, wire_mask_some, masked_input P o h hp]
theorem wire_kept {p S φ} (hp : P.role p = .kept S φ) :
    P.wire (.held p (P.maskSlot p) none (P.mask p)) o h e = P.masked p o h + (G.kind _).up (e p) := by
  rw [wire_held, wire_mask, masked_kept P o h hp]
theorem wire_loose {p S φ j} (hp : P.role p = .loose S φ j) :
    P.wire (.mask (P.maskSlot p) none (P.mask p)) o h e = P.masked p o h := by
  rw [wire_mask, masked_loose P o h hp]
theorem value_input {p j value s} (hp : P.role p = .input j value) :
    P.wire (.held p s (some j) (P.mask p)) none h e = P.masked p none h + (G.kind _).up (e p) := wire_input P none h e hp
theorem value_kept {p S φ s} (hp : P.role p = .kept S φ) :
    P.wire (.held p s none (P.mask p)) none h e = P.masked p none h + (G.kind _).up (e p) := wire_kept P none h e hp
theorem value_loose {p S φ j s} (hp : P.role p = .loose S φ j) :
    P.wire (.mask s none (P.mask p)) none h e = P.masked p none h := wire_loose P none h e hp

theorem wire_family_none (s F) (g : G.Stream → k.W) :
    P.wire (.family s F g) none h e = ∑ U, if F U then (g (h.t U) : k.P) else 0 := wire_family P none h e s F g
theorem wire_drawn_none (s) (g : G.Stream → k.W) : P.wire (.drawn s g) none h e = ∑ U, (g (h.t U) : k.P) := wire_drawn P none h e s g
theorem wire_known_none (s j) (g : G.Stream → k.W) :
    P.wire (.known s j g) none h e = ∑ U : G.Sets, if j ∈ U.1 then 0 else (g (h.t U) : k.P) := by
  rw [wire_known, at_none]
  exact sum_congr rfl fun U _ => by unfold without; congr
theorem wire_ofSet_none (s U₀) (g : G.Stream → G.Vals → G.Replies → k.W) :
    P.wire (.ofSet s U₀ g) none h e = g (h.t U₀) (P.within U₀.1 h.vals) e := by
  rw [wire_ofSet, at_none]; simp
theorem wire_mask_none (s) (m : G.Stream → k.V) : P.wire (.mask s none m) none h e = ∑ U, k.up (m (h.t U)) := wire_mask P none h e s m
theorem wire_mask_some_none (s j) (m : G.Stream → k.V) :
    P.wire (.mask s (some j) m) none h e = ∑ U : G.Sets, if j ∈ U.1 then 0 else k.up (m (h.t U)) := by
  rw [wire_mask_some, at_none]
  exact sum_congr rfl fun U _ => by unfold without; congr
/-- The sum of two wires as values needs no common slot. -/
theorem wire_add_none (w w' : G.Wire k) : P.wire (w.add w') none h e = P.wire w none h e + P.wire w' none h e := by
  simp only [Program.wire, Wire.add, merge_add, sum_add_distrib, Pi.add_apply, at_none]
  abel

theorem linear_one (ws : List (G.Wire k)) : P.linear ws 1 o h e = (ws.map fun w => P.wire w o h e).sum := by
  simp [Program.linear]
theorem form_one (φ : G.Form k) : P.form φ 1 o h e =
    (φ.prods.map fun t => P.wire t.1 o h e * P.wire t.2 o h e).sum + (φ.lin.map fun w => P.wire w o h e).sum := by
  simp [Program.form, linear_one]

theorem map_mem {k₀ : Kind G.H G.σ} (a : Option (k₀.Map k)) {y : k₀.P} (hy : y ∈ k₀.W) :
    (a.map fun m => m.map y).getD 0 ∈ k.W := by
  cases a
  exacts [k.W.zero_mem, Kind.Map.value _ y hy]
theorem wire_mem (hc : ∀ s c, h.car s c ∈ (G.kind s).W) (hl : ∀ s l, h.las s l ∈ (G.kind s).W) (w : G.Wire k) :
    P.wire w none h e ∈ k.W :=
  k.W.add_mem (k.W.add_mem (k.W.add_mem (k.W.sum_mem fun _ _ => w.piece_mem ..)
    (k.W.sum_mem fun s _ => k.W.sum_mem fun c _ => map_mem _ (hc s c)))
    (k.W.sum_mem fun s _ => k.W.sum_mem fun l _ => map_mem _ (hl s l))) (w.const_mem e)
theorem linear_mem (hc : ∀ s c, h.car s c ∈ (G.kind s).W) (hl : ∀ s l, h.las s l ∈ (G.kind s).W) (ws : List (G.Wire k)) :
    P.linear ws 1 none h e ∈ k.W := by
  rw [linear_one]
  refine k.W.list_sum_mem fun y hy => ?_
  obtain ⟨w, -, rfl⟩ := List.mem_map.1 hy
  exact wire_mem P h e hc hl w
theorem form_mem (hc : ∀ s c, h.car s c ∈ (G.kind s).W) (hl : ∀ s l, h.las s l ∈ (G.kind s).W) (φ : G.Form k) :
    P.form φ 1 none h e ∈ k.W := by
  rw [form_one, ← linear_one]
  refine k.W.add_mem (k.W.list_sum_mem fun y hy => ?_) (linear_mem P h e hc hl _)
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hy
  exact k.W.mul_mem (wire_mem P h e hc hl _) (wire_mem P h e hc hl _)
theorem masked_mem (p : G.Place) : P.masked p none h ∈ (G.kind (G.sort p)).W := by
  have up (U : G.Sets) := (G.kind (G.sort p)).up_mem (P.mask p (h.t U))
  rcases hr : P.role p with _ | ⟨j, v⟩ | _ | _ | _ | _ | _
  case input =>
    rw [masked_input P none h hr, at_none]
    exact (G.kind _).W.sum_mem fun U _ => by by_cases hU : j ∈ U.1 <;> simp [without, hU, up]
  case kept => rw [masked_kept P none h hr]; exact (G.kind _).W.sum_mem fun U _ => up U
  case loose => rw [masked_loose P none h hr]; exact (G.kind _).W.sum_mem fun U _ => up U
  all_goals rw [masked_other P none h (by simp [Program.Masked, hr])]; exact (G.kind _).W.zero_mem

theorem pr_masked_input {p j value} (hp : P.role p = .input j value) :
    (G.kind _).pr (P.masked p none h) = ∑ U : G.Sets, if j ∈ U.1 then 0 else P.mask p (h.t U) := by
  rw [masked_input P none h hp, at_none, map_sum]
  refine sum_congr rfl fun U _ => ?_
  by_cases hU : j ∈ U.1 <;> simp [without, hU, Kind.pr_up]
theorem pr_masked_kept {p S φ} (hp : P.role p = .kept S φ) : (G.kind _).pr (P.masked p none h) = ∑ U, P.mask p (h.t U) := by
  simp only [masked_kept P none h hp, at_none, map_sum, Kind.pr_up]
theorem pr_masked_loose {p S φ j} (hp : P.role p = .loose S φ j) :
    (G.kind _).pr (P.masked p none h) = ∑ U, P.mask p (h.t U) := by
  simp only [masked_loose P none h hp, at_none, map_sum, Kind.pr_up]
/-- The mask reads the pieces of the sets without its owner. -/
theorem pr_masked {p} (hp : P.Masked p) : (G.kind _).pr (P.masked p none h) =
    ∑ U : G.Sets, if ∃ j ∈ U.1, P.owner (.prog p) = some j then 0 else P.mask p (h.t U) := by
  unfold Program.Masked at hp
  rcases hr : P.role p with _ | ⟨j, v⟩ | _ | _ | _ | _ | _ <;> simp only [hr] at hp
  · simp [pr_masked_input P h hr, Program.owner, hr]
  · simp [pr_masked_kept P h hr, Program.owner, hr]
  · simp [pr_masked_loose P h hr, Program.owner, hr]

/-- A wire that may read no lasting wire does not read them. -/
theorem wire_las {w : G.Wire k} (hw : P.Placed False w) (las : G.Lass) : P.wire w o { h with las := las } e = P.wire w o h e := by
  have none' (s l) : w.lasting s l e = none := Option.not_isSome_iff_eq_none.1 fun x => (hw.2 s l e x).1
  simp [Program.wire, none']
theorem wire_congr {w : G.Wire k} (hw : P.Placed False w) {h h' : G.Hand} (ht : h.t = h'.t) (hv : h.vals = h'.vals)
    (hc : h.car = h'.car) : P.wire w o h e = P.wire w o h' e := by
  obtain ⟨t, v, c, l⟩ := h
  obtain ⟨t', v', c', l'⟩ := h'
  cases ht; cases hv; cases hc
  exact wire_las P o ⟨t, v, c, l'⟩ e hw l
end Laws

/-! ## Where wires stand, and who knows them -/
section Placed
variable {b : Prop} {j : G.H}

theorem placed_seeds (s) (g : G.Sets → G.Stream → G.Vals → G.Replies → k.W) : P.Placed b (.seeds s g) := ⟨fun _ _ _ h => by simp [Wire.seeds] at h, fun _ _ _ h => by simp [Wire.seeds] at h⟩
theorem placed_family (s F) (g : G.Stream → k.W) : P.Placed b (.family s F g) := placed_seeds P _ _
theorem placed_drawn (s) (g : G.Stream → k.W) : P.Placed b (.drawn s g) := placed_seeds P _ _
theorem placed_known (s j) (g : G.Stream → k.W) : P.Placed b (.known s j g) := placed_seeds P _ _
theorem placed_ofSet (s U) (g : G.Stream → G.Vals → G.Replies → k.W) : P.Placed b (.ofSet s U g) := placed_seeds P _ _
theorem placed_mask (s o) (m : G.Stream → k.V) : P.Placed b (.mask s o m) := placed_seeds P _ _
theorem placed_public (s) (c : G.Replies → k.W) : P.Placed b (.public' s c) :=
  ⟨fun _ _ _ h => by simp [Wire.public'] at h, fun _ _ _ h => by simp [Wire.public'] at h⟩
theorem single_isSome {N : G.S → Type} {s s' : G.S} {c : N s} {c' : N s'} {e : G.Replies}
    (h : (Wire.single s c s' c' e).isSome) : (⟨s', c'⟩ : Σ s, N s) = ⟨s, c⟩ := by
  by_cases hs : s' = s
  · subst hs
    by_cases hc : c' = c
    · rw [hc]
    · simp [Wire.single, hc] at h
  · simp [Wire.single, update_of_ne hs] at h
theorem placed_carry {slot s} {c : G.Car s} {a} (ha : P.reads s c = some a) (hs : a.slot = slot) :
    P.Placed b (.carry slot s c) := by
  refine ⟨fun s' c' e h => ?_, fun _ _ _ h => by simp [Wire.carry] at h⟩
  cases single_isSome h
  exact ⟨a, ha, hs⟩
theorem placed_last {s} {l : G.Las s} (hb : b) (hl : P.needs s l) : P.Placed b (.last s l) := by
  refine ⟨fun _ _ _ h => by simp [Wire.last] at h, fun s' l' e h => ?_⟩
  cases single_isSome h
  exact ⟨hb, hl, rfl⟩
theorem merge_isSome {α : Type} {g : α → α → α} {a b : Option α} (h : (Option.merge g a b).isSome) : a.isSome ∨ b.isSome := by
  cases a <;> cases b <;> simp_all [Option.merge]
theorem placed_not {w : G.Wire k} (h : P.Placed b w) (hb : ¬ b) : P.Placed False w :=
  ⟨h.1, fun s l e m => (hb (h.2 s l e m).1).elim⟩
theorem placed_add {w w' : G.Wire k} (h : P.Placed b w) (h' : P.Placed b w') (hs : w.slot = w'.slot) :
    P.Placed b (w.add w') :=
  ⟨fun s c e x => (merge_isSome x).elim (h.1 s c e) fun y => (h'.1 s c e y).imp fun _ z => ⟨z.1, z.2.trans hs.symm⟩,
    fun s l e x => (merge_isSome x).elim (h.2 s l e) fun y =>
      let z := h'.2 s l e y
      ⟨z.1, z.2.1, z.2.2.trans hs.symm⟩⟩
theorem placed_map {w : G.Wire k} (h : P.Placed b w) (m : G.Replies → k.Map k') : P.Placed b (w.map m) :=
  ⟨fun s c e x => h.1 s c e (by simpa [Wire.map] using x), fun s l e x => h.2 s l e (by simpa [Wire.map] using x)⟩
theorem placed_held (p : G.Place) (s o m) : P.Placed b (.held p s o m) :=
  placed_add P (placed_mask P _ _ _) (placed_public P _ _) rfl

theorem known_family (s) {F : G.Sets → Prop} (hF : ∀ U, F U → j ∉ U.1) (g : G.Stream → k.W) : P.Known j (.family s F g) :=
  ⟨fun U t x e h => by
    have : ¬ F U := fun y => hF U y h
    simp [Wire.family, Wire.seeds, this], fun _ _ _ h => by simp [Wire.family, Wire.seeds] at h⟩
theorem known_known (s) (g : G.Stream → k.W) : P.Known j (.known s j g) := known_family P s (fun _ h => h) g
theorem known_ofSet (s) {U : G.Sets} (hU : j ∉ U.1) (g : G.Stream → G.Vals → G.Replies → k.W) : P.Known j (.ofSet s U g) :=
  ⟨fun U' t x e h => by
    have : U' ≠ U := fun y => hU (y ▸ h)
    simp [Wire.ofSet, Wire.seeds, this], fun _ _ _ h => by simp [Wire.ofSet, Wire.seeds] at h⟩
theorem known_mask (s) (m : G.Stream → k.V) : P.Known j (.mask s (some j) m) := known_family P s (fun _ h => h j rfl) _
theorem known_public (s) (c : G.Replies → k.W) : P.Known j (.public' s c) :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ h => by simp [Wire.public'] at h⟩
theorem known_carry (slot) {s} {c : G.Car s} (hj : j ∈ P.knows s c) : P.Known j (.carry slot s c) := by
  refine ⟨fun _ _ _ _ _ => rfl, fun s' c' e h => ?_⟩
  cases single_isSome h
  exact hj
theorem known_add {w w' : G.Wire k} (h : P.Known j w) (h' : P.Known j w') : P.Known j (w.add w') :=
  ⟨fun U t x e hU => by simp [Wire.add, h.1 U t x e hU, h'.1 U t x e hU],
    fun s c e x => (merge_isSome x).elim (h.2 s c e) (h'.2 s c e)⟩
theorem known_map {w : G.Wire k} (h : P.Known j w) (m : G.Replies → k.Map k') : P.Known j (w.map m) :=
  ⟨fun U t x e hU => by simp [Wire.map, h.1 U t x e hU], fun s c e x => h.2 s c e (by simpa [Wire.map] using x)⟩
theorem known_held (p : G.Place) (s m) : P.Known j (.held p s (some j) m) := known_add P (known_mask P _ _) (known_public P _ _)
end Placed

theorem wireLaws : WireLaws := fun _ P o h e =>
  ⟨fun _ => wire_family P o h e, fun _ => wire_ofSet P o h e,
    fun _ _ _ _ hp c => by rcases c with rfl | rfl; exacts [wire_input P o h e hp, value_input P h e hp],
    fun _ _ _ _ hp c => by rcases c with rfl | rfl; exacts [wire_kept P o h e hp, value_kept P h e hp],
    fun _ _ _ _ _ hp c => by rcases c with rfl | rfl; exacts [wire_loose P o h e hp, value_loose P h e hp],
    wire_carry P o h e, wire_last P o h e, fun _ => wire_public P o h e,
    fun _ _ _ => wire_add P o h e, fun _ _ => wire_map P o h e⟩

end SeedEngine.Proof.Plain
