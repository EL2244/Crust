import ExactSeeds.Prep.Witness.MixedBase
/-! # Requests that mix new and carried parts, their orders and the profile -/
noncomputable section
namespace ExactSeeds.Prep.Witness.Mixed
open Classical Finset Function Batch Lines Design
open SeedEngine (Setting)
open SeedEngine.Witness (Digest)
open ExactSeeds.Witness (layouts)
open scoped BigOperators

/-- The numbers of new kept parts and of gates, and the carried kept parts, each by the name of its batch and its index there. -/
structure Mix where (new gates : ℕ) (carried : List (Digest × ℕ))
namespace Mix
variable (x : Mix)
/-- The number of attempts. -/
def size : ℕ := x.new + x.carried.length
/-- At most 32 attempts and gates, indices under 32, and each carried part named once. -/
def Valid : Prop := x.size ≤ 32 ∧ x.gates ≤ 32 ∧ (∀ c ∈ x.carried, c.2 < 32) ∧ x.carried.Nodup
def names : List Digest := x.carried.map Prod.fst
/-- The carried part of attempt `a`. -/
def held (a : ℕ) : Digest × ℕ := x.carried.getD (a - x.new) 0
/-- The kept part of attempt `a`. The first attempts take the new parts in order. An earlier batch gets the number after the position
at which its name first stands. -/
def part (a : ℕ) : ℕ × ℕ := if a < x.new then (0, a) else (x.names.idxOf (x.held a).1 + 1, (x.held a).2)
/-- Each attempt takes a new fresh part. -/
def request : BatchReq 9 := ⟨univ, none, x.new, x.size, x.gates, (List.range x.size).map fun a => (x.part a, (0, a))⟩
theorem length_eq : x.request.attempts.length = x.size := by simp [request]
variable {x}
theorem attempt {a : ℕ} (h : a < x.size) : x.request.attempts.getD a default = (x.part a, (0, a)) := by
  rw [List.getD_eq_getElem _ _ (x.length_eq ▸ h)]
  simp [request]
theorem held_eq {a : ℕ} (h : a < x.size) (h' : ¬ a < x.new) :
    ∃ lt : a - x.new < x.carried.length, x.held a = x.carried[a - x.new] :=
  ⟨by rw [size] at h; omega, List.getD_eq_getElem ..⟩
theorem held_mem {a : ℕ} (h : a < x.size) (h' : ¬ a < x.new) : x.held a ∈ x.carried :=
  let ⟨_, e⟩ := held_eq h h'; e ▸ List.getElem_mem _
theorem name_eq {a : ℕ} (h : a < x.size) (h' : ¬ a < x.new) : x.names.getD (x.names.idxOf (x.held a).1) 0 = (x.held a).1 := by
  have : (x.held a).1 ∈ x.names := List.mem_map_of_mem (held_mem h h')
  rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem this), List.getElem_idxOf]
theorem made_le (h : x.Valid) (P : Part) : made x.request P ≤ 32 := by
  have := h.1
  cases P
  exacts [x.length_eq.trans_le this, (Nat.le_add_right ..).trans this, this]
theorem part_lt (h : x.Valid) {a : ℕ} (ha : a < x.size) : (x.part a).2 < 32 := by
  unfold part
  split_ifs with e
  exacts [ha.trans_le h.1, h.2.2.1 _ (held_mem ha e)]
theorem once (h : x.Valid) (k) : (Protocol.partsOf x.request k).Nodup := by
  cases k with
  | gate => exact List.nodup_nil
  | fresh =>
    simp only [Protocol.partsOf, request, List.map_map]
    exact List.nodup_range.map fun a b e => congrArg Prod.snd e
  | kept =>
    simp only [Protocol.partsOf, request, List.map_map]
    refine List.nodup_range.map_on fun a ha b hb e => ?_
    rw [List.mem_range] at ha hb
    change x.part a = x.part b at e
    unfold part at e
    split_ifs at e with c d d
    · exact congrArg Prod.snd e
    · cases congrArg Prod.fst e
    · cases congrArg Prod.fst e
    have f : (x.held a).1 = (x.held b).1 := by
      rw [← name_eq ha c, ← name_eq hb d, Nat.succ_injective (congrArg Prod.fst e)]
    obtain ⟨la, ea⟩ := held_eq ha c
    obtain ⟨lb, eb⟩ := held_eq hb d
    have := (h.2.2.2.getElem_inj_iff (hi := la) (hj := lb)).1 (ea.symm.trans ((Prod.ext f (Prod.mk.inj e).2).trans eb))
    omega
end Mix

variable (κ : Key) (x : Mix)
/-- Holder `i` deals entry `i` of each vector, holders 0 to 3 lead each place of a gate, and holder 4 is the further sender. -/
def plain : (design κ).Order :=
  ⟨x.request, fun d => d.2, fun _ => Fin.castLEEmb (by decide : 4 ≤ 9), fun _ => (4 : Fin 9), fun n => x.names.getD (n - 1) 0,
    (fit κ).blank⟩
def order : (design κ).Order := (fit κ).framed (plain κ x)
/-- The mix that an input names. -/
def Input.mix (i : Input) : Mix := ⟨i.2.1, i.2.2.1, i.2.2.2.map Prod.fst⟩
/-- An input gives a request if its mix is valid. A carried wire comes from the output that its address names, under the last digest
that the input gives for this part. -/
def profile : (design κ).setting.Profile where
  parse i := let x := Input.mix i
    if x.Valid then some ⟨program (order κ x), i.1, fun _ c =>
      ((i.2.2.2.getD (c.1 - x.new) 0).2, ((address (order κ x) c).map (·.tag)).getD (.gate 0))⟩ else none
  read _ _ i := if h : i < Fintype.card (design κ).setting.Msg then some ((Fintype.equivFin _).symm ⟨i, h⟩) else none
  used := univ
  rowed := univ
  width := 42
variable {κ} in
theorem parsed {i z} (h : (profile κ).parse i = some z) : (Input.mix i).Valid ∧ z = ⟨program (order κ (Input.mix i)), i.1, fun _ c =>
    ((i.2.2.2.getD (c.1 - (Input.mix i).new) 0).2, ((address (order κ (Input.mix i)) c).map (·.tag)).getD (.gate 0))⟩ :=
  let ⟨a, b⟩ := Option.ite_none_right_eq_some.1 h; ⟨a, (Option.some.inj b).symm⟩
variable {x} (h : x.Valid)
include h
theorem order_ok : (order κ x).Ok where
  hides := ExactSeeds.Proof.rank9
  fits := by
    have a := Mix.made_le h
    have c (P) : (layouts P).slots * made x.request P ≤ 26 * 32 := Nat.mul_le_mul (by cases P <;> decide) (a P)
    refine ⟨fun s => ?_, (Nat.mul_le_mul_left 1536 h.2.1).trans (by decide : 1536 * 32 ≤ 49161),
      fun P => (a P).trans (by decide : 32 ≤ 49161)⟩
    cases s with
    | nonce =>
      have k : (order κ x).r.kept ≤ 32 ∧ (order κ x).r.fresh ≤ 32 := ⟨a .kept, a .fresh⟩
      exact (Nat.add_le_add_right (if_pos k).le 9).trans (show _ ≤ 49161 by omega)
    | round =>
      have : x.request.attempts.length ≤ 32 := a .low
      exact show 1536 * x.request.attempts.length + 9 ≤ 49161 by omega
    | digit u =>
      have := c u.1
      exact show (1112 * ((layouts u.1).slots * made x.request u.1) + 999) / 1000 + 50 + 9 ≤ 49161 by omega
    | mask P =>
      have := c P
      exact show (layouts P).slots * made x.request P + 9 ≤ 49161 by omega
  once := Mix.once h
theorem near : Near (plain κ x) := fun p hp => by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
  have := List.mem_range.1 ha
  have := h.1
  have := Mix.part_lt h (List.mem_range.1 ha)
  exact ⟨show (x.part a).2 < 49161 by omega, show a < 49161 by omega⟩
omit h in
theorem count_written {N : ℕ} (D : Design N) (b r s) : D.count r s = (D.written b).count r s := by
  cases s <;> dsimp only [Design.count]
theorem counts_fit (s) : (bare κ).count (plain κ x).r s ≤ 49161 := by
  have := ((order_ok κ h).fits.1 s).trans_eq (rfl : _ = 49161)
  rw [show (order κ x).r = (plain κ x).r from .trans (b := x.request) rfl rfl] at this
  exact (count_written (bare κ) Full.most _ s).trans_le ((Nat.le_add_right ..).trans this)
theorem shape : (program (order κ x)).Shape (profile κ) :=
  Tight.shape_nine (fit κ) (near κ h) (fun _ d => (d.2.trans_eq (rfl : 4 = (4 : Fin 9).val)).ne ∘ congrArg Fin.val) rfl rfl
    ⟨rfl, rfl, rfl, Fintype.card_fin 9⟩ ⟨rfl, rfl, (Tight.base_sums κ Input).le⟩
    (fun s => (count_written (bare κ) Full.most _ s).symm.trans_le (Full.within κ _ (counts_fit κ h) s)) h.2.1
    (fun j => by convert Full.columns j using 2; congr) ((built κ).2.2.1.2 _)
omit h
variable (x)
variable {x} in
/-- Each holder has numbers under both moduli. -/
theorem both (h : x.Valid) (j : Fin 9) (m : Bool) : (program (order κ x)).under j m := by
  have a := Mix.made_le h
  have k : (order κ x).r.kept ≤ 32 ∧ (order κ x).r.fresh ≤ 32 := ⟨a .kept, a .fresh⟩
  cases m
  · refine ⟨.inl (.digit (.low, false), (0 : Fin 49161), (none, j)), if_pos ?_, rfl⟩
    show 9 * 0 < (1112 * _ + 999) / 1000 + 50
    omega
  · refine ⟨.inl (.nonce, (0 : Fin 49161), (none, j)), if_pos ?_, rfl⟩
    exact lt_of_lt_of_eq (show 9 * 0 < _ + 456 by omega) (if_pos k).symm
theorem separates : (program (order κ x)).Separates := (fit κ).framed_separates _
theorem depth_eq : (program (order κ x)).depth = 141 := congrArg Times.depth (times_eq κ)
theorem last_eq : (program (order κ x)).last = 151 :=
  ((fit κ).framed_last _ (by decide : 0 < 9)).trans (congrArg (· + 9 + 1) (depth_eq κ x))
end ExactSeeds.Prep.Witness.Mixed
