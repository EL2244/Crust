import Rep3.Spec.ListingChecks
import Rep3.Protocol.Complete
import Rep3.Protocol.Implemented
import Rep3.Circuit.Size
import Rep3.Circuit.ScheduleBase
/-! The theorems of `Rep3/Spec/ListingChecks.lean`. -/
namespace Faest.Rep3.Three
open Plans

/-! ## The gates -/

theorem load_at {ps : List Product} {t p} (h : ps[t]? = some p) (get) :
    Memory.load ps get (.x t) = p.field.proj (get p.x) ∧ Memory.load ps get (.y t) = p.field.proj (get p.y) := by
  simp only [Memory.load, h, Option.elim, and_self]

theorem along_row (x y z) : Keccak.along 2 (Keccak.index x y z) = Keccak.along 1 (Keccak.index (x + 1) y z) := by
  simp only [Keccak.along, Keccak.cube, Keccak.index]; omega

attribute [local irreducible] Tower.up Tower.down Tower.lo Tower.hi Tower.lo' Tower.hi' Subfield.proj Keccak.along in
theorem gatesFit : GatesFit := by
  refine ⟨fun t x stage i ps f h => ?_, fun t y z A stage i ps f h => ?_⟩
  · have h0 := h 0 (Nat.le_of_ble_eq_true rfl); have h1 := h 1 (Nat.le_of_ble_eq_true rfl); have h2 := h 2 (Nat.le_of_ble_eq_true rfl)
    have h3 := h 3 (Nat.le_of_ble_eq_true rfl); have h4 := h 4 (Nat.le_of_ble_eq_true rfl); have h5 := h 5 (Nat.le_of_ble_eq_true rfl)
    refine ⟨_, .inversion (a := cell (.x (f 0))) (b := cell (.y (f 0))) (c := cell (.x (f 1))) (d := cell (.y (f 1))) (s := cell (.x (f 2)))
      (t := cell (.x (f 4))) (ab := f 0) (cd := f 1) (sc := f 2) (sd := f 3) (ta := f 4) (tb := f 5)
      ⟨h0 ▸ rfl, of_x _, of_y _, fun _ => rfl⟩ ⟨h1 ▸ rfl, of_x _, of_y _, fun _ => rfl⟩ ⟨h2 ▸ rfl, of_x _, of_x _, fun _ => ?_⟩
      ⟨h3 ▸ rfl, of_x _, of_y _, fun _ => ?_⟩ ⟨h4 ▸ rfl, of_x _, of_x _, fun _ => ?_⟩ ⟨h5 ▸ rfl, of_x _, of_y _, fun _ => ?_⟩, fun n hn => ?_⟩
    iterate 4 (simp only [cell, load_at h0, load_at h1, load_at h2, load_at h3, load_at h4, load_at h5]; rfl)
    have : n < 6 := hn
    obtain rfl | rfl | rfl | rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    · exact ⟨0, by decide, .head _⟩
    · exact ⟨1, by decide, .head _⟩
    · exact ⟨2, by decide, .head _⟩
    · exact ⟨2, by decide, .tail _ (.head _)⟩
    · exact ⟨3, by decide, .head _⟩
    · exact ⟨4, by decide, .head _⟩
  · have h0 := h 0 (Nat.le_of_ble_eq_true rfl); have h1 := h 1 (Nat.le_of_ble_eq_true rfl); have h2 := h 2 (Nat.le_of_ble_eq_true rfl)
    have h3 := h 3 (Nat.le_of_ble_eq_true rfl); have h4 := h 4 (Nat.le_of_ble_eq_true rfl)
    have wrap : Keccak.along 2 (Keccak.index 4 y z) = Keccak.along 1 (Keccak.index 0 y z) := along_row 4 y z
    refine ⟨_, .chi (x₀ := cell (.x (f 0))) (x₁ := cell (.x (f 1))) (x₂ := cell (.x (f 2))) (x₃ := cell (.x (f 3))) (x₄ := cell (.x (f 4)))
      (z₀ := f 0) (z₁ := f 1) (z₂ := f 2) (z₃ := f 3) (z₄ := f 4)
      ⟨h0 ▸ rfl, of_x _, of_x _, fun _ => ?_⟩ ⟨h1 ▸ rfl, of_x _, of_x _, fun _ => ?_⟩ ⟨h2 ▸ rfl, of_x _, of_x _, fun _ => ?_⟩
      ⟨h3 ▸ rfl, of_x _, of_x _, fun _ => ?_⟩ ⟨h4 ▸ rfl, of_x _, of_x _, fun _ => ?_⟩, fun n hn => ?_⟩
    iterate 5
      simp only [cell, load_at h0, load_at h1, load_at h2, load_at h3, load_at h4, Gate.product, along_row, wrap]
    have : n < 5 := hn
    obtain rfl | rfl | rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    · exact ⟨0, by decide, .head _⟩
    · exact ⟨0, by decide, .tail _ (.head _)⟩
    · exact ⟨0, by decide, .tail _ (.tail _ (.head _))⟩
    · exact ⟨0, by decide, .tail _ (.tail _ (.tail _ (.head _)))⟩
    · exact ⟨1, by decide, .head _⟩

/-! ## The length of the first toss -/

theorem vars_le (T : Transcript) (h : T.kinds.Nodup) : T.plan.vars ≤ T.blocks + 13 := by
  obtain ⟨ks, tiles, gate, large⟩ := T
  suffices (Transcript.mk ks tiles gate large).coins.length ≤ (Transcript.mk ks tiles gate large).blocks +
      (5 * ks.count .inversion + 2 * ks.count .chi + ks.count .product) + 5 by
    have once := List.nodup_iff_count.1 h
    have := once .inversion; have := once .chi; have := once .product
    exact Nat.le_trans ‹_› (by dsimp only at *; omega)
  clear h
  induction ks with
  | nil => simp [Transcript.coins, Transcript.blocks, Transcript.allTiles]
  | cons k ks ih =>
    simp only [Transcript.coins, Transcript.blocks, Transcript.allTiles, Transcript.groups, List.reverse_cons, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_cons, List.length_map, List.length_range, List.map_append,
      List.sum_append, List.map_map, Function.comp_def, sum_const, List.append_nil, List.count_cons] at ih ⊢
    generalize List.length (List.flatMap _ ks.reverse) = n at ih ⊢
    cases k <;> simp [Kind.relations] <;> omega

theorem shortPlans : ShortPlans := ⟨fun _ => by simp only [plainSettings, plainPlan]; omega, fun T _ h => vars_le T h.kinds, fun ps =>
  ⟨_, (records_single ps).1, by
    have := List.length_filter_le (!isSmall ps ·) (List.range ps.length)
    simp [single, Transcript.blocks, Transcript.allTiles, Transcript.groups, Function.comp_def, sum_const] at this ⊢
    omega, (records_single ps).2⟩⟩

/-! ## The checks along a branch -/

/-- After at most `m` unchecked products, `L` has at most `c` checks, each of at most `n` products. -/
def Checks (n : Nat) (L : Listing) (m c : Nat) : Prop := ∀ (S : Settings), S.Short → ∀ before branch, (unchecked before).length ≤ m →
  L.Branch branch → stopWeight (S.opsFrom before branch) ≤ c * (2 ^ 64 + (2 * n + 13))

namespace Checks
variable {n m c : Nat} {L : Listing}

theorem mono {c'} (h : Checks n L m c) (l : c ≤ c') : Checks n L m c' := fun S s b r u k => Nat.le_trans (h S s b r u k) (Nat.mul_le_mul_right _ l)

theorem done : Checks n .done m c := fun _ _ _ _ _ k => by cases k; exact Nat.zero_le _

theorem weight_append (a b) : stopWeight (a ++ b) = stopWeight a + stopWeight b := by simp [stopWeight]

theorem weight_check (p : Plan) (ps) : stopWeight (p.ops ps) = 2 ^ 64 + p.vars := by
  have (l : List Nat) : stopWeight (l.flatMap fun s => [.reshare p s, .toss p (s + 1)]) = 0 := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.flatMap_cons, weight_append, ih]; rfl
  simp only [Plan.ops, weight_append, this]; simp [stopWeight]

theorem step {i next} (no : ¬ i matches .check) (h : ∀ v, Checks n (next v) (m + i.products.length) c) : Checks n (.step i next) m c := by
  intro S s before _ u k
  cases k with | step v _ k =>
  have e : unchecked (before ++ [i]) = unchecked before ++ i.products := by
    rw [unchecked, List.foldl_append]; cases i <;> first | rfl | exact absurd rfl no
  have z : stopWeight (S.ops before i) = 0 := by
    cases i <;> first | rfl | exact absurd rfl no | (simp only [Settings.ops, syncOps]; split <;> rfl)
  rw [Settings.opsFrom, weight_append, z, Nat.zero_add]
  exact h v S s _ _ (by rw [e, List.length_append]; omega) k

theorem check (l : m ≤ n) (h : Checks n L 0 c) : Checks n (.step .check fun _ => L) m (c + 1) := by
  intro S s before _ u k
  cases k with | step v _ k =>
  have := h S s (before ++ [.check]) _ (by rw [unchecked, List.foldl_append]; exact Nat.le_refl _) k
  have := s before
  rw [Settings.opsFrom, weight_append, Settings.ops, weight_check, Nat.succ_mul]
  omega

theorem seq : ∀ {l : List Instr} {m}, (∀ i ∈ l, ¬ i matches .check) → Checks n L (m + (products l).length) c → Checks n (.seq l L) m c
  | [], _, _, h => h
  | i :: l, _, no, h => step (no i (.head _)) fun _ => seq (fun j k => no j (.tail _ k))
    (by rwa [Sched.products_cons, List.length_append, ← Nat.add_assoc] at h)

theorem draw {k js} (h : Checks n L 0 c) : Checks n (.drawElements k js L) 0 c :=
  seq (List.forall_mem_map.2 fun _ _ => nofun) (by
    rwa [show products (List.map .coin _) = [] from List.flatMap_eq_nil_iff.2 (List.forall_mem_map.2 fun _ _ => rfl)])

theorem reveal {x next} (h : ∀ v, Checks n (next v) 0 c) : Checks n (.reveal x next) 0 c := step nofun h
theorem revealEach {size k x next} (h : ∀ v, Checks n (next v) 0 c) : Checks n (.revealEach size k x next) 0 c := reveal fun _ => h _
theorem revealTo {i x} (h : Checks n L 0 c) : Checks n (.revealTo i x L) 0 c := step nofun fun _ => h

theorem sorted_le {α : Type} (key : α → Nat) (l : List α) (k) : ((List.range k).map fun t => l.countP (key · = t)).sum ≤ l.length := by
  suffices ((List.range k).map fun t => l.countP (key · = t)).sum = l.countP (key · < k) from this ▸ List.countP_le_length
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    clear ih
    simp only [List.map, List.sum_cons, List.sum_nil]
    induction l <;> grind

theorem sum_le {f g : Nat → Nat} (l : List Nat) (h : ∀ t, f t ≤ g t) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons t l ih => exact Nat.add_le_add (h t) ih

theorem byRound_le (N : Netlist) : (products (byRound N)).length ≤ N.length := by
  have row (t) : ((List.range 16).map fun o => N.countP fun g => g.2.round = t ∧ g.2.order = o).sum ≤ N.countP (·.2.round = t) := by
    have := sorted_le (·.2.order) (N.filter (·.2.round = t)) 16
    simp only [List.countP_filter, ← List.countP_eq_length_filter] at this
    simpa only [Bool.decide_and, Bool.and_comm] using this
  refine Nat.le_trans ?_ (sorted_le (·.2.round) N N.rounds)
  simp only [byRound, products, List.flatMap_append, List.flatMap_map, Instr.products, List.length_append, List.length_flatMap, List.length_map,
    ← List.countP_eq_length_filter, List.length_nil, sum_const, Nat.mul_zero, Nat.zero_add]
  exact sum_le _ row

theorem count_check (l) : checkCount (.check :: l) = checkCount l + 1 := List.countP_cons_of_pos rfl
theorem count_other {i} (e : i ≠ .check) (l) : checkCount (i :: l) = checkCount l := by cases i <;> first | exact absurd rfl e | rfl

theorem early_byRound (N : Netlist) : Early byRound N 0 := ⟨byRound_le N, Nat.le_of_eq <| List.countP_eq_zero.2 <|
  List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun _ _ => nofun, List.forall_mem_map.2 fun _ _ => nofun⟩⟩

theorem body (h : Checks n L 0 c) : ∀ (l : List Instr) m, m + (products l).length ≤ n →
    Checks n (.seq (l ++ [.check]) L) m (checkCount l + c + 1)
  | [], _, k => (check (Nat.le_trans (Nat.le_add_right ..) k) h).mono (by omega)
  | i :: l, m, k => by
    rw [Sched.products_cons, List.length_append] at k
    by_cases e : i = .check
    · subst e
      exact (check (by omega) (body h l 0 (by omega))).mono (by rw [count_check]; omega)
    · exact (step (by cases i <;> first | exact absurd rfl e | exact nofun) fun _ => body h l _ (by omega)).mono (by rw [count_other e]; omega)

theorem compute {α} {sched stage e} {b : Build α} {next} (few : Few b n) (early : Early sched (b.run stage 0).2 e)
    (h : ∀ a, Checks n (next a) 0 c) : Checks n (.compute sched stage b next) 0 (e + c + 1) :=
  (body (h _) _ 0 (by have := early.1; have := few.length stage 0; omega)).mono (by have := early.2; omega)

theorem stops {P w} (h : Checks n L 0 c) (l : c * (2 ^ 64 + (2 * n + 13)) ≤ w) : StopsAtMost L P w := fun S B ident s v =>
  rarelyStops P (fun _ => ⟨L, S⟩) B ident w v fun branch k => Nat.le_trans (Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) (h S s [] branch (Nat.le_refl _) k)) l

end Checks
open Checks

theorem presignRarelyStops : PresignRarelyStops := by
  intro set T sk hl P _ hd c d hc hd'
  refine Checks.stops (n := 2 ^ 42 * (P.batch.size + 1)) (c := c + if P.batch.early then 1 else d + 2) ?_ (Nat.mul_le_mul_left _ (by omega))
  rw [Presigner.listing, show (c + if P.batch.early then 1 else d + 2) = c + (if P.batch.early then 0 else d + 0 + 1) + 1 by split <;> rfl]
  refine draw (revealEach fun ivpre => draw (compute (.circuit hl P ivpre (hd _)) (hc _) fun _ => reveal fun _ => ?_))
  split
  · exact done
  refine revealEach fun _ => revealEach fun _ => ?_
  unfold Presigner.tickets
  split
  · exact revealEach fun _ => revealEach fun _ => done
  · exact compute (Few.timesKeys.mono (by omega)) (hd' _) (c := 0) fun _ => revealEach fun _ => done

theorem keyGenRarelyStops : KeyGenRarelyStops := by
  intro s T sk sched plan retries hl hd one owf
  suffices ∀ m n, Checks (2 ^ 21) (keyGenFrom s T sk sched plan n m) 0 (m + 2) from (this _ _).stops (Nat.mul_le_mul_left _ (by decide))
  intro m
  induction m with
  | zero => exact fun _ => done
  | succ m ih =>
    refine fun n => (draw (compute (c := m + 2) (Few.mulBits.mono (by decide)) (one _ (Nat.le_refl _)) fun _ => reveal fun _ => ?_)).mono (by omega)
    split
    · exact ih _
    · refine (draw (reveal fun _ => compute (.owfCircuit hl hd) (owf ..) fun _ => reveal fun _ => draw
        (compute (c := 0) (Few.mulField.mono (by decide)) (one _ (Nat.le_refl _))
          fun _ => draw (revealTo (revealTo (revealTo done)))))).mono (by omega)

end Faest.Rep3.Three
