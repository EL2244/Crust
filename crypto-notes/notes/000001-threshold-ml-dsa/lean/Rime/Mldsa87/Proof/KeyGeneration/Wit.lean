import Rime.Mldsa87.Proof.KeyGeneration.WitSpec
import Rime.Proof.Tools.All
open Common.Hop Rime.Mldsa87.Stamped
noncomputable section
namespace Rime.Mldsa87.Stamped.Wit
open Classical Finset Shared.Games Common Rime.Tool Rime.Mldsa87.Keygen
variable {ρ : Row} {W : World ρ.n} (g : Group (setting ρ W)) (a : Share (setting ρ W))
  {c : Ask (setting ρ W) (Point ρ W) → Bool} {e : ℕ}
structure Light (c : Ask (setting ρ W) (Point ρ W) → Bool) (i : Fin ρ.n) (e : ℕ) : Prop where
  h : ∀ x, Law.Calls c (H x) e
  f : ∀ y, Law.Calls c (fips y) e
  own : ∀ u, (∀ n l, u ≠ .id n l) → Law.Calls c (own u) e
  pair : ∀ j m l, j ≠ i → Law.Calls c (call (Ask.pair j (.mask m l)) : Z ρ W _) e
variable (L : Light c a.i e)
include L
theorem offer_calls : Law.Calls c (offer (ρ := ρ) (W := W)) e :=
  calls_le (n := 0) (calls_sample _) (fun _ => L.h _) (by omega)
theorem masks_calls (S lab) : Law.Calls c (masks a S lab) (ρ.n * e) := by
  refine calls_le (m := 0) (calls_each fun j => ?_) (fun _ => trivial) le_rfl
  split_ifs with h
  · exact Law.calls_map.2 (L.pair _ _ _ (mem_erase.1 h).1)
  · trivial
theorem share_calls (b X k u ch) : Law.Calls c (share a b X k u ch) ((ρ.n + 3) * e) := by
  unfold share
  refine calls_le (m := (ρ.n + 2) * e) (L.h _) (fun _ => calls_le (m := (ρ.n + 1) * e) (L.own _ nofun) (fun v => ?_) (by nlinarith)) (by nlinarith)
  generalize accept _ _ _ _ _ _ _ = t
  cases t
  · trivial
  · exact calls_le (L.h _) (fun _ => calls_le (m := 0) (masks_calls a L _ _) (fun _ => trivial) le_rfl) (by nlinarith)
theorem pick_calls (filt point) : Law.Calls c (pick (fips (ρ := ρ) (W := W)) filt point) (2 * e) :=
  calls_le (Law.calls_map.2 (L.f _)) (fun _ => calls_le (m := 0) (L.f _) (fun _ => trivial) le_rfl) (by omega)
theorem answers_calls (b total D mu ct u) : Law.Calls c (answers g a b total D mu ct u) ((ρ.K * (ρ.n + 6) + 1) * e) := by
  unfold answers
  refine calls_le (n := ρ.K * (3 * e)) (m := e + ρ.K * ((ρ.n + 3) * e))
    (calls_each fun _ => calls_le (L.h _) (fun _ => pick_calls a L _ _) (by omega))
    (fun p => calls_add (L.h _) fun _ => calls_le (m := 0) (calls_each fun k => ?_) (fun _ => trivial) le_rfl) (by nlinarith)
  cases p k
  · trivial
  · exact share_calls a L ..
theorem step_calls (room x s) : Law.Calls c (step g a room x s) (signerWork ρ * e) := by
  have w : signerWork ρ * e = ρ.slots * (2 * e) + (ρ.n * e + (7 * e + ρ.K * (ρ.n + 7) * e)) := by unfold signerWork; ring
  cases x with
  | offer => rw [step]; exact calls_ite (calls_le (m := 0) (offer_calls a L) (fun _ => trivial) (by omega)) trivial
  | commit u salt S =>
    rw [step]
    refine calls_ite (calls_le (m := ρ.slots * (2 * e) + 3 * e) (L.h _) (fun _ => calls_add (calls_each fun _ =>
      calls_le (L.h _) (fun _ => Law.calls_map.2 (L.own _ nofun)) (by omega)) fun v => ?_) (by omega)) trivial
    cases Body.of v
    · trivial
    · exact calls_le (m := 2 * e) (L.own _ nofun) (fun _ => calls_le (L.h _)
        (fun _ => calls_le (m := 0) (offer_calls a L) (fun _ => trivial) le_rfl) (by omega)) (by omega)
  | bind u cms total => rw [step]; trivial
  | sign u sd ctr ctx M =>
    rw [step]; split
    · refine calls_ite (calls_le (n := ρ.n * e) (m := 6 * e + ρ.K * (ρ.n + 7) * e)
        (calls_each fun _ => calls_ite (L.h _) trivial) (fun _ => calls_ite ?_ trivial) (by omega)) trivial
      refine calls_le (m := 5 * e + ρ.K * (ρ.n + 7) * e) (L.h _) (fun _ => ?_) (by omega)
      refine calls_le (n := 2 * e) (m := 3 * e + ρ.K * (ρ.n + 7) * e)
        (calls_le (L.f _) (fun _ => calls_le (m := 0) (L.f _) (fun _ => trivial) le_rfl) (by omega)) (fun _ => ?_) (by omega)
      refine calls_le (m := 2 * e + ρ.K * (ρ.n + 7) * e) (L.h _) (fun _ => calls_ite ?_ trivial) (by omega)
      refine calls_le (m := e + (ρ.K * (ρ.n + 6) + 1) * e) (calls_each fun _ => L.h _) (fun _ => calls_ite ?_ trivial) (by nlinarith)
      exact calls_add (L.own _ nofun) fun _ => calls_ite trivial
        (calls_le (m := 0) (answers_calls g a L ..) (fun _ => trivial) le_rfl)
    · trivial
omit L
theorem light_all (i : Fin ρ.n) : Light (W := W) (fun _ => true) i 1 :=
  ⟨fun _ => calls_one _, fun _ => calls_one _, fun _ _ => calls_one _, fun _ _ _ _ => calls_one _⟩
theorem light_barred (i : Fin ρ.n) : Light (W := W) (Barred (G := setting ρ W) i) i 0 :=
  ⟨fun _ => calls_call _ le_rfl, fun _ => calls_call _ le_rfl,
    fun u n => calls_call _ (by cases u <;> first | exact le_rfl | exact absurd rfl (n _ _)),
    fun _ _ _ n => calls_call _ (by simp [Barred, n])⟩
end Rime.Mldsa87.Stamped.Wit
namespace Rime.Mldsa87.Keygen
open Classical Finset Shared.Games Common Rime.Tool
theorem signerFits : SignerFits := fun ρ W _ _ pos le honest sub lead small sound =>
  ⟨pos, le, honest, sub, lead, small, fun x => by cases x <;> infer_instance, sound, fun g a r x l =>
    ⟨by simpa using Wit.step_calls g a (Wit.light_all a.i) r x l,
      by simpa using Wit.step_calls g a (Wit.light_barred a.i) r x l⟩⟩
theorem pos_counted (q : ℕ) : Pos (Gains.counted q) := fun k n => by
  have e : (0 : ℝ) ≤ (k * q + n) * (k * q + n - 1) := by
    have : ((k * q + n : ℕ) : ℝ) * ((k * q + n : ℕ) - 1) ≥ 0 := by
      rcases Nat.eq_zero_or_pos (k * q + n) with z | z
      · simp [z]
      · exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (by exact_mod_cast z))
    push_cast at this; exact this
  exact ⟨fun μ hμ => ⟨le_rfl, by simp only [Gains.counted]; positivity, by simp only [Gains.counted]; positivity⟩,
    fun M => by simp only [Gains.counted]; positivity⟩
theorem pos_quantum (q d h : ℕ) : Pos (Gains.quantum q d h) := fun k n =>
  ⟨fun μ hμ => ⟨by simp only [Gains.quantum]; positivity, by simp only [Gains.quantum]; positivity, by simp only [Gains.quantum]; positivity⟩,
    fun M => by simp only [Gains.quantum]; positivity⟩
theorem met_at (ρ : Row) (l : ℕ) (le : ρ.t ≤ ρ.n) (lt : l < ρ.t) :
    ∃ (W : World ρ.n) (C' : PieceSet (setting ρ W)) (ld : Fin ρ.n), #W.C = l ∧
      0 < W.qG ∧ 0 < W.qRun ∧ 0 < W.qOff ∧ 0 < W.qC ∧ 0 < W.qS ∧ Fit (signer ρ W) C' ld (signerWork ρ) ∧
      ∃ (A : Attacker (signer ρ W)) (q N : ℕ), (Gains.counted q).Bounds Call.isOra A ∧ Sends Call.isOra A N := by
  let L : Scheme := ⟨Key, Key, Key × Bytes × Bytes, fun k => (k, k), fun sk c m _ => some (sk, c, m),
    fun vk c m s => decide (s = (vk, c, m))⟩
  let K : Kem := ⟨Unit, Unit, Key, fun _ => ((), ()), fun _ => true, fun _ m => (m, m), fun _ c => c⟩
  let W : World ρ.n := ⟨univ.filter (·.val < l), ⟨ρ.n - 1, by omega⟩, L, K, fun _ _ _ _ => 0, 1, 1, 1, 1, 1⟩
  let C' : PieceSet (setting ρ W) := ⟨univ.filter (·.val < ρ.t - 1), by rw [Fin.card_filter_val_lt]; show min ρ.n _ = ρ.t - 1; omega⟩
  obtain ⟨ld, e⟩ : ∃ ld, dealer C' = some ld := Option.isSome_iff_exists.1
    (List.find?_isSome.2 ⟨W.h, List.mem_finRange _, by simp [C', W]; omega⟩)
  refine ⟨W, C', ld, by rw [Fin.card_filter_val_lt]; omega, one_pos, one_pos, one_pos, one_pos, one_pos,
    signerFits ρ W C' ld (by omega) le (by simp [W]; omega) (fun i h => ?_) e (Nat.one_le_two_pow) (fun x c m rnd s h => ?_),
    fun _ => pure ⟨⟨0, ⟨0, 0, fun _ => (0, [], none), fun _ => 0⟩, fun _ => (([], 0), (0, [], []))⟩, [], [], [], []⟩, 0, 0,
    (tools.meets _ _ _ _ _).1 _ _ fun _ => trivial, fun _ => trivial⟩
  · simp only [W, C', mem_filter, mem_univ, true_and] at h ⊢; omega
  · exact decide_eq_true (Option.some.inj h).symm
theorem met : Met := ⟨pos_counted, pos_quantum, fun z hz ρ ht hn => met_at ρ _
  (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl <;> simp [ht, hn])
  (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl <;> simp [ht])⟩
end Rime.Mldsa87.Keygen
