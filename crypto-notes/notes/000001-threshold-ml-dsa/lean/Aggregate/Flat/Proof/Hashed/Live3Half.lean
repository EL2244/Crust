import Aggregate.Flat.Proof.Hashed.Live3Front
import Aggregate.Flat.Proof.Hashed.Live3Open
import Aggregate.Registered.Proof.CompleteJoin
import Aggregate.Registered.Statement.Complete
open Aggregate.Iop.Fields Aggregate.Registered

/-! # Survival run by run for the whole check of the half form -/

noncomputable section
namespace Aggregate.Half
open Classical Finset Aggregate.Iop Aggregate.Iop.Inner Aggregate.Circuit.Rounds.Prot Aggregate.Flat
open Aggregate.Iop.Fields (K E4)
open Aggregate.Circuit.Compact (W)
open Aggregate.Hashed (oddsQ)

/-- The rows `rw 0` have the width of the first tree and hold the word `f`, and some prover passes each run of the whole
check with at least the chance `oddsQ` of its grinding value. -/
def Runs' (y : Flat3.Sys) (H : Data) (f : Tab K) (rw : ℕ → ℕ → List Word) : Prop :=
  (∀ r, (rw 0 r).length = 7 * y.cols H.s) ∧ (∀ r t, Fields.word ((rw 0 r).getD t 0) = f r t) ∧
    Flat3.SurvQ (F := Flat3.whole) (trees y H.s) (fun _ => True) (whole y H) rw ((H.grinds Flat3.nine Flat3.five ++ openGrinds y).map oddsQ)

attribute [local irreducible] Data.front opening Data.grinds openGrinds in
theorem wholeRuns (x) (hx : x ∈ systems) (H : Data) (a f : Tab K) (hon : Honest x.2 H a)
    (com : Commits cm (group x.2) (listed x.2 H.s) a fun r c => f r (stored c))
    (far : ∀ r t, 7 * x.2.cols H.s ≤ t → f r t = 0) :
    Runs' x.2 H f fun _ r => (List.range (7 * x.2.cols H.s)).map fun t => toWord (f r t) := by
  have e (r t) : Fields.word (((List.range (7 * x.2.cols H.s)).map fun t => toWord (f r t)).getD t 0) = f r t := by
    by_cases ht : t < 7 * x.2.cols H.s
    · simp [List.getD_eq_getElem?_getD, ht, word_toWord]
    · rw [List.getD_eq_default _ _ (by simpa using ht), far r t (not_lt.1 ht)]; simp [Fields.word]
  refine ⟨fun r => by simp, e, ?_⟩
  have hs : H.s + x.2.spare ≤ 2 ^ x.2.n := by
    have h1 : H.slots ≤ 2 ^ H.n := hon.1.2.2
    rwa [hon.2.2.1, hon.2.1] at h1
  have op := fun r₀ => openRuns x hx H.s hs a f (fun _ r => (List.range (7 * x.2.cols H.s)).map fun t => toWord (f r t)) r₀
    hon.2.2.2.1 hon.2.2.2.2.1 com fun r t => (if_pos rfl).trans (congrArg (algebraMap K E4) (e r t))
  have fr := front_svH hx hon
  rw [List.map_append, whole, trees]
  exact Flat3.sq_after (fun c hc => op _ c hc) fr

/-- **The runs of the half form,** for any slots of relaxed triples (`Filled`) and each digest of their digits. -/
def HalfRuns : Prop := ∀ T (x : Flat.Claim) w₁ v z ct, x.Sized → Filled T x w₁ v z →
  Flat.Shown.Sums ⟨x, ct⟩ T (fun i => Flat.digitsOf (Decode.blk (low (z (x.rank i))))) →
  let x' : Shown := ⟨⟨x, ct⟩, w₁⟩; ∀ y ∈ systems.lookup x'.byte.val,
    let H := dataOf y T #x.signers (fun j => x.key (x.index j)) (fun j => x'.tilde (x.index j)) (fun j => w₁ (x.index j)) ct
    ∃ (a f : Tab K) (rw : ℕ → ℕ → List Word), H.Witness (slot y a) ∧ On (group y) (listed y H.s) a ∧
      Commits cm (group y) (listed y H.s) a (fun r c => f r (stored c)) ∧ Runs' y H f rw

theorem halfRuns : HalfRuns := by
  intro T x w₁ v z ct hx hz hc
  obtain ⟨-, d2⟩ := digest_slots T x fun j => low (z j)
  intro x' y hy H
  obtain ⟨z', e1, e2, e3, e4⟩ := d2 ct hc
  have hm := mem_of_lookup hy
  obtain ⟨b1, b2⟩ := byte_facts (x := x') hx hy
  have c3 := (by decide : ∀ x ∈ systems, x.2.spare = if x.2.spare ≠ 0 then 10 else 0) _ hm
  have sl' : Flat.Shown.slots ⟨x, ct⟩ = #x.signers + y.spare := by
    rw [Flat.Shown.slots, show Flat.Shown.rounded ⟨x, ct⟩ = _ from b2]
    simp only [decide_eq_true_eq]; exact congrArg _ c3.symm
  let Z (j : ℕ) : ℕ → W := if j < #x.signers then z j else z' j
  have out (j i) (h : ¬ (7168 ≤ i ∧ i ≤ 8048)) : Z j i = 0 := by
    simp only [Z]
    split_ifs with hj
    exacts [(hz j hj).2.1 i h, e2 j (not_lt.1 hj) i (by omega)]
  have lowZ (j) : low (Z j) = z' j := by
    simp only [Z]
    split_ifs with hj
    · exact (e1 j hj).symm
    · funext i
      rw [low]
      split_ifs
      exacts [rfl, (e2 j (not_lt.1 hj) i (by omega)).symm]
  have p : 0 < 2 ^ y.lo := by positivity
  let a : Tab K := fun c k => if c ∈ listed y #x.signers ∧ k < 2 ^ (y.lo + 7) then
    Fields.word (Z (k % 2 ^ y.lo + 2 ^ y.lo * (c / 8)) (7168 + 128 * (c % 8) + k / 2 ^ y.lo)).toNat else 0
  have e : slot y a = Z := funext₂ fun j i => by
    rw [slot]
    split_ifs with hi
    swap
    · exact (out j i (by omega)).symm
    have lt := Nat.mod_lt j p
    have k : j % 2 ^ y.lo + 2 ^ y.lo * (i % 128) < 2 ^ (y.lo + 7) :=
      calc _ < 2 ^ y.lo * (i % 128 + 1) := by rw [Nat.mul_succ]; omega
        _ ≤ 2 ^ y.lo * 2 ^ 7 := Nat.mul_le_mul_left _ (by omega)
        _ = _ := (pow_add _ _ _).symm
    generalize hq : j / 2 ^ y.lo = q
    by_cases c : (i - 7168) / 128 + 8 * q ∈ listed y #x.signers
    · simp only [a, if_pos (And.intro c k), Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.add_mul_div_left _ _ p,
        Nat.div_eq_of_lt lt, zero_add, show ((i - 7168) / 128 + 8 * q) / 8 = q by omega,
        show 7168 + 128 * ((i - 7168) / 128 % 8) + i % 128 = i by omega]
      rw [← hq, Nat.mod_add_div]
      exact BoolProof.ofNat_wordNat _
    · simp only [a, if_neg fun h : _ ∧ _ => c h.1]
      rw [Flat3.word_zero]
      simp only [listed, mem_filter, mem_range, not_and_or, not_lt] at c
      rcases c with c | c
      · have := Nat.lt_mul_div_succ (#x.signers + y.spare + 2 ^ y.lo - 1) p
        have := Nat.mul_le_mul_left (2 ^ y.lo) (show y.cols #x.signers ≤ q by omega)
        have := Nat.mod_add_div j (2 ^ y.lo)
        rw [Flat3.Sys.cols, Nat.mul_succ, hq] at *
        simp only [Z, if_neg (show ¬ j < #x.signers by omega), e3 j (by omega)]
        rfl
      · exact (out j i (by omega)).symm
  have s1 := card_pos.2 hx.2.1
  have wit : H.Witness (slot y a) := by
    rw [e]
    refine ⟨fun j hj => by simp only [Z, if_pos (show j < #x.signers from hj)]; exact (hz j hj).2.2.2 y ct, ?_⟩
    rw [funext lowZ]
    have := e4 (y.n, y.r, [])
    rw [Flat.Shown.data, show Flat.Shown.rounded ⟨x, ct⟩ = _ from b2] at this
    exact this
  have on : On (group y) (listed y H.s) a := fun c k h => if_neg fun g => h.elim (· g.1) fun n => n.not_gt g.2
  have ne : a ≠ 0 := fun h0 => (hz 0 s1).1 (by
    rw [show z 0 = Z 0 from (if_pos s1).symm, ← e, h0]
    funext i
    rw [slot]
    split_ifs
    exacts [Flat3.word_zero, rfl])
  let f (r t : ℕ) : K := enc (group y).logMsg (a (t % 7 + 8 * (t / 7))) (cm r)
  have com : Commits cm (group y) (listed y H.s) a fun r c => f r (stored c) := fun r _ c hc => by
    have := (mem_filter.1 hc).2
    simp only [f, stored, show (c % 8 + 7 * (c / 8)) % 7 + 8 * ((c % 8 + 7 * (c / 8)) / 7) = c by omega]
  exact ⟨a, f, _, wit, on, com, wholeRuns _ hm H a f ⟨data_ok (x := x') hx hy _ _ _ _, rfl, slots_eq hm _ _ _ _ _, on, ne, wit,
    fun j hj => by rw [e]; simp only [Z, if_neg (show ¬ j < #x.signers from hj.not_gt)]; exact e2 j hj⟩ com fun r t ht =>
      sum_eq_zero fun u _ => by rw [on _ u (.inl fun h => by
        have h1 := mem_range.1 (mem_filter.1 h).1
        have h2 : 7 * y.cols H.s ≤ t := ht
        generalize y.cols H.s = q at h1 h2
        omega), zero_mul]⟩

end Aggregate.Half
