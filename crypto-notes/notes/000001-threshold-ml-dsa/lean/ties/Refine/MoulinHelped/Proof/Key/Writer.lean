import Refine.MoulinHelped.Core.Proof.Ntt.All
import Refine.MoulinHelped.Core.Proof.Params.Base
import Refine.MoulinHelped.Proof.Batch.Timing
import Refine.MoulinHelped.Proof.Evals
import Refine.MoulinHelped.Proof.Key.Making
import Refine.MoulinHelped.Proof.Points
import Rust.MoulinMajority.Funs.Key
open Refine.Moulin Moulin MoulinHelped
/-! # What the program of key generation takes from the engine

The program writes relations one call at a time. Writer holds the four laws of these calls, on a relation between the
engine and the claims written so far in the round. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Helped.Key
open Rust
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Circ Refine.Helped.Pts
variable {S : Type} [AddCommGroup S] [Module Fp S] [One S]

/-- The count of claims that take a plain (false) or a kept (true) mask. -/
def masksIn (b : Bool) (l : List (Relation S)) : ℕ := l.countP (·.mask = some b)
/-- W e l cur says that the engine e has written the claims l in this round, and the products cur of the next claim. It has
np plain and nk kept masks for the round. -/
structure Writer (a : S → Fp) (W : engine.Engine → List (Relation S) → List (S × S) → Prop) (np nk : ℕ) : Prop where
  product : ∀ e l cur x y X Y, W e l cur → l.length < 2 ^ 13 → cur.length < 255 → Fp1 x (a X) → Fp1 y (a Y) →
    relations.Relations.product e.work.relations x y ⦃ r => W { e with work := { e.work with relations := r } } l (cur ++ [(X, Y)]) ⦄
  close : ∀ e l cur v V, W e l cur → l.length < 2 ^ 13 → Fp1 v (a V) →
    relations.Relations.close e.work.relations v field.Fp.ZERO ⦃ r => W { e with work := { e.work with relations := r } } (l ++ [⟨cur, V, none⟩]) [] ⦄
  masked : ∀ e l cur v V, W e l cur → l.length < 2 ^ 13 → masksIn false l < np → Fp1 v (a V) →
    coins.Work.masked e.work v ⦃ w => W { e with work := w } (l ++ [⟨cur, V, some false⟩]) [] ⦄
  tie : ∀ e l cur v V, W e l cur → l.length < 2 ^ 13 → masksIn true l < nk → Fp1 v (a V) →
    engine.Engine.tie e v ⦃ e' => W e' (l ++ [⟨cur, V, some true⟩]) [] ⦄
theorem masksIn_le (b : Bool) (l : List (Relation S)) : masksIn b l ≤ l.length := List.countP_le_length
theorem masksIn_append (b : Bool) (l l' : List (Relation S)) : masksIn b (l ++ l') = masksIn b l + masksIn b l' := List.countP_append
theorem masksIn_claimList (b : Bool) (m : Option Bool) (n : ℕ) (p : Pairs S) (v : ℕ → S) :
    masksIn b (claimList m n p v) = if m = some b then n else 0 := by
  simp only [masksIn, claimList, List.countP_map, Function.comp_def]
  split_ifs with h <;> simp [h]
variable {a : S → Fp} {W : engine.Engine → List (Relation S) → List (S × S) → Prop} {np nk : ℕ}
/-- Products under plain masks, after the claims base. -/
theorem Writer.timing (T : Writer a W np nk) (E : Evals a) (e : engine.Engine) (base : List (Relation S)) {cap : ℕ}
    (h1 : base.length + cap ≤ 2 ^ 13) (h2 : masksIn false base + cap ≤ np) :
    Timing a (fun w l => W { e with work := w } (base ++ l) []) cap where
  times w l x y X Y h hl hx hy := by
    have := masksIn_le false l
    unfold coins.Work.times
    refine spec_bind (T.product _ _ _ x y X Y h (by rw [List.length_append]; omega) (by simp) hx hy) fun r hr => ?_
    refine spec_mono (T.masked _ _ _ _ 0 hr (by rw [List.length_append]; omega) (by rw [masksIn_append]; omega)
      (E.zero ▸ zero_fp)) fun w' q => ?_
    rw [← List.append_assoc]; exact q

theorem len_k : fips.LEN_K ⦃ r => r.val = 1536 ⦄ := by unfold fips.LEN_K fips.K fips.N; step*
theorem len_l : fips.LEN_L ⦃ r => r.val = 1280 ⦄ := by unfold fips.LEN_L fips.L fips.N; step*
theorem coords : dist.COORDINATES.val = 2816 := by unfold dist.COORDINATES; rfl
theorem cand_bits : dist.CANDIDATE_BITS.val = 44 := by unfold dist.CANDIDATE_BITS; rfl
theorem n_val' : ntt.N.val = 256 := by unfold ntt.N; rfl
theorem rows_val : key.ROWS.val = 21 := by unfold key.ROWS; rfl
theorem seeds_val : key.SEEDS.val = 12 := by unfold key.SEEDS; rfl
theorem quotient_val : key.QUOTIENT_BITS.val = 20 := by unfold key.QUOTIENT_BITS; rfl
theorem cands_val : key.CANDIDATES.val = 6 := by unfold key.CANDIDATES; rfl
theorem polys_val : params.POLYNOMIALS.val = 11 := by unfold params.POLYNOMIALS; rfl
theorem trits_spec : key.TRITS ⦃ r => r.val = 5632 ⦄ := by have := coords; unfold key.TRITS; step*
theorem gram_len : key.GRAM ⦃ r => r.val = 128 ⦄ := by have := n_val'; unfold key.GRAM; step*
theorem tied_spec : key.TIED ⦃ r => r.val = 4352 ⦄ := by
  have := coords; unfold key.TIED
  refine spec_bind len_k fun i hi => ?_
  step*
theorem wide_spec : key.WIDE ⦃ r => r.val = 1301 ⦄ := by
  have := rows_val; unfold key.WIDE
  refine spec_bind len_l fun i hi => ?_
  step*
theorem first_spec : key.FIRST_MASK ⦃ r => r.val = 5665 ⦄ := by
  have := rows_val; have := seeds_val; unfold key.FIRST_MASK
  step as ⟨i, hi⟩
  refine spec_bind trits_spec fun j hj => ?_
  step*
theorem params_spec : suite.PARAMS ⦃ p => ClassReads p .c32 ⦄ := by
  unfold suite.PARAMS; exact spec_mono fips_small_spec fun _ h => h.1
/-- The square of the scale of polynomial b. -/
theorem scale_sq (b : Usize) {β : Type} (f : field.Fp → Result β) {post : β → Prop}
    (h : ∀ x, Fp1 x (scaleOf Class.c32.row b.val ^ 2) → f x ⦃ post ⦄) :
    (do let p ← suite.PARAMS; let i ← params.Params.scale p b; let p1 ← suite.PARAMS; let i1 ← params.Params.scale p1 b
        let i2 ← i * i1; let x ← field.Fp.from_i64 i2; f x) ⦃ post ⦄ := by
  refine spec_bind params_spec fun p hp => spec_bind (scale_reads hp b) fun i hi => spec_bind params_spec fun p1 hp1 =>
    spec_bind (scale_reads hp1 b) fun i1 hi1 => ?_
  have e : i.val = 5 ∨ i.val = 20 := by rw [hi]; split_ifs; exacts [.inl rfl, .inr rfl]
  have e1 : i1.val = i.val := hi1.trans hi.symm
  have : (i * i1 : Result I64) ⦃ r => r.val = i.val * i1.val ⦄ := by
    have b : I64.min ≤ i.val * i1.val ∧ i.val * i1.val ≤ I64.max := by rcases e with e | e <;> rw [e1, e] <;> scalar_tac
    have := b.1; have := b.2
    step*
  refine spec_bind this fun i2 h2 => spec_bind (from_p i2 h2) fun x hx => h x (fp1_congr hx ?_)
  rw [e1, hi, scaleOf]; split_ifs <;> push_cast <;> ring
/-- The bits of signs. -/
theorem bits_spec (s : Slice U64) {n : ℕ} {f : ℕ → Fp} (h : Fps s.val n f) (hn : n < 2 ^ 31) :
    engine.bits s ⦃ r => Fps r.val n fun i => (2 : Fp)⁻¹ * (1 + f i) ⦄ := by
  have hl : (Slice.len s).val = n := by simp [h.1]
  have half : engine.HALF ⦃ x => Fp1 x (2 : Fp)⁻¹ ⦄ := by
    unfold engine.HALF
    step as ⟨p, hp⟩; step as ⟨p1, hp1⟩
    have e1 : p1.val = (P : ℤ) := by
      rw [← hp, hp1]
      simpa only [Std.lift, spec_ok] using UScalar.hcast_inBounds_spec .I64 p (by rw [hp]; simp [P]; scalar_tac)
    have : P = 16476570255361 + 0 := by simp [P]
    step as ⟨p2, hp2⟩; step as ⟨p3, hp3⟩
    refine spec_mono (from_p p3 (k := 8238285127681) (by rw [hp3, hp2, e1]; simp [P])) fun x hx => fp1_congr hx ?_
    exact eq_inv_of_mul_eq_one_left (by decide +kernel)
  unfold engine.bits engine.bits_loop
  simp only [secret_new, bind_tc_ok]
  refine span_loop _ (fun i (r : alloc.vec.Vec U64) => Fps r.val i fun i => (2 : Fp)⁻¹ * (1 + f i)) _ _ _ _ (by simp) (Fps.nil _)
    (fun i it it' v _ hi e I => ?_) fun it it' v e I => ?_
  · unfold engine.bits_loop.body
    simp only [e, bind_tc_ok]
    exact spec_bind (fps_slice h i (hl ▸ hi)) fun x hx => spec_bind (add_spec _ _ _ _ one_fp hx) fun y hy => spec_bind half fun z hz =>
      spec_bind (mul_spec _ _ _ _ hz hy) fun u hu => spec_bind (push_p v u I hu (by omega)) fun w hw => (spec_ok _).2 ⟨w, rfl, hw⟩
  · unfold engine.bits_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, hl ▸ I⟩
/-- The autocorrelation by coefficient, from its first 128 slots. -/
theorem gram_spec (half : Slice U64) {f : ℕ → Fp} (h : Fps half.val 128 f) : key.gram half ⦃ r => Fps r.val 128 (gramOf f) ⦄ := by
  have hl : (Slice.len half).val = 128 := by simp [h.1]
  unfold key.gram key.gram_loop
  refine spec_bind (fp_to_vec half) fun v hv => ?_
  simp only [secret_new, secret_deref, secret_deref_mut, bind_tc_ok]
  refine spec_bind (span_loop _ (fun i (r : alloc.vec.Vec U64) => Fps r.val (128 + i) fun k => f (if k < 128 then k else 255 - k))
    (fun r : alloc.vec.Vec U64 => Fps r.val 256 fun k => f (if k < 128 then k else 255 - k)) _ _ _ (by simp)
    (hv ▸ h.congr fun k hk => by rw [if_pos hk]) (fun i it it' v _ hi e I => ?_) fun it it' v e I => ?_) fun all ha => ?_
  · unfold key.gram_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind gram_len fun g hg => ?_
    step as ⟨g1, h1⟩; step as ⟨g2, h2⟩
    exact spec_bind (fps_slice h g2 (by omega)) fun x hx => spec_bind (push_p v x I (fp1_congr hx (by
      rw [if_neg (by omega)]; congr 1; omega)) (by omega)) fun w hw => (spec_ok _).2 ⟨w, rfl, hw⟩
  · unfold key.gram_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, by rw [hl] at I; exact I⟩
  step as ⟨b, hb⟩
  have : b = false := by have := ha.1; cases b; rfl; simp_all
  subst this
  simp only [Bool.false_eq_true, if_false, Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut, Std.uncurry_apply_pair]
  refine spec_bind (Pₘ := fun w : alloc.vec.Vec U64 => Fps w.val 256 fun i => intt (fun k : Fin 256 => f (if k.val < 128 then k else 255 - k)) (.ofNat 256 i))
    (spec_bind (inverse_spec _ _ ha) fun s hs => (spec_ok _).2 hs) fun w hw => ?_
  refine spec_bind (vec_to w _ (by rw [hw.1]; omega)) fun s hs => spec_bind (fp_to_vec s) fun u hu => (spec_ok _).2 ?_
  rw [hu, hs, hl]
  exact (hw.take (by omega)).congr fun i hi => by simp only [gramOf, below, if_pos hi]
theorem gram_nil (half : Slice U64) (h : half.val = []) : key.gram half ⦃ r => r.val = [] ⦄ := by
  have hl : (Slice.len half).val = 0 := by simp [h]
  unfold key.gram key.gram_loop
  refine spec_bind (fp_to_vec half) fun v hv => ?_
  simp only [secret_new, secret_deref, secret_deref_mut, bind_tc_ok]
  refine spec_bind (span_loop _ (fun _ (r : alloc.vec.Vec U64) => r.val = []) (fun r : alloc.vec.Vec U64 => r.val = []) _ _ _ (by simp)
    (hv.trans h) (fun i it it' v _ hi e I => by omega) fun it it' v e I => ?_) fun all ha => ?_
  · unfold key.gram_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, I⟩
  step as ⟨b, hb⟩
  have : b = true := by simp_all
  subst this
  simp only [if_true, bind_tc_ok]
  refine spec_bind (vec_to all _ (by omega)) fun s hs => spec_bind (fp_to_vec s) fun u hu => (spec_ok _).2 ?_
  rw [hu, hs, ha, List.take_nil]
theorem gramOf_ev (E : Evals a) (half : ℕ → S) (i : ℕ) : a (gramOf half i) = gramOf (fun k => a (half k)) i := by
  simp only [gramOf, E.below, E.intt]
end Refine.Helped.Key
