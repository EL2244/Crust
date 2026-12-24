import ExactSeeds.Filter.Proof.AloneRelease
import ExactSeeds.Filter.Witness.Met
/-! # The hole in the nonce alone: premises, plays and controls -/
noncomputable section
namespace ExactSeeds.Filter.Alone.Witness
open Classical Finset ExactSeeds.Proof ExactSeeds.Witness Alone.Proof
open Common hiding law
open Online (Setting)
open LowerBounds.Exact (law fixedHash)

/-- The two rows for the hole in the nonce alone fit the design's slots. -/
theorem rows_fit : ∀ P ∈ table, P.row.both = false → ∀ f carry, Fit ⟨design, f, carry⟩ P.row := fun P hP b f carry => by
  have r : P.row.r ≤ 196 := by
    simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have s := (Filter.Proof.tailRows P hP).2.2.1
  rw [b, if_neg Bool.false_ne_true] at s
  exact ⟨b, r, Filter.Proof.delta_small.trans_lt (by norm_num), le_trans (by norm_num) s⟩
/-- A forger that finds a short key wins both games surely, with no attempt. -/
theorem solver_wins (H : Bytes → Out) (e : Rho → Mat) (S : Setting) (ρ : Row) (strong : Bool) :
    let B : Forger (.plain H e) S := fun pk => pure ([], zeroSig H pk.1 (someKey pk) [])
    Within _ S B 0 0 ∧ (World.plain H e).Pr (game _ S ρ strong B) = 1 := by
  refine ⟨fun _ => ⟨trivial, trivial⟩, (game_eq H e S ρ _ strong).trans ?_⟩
  rw [← ENNReal.toReal_one]
  refine congrArg _ ((congrArg _ (funext fun rho => (mean_congr _ fun s hs => ?_).trans (mean_const _ 1))).trans (mean_const _ 1))
  have h : ∃ s' : Pair, (size s'.1 ≤ 4 ∧ size s'.2 ≤ 4) ∧ image (e rho) s' = image (e rho) s := ⟨s, Stock.key_short (support_given_subset hs), rfl⟩
  have k := zeroSig_accepts H (rho, e rho) [] h.choose_spec.1.1 h.choose_spec.1.2
  rw [h.choose_spec.2, ← show someKey ((rho, e rho), image (e rho) s) = h.choose from dif_pos h] at k
  refine (Detach.val_ret ..).trans ?_
  rw [score, Last.wins, Last.verdict, k, LowerBounds.Exact.law_pure, mean_pure]
  exact ind_pos (by cases strong <;> simp [Last.fresh])
/-- At the design's slots one attempt in order releases a signature with a positive chance. It is shown on the nonce 0, so no rate follows. -/
theorem once_releases (H : Bytes → Out) (f : ℕ) (carry : Bool) {ρ : Row} (hr : ρ.r ≤ 196) (A : Mat) {s : Pair} (k2 : size s.2 ≤ 4) (mu msg : Bytes)
    (n : Named f) (hand fib) : ∃ σ, some σ ∈ (law (Prod.fst <$> (once f msg n).serve (host ⟨design, f, carry⟩ ρ (fun y => call y) hand
      (fun y _ n => plain (fixedHash H) ⟨design, f, carry⟩ A s mu n y) fib) ⟨[], []⟩)).support := by
  obtain ⟨h0, -, h2⟩ := Filter.Witness.zero_signs H f carry hr A k2 mu n 0
  obtain ⟨σ, hσ⟩ := Option.ne_none_iff_exists'.1 h2
  refine ⟨σ, plays ⟨design, f, carry⟩ ρ hand _ fib msg n ▸ (PMF.mem_support_bind_iff _ _ _).2 ⟨0, h0, ?_⟩⟩
  rw [LowerBounds.Exact.law_map, law_plain]
  refine (PMF.mem_support_map_iff _ _ _).2 ⟨_, (PMF.mem_support_map_iff _ _ _).2 ⟨0, PMF.mem_support_uniformOfFintype _, rfl⟩, ?_⟩
  rw [keyView, viewOn, if_pos (by simp only [app_modq_zero, leakW_zero]; exact clear_far ..)]
  exact hσ
/-- One attempt that lies in place of the marks, then carries its kept part. -/
def lying (f : ℕ) (msg : Bytes) (named : Named f) (c : Chal) (err : Vec 6 ℤ) :
    Prog (Empty ⊕ Ask f) (Two (fun _ => Unit) Ask.Reply) (Option (Leak 6) × Option Unit) := do
  let ask (x : Ask f) := call (R := Two (fun _ : Empty => Unit) Ask.Reply) (Sum.inr x)
  let _ ← ask (.attempt none); let _ ← ask (.top 0 msg named)
  let l ← ask (.lie 0 c err)
  let u ← ask (.attempt (some 0))
  pure (l, u)
/-- The host answers a lie, and with carried parts it then hands the kept part on. -/
theorem lie_answered {Q : Type} {R : Q → Type} (σ : Slots) (f : ℕ) (ρ : Row) (up hand)
    (see : Vec 5 ℤ → Bytes → Named f → Prog Q R Sight) (fib) (msg named c err) :
    Prod.fst <$> (lying f msg named c err).serve (host ⟨σ, f, true⟩ ρ up hand see fib) ⟨[], []⟩ =
      (do let k ← sample (short ρ.r 3); let g ← sample (short ρ.r 2); let v ← see (join k g) msg named
          let l ← sample (fib (join k g) v.1.1 c err); let _ ← sample (hand (join k g)); let _ ← sample (short ρ.r 2); pure (some l, some ())) := by
  refine congrArg (Prog.draw _) (funext fun k => congrArg (Prog.draw _) (funext fun g => ?_))
  change (((see (join k g) msg named >>= _) >>= _) >>= _) = see (join k g) msg named >>= _
  rw [LowerBounds.Exact.prog_bind_assoc, LowerBounds.Exact.prog_bind_assoc]
  refine congrArg _ (funext fun v => ?_)
  refine congrArg (Prog.draw _) (funext fun l => ?_)
  change Prod.fst <$> ((if (true = true ∧ Stage.Free .lied) then _ else _ : Prog Q R _) >>= _) = _
  rw [if_pos ⟨rfl, trivial⟩]
  rfl
/-- Two leaks of one live place give the difference of the shifts modulo 1,021. So a low part may show one leak only. -/
theorem two_leaks (a e e' : ℤ) : (leakAt .live a e).2 - (leakAt .live a e').2 = ((e - e' : ℤ) : Fp) := by
  simp [leakAt]
/-- At radius 40 a false shift of 196 lets 40 of the 80 values of the hole of the nonce pass, and the shift 0 lets none pass. The claim names the interval of
distances that `HoleY 40` admits, and not `HoleY` itself. No attack by a lie is written. -/
theorem false_shift : #(Icc (-39 : ℤ) 40) = 80 ∧ (∀ a ∈ Icc (-39 : ℤ) 40, ¬ Refused (leakAt .live a 196) ↔ 1 ≤ a) ∧
    ∀ a ∈ Icc (-39 : ℤ) 40, Refused (leakAt .live a 0) := by
  refine ⟨by decide, ?_, ?_⟩ <;> simp only [Refused, leakAt, Table, if_true, reduceCtorEq, false_or, true_and] <;> decide +kernel
end ExactSeeds.Filter.Alone.Witness
