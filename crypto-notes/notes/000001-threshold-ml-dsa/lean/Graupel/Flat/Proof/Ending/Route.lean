import Graupel.Flat.Proof.Ending.Parts
/-! # Flat Graupel: ranked points, and code under a route of its calls -/
noncomputable section
namespace Graupel.Flat.Signer.End
open Classical Function Common Common.Hop
open Common.Hop.Redraw (write)
open Graupel.Proof.Sign (Caps Cover Held values Yields Valid ballsOf short yields_balls yields_digest put_ne)
open Graupel.Proof.Sign.Table (via_digest)
open Graupel.Proof.Signer.W.Chain.Dither (writes_at writes_off sorted_injective)
open Graupel.Proof.Hops.Core (muOf length_muOf support_fixed avg_bind' avg_mul)
open Graupel.Proof.Hops.Core.Anew (fixed_sample)
open Graupel.Proof.Hops.Keygen (leaves_fmap leaves_mono)
open Graupel.Rejection (Outcome Answer idealBlock valueDistribution acceptRate)
open Graupel.LastMessage (most erase)
open Graupel.LastMessage.End (Won tested vis yields_tested)
open Graupel.Lock (with_bind with_map with_pure with_sample with_call)
open scoped ENNReal
variable {Q Q' α β δ σ X : Type} {R : Q → Type} {R' : Q' → Type} (C : Caps)

/-! ## Ranked points -/
theorem best_injective (A wt) : Injective (bestOffset A wt) :=
  sorted_injective (List.nodup_finRange 8192) ((by decide : 16 ≤ 8192).trans_eq List.length_finRange.symm) _ 0
attribute [local irreducible] offsetPoint firstGood bestOffset
theorem points_injective {P : Given} (h : Proof.Sign.Apart P.A) (μ W gk) : Injective (points P μ W gk) := fun _ _ e =>
  best_injective P.A _ (by_contra fun n => h _ _ _ n (Common.w1Encode_injective (List.append_cancel_left e)))
theorem length_points (P : Given) {μ : Bytes} (l : μ.length = 64) (W gk j) : (points P μ W gk j).length = 832 := by
  rw [points, rankedPoints, List.length_append, l, Common.length_w1Encode]
theorem Shaped.put {s : Cover} (h : Shaped s) (P : Given) {μ : Bytes} (l : μ.length = 64) (W gk o) :
    Shaped (s.put (points P μ W gk) o) := fun y u => by
  rcases Proof.Sign.put_ne u with c | ⟨j, rfl⟩
  exacts [h y c, length_points P l ..]
theorem Shaped.erase {s : Cover} (h : Shaped s) (y) : Shaped (erase s y) := fun z u => h z fun e => u (by
  unfold LastMessage.erase; split_ifs; exacts [rfl, e])
theorem put_at {y : Fin 16 → Bytes} (inj : Injective y) (T : Cover) (o j) : T.put y o (y j) = some (o j) :=
  writes_at (y := y) o inj _ (List.mem_finRange j) T
theorem put_off {y : Fin 16 → Bytes} {z} (h : ¬ ∃ j, y j = z) (T : Cover) (o) : T.put y o z = T z :=
  writes_off (y := y) o _ (fun j _ e => h ⟨j, e⟩) T
/-- An input of H is a ranked point of a fresh gate key with a small chance. -/
theorem room (spread : Spread) {P : Given} (part : Parting P.wMatrix) (μ W y) :
    ((listed P μ W).map fun z => y ∈ z.1) True ≤ .ofReal eGate := by
  let S (n : Fin 8192) : Set GateKey := {gk | μ ++ w1Encode (roundedHigh (offsetPoint P.A (unmasked P.wMatrix W gk) n)) = y}
  have one (n) : gateKeys.toOuterMeasure (S n) ≤ .ofReal (2 ^ (-398.5 : ℝ)) := by
    rcases (S n).eq_empty_or_nonempty with e | ⟨gk, h⟩
    · rw [e, MeasureTheory.measure_empty]; exact zero_le
    refine le_trans (MeasureTheory.measure_mono (t := {gk}) fun gk' h' => ?_)
      ((PMF.toOuterMeasure_apply_singleton ..).trans_le (spread gk))
    exact part P.A W n gk' gk (Common.w1Encode_injective (List.append_cancel_left (h'.trans h.symm)))
  rw [listed, PMF.map_comp, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  refine (MeasureTheory.measure_mono (t := ⋃ n, S n) fun gk h => ?_).trans
    ((MeasureTheory.measure_iUnion_fintype_le _ S).trans ((Finset.sum_le_card_nsmul _ _ _ fun n _ => one n).trans_eq ?_))
  · simp only [Set.mem_preimage, comp, Set.mem_singleton_iff, eq_iff_iff, iff_true, List.mem_map] at h
    obtain ⟨j, -, h⟩ := h
    exact Set.mem_iUnion.2 ⟨_, h⟩
  · rw [Finset.card_fin, nsmul_eq_mul, eGate, ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]; norm_num

/-! ## Routes -/
section
variable (up : (z : Inner) → Prog Q R z.Ans) (r : (x : Q) → Prog Q' R' (R x)) (hash : Bytes → Prog Q R Out)
theorem call_via (up : (z : Inner) → Prog Q R z.Ans) :
    (fun z : Inner => (call z : Prog Inner Inner.Ans z.Ans).via up) = up := funext fun _ => via_call ..
theorem via_read (set y) : (read up set y).via r = read (fun z => (up z).via r) set y := by unfold read; cases set y <;> rfl
theorem via_reading (z set) : (reading up z set).via r = reading (fun z => (up z).via r) z set := by
  rcases z with (y | _) | z
  exacts [via_read up r set y, rfl, rfl]
theorem via_first (o) : (firstPick hash o).via r = firstPick (fun y => (hash y).via r) o := by
  simp only [firstPick, Hop.via_bind, Hop.via_pure, via_each, Hop.via_map]
theorem via_pick (A μ w) : (pick hash A μ w).via r = pick (fun y => (hash y).via r) A μ w := by
  simp only [pick, Hop.via_bind, via_each, via_first]
theorem via_blind (P d) : (blind P hash d).via r = blind P (fun y => (hash y).via r) d := by
  simp only [blind, Hop.via_bind, via_pick]
  refine congrArg _ (funext fun c => ?_)
  cases c <;> rfl
theorem via_telling (other : Try → Prog Q R (Option (Fin P4 × Try))) (d y) :
    (telling other d y).via r = telling (fun d => (other d).via r) d y := by
  unfold telling; dsimp only; split_ifs <;> rfl
theorem via_closing (x d) (p : Held → PMF x.Symbols) (m) (s : σ) :
    (closing C x d (fun h => (·, s) <$> sample (p h)) m s : Prog Q R _).via r = closing C x d (fun h => (·, s) <$> sample (p h)) m s := by
  unfold closing; cases d.held
  · rfl
  · simp only [Option.elim]; split_ifs <;> rfl
theorem via_unlocked (M shut x d) (s : σ) : (unlocked C M shut x d s : Prog Q R _).via r = unlocked C M shut x d s := by
  unfold unlocked; split_ifs
  · exact congrArg (Prog.draw _) (funext fun uk => via_closing C r x d (fun _ => _) _ s)
  · exact via_closing C r x d (fun _ => _) _ s
theorem via_fresh (make : Seed → PMF β) (nb n) (s : σ) : (fresh C make nb n s : Prog Q R _).via r = fresh C make nb n s := by
  unfold fresh; split_ifs <;> rfl
theorem via_fixes (P more more') (a : Fix → β → Challenge → RealPair → PMF Outcome) (x b set) :
    ((soon C P up more fun x b c u => sample (a x b c u)).fixes x b set).via r =
      (soon C P (fun z => (up z).via r) more' fun x b c u => sample (a x b c u)).fixes x b set := by
  simp only [soon, Hop.via_bind, via_sample, via_first, via_read]
  refine congrArg _ (funext fun gk => congrArg _ (funext fun o => congrArg _ (funext fun c => ?_)))
  cases c <;> rfl
theorem via_unmarked (k d μ W set gk) :
    (unmarked k up d μ W set gk).via r = unmarked k (fun z => (up z).via r) d μ W set gk := by
  simp only [unmarked, Hop.via_bind, Hop.via_pure, via_each, via_first, via_read]
  refine congrArg _ (funext fun o => congrArg _ (funext fun c => congrArg (· >>= _) ?_))
  cases c <;> rfl
theorem routed_spare (k gate) :
    routed r (spare C k up gate) = spare C k (fun z => (up z).via r) fun μ W => (gate μ W).via r := by
  have e (c : Code R' Inner.Ans PlainBlock (Fin 8) (Fin 8 → Seed) Try Cover) :
    c = ⟨c.ora, c.hash, c.more, c.fixes, c.opens, c.tells, c.closes, c.frees⟩ := rfl
  rw [e (spare C k _ _), routed]
  congr 1
  · funext z set; exact (Hop.via_map ..).trans (congrArg _ (via_reading up r z set))
  · funext set y; exact via_read up r set y
  · funext nb n s; exact via_fresh C r (fun _ => idealBlock) nb n s
  · funext x b set
    refine congrArg (Prog.draw _) (funext fun d => ?_)
    cases d
    exacts [rfl, via_fixes C up r k.1 _ _ (fun x b c u => kept k.2 b x.k c x.dev u) x b set]
  · funext d μ W set
    simp only [spare]
    split_ifs
    · rfl
    · exact (Hop.via_bind ..).trans (congrArg _ (funext fun gk => via_unmarked up r k d μ W set gk))
  · funext d y set
    exact (via_telling r _ d y).trans (congrArg (telling · d y) (funext fun d => (via_blind r _ k.1 d).trans
      (congrArg (blind k.1 · d) (funext fun z => via_read up r set z))))
  · funext x d set; exact via_unlocked C r _ _ x d set
theorem routed_sparing (k : Plain) : routed r (sparing C k.1 up k.2) = sparing C k.1 (fun z => (up z).via r) k.2 :=
  routed_spare C up r k fun _ _ => sample gateKeys
end
end Graupel.Flat.Signer.End
