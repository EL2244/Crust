import Rime.Estimates.Repair.Witness.Controls.Step
import Rime.Estimates.Repair.Witness.Live.KeyWin
import Rime.Estimates.Witness.Controls.KeyLoad
open Rime.Estimates.Masked Rime.Estimates.Repair.Live
noncomputable section
namespace Rime.Estimates.Repair.Control
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Live
open Rime.Live (Toy toySeed p0 e2 e4 got0 got0_getD parcel0 sig0 mapM_eq lead_some mem_led b_one flat_zero keys_zero xor_zeros xor_ones)
open Rime.Estimates.Live (Good Harsh rowW sess0 sess_support noiseStr peakStr lad₁ lad₂ index big peak samp_noise ready_peak)
export Rime.Estimates.Control (voidRefused restRefused)
attribute [local irreducible] keyCheck gaussianSample
variable [M : Caps] {y : Toy} {T : Signer y.G}
omit M in
theorem val_four_gen (hy : y.Fit) (cd : Dig → Party y.G → Key → Coin) (g : Table T)
    (hg : ∀ x : Point y.G, (∀ s sid C, x ≠ .pieceKey s sid C) → g (.h x) = toyH cd x) (i : Party y.G) :
    Live.val g ((in4 y i).step (p0 y) (toySeed y.n i) i (.four (e4 y))) =
      (Live.val g (load (pub0 y) i (.replicate (secretLength i) 0))).bind fun _ => some (.certification 0 (pub0 y) (cert0 y i), none) := by
  have hE : ∀ e, g (.h (.entry e)) = 0 := fun e => hg _ (by simp)
  have hV : ∀ V k es c, g (.h (.view V k es c)) = 0 := fun _ _ _ _ => hg _ (by simp)
  have hI : ∀ V (j : Party y.G) si, g (.h (.image V j si)) = (0, 1) := fun _ _ _ => hg _ (by simp)
  have hP : ∀ p, g (.h (.description p)) = 0 := fun _ => hg _ (by simp)
  have hG : ∀ a b c, g (.h (.group a b c)) = 0 := fun _ _ _ => hg _ (by simp)
  have hPub : ∀ P, g (.h (.publicValues P)) = 0 := fun _ => hg _ (by simp)
  have hD : ∀ rs C, g (.h (.dealDraw rs (.seed C))) = (0 : Key) := fun _ _ => hg _ (by simp)
  have hM : ∀ s gid k x, g (.h (.mac s gid k x)) = fun _ => x.sum := fun _ _ _ _ => hg _ (by simp)
  have hB : ∀ s m, g (.h (.box s m)) = 1 := fun _ _ => hg _ (by simp)
  have hH : ∀ s, g (.h (.identity s)) = s := fun _ => hg _ (by simp)
  have hS : ∀ gid j b, g (.h (.certify gid j b)) = 0 := fun _ _ _ => hg _ (by simp)
  have hR : ∀ σ V, g (.h (.draw σ V .sig)) = (0 : Key) := fun _ _ => hg _ (by simp)
  have h : 32 * secretLength i ≤ 32 * y.G.width := Nat.mul_le_mul_left _ (secret_le' i)
  simp only [in4, Run.step, view, identitySign, val_bind, val_H, val_test, val_mapM', Option.bind_some,
    hE, hV, hP, hG, hPub, hM, hB, hH, hS, hR]
  rw [if_pos ⟨trivial, fun j => by unfold e4; split <;> simp [*]⟩,
    mapM_eq _ _ (fun j => .replicate (dealtBy j).length 1) fun j _ => by
      unfold e4 e3; split <;> simp [*, val_test, toyH]
      exact List.ofFn_const ..]
  simp only [Option.bind_some, image0 hy, Option.isSome_some, implies_true, if_true, Option.getD_some, val_pure,
    Rime.Live.mapM_some]
  rw [mapM_eq (held i) _ (fun _ => 0) fun C _ => by
      obtain ⟨j, hj⟩ := lead_some (G := y.G) hy.one hy.le C
      simp only [hj, val_ite, val_H, val_pure, got0_getD, hD]; split <;> rfl]
  simp only [Option.bind_some, List.map_const', show (held i).length = secretLength i from rfl, flat_zero, sum_zeros, zero_fun,
    xor_zeros h, unbox, val_bind, val_H, hB, hM, xor_ones h, val_test, if_true, val_pure, keys_zero, val_discard, val_need,
    decide_true]
  have p : ({ rho := 0, sid := 0, ids := fun j => (e3 y j).pairIds, img := fun _ => 0 } : Public y.G) = pub0 y := rfl
  have q : List.replicate (32 * secretLength i) (1 : Fin 256) ≠ List.replicate (32 * secretLength i) 0 := fun e => by
    have := congrArg List.head? e
    rw [List.head?_replicate, List.head?_replicate, if_neg (by have := secret_pos' hy i; omega)] at this
    simp at this
  rw [p]
  cases Live.val g (load (pub0 y) i (.replicate (secretLength i) 0)) with
  | none => simp
  | some _ => simp [q]; rfl
omit M in
theorem val_four_if (hy : y.Fit) {cd : Dig → Party y.G → Key → Coin} {sess : (x : T.P) → T.A x} {fips : Bytes → Out} (i : Party y.G) :
    Live.val (coinTable T cd sess fips) ((in4 y i).step (p0 y) (toySeed y.n i) i (.four (e4 y))) =
      if Ready T sess i then some (.certification 0 (pub0 y) (cert0 y i), none) else none := by
  rw [val_four_gen hy cd _ (fun _ _ => rfl), val_load hy]
  split <;> rfl
variable {ρ : Row} {C : Finset (Fin ρ.n)} {h : Fin ρ.n} {coin : ℕ → B 8}
omit M in
theorem relabel_toy (sess : (x : Masked.Point ρ (rowW ρ C h coin)) → x.Ans) (fips) (lab : Dig) :
    relabel (toyTable (Masked.signer ρ (rowW ρ C h coin)) sess fips) 0 lab =
      toyTable (Masked.signer ρ (rowW ρ C h coin)) (update sess (.estimate 0) lab) fips := by
  funext z; unfold relabel
  cases z with
  | s x =>
    by_cases e : x = .estimate 0
    · subst e; rw [update_self]; exact (update_self (Point.estimate 0) lab sess).symm
    · rw [update_of_ne fun q => e (Ora.s.inj q)]; exact (update_of_ne e lab sess).symm
  | _ => rw [update_of_ne (by simp)]; rfl
theorem loadEnds (hρ : Good ρ) (hh : h ∉ C) (shown : Pair → Prop) (lab : Dig)
    (hs : ∀ (i j : Fin ρ.n) v, ρ.noise i j = some v → ∃ y, gaussianSample (v.1, 1) (v.2, 1) (noiseStr ρ lab) = some y ∧ shown y)
    (no : Masked.ready (W := rowW ρ C h coin) h (fun _ => 0) (fun _ => noiseStr ρ lab) = false) :
    LoadEnds (W := rowW ρ C h coin) shown := by
  let y := rowToy ρ C h (rowF ρ coin)
  have hy : y.Fit := hρ.fit C h coin
  have k := stage_get (y := y) (fun i => some (in4 y i)) (i := h) hh
  let T := Masked.signer ρ (rowW ρ C h coin)
  let s : State T := st (y := y) T (stage fun i => some (in4 y i)) []
  have key : ∀ g : Table T, g = toyTable T (update sess0 (Point.estimate 0) lab) (fun _ => 0) → Reach g (play4 (y := y) T) s ∧
      ∀ o ∈ (fixed g (answer (.step ((Live.honest y).idxOf h) (.four (e4 y))) s)).support,
        Refused (T := T) (.step ((Live.honest y).idxOf h) (.four (e4 y))) o.1 := by
    rintro g rfl
    refine ⟨reach_of (y := y) (goes4 hy), refused_step _ rfl k ((val_four_if (y := y) (T := T) hy h).trans (if_neg fun r => ?_))⟩
    have := (ready_iff _ h).1 r
    rw [update_self, no] at this
    cases this
  have key := key _ (relabel_toy sess0 (fun _ => 0) lab)
  exact ⟨toyTable T sess0 fun _ => 0, toyTable_support _ _ _ (sess_support _), 0, lab,
    fun K i j v e => by rw [show (rowW ρ C h coin).prf.use K (.dither lab) = _ from use_dither ..]; exact hs i j v e,
    play4 (y := y) T, s, _, e4 y, reach_of (y := y) (goes4 hy), key.1,
    ⟨_, _, _, passes_step _ rfl k (val_four (y := y) hy h (passes hρ _ rfl h))⟩, key.2⟩
theorem loadEnds_rest (hρ : Good ρ) (hN : Live.Noised ρ) (hb : Harsh ρ) (hh : h ∉ C) : LoadEnds (W := rowW ρ C h coin) fun _ => True := by
  have e : noiseStr ρ 2 = peakStr (lad₁ ρ) (lad₂ ρ) (big ρ) (big ρ) := by
    rw [noiseStr, index, if_neg fun q => by simpa using congrFun q 0, if_neg fun q => by simpa using congrFun q 0]
  have b : big ρ ≠ 0 := Nat.succ_ne_zero _
  refine loadEnds hρ hh _ 2 (fun i j v hv => ⟨_, e ▸ samp_noise hN.2.1 hb.1 hb.1 hv, trivial⟩) ?_
  rw [e, ← Bool.not_eq_true, ready_peak hN.1 hN.2.1 hb.1 b h hρ.2.2.1.1 hρ.2.2.1.2.1]; exact hb.2
end Rime.Estimates.Repair.Control
