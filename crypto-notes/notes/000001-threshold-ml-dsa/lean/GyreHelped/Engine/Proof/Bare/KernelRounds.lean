import GyreHelped.Engine.Proof.Bare.KernelStep
import GyreHelped.Engine.Proof.Bare.Keys
/-! # The shared step: rounds 2 and 3

The messages of rounds 2 and 3 read the shares of the key, which differ in the two layers. What `toLayer` adds at the least
honest signer makes the sums agree, so the moved pads have the law of pads. At round 3 both runs read `G` from the joined table. -/
noncomputable section
namespace GyreHelped.Engine.Bare
open Classical Finset Function Common
open GyreHelped.Layer (LockField dot sigma pubPart Share KeyShare Third packE packMask highOfPacked point weight padAt
  oracleAt lockOf NonceRec W realHost viewOf putAt padLaw fill putAt_self putAt_ne putAt_of_some lawW_pure lawW_bind
  lawW_sample lawW_map law_padAt law_oracleAt_put)
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

variable {ν : Type}

section Step
variable (H : Bytes → Out) (expandA : Rho → Mat) (L : LockField) {N : ℕ} (T : ℕ) (a : Rho × Mat) (s : Pair)
  {C P : Finset (Fin N)} (K : Fin N → Fin L.ℓ → L.F) (key : Fin N → KeyShare L N) {u : Joint ν L N}
  (hN : N < q) (hCP : C ⊆ P) (hPT : P.card < T) (hfit : Layer.KeysFit L T a s K key)
include hN hCP hPT hfit

theorem step_round2 (hu : Inv T u) (name : ν) (j : Fin N) (e : Fin 308 → Fq) (hj : ∀ n r, u.at name = some (n, r) →
    r.msg1 j ≠ none → j ∈ r.S \ C) : StepOK H expandA L T a s K key C P (.inr (.round2 name j e)) u := by
  unfold StepOK midHost
  cases hi : u.1.idx name with
  | none => rw [bare_round2_none (h := toBare_nonces_none H L a s C P K key hi), joint_round2_none (hi := hi), PMF.pure_map]
  | some n =>
    obtain ⟨hd, r, hh, -, hr⟩ := hu.recs hi
    obtain ⟨h1, h2, h3, h4, h5⟩ := hu.same n hd r hh hr
    have hat := Joint.at_some.2 ⟨hi, hr⟩
    have hB := toBare_nonces H L a s C P K key hat
    by_cases g : r.msg1 j = none ∨ r.e2 j ≠ none
    · rw [bare_round2_refused (h := hB) (g := g), joint_round2_refused (hi := hi) (hh := hh) (hr := hr) (g := g),
        PMF.pure_map]
    · obtain ⟨msg, hm⟩ := Option.ne_none_iff_exists'.1 (not_or.1 g).1
      have he := not_not.1 (not_or.1 g).2
      have hne := honest_nonempty hCP hPT h5
      have hp : (toBare H L a s C P K key u).pads2 (name, msg, e) =
          (u.2.pads2 (n, msg, e)).map (· + shift2 L a s C P K key r (chalAt H L a s r msg e)) :=
        liftPads_at (sh := sh2 H L a s C P K key) hat (msg, e)
      have hc : chalAt H L a s (barRec L C r) = chalAt H L a s r := rfl
      have hc' : Wrapped.chal H (Layer.muOf H (PK.of a (image a.2 s)) msg) (highOfPacked hd.d e) =
          chalAt H L a s r msg e := by rw [h1]; rfl
      rw [bare_round2 (K := K) (hK := rfl) (h := hB) (hm := hm) (g := he),
        joint_round2 (hi := hi) (hh := hh) (hr := hr) (hm' := h3 ▸ hm) (hm := hm) (g := he), hp, hc, hc']
      dsimp only [barRec]
      rw [padLaw_shift (shift2_off L a s K key _) (shift2_sum L a s K key hfit (keysFit_keyOf L T a s K hN hPT)
        (fun c hc => keyOf_mem L a.2 s K (hCP hc)) h5 hne _), PMF.map_comp, PMF.map_comp]
      refine congrArg (PMF.map · _) (funext fun p => Prod.ext ?_ ?_)
      · dsimp only [Function.comp_apply]
        rw [h2]
        exact congrArg some (msg2_eq L a s K key (hj n r hat (by simp [hm])) _ p)
      · dsimp only [Function.comp_apply]
        symm
        refine Eq.trans (toBare_set H L a s C P K key hat
          (Late.idx_set (hd' := { hd with e2 := update hd.e2 j (some e) }) hh rfl rfl) rfl rfl rfl rfl) ?_
        dsimp only
        rw [liftPads_put hat fun _ _ h' => Joint.at_inj hat h', toBare_table]
        rfl

theorem step_round3 (hu : Inv T u) (name : ν) (j : Fin N) (psi : Vec 5 Fq) (psi' : Vec 6 Fq)
    (hj : ∀ n r, u.at name = some (n, r) → r.msg1 j ≠ none → j ∈ r.S \ C) :
    StepOK H expandA L T a s K key C P (.inr (.round3 name j psi psi')) u := by
  unfold StepOK midHost
  cases hi : u.1.idx name with
  | none => rw [bare_round3_none (h := toBare_nonces_none H L a s C P K key hi), joint_round3_none (hi := hi), PMF.pure_map]
  | some n =>
    obtain ⟨hd, r, hh, hname, hr⟩ := hu.recs hi
    obtain ⟨h1, h2, h3, h4, h5⟩ := hu.same n hd r hh hr
    have hat := Joint.at_some.2 ⟨hi, hr⟩
    have hB := toBare_nonces H L a s C P K key hat
    by_cases g : r.msg1 j = none ∨ r.e2 j = none ∨ r.v3 j ≠ none
    · rw [bare_round3_refused (h := hB) (g := g), joint_round3_refused (hi := hi) (hh := hh) (hr := hr) (g := g),
        PMF.pure_map]
    · obtain ⟨msg, hm⟩ := Option.ne_none_iff_exists'.1 (not_or.1 g).1
      obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 (not_or.1 (not_or.1 g).2).1
      have hv := not_not.1 (not_or.1 (not_or.1 g).2).2
      by_cases hp : Passes r.d (image a.2 s) (chalAt H L a s r msg e) (highOfPacked r.d e, psi, psi')
      · have hne := honest_nonempty hCP hPT h5
        have hq : (toBare H L a s C P K key u).pads3 (name, msg, e, psi, psi') =
            (u.2.pads3 (n, msg, e, psi, psi')).map (· + shift3 L a s C P K key r (chalAt H L a s r msg e)) :=
          liftPads_at (sh := sh3 H L a s C P K key) hat (msg, e, psi, psi')
        have hc : chalAt H L a s (barRec L C r) = chalAt H L a s r := rfl
        have hc' : Wrapped.chal H (Layer.muOf H (PK.of a (image a.2 s)) msg) (highOfPacked hd.d e) =
            chalAt H L a s r msg e := by rw [h1]; rfl
        have hG (g : L.F) (v : Fin 640 → Fq) : readG L (Late.byNumber u.1) u.2.table ((n, msg, e, psi, psi'), j, g) v =
            (joinTab u.1.idx u.1.table u.2.table ((name, msg, e, psi, psi'), j, g)).getD v := by
          simp only [readG, Late.byNumber, hh, hname, joinTab, hi, Option.bind_some]
        rw [bare_round3 (K := K) (hK := rfl) (h := hB) (hm := hm) (he := he) (hv := hv) (hp := hp),
          joint_round3 (hi := hi) (hh := hh) (hr := hr) (hm' := h3 ▸ hm) (he' := h4 ▸ he) (hm := hm) (he := he) (hv := hv)
            (hp := hp), hq, hc, hc', toBare_table, h2]
        dsimp only [barRec]
        rw [padLaw_shift (shift3_off L a s K key _) (shift3_sum L a s K key hfit (keysFit_keyOf L T a s K hN hPT)
          (fun c hc => keyOf_mem L a.2 s K (hCP hc)) h5 hne _)]
        simp only [PMF.map_bind, PMF.map_comp, hG]
        refine congrArg (PMF.bind _) (funext fun g => congrArg (PMF.bind _) (funext fun v => ?_))
        refine congrArg (PMF.map · _) (funext fun p => Prod.ext ?_ ?_)
        · exact congrArg some (msg3_eq L a s K key (hj n r hat (by simp [hm])) _ p _ g _ _)
        · dsimp only [Function.comp_apply]
          symm
          refine Eq.trans (toBare_set H L a s C P K key hat rfl rfl rfl rfl rfl) ?_
          dsimp only
          rw [liftPads_put hat fun _ _ h' => Joint.at_inj hat h', joinTab_put_read hi fun _ h' => Late.idx_inj hi h']
          rfl
      · rw [bare_round3_fail (h := hB) (hm := hm) (he := he) (hv := hv) (hp := hp),
          joint_round3_fail (hi := hi) (hh := hh) (hr := hr) (hm := hm) (he := he) (hv := hv) (hp := hp), PMF.pure_map]
        refine congrArg PMF.pure (Prod.ext rfl ?_)
        symm
        refine Eq.trans (toBare_set H L a s C P K key hat rfl rfl rfl rfl rfl) ?_
        rw [toBare_table]
        rfl
end Step
end GyreHelped.Engine.Bare
