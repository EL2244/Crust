import GyreHelped.Engine.Proof.Bare.KernelInv
import GyreHelped.Engine.Proof.Bare.KernelShift
import GyreHelped.Engine.Proof.Bare.KernelBare
/-! # The shared step: keys, calls of `G`, hand-offs and round 1

From the state that `toBare` reads, the bare layer takes the step that the middle run takes, read through `toBare`. A hand-off of
the signing layer draws shares that `toBare` sums, and a fresh pad moved by a vector of sum zero is a fresh pad. -/
noncomputable section
namespace GyreHelped.Engine.Bare
open Classical Finset Function Common
open GyreHelped.Layer (LockField dot sigma pubPart Share KeyShare Third packE packMask highOfPacked point weight padAt
  oracleAt lockOf NonceRec W realHost viewOf putAt padLaw fill putAt_self putAt_ne putAt_of_some lawW_pure lawW_bind
  lawW_sample lawW_map law_padAt law_oracleAt_put)
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

variable {ν : Type}

theorem map_const_on {α β : Type} {p : PMF α} {f : α → β} {c : β} (h : ∀ x ∈ p.support, f x = c) :
    p.map f = PMF.pure c := by
  rw [← PMF.bind_pure_comp, ← PMF.bind_const p (PMF.pure c)]
  exact bind_congr_support _ fun x hx => by rw [Function.comp_apply, h x hx]

/-- Writing the value that a point reads, from either table, into the table at numbers. -/
theorem joinTab_put_read {β γ V : Type} {ix : ν → Option ℕ} {own : (ν × β) × γ → Option V}
    {tab : (ℕ × β) × γ → Option V} {name : ν} {n : ℕ} {b : β} {c : γ} (hi : ix name = some n)
    (hinj : ∀ name', ix name' = some n → name' = name) (v : V) :
    joinTab ix own (putAt tab ((n, b), c) ((joinTab ix own tab ((name, b), c)).getD v)) =
      putAt (joinTab ix own tab) ((name, b), c) ((joinTab ix own tab ((name, b), c)).getD v) := by
  cases h : own ((name, b), c) with
  | none => exact joinTab_put h hi hinj _
  | some w => rw [joinTab_put_own h hi hinj, joinTab_own h, Option.getD_some, putAt_of_some (joinTab_own h)]

section Parts
variable (H : Bytes → Out) (L : LockField) {N : ℕ} {T : ℕ} (a : Rho × Mat) (s : Pair) (C P : Finset (Fin N))
  (K : Fin N → Fin L.ℓ → L.F) (key : Fin N → KeyShare L N) {u u' : Joint ν L N} {name : ν} {n : ℕ} {r r' : NonceRec L N}

theorem toBare_table (u : Joint ν L N) : (toBare H L a s C P K key u).table = joinTab u.1.idx u.1.table u.2.table := by
  rw [toBare_eq]
theorem toBare_nonces_none (hi : u.1.idx name = none) : (toBare H L a s C P K key u).nonces name = none := by
  rw [toBare_eq]; simp only [Joint.at_eq, hi, Option.bind_none, Option.map_none]
theorem toBare_nonces (h : u.at name = some (n, r)) : (toBare H L a s C P K key u).nonces name = some (barRec L C r) := by
  rw [toBare_eq]; simp only [h, Option.map_some]

/-- A change of the progress of one nonce. -/
theorem toBare_set (h : u.at name = some (n, r)) (hi : u'.1.idx = u.1.idx) (hn : u'.2.nonces = u.2.nonces.set n r')
    (hd : r'.d = r.d) (hS : r'.S = r.S) (hs : r'.share = r.share) :
    toBare H L a s C P K key u' = ⟨some K, u.2.nonces.length,
      update (toBare H L a s C P K key u).nonces name (some (barRec L C r')), liftPads u.at (sh1 L C) u'.2.pads1,
      liftPads u.at (sh2 H L a s C P K key) u'.2.pads2, liftPads u.at (sh3 H L a s C P K key) u'.2.pads3,
      joinTab u.1.idx u'.1.table u'.2.table⟩ := by
  obtain ⟨d, S, share, m1, e2, v3⟩ := r
  obtain ⟨d', S', share', m1', e2', v3'⟩ := r'
  cases hd; cases hS; cases hs
  rw [toBare_eq, Joint.at_set h hi hn, map_update_at,
    liftPads_update (sh := sh1 L C) (r' := ⟨d, S, share, m1', e2', v3'⟩) h rfl,
    liftPads_update (sh := sh2 H L a s C P K key) (r' := ⟨d, S, share, m1', e2', v3'⟩) h rfl,
    liftPads_update (sh := sh3 H L a s C P K key) (r' := ⟨d, S, share, m1', e2', v3'⟩) h rfl, hi, hn, List.length_set]
  rfl

/-- A new nonce. -/
theorem toBare_append (hu : Inv T u) {hd : Handed ν N} (hi : u.1.idx hd.name = none)
    (e1 : u'.1.handed = u.1.handed ++ [hd]) (et : u'.1.table = u.1.table) (e2 : u'.2.nonces = u.2.nonces ++ [r])
    (p1 : u'.2.pads1 = u.2.pads1) (p2 : u'.2.pads2 = u.2.pads2) (p3 : u'.2.pads3 = u.2.pads3)
    (pt : u'.2.table = u.2.table) :
    toBare H L a s C P K key u' = ⟨some K, u.2.nonces.length + 1,
      update (toBare H L a s C P K key u).nonces hd.name (some (barRec L C r)), (toBare H L a s C P K key u).pads1,
      (toBare H L a s C P K key u).pads2, (toBare H L a s C P K key u).pads3, (toBare H L a s C P K key u).table⟩ := by
  have hx := Late.idx_append hi e1
  have hA : u.at hd.name = none := by rw [Joint.at_eq, hi]; rfl
  rw [toBare_eq H L a s C P K key u', Joint.at_append hu.len hx e2, map_update_at, p1, p2, p3, pt, et, hx, e2,
    liftPads_new hA fun b => not_not.1 fun h => lt_irrefl _ (hu.pads1 _ h),
    liftPads_new hA fun b => not_not.1 fun h => lt_irrefl _ (hu.pads2 _ h),
    liftPads_new hA fun b => not_not.1 fun h => lt_irrefl _ (hu.pads3 _ h),
    joinTab_new hi fun b c => not_not.1 fun h => lt_irrefl _ (hu.len ▸ hu.table _ h), List.length_append,
    toBare_table]
  rfl
end Parts

section Step
variable (H : Bytes → Out) (expandA : Rho → Mat) (L : LockField) {N : ℕ} (T : ℕ) (a : Rho × Mat) (s : Pair)
  {C P : Finset (Fin N)} (K : Fin N → Fin L.ℓ → L.F) (key : Fin N → KeyShare L N) {u : Joint ν L N}

/-- The step of the bare layer from the state that `toBare` reads is the middle run's step, read through `toBare`. -/
def StepOK (C P : Finset (Fin N)) (x : (W H expandA).Q ⊕ Ask ν L N) (u : Joint ν L N) : Prop :=
  bareHost H expandA L T a s C P x (toBare H L a s C P K key u) =
    (midHost H expandA L T a s C K key x u).map fun r => (r.1, toBare H L a s C P K key r.2)

theorem step_keys (named : Fin N → Fin L.ℓ → L.F) : StepOK H expandA L T a s K key C P (.inr (.keys named)) u := by
  unfold StepOK midHost
  rw [bare_keys (K := K) (hK := rfl), joint_keys, PMF.pure_map]

theorem step_oracle (d : D3 ν) (j : Fin N) (g : L.F) : StepOK H expandA L T a s K key C P (.inr (.oracle d j g)) u := by
  obtain ⟨name, b⟩ := d
  unfold StepOK midHost
  rw [bare_oracle, toBare_table]
  cases h : u.1.table ((name, b), j, g) with
  | some v =>
    rw [joint_oracle_own (h := h), PMF.pure_map, joinTab_own h]
    simp only [Option.getD_some, putAt_of_some (joinTab_own h)]
    rw [Layer.map_unif_const, ← toBare_table H L a s C P K key u]
  | none =>
    cases hi : u.1.idx name with
    | none =>
      rw [joint_oracle_new (h := h) (hi := hi), PMF.map_comp, joinTab_none h hi]
      congr 1; funext v
      refine Prod.ext rfl ?_
      dsimp only [Function.comp_apply, Option.getD_none]
      rw [← joinTab_putOwn]
      symm
      refine Eq.trans (toBare_eq H L a s C P K key _) ?_
      rfl
    | some n =>
      rw [joint_oracle_num (h := h) (hi := hi), PMF.map_comp, joinTab_num h hi]
      congr 1; funext v
      refine Prod.ext rfl ?_
      dsimp only [Function.comp_apply]
      rw [← joinTab_put h hi fun _ h' => Late.idx_inj hi h']
      symm
      refine Eq.trans (toBare_eq H L a s C P K key _) ?_
      rfl

variable (hCP : C ⊆ P) (hPT : P.card < T) (hu : Inv T u)
include hCP hPT hu

theorem step_handoff (name : ν) (d : Vec 6 Fq) (S : Finset (Fin N)) (named : Fin N → Share L N) (coord : Share L N) :
    StepOK H expandA L T a s K key C P (.inr (.handoff name d S named coord)) u := by
  unfold StepOK midHost
  by_cases hS : S.card = T
  · cases hi : u.1.idx name with
    | some n =>
      obtain ⟨hd, r, hh, -, hr⟩ := hu.recs hi
      rw [bare_handoff_refused (K := K) (hK := rfl) (g := .inr (by
        rw [toBare_nonces H L a s C P K key (Joint.at_some.2 ⟨hi, hr⟩)]; simp)), joint_handoff_used (hi := hi), PMF.pure_map]
    | none =>
      rw [bare_handoff (K := K) (hK := rfl) (g := by rw [toBare_nonces_none H L a s C P K key hi]; simp [hS]),
        joint_handoff (hi := hi) (hS := hS)]
      simp only [PMF.map_bind, PMF.map_comp]
      refine congrArg (PMF.bind _) (funext fun xi => congrArg (PMF.bind _) (funext fun w => congrArg (PMF.bind _)
        (funext fun e => ?_)))
      symm
      refine map_const_on fun share hs => ?_
      refine Prod.ext rfl ?_
      dsimp only [Function.comp_apply]
      refine Eq.trans (toBare_append H L a s C P K key hu (hd := ⟨name, d, S, fun _ => none, fun _ => none⟩) hi
        rfl rfl rfl rfl rfl rfl rfl) ?_
      have e' : barRec L C ⟨d, S, share, fun _ => none, fun _ => none, fun _ => none⟩ = ⟨d, S,
          handShares S C (totalAt L a K d xi w e) named coord, fun _ => none, fun _ => none, fun _ => none⟩ := by
        unfold barRec barShares handShares
        dsimp only
        rw [Layer.fill_sum (honest_nonempty hCP hPT hS) hs]
      rw [e']
      rfl
  · rw [bare_handoff_refused (K := K) (hK := rfl) (g := .inl hS),
      joint_handoff_refused H expandA L T a s C K key _ d S named coord hS, PMF.pure_map]

theorem step_round1 (name : ν) (j : Fin N) (msg : Bytes) :
    StepOK H expandA L T a s K key C P (.inr (.round1 name j msg)) u := by
  unfold StepOK midHost
  cases hi : u.1.idx name with
  | none => rw [bare_round1_none (h := toBare_nonces_none H L a s C P K key hi), joint_round1_none (hi := hi), PMF.pure_map]
  | some n =>
    obtain ⟨hd, r, hh, -, hr⟩ := hu.recs hi
    have hat := Joint.at_some.2 ⟨hi, hr⟩
    have hB := toBare_nonces H L a s C P K key hat
    by_cases g : j ∈ r.S ∧ j ∉ C ∧ r.msg1 j = none
    · have hne := honest_nonempty hCP hPT (hu.same n hd r hh hr).2.2.2.2
      have hp : (toBare H L a s C P K key u).pads1 (name, msg) = (u.2.pads1 (n, msg)).map (· + shift1 L C r) :=
        liftPads_at (sh := sh1 L C) hat msg
      rw [bare_round1 (h := hB) (g := g), joint_round1 (hi := hi) (hh := hh) (hr := hr) (g := g), hp]
      dsimp only [barRec]
      rw [padLaw_shift (shift1_off L) (shift1_sum L hne), PMF.map_comp, PMF.map_comp]
      congr 1; funext p
      refine Prod.ext (congrArg some (msg1_eq L (mem_sdiff.2 ⟨g.1, g.2.1⟩) p)) ?_
      dsimp only [Function.comp_apply]
      symm
      refine Eq.trans (toBare_set H L a s C P K key hat
        (Late.idx_set (hd' := { hd with msg1 := update hd.msg1 j (some msg) }) hh rfl rfl) rfl rfl rfl rfl) ?_
      dsimp only
      rw [liftPads_put hat fun _ _ h' => Joint.at_inj hat h', toBare_table]
      rfl
    · rw [bare_round1_refused (h := hB) (g := g), joint_round1_refused (hi := hi) (hh := hh) (hr := hr) (g := g),
        PMF.pure_map]
end Step
end GyreHelped.Engine.Bare
