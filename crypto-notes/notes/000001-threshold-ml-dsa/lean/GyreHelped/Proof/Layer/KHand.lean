import GyreHelped.Proof.Layer.KStep
/-! # The shared step on a hand-off

A taken hand-off of the honest holders draws the attempt's values and the honest shares, and opens a nonce with no pads
and no seeds. The middle host only opens the nonce, and `kappa` draws the same values and shares for it. -/
noncomputable section
namespace GyreHelped.Layer
open Classical Finset Function Common
open Common.Subgaussian (pi pi_pure)
open scoped BigOperators

section Hand
variable (H : Bytes → Out) (expandA : Rho → Mat) (L : LockField) {N : ℕ} (T : ℕ) (a : Rho × Mat) (s : Pair)
  (C : Finset (Fin N)) (K : Fin N → Fin L.ℓ → L.F) (key : Fin N → KeyShare L N)

/-- A nonce's part with no pads and no seeds. -/
def NData.bare (share : Fin N → Share L N) : NData L N := ⟨share, fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩

theorem grp1_fresh (d : Vec 6 Fq) (S : Finset (Fin N)) (named : Fin N → Share L N) (coord : Share L N) (msg : Bytes) :
    grp1 L C (SimNonce.fresh d S named coord) msg = ∅ := by
  simp [grp1, SimNonce.fresh]
theorem grp2_fresh (d : Vec 6 Fq) (S : Finset (Fin N)) (named : Fin N → Share L N) (coord : Share L N) (msg : Bytes)
    (e : Fin 308 → Fq) : grp2 L C (SimNonce.fresh d S named coord) msg e = ∅ := by
  simp [grp2, SimNonce.fresh]
theorem grp3_fresh (d : Vec 6 Fq) (S : Finset (Fin N)) (named : Fin N → Share L N) (coord : Share L N) (msg : Bytes)
    (e : Fin 308 → Fq) (psi : Vec 5 Fq) (psi' : Vec 6 Fq) : grp3 L C (SimNonce.fresh d S named coord) msg e psi psi' = ∅ := by
  simp [grp3, SimNonce.fresh]

/-- The law of a new nonce's part: its values and shares. -/
theorem kf_fresh (u : MidSt L N) (m : ℕ) (d : Vec 6 Fq) (S : Finset (Fin N)) (named : Fin N → Share L N)
    (coord : Share L N) (hg : gAt L u m = ⟨d, none, none⟩) (hf : finOf L u m = none) :
    kf H L a s C K key u (SimNonce.fresh d S named coord, m) = hidPrior.bind fun h =>
      (fill (S \ C) (totalOf L a K d h - (SimNonce.fresh d S named coord).corrupt C)).map (NData.bare L) := by
  unfold kf nDraw
  rw [hg, hf]
  dsimp only
  congr 1; funext h
  have e1 (share : Fin N → Share L N) : comp1Law L C (SimNonce.fresh d S named coord) share = fun _ => PMF.pure 0 := by
    funext j; simp [comp1Law, SimNonce.fresh]
  have e2 (share : Fin N → Share L N) : comp2Law H L a s C key (SimNonce.fresh d S named coord) share =
      fun _ => PMF.pure 0 := by
    funext j; simp [comp2Law, SimNonce.fresh]
  have e3 (share : Fin N → Share L N) (seeds : Fin N → Option (L.F × (Fin 640 → Fq))) :
      comp3Law H L a s C K key (SimNonce.fresh d S named coord) share seeds = fun _ => PMF.pure 0 := by
    funext j; simp [comp3Law, SimNonce.fresh]
  have e4 (gs : Fin N → L.F) (fr : Fin N → Fin 640 → Fq) :
      seedAt H L a s C K m (SimNonce.fresh d S named coord) none u.1.1.table gs fr = fun _ => none := by
    funext j; simp [seedAt, SimNonce.fresh]
  have e5 (share : Fin N → Share L N) (c : Fin N → Fin N → Fin 308 → Fq) :
      pads1Of L C (SimNonce.fresh d S named coord) share c = fun _ => none := by
    funext msg; simp [pads1Of, grp1_fresh]
  have e6 (share : Fin N → Share L N) (c : Fin N → Fin N → Vec 5 Fq × Vec 6 Fq) :
      pads2Of H L a s C key (SimNonce.fresh d S named coord) share c = fun _ => none := by
    funext k; simp [pads2Of, grp2_fresh]
  have e7 (share : Fin N → Share L N) (seeds : Fin N → Option (L.F × (Fin 640 → Fq))) (c : Fin N → Fin N → Third L N) :
      pads3Of H L a s C K key (SimNonce.fresh d S named coord) share seeds c = fun _ => none := by
    funext k; simp [pads3Of, grp3_fresh]
  refine ext_mean fun g => ?_
  simp only [mean_map, e1, e2, e3, e4, e5, e6, e7]
  simp only [show (pi fun _ : Fin N => (PMF.pure 0 : PMF (Fin N → Fin 308 → Fq))) = PMF.pure (fun _ => 0) from pi_pure _,
    show (pi fun _ : Fin N => (PMF.pure 0 : PMF (Fin N → Vec 5 Fq × Vec 6 Fq))) = PMF.pure (fun _ => 0) from pi_pure _,
    show (pi fun _ : Fin N => (PMF.pure 0 : PMF (Fin N → Third L N))) = PMF.pure (fun _ => 0) from pi_pure _]
  simp only [mean_bind', mean_pure', mean_const]
  rfl

/-- The honest holders' law on a taken hand-off: the attempt's values, then the honest shares. -/
theorem realHost_handoff (st : State L N) (d : Vec 6 Fq) (S : Finset (Fin N)) (named : Fin N → Share L N)
    (coord : Share L N) (hS : #S = T) :
    realHost H expandA L T a s C K key (.inr (.handoff d S named coord)) st = hidPrior.bind fun h =>
      (fill (S \ C) (totalOf L a K d h - (SimNonce.fresh d S named coord).corrupt C)).map fun share =>
        (true, { st with nonces := st.nonces ++ [⟨d, S, share, fun _ => none, fun _ => none, fun _ => none⟩] }) := by
  unfold realHost
  rw [parties, if_neg (not_not.2 hS)]
  refine ext_mean fun g => ?_
  simp only [lawW_bind, lawW_sample, lawW_pure, mean_bind, mean_bind', mean_map, mean_pure, mean_pure', hidPrior]
  simp only [SimNonce.corrupt, SimNonce.fresh, totalOf, sub_sub]

/-- The honest holders' state after a new nonce with no pads and no seeds. -/
theorem assemble_concat (u u' : MidSt L N) (r : SimNonce L N) (ds : List (NData L N)) (share : Fin N → Share L N)
    (hds : ds.length = u.1.1.nonces.length) (hn : u'.1.1.nonces = u.1.1.nonces ++ [r])
    (ht : u'.1.1.table = u.1.1.table) :
    assemble L u' (ds ++ [NData.bare L share]) = { assemble L u ds with
      nonces := (assemble L u ds).nonces ++ [⟨r.d, r.S, share, r.msg1, r.e2, r.v3⟩] } := by
  unfold assemble
  rw [hn, ht]
  dsimp only
  congr 1
  · rw [List.zipWith_append (by rw [hds])]; rfl
  · funext k
    rcases lt_trichotomy k.1 ds.length with h | h | h
    · rw [List.getElem?_append_left h]
    · rw [List.getElem?_append_right h.ge, h, Nat.sub_self]; simp [NData.bare]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
  · funext k
    rcases lt_trichotomy k.1 ds.length with h | h | h
    · rw [List.getElem?_append_left h]
    · rw [List.getElem?_append_right h.ge, h, Nat.sub_self]; simp [NData.bare]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
  · funext k
    rcases lt_trichotomy k.1 ds.length with h | h | h
    · rw [List.getElem?_append_left h]
    · rw [List.getElem?_append_right h.ge, h, Nat.sub_self]; simp [NData.bare]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
  · funext k
    congr 1
    rcases lt_trichotomy k.1.1 ds.length with h | h | h
    · rw [List.getElem?_append_left h, List.getElem?_append_left (by rw [← hds]; exact h)]
    · rw [List.getElem?_append_right h.ge, h, Nat.sub_self, List.getElem?_append_right (by rw [hds])]
      simp [hds, seedEntry, NData.bare]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega),
        List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- **The shared step on a hand-off.** -/
theorem stepOK_handoff (u : MidSt L N) (hu : MidInv H L T a s C key u) (d : Vec 6 Fq) (S : Finset (Fin N))
    (named : Fin N → Share L N) (coord : Share L N) :
    StepOK H expandA L T a s C K key (.inr (.handoff d S named coord)) u := by
  unfold StepOK midHostK
  have hmid : midParties H expandA L T a s C K key (some K) (.inr (.handoff d S named coord)) u =
      viaSim H expandA L T a s C K key (.inr (.handoff d S named coord)) u := rfl
  rw [hmid]
  by_cases hS : #S = T
  · rw [law_handoff H expandA L T a s C K key d S named coord u hS, PMF.pure_bind]
    set u' := afterHandoff L u d S named coord with hu'
    have hlen := hu.len
    have hZ : u'.1.1.nonces.zipIdx = u.1.1.nonces.zipIdx ++ [(SimNonce.fresh d S named coord, u.1.1.nonces.length)] := by
      simp [hu', afterHandoff, List.zipIdx_append]
    have hcong : ∀ p ∈ u.1.1.nonces.zipIdx, kf H L a s C K key u' p = kf H L a s C K key u p := by
      intro p hp
      have hlt : p.2 < u.1.1.nonces.length := by
        have := List.mem_zipIdx (x := p.1) (i := p.2) (by simpa using hp); omega
      refine kf_congr H L a s C K key p.2 p.1 ?_ rfl fun _ _ => rfl
      simp only [gAt, hu', afterHandoff]
      rw [List.getElem?_append_left (by omega)]
    have hfresh : kf H L a s C K key u' (SimNonce.fresh d S named coord, u.1.1.nonces.length) =
        hidPrior.bind fun h => (fill (S \ C) (totalOf L a K d h - (SimNonce.fresh d S named coord).corrupt C)).map
          (NData.bare L) := by
      refine kf_fresh H L a s C K key u' _ d S named coord ?_ ?_
      · simp only [gAt, hu', afterHandoff]
        rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]; rfl
      · simp only [finOf, hu', afterHandoff]
        rw [List.find?_eq_none]
        intro f hf
        have := hu.bound f hf
        simp only [decide_eq_true_eq]; omega
    rw [kappa_eq, kappa_eq, hZ, mapM_concat, mapM_congr' hcong, hfresh, PMF.bind_map]
    simp only [PMF.map_bind, PMF.map_comp]
    refine Common.bind_congr_support _ fun ds hds => ?_
    have hds' : ds.length = u.1.1.nonces.length := by
      rw [mem_mapM_length _ _ ds hds, List.length_zipIdx]
    rw [Function.comp_apply, realHost_handoff H expandA L T a s C K key _ d S named coord hS]
    refine ext_mean fun g => ?_
    simp only [mean_bind, mean_map, Function.comp_apply]
    congr 1; funext h; congr 1; funext share
    rw [assemble_concat L u u' _ ds share hds' rfl rfl]
    rfl
  · rw [law_handoff_refused H expandA L T a s C K key d S named coord u hS, PMF.pure_bind]
    have hr : ∀ st, realHost H expandA L T a s C K key (.inr (.handoff d S named coord)) st = PMF.pure (false, st) := by
      intro st
      unfold realHost
      rw [parties, if_pos hS, lawW_pure]
    rw [show realHost H expandA L T a s C K key (.inr (.handoff d S named coord)) = PMF.pure ∘ (fun st => (false, st))
      from funext hr, PMF.bind_pure_comp]

end Hand
end GyreHelped.Layer
