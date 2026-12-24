import GyreHelped.Proof.Layer.KParts
/-! # The shared step at round 1

A message of round 1 that does not close the round is uniform on both sides. The message that closes it draws the attempt:
behind the middle host's state the attempt's values are still to be drawn, and the message is the honest total of `Ē` less
what the others sent. -/
noncomputable section
namespace GyreHelped.Layer
open Classical Finset Function Common
open Common.Subgaussian (pi)
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

theorem mean_comm_out {α β γ : Type} (p : PMF α) (p' : PMF β) (p'' : PMF γ) (g : α → β → γ → ℝ≥0∞) :
    mean p (fun a => mean p' fun b => mean p'' fun c => g a b c) = mean p'' fun c => mean p fun a => mean p' fun b => g a b c := by
  rw [mean_comm p'' p]; exact congrArg _ (funext fun a => mean_comm _ _ _)

section Round1
variable (H : Bytes → Out) (expandA : Rho → Mat) (L : LockField) {N : ℕ} (T : ℕ) (a : Rho × Mat) (s : Pair)
  (C : Finset (Fin N)) (K : Fin N → Fin L.ℓ → L.F) (key : Fin N → KeyShare L N)

/-! ## The honest holders' round 1 -/

theorem real_round1_none (n : ℕ) (j : Fin N) (msg : Bytes) {st : State L N} (h : st.nonces[n]? = none) :
    realHost H expandA L T a s C K key (.inr (.round1 n j msg)) st = PMF.pure (none, st) := by
  simp only [realHost, parties, h, lawW_pure]
theorem real_round1_refused (n : ℕ) (j : Fin N) (msg : Bytes) {st : State L N} {r : NonceRec L N}
    (h : st.nonces[n]? = some r) (g : ¬ (j ∈ r.S ∧ j ∉ C ∧ r.msg1 j = none)) :
    realHost H expandA L T a s C K key (.inr (.round1 n j msg)) st = PMF.pure (none, st) := by
  simp only [realHost, parties, h, if_neg g, lawW_pure]
theorem real_round1 (n : ℕ) (j : Fin N) (msg : Bytes) {st : State L N} {r : NonceRec L N}
    (h : st.nonces[n]? = some r) (g : j ∈ r.S ∧ j ∉ C ∧ r.msg1 j = none) :
    realHost H expandA L T a s C K key (.inr (.round1 n j msg)) st = (padLaw (r.S \ C) (st.pads1 (n, msg))).map fun p =>
      (some ((r.share j).2.2.1 + p j), { st with
        nonces := st.nonces.set n { r with msg1 := update r.msg1 j (some msg) }, pads1 := putAt st.pads1 (n, msg) p }) := by
  simp only [realHost, parties, h, if_pos g, lawW_bind, law_padAt, lawW_pure, PMF.bind_map]
  rfl

/-! ## A nonce's part after a message of round 1 -/

section Part
variable {r : SimNonce L N} {j : Fin N} (he : r.e2 j = none) (hv : r.v3 j = none) (msg : Bytes) (out : Fin 308 → Fq)
  (w1 : Option (Vec 6 (ZMod 16)))
include hv in
theorem sent1At_three : ∀ i, r.v3 i ≠ none →
    (r.sent1At j msg out w1).msg1 i = r.msg1 i ∧ (r.sent1At j msg out w1).e2 i = r.e2 i := fun i hi =>
  ⟨update_of_ne (fun e : i = j => hi (e ▸ hv)) _ _, rfl⟩
include he in
theorem dg2_sent1At : dg2 L (r.sent1At j msg out w1) = dg2 L r := by
  funext i
  by_cases e : i = j
  · subst e
    have h' : (r.sent1At i msg out w1).e2 i = none := he
    unfold dg2
    rw [h', he]
    cases r.msg1 i <;> cases (r.sent1At i msg out w1).msg1 i <;> rfl
  · have h' : (r.sent1At j msg out w1).msg1 i = r.msg1 i := update_of_ne e _ _
    unfold dg2
    rw [h']; rfl
include he hv in
/-- A nonce's part after a message of round 1, as iterated means: only round 1's pads change. -/
theorem mean_nDraw_sent1 (n : ℕ) (o : GNonce) (fin : Option (Closed L N)) (tbl : D3 × Fin N × L.F → Option (Fin 640 → Fq))
    (G : NData L N → ℝ≥0∞) :
    mean (nDraw H L a s C K key n (r.sent1At j msg out w1) o fin tbl) G =
      mean (hidLaw o) fun h => mean (fill (r.S \ C) (totalOf L a K r.d h - r.corrupt C)) fun share =>
        mean (unif (Fin N → L.F)) fun gs => mean (unif (Fin N → Fin 640 → Fq)) fun fr =>
          mean (pi (gComp (r.S \ C) (update r.msg1 j (some msg)) (update r.sent1 j out) fun _ => known1 L share)) fun c1 =>
            mean (pi (comp2Law H L a s C key r share)) fun c2 =>
              mean (pi (comp3Law H L a s C K key r share (seedAt H L a s C K n r fin tbl gs fr))) fun c3 =>
                G ⟨share, gPads (r.S \ C) (update r.msg1 j (some msg)) (update r.sent1 j out) (fun _ => known1 L share) c1,
                  pads2Of H L a s C key r share c2,
                  pads3Of H L a s C K key r share (seedAt H L a s C K n r fin tbl gs fr) c3,
                  seedAt H L a s C K n r fin tbl gs fr⟩ := by
  have h3 := sent1At_three L hv msg out w1
  rw [mean_nDraw]
  simp only [comp1Law_eq, pads1Of_eq, comp2Law_eq, pads2Of_eq, dg2_sent1At L he,
    seedAt_congr' H L a s C K (r' := r.sent1At j msg out w1) (r := r) rfl rfl rfl h3,
    comp3Law_congr H L a s C K key (r' := r.sent1At j msg out w1) (r := r) rfl rfl rfl rfl h3,
    pads3Of_congr H L a s C K key (r' := r.sent1At j msg out w1) (r := r) rfl rfl rfl rfl h3]
  rfl
end Part

section Send
variable {r : SimNonce L N} {j : Fin N} (hj : j ∈ r.S \ C) (hm : r.msg1 j = none) (he : r.e2 j = none) (hv : r.v3 j = none)
  (msg : Bytes) (n : ℕ) (fin : Option (Closed L N)) (tbl : D3 × Fin N × L.F → Option (Fin 640 → Fq))
include hj hm he hv

theorem mean_nDraw_open1 (hc : ¬ ∀ i ∈ (r.S \ C).erase j, r.msg1 i = some msg) (o : GNonce)
    (w1 : Option (Vec 6 (ZMod 16))) (F : (Fin 308 → Fq) → NData L N → ℝ≥0∞) :
    mean (nDraw H L a s C K key n r o fin tbl) (fun b => mean (padLaw (r.S \ C) (b.p1 msg)) fun p =>
      F (known1 L b.share j + p j) { b with p1 := putAt b.p1 msg p }) =
    mean (unif (Fin 308 → Fq)) fun out => mean (nDraw H L a s C K key n (r.sent1At j msg out w1) o fin tbl) (F out) := by
  simp only [mean_nDraw_sent1 H L a s C K key he hv]
  rw [mean_nDraw]
  refine Eq.trans ?_ (mean_comm _ _ _)
  refine congrArg _ (funext fun h => ?_)
  refine Eq.trans ?_ (mean_comm _ _ _)
  refine congrArg _ (funext fun share => ?_)
  refine Eq.trans ?_ (mean_comm _ _ _)
  refine congrArg _ (funext fun gs => ?_)
  refine Eq.trans ?_ (mean_comm _ _ _)
  refine congrArg _ (funext fun fr => ?_)
  refine Eq.trans ?_ (mean_send_open (sent := r.sent1) (known := fun _ => known1 L share) hj hm msg hc
    fun out pads => mean (pi (comp2Law H L a s C key r share)) fun c2 =>
      mean (pi (comp3Law H L a s C K key r share (seedAt H L a s C K n r fin tbl gs fr))) fun c3 =>
        F out ⟨share, pads, pads2Of H L a s C key r share c2,
          pads3Of H L a s C K key r share (seedAt H L a s C K n r fin tbl gs fr) c3, seedAt H L a s C K n r fin tbl gs fr⟩)
  rw [comp1Law_eq, pads1Of_eq]
  refine congrArg _ (funext fun c1 => ?_)
  simp only [known1]
  exact mean_comm_out _ _ _ _

theorem mean_nDraw_close1 (hP : (r.S \ C).Nonempty) (hc : ∀ i ∈ (r.S \ C).erase j, r.msg1 i = some msg) {o : GNonce}
    (ho : o.hid = none) (o' : Hidden → GNonce) (ho' : ∀ z, (o' z).hid = some z) (w1 : Hidden → Option (Vec 6 (ZMod 16)))
    (out : Hidden → Fin 308 → Fq)
    (hout : ∀ z, out z = (totalOf L a K r.d z - r.corrupt C).2.2.1 - ∑ i ∈ (r.S \ C).erase j, r.sent1 i)
    (F : (Fin 308 → Fq) → NData L N → ℝ≥0∞) :
    mean (nDraw H L a s C K key n r o fin tbl) (fun b => mean (padLaw (r.S \ C) (b.p1 msg)) fun p =>
      F (known1 L b.share j + p j) { b with p1 := putAt b.p1 msg p }) =
    mean hidPrior fun z => mean (nDraw H L a s C K key n (r.sent1At j msg (out z) (w1 z)) (o' z) fin tbl) (F (out z)) := by
  simp only [mean_nDraw_sent1 H L a s C K key he hv]
  rw [mean_nDraw]
  have e0 : hidLaw o = hidPrior := by rw [hidLaw, ho]
  have e1 (z : Hidden) : hidLaw (o' z) = PMF.pure z := by rw [hidLaw, ho']
  simp only [e0, e1, mean_pure]
  refine congrArg _ (funext fun z => mean_congr _ fun share hs => ?_)
  have e2 : out z = ∑ i ∈ r.S \ C, known1 L share i - ∑ i ∈ (r.S \ C).erase j, r.sent1 i := by
    rw [hout, ← fill_sum hP hs, Prod.snd_sum, Prod.snd_sum, Prod.fst_sum]; rfl
  refine congrArg _ (funext fun gs => congrArg _ (funext fun fr => ?_))
  rw [e2]
  refine Eq.trans ?_ (mean_send_close (sent := r.sent1) (known := fun _ => known1 L share) hj hm msg hc
    fun out pads => mean (pi (comp2Law H L a s C key r share)) fun c2 =>
      mean (pi (comp3Law H L a s C K key r share (seedAt H L a s C K n r fin tbl gs fr))) fun c3 =>
        F out ⟨share, pads, pads2Of H L a s C key r share c2,
          pads3Of H L a s C K key r share (seedAt H L a s C K n r fin tbl gs fr) c3, seedAt H L a s C K n r fin tbl gs fr⟩)
  rw [comp1Law_eq, pads1Of_eq]
  refine congrArg _ (funext fun c1 => ?_)
  simp only [known1]
  exact mean_comm_out _ _ _ _
end Send

/-! ## The shared step -/

/-- The honest holders' state after a message of round 1. -/
theorem assemble_sent1 {u u' : MidSt L N} {n : ℕ} {r : SimNonce L N} {xs ys : List (NData L N)}
    (hr : u.1.1.nonces[n]? = some r) (hx : xs.length = n) {j : Fin N} (hv : r.v3 j = none) (msg : Bytes)
    (out : Fin 308 → Fq) (w1 : Option (Vec 6 (ZMod 16))) (hn : u'.1.1.nonces = u.1.1.nonces.set n (r.sent1At j msg out w1))
    (hT : u'.1.1.table = u.1.1.table) (b : NData L N) (p : Fin N → Fin 308 → Fq) :
    assemble L u' (xs ++ { b with p1 := putAt b.p1 msg p } :: ys) =
      { assemble L u (xs ++ b :: ys) with
        nonces := (assemble L u (xs ++ b :: ys)).nonces.set n ⟨r.d, r.S, b.share, update r.msg1 j (some msg), r.e2, r.v3⟩,
        pads1 := putAt (assemble L u (xs ++ b :: ys)).pads1 (n, msg) p } := by
  rw [assemble_set L hr hx hn (fun k _ => by rw [hT]) b]
  congr 1
  · funext k
    split
    · rename_i h
      obtain ⟨k1, k2⟩ := k
      obtain rfl : k1 = n := h
      by_cases e : k2 = msg
      · subst e; rw [putAt_self]; exact putAt_self _ _ _
      · rw [putAt_ne (d := (k1, msg)) _ (by simp [e]), assemble_pads1 L hx]; exact putAt_ne _ e _
    · rename_i h; rw [putAt_ne _ fun e => h (by rw [e])]
  · funext k; split
    · rename_i h; rw [← assemble_pads2 L (u := u) (ys := ys) hx b k.2, ← h]
    · rfl
  · funext k; split
    · rename_i h; rw [← assemble_pads3 L (u := u) (ys := ys) hx b k.2, ← h]
    · rfl
  · funext k; split
    · rename_i h
      rw [assemble_table L hr hx b h, hT,
        seedEntry_congr L (r' := r.sent1At j msg out w1) (r := r) rfl (sent1At_three L hv msg out w1)]
      rfl
    · rfl

/-- The honest holders' state does not read what was sent in round 1, nor the high bits. -/
theorem assemble_sent1_eq {u u' u'' : MidSt L N} {n : ℕ} {r : SimNonce L N} {xs ys : List (NData L N)}
    (hr : u.1.1.nonces[n]? = some r) (hx : xs.length = n) {j : Fin N} {msg : Bytes} {out out' : Fin 308 → Fq}
    {w1 w1' : Option (Vec 6 (ZMod 16))} (hn : u'.1.1.nonces = u.1.1.nonces.set n (r.sent1At j msg out w1))
    (hn' : u''.1.1.nonces = u.1.1.nonces.set n (r.sent1At j msg out' w1')) (hT : u'.1.1.table = u.1.1.table)
    (hT' : u''.1.1.table = u.1.1.table) (b : NData L N) :
    assemble L u' (xs ++ b :: ys) = assemble L u'' (xs ++ b :: ys) := by
  rw [assemble_set L hr hx hn (fun k _ => by rw [hT]) b, assemble_set L hr hx hn' (fun k _ => by rw [hT']) b, hT, hT']
  rfl

theorem outcome_high (d : Vec 6 Fq) (mu : Bytes) (z : Hidden) :
    (outcome H a s d mu z).1.1.1 = rounded d (scaled a.2 z.1 (image a.2 z.2.2) z.2.1) z.2.1 := by
  unfold outcome; dsimp only; split <;> rfl

theorem gAt_set_ne {u u' : MidSt L N} {n : ℕ} {o : GNonce} (h : u'.1.2.nonces = u.1.2.nonces.set n o) :
    ∀ m ≠ n, gAt L u' m = gAt L u m := fun m hm => by
  rw [gAt, gAt, h, List.getElem?_set_ne (Ne.symm hm)]

/-- **The shared step at round 1.** -/
theorem stepOK_round1 {u : MidSt L N} (hu : MidInv H L T a s C key u) (n : ℕ) (j : Fin N) (msg : Bytes) :
    StepOK H expandA L T a s C K key (.inr (.round1 n j msg)) u := by
  have hmid : midHostK H expandA L T a s C K key (.inr (.round1 n j msg)) u =
    law (viaSim H expandA L T a s C K key (.inr (.round1 n j msg)) u) := rfl
  rcases hr : u.1.1.nonces[n]? with _ | r
  · refine stepOK_of_refused H expandA L T a s C K key _ none (hmid.trans (law_round1_none H expandA L T a s C K key n j msg u hr))
      fun ds _ => real_round1_none H expandA L T a s C K key n j msg ?_
    simp only [assemble, List.getElem?_zipWith, hr]
  have hl : n < u.1.1.nonces.length := (List.getElem?_eq_some_iff.1 hr).1
  by_cases g : j ∈ r.S ∧ j ∉ C ∧ r.msg1 j = none
  swap
  · refine stepOK_of_refused H expandA L T a s C K key _ none
      (hmid.trans (law_round1_refused H expandA L T a s C K key n j msg u hr g)) fun ds hds => ?_
    have hb : ds[n]? = some ds[n] := List.getElem?_eq_getElem (by omega)
    refine real_round1_refused H expandA L T a s C K key n j msg (r := ⟨r.d, r.S, ds[n].share, r.msg1, r.e2, r.v3⟩) ?_ g
    simp only [assemble, List.getElem?_zipWith, hr, hb]
  obtain ⟨o, ho, hi⟩ := hu.nonce hr
  have hj : j ∈ r.S \ C := mem_sdiff.2 ⟨g.1, g.2.1⟩
  have he := hi.e2_none g.2.2
  have hv := hi.v3_none he
  have hreal (xs ys : List (NData L N)) (hx : xs.length = n) (F : Option (Fin 308 → Fq) × State L N → ℝ≥0∞) (b : NData L N) :
      mean (realHost H expandA L T a s C K key (.inr (.round1 n j msg)) (assemble L u (xs ++ b :: ys))) F =
      mean (padLaw (r.S \ C) (b.p1 msg)) fun p => F (some (known1 L b.share j + p j),
        assemble L (u.setSim n (r.sent1At j msg (known1 L b.share j + p j) r.w1))
          (xs ++ { b with p1 := putAt b.p1 msg p } :: ys)) := by
    rw [real_round1 H expandA L T a s C K key n j msg (assemble_nonce L hr hx b) g, mean_map, assemble_pads1 L hx]
    refine congrArg _ (funext fun p => ?_)
    rw [assemble_sent1 L (u' := u.setSim n (r.sent1At j msg (known1 L b.share j + p j) r.w1)) hr hx hv msg _ r.w1 rfl rfl]
    rfl
  by_cases hc : ∀ i ∈ (r.S \ C).erase j, r.msg1 i = some msg
  · have ho' := hu.online_of_round1 hr g
    have hm := hmid.trans (law_round1_close H expandA L T a s C K key n j msg u hr g hc ho')
    refine stepOK_of_local H expandA L T a s C K key _ hr (fun ρ => (ρ.2.1.1.nonces[n]?).getD r) (fun ρ hρ => ?_)
      fun xs ys hx F => ?_
    · rw [hm, PMF.mem_support_map_iff] at hρ
      obtain ⟨z, -, rfl⟩ := hρ
      refine ⟨?_, gAt_set_ne L rfl, fun _ _ => rfl, fun _ _ => rfl⟩
      show _ = u.1.1.nonces.set n (((u.1.1.nonces.set n _)[n]?).getD r)
      rw [getElem?_set_at hr]; rfl
    · rw [hm, mean_map]
      simp only [hreal xs ys hx F]
      have hg : (gAt L u n).hid = none := by rw [gAt, ho']; rfl
      refine (mean_nDraw_close1 H L a s C K key hj g.2.2 he hv msg n (finOf L u n) u.1.1.table hi.nonempty hc hg
        (fun z => ⟨r.d, some (attemptRec H a s u.1.2.count r.d msg z), some z⟩) (fun _ => rfl)
        (fun z => some (attemptRec H a s u.1.2.count r.d msg z).shown.1.1) (close1Out H L a s C r j msg) (fun z => ?_)
        fun out b' => F (some out, assemble L (u.setSim n (r.sent1At j msg out r.w1)) (xs ++ b' :: ys))).trans ?_
      · rw [close1Out, outcome_high]; rfl
      · refine congrArg _ (funext fun z => ?_)
        have e1 : ((afterClose1 H L a s C u n r j msg z).1.1.nonces[n]?).getD r = r.sent1At j msg
            (close1Out H L a s C r j msg z) (some (attemptRec H a s u.1.2.count r.d msg z).shown.1.1) := by
          show ((u.1.1.nonces.set n _)[n]?).getD r = _
          rw [getElem?_set_at hr]; rfl
        have e2 : gAt L (afterClose1 H L a s C u n r j msg z) n =
            ⟨r.d, some (attemptRec H a s u.1.2.count r.d msg z), some z⟩ := by
          show ((u.1.2.nonces.set n _)[n]?).getD _ = _
          rw [getElem?_set_at ho']; rfl
        rw [e1, kf, e2]
        refine congrArg _ (funext fun b' => ?_)
        rw [assemble_sent1_eq L hr hx (u' := u.setSim n _) (u'' := afterClose1 H L a s C u n r j msg z) rfl rfl rfl rfl]
  · have hm := hmid.trans (law_round1_open H expandA L T a s C K key n j msg u hr g hc)
    refine stepOK_of_local H expandA L T a s C K key _ hr (fun ρ => (ρ.2.1.1.nonces[n]?).getD r) (fun ρ hρ => ?_)
      fun xs ys hx F => ?_
    · rw [hm, PMF.mem_support_map_iff] at hρ
      obtain ⟨out, -, rfl⟩ := hρ
      refine ⟨?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
      show _ = u.1.1.nonces.set n (((u.1.1.nonces.set n _)[n]?).getD r)
      rw [getElem?_set_at hr]; rfl
    · rw [hm, mean_map]
      simp only [hreal xs ys hx F]
      refine (mean_nDraw_open1 H L a s C K key hj g.2.2 he hv msg n (finOf L u n) u.1.1.table hc (gAt L u n) r.w1
        fun out b' => F (some out, assemble L (u.setSim n (r.sent1At j msg out r.w1)) (xs ++ b' :: ys))).trans ?_
      refine congrArg _ (funext fun out => ?_)
      have e1 : ((u.setSim n (r.sent1At j msg out r.w1)).1.1.nonces[n]?).getD r = r.sent1At j msg out r.w1 := by
        show ((u.1.1.nonces.set n _)[n]?).getD r = _
        rw [getElem?_set_at hr]; rfl
      rw [e1]
      rfl

end Round1
end GyreHelped.Layer
