import GyreHelped.Proof.Layer.KRound1
import GyreHelped.Proof.Layer.Locks
/-! # The shared step at round 2

A message of round 2 that does not close the round is uniform on both sides. The message that closes it opens the online
attempt at the high bits of the reply, and is the honest total of `(ψ(c*), ψ'(c*) + 16 c* t)`, which Lagrange's weights give
from the corrupt key shares, less what the others sent. -/
noncomputable section
namespace GyreHelped.Layer
open Classical Finset Function Common
open Common.Subgaussian (pi)
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

section Round2
variable (H : Bytes → Out) (expandA : Rho → Mat) (L : LockField) {N : ℕ} (T : ℕ) (a : Rho × Mat) (s : Pair)
  (C : Finset (Fin N)) (K : Fin N → Fin L.ℓ → L.F) (key : Fin N → KeyShare L N)

/-! ## The honest holders' round 2 -/

theorem real_round2_none (n : ℕ) (j : Fin N) (e : Fin 308 → Fq) {st : State L N} (h : st.nonces[n]? = none) :
    realHost H expandA L T a s C K key (.inr (.round2 n j e)) st = PMF.pure (none, st) := by
  simp only [realHost, parties, h, lawW_pure]
theorem real_round2_early (n : ℕ) (j : Fin N) (e : Fin 308 → Fq) {st : State L N} {r : NonceRec L N}
    (h : st.nonces[n]? = some r) (hm : r.msg1 j = none) :
    realHost H expandA L T a s C K key (.inr (.round2 n j e)) st = PMF.pure (none, st) := by
  simp only [realHost, parties, h, hm, lawW_pure]
theorem real_round2_again (n : ℕ) (j : Fin N) (e : Fin 308 → Fq) {st : State L N} {r : NonceRec L N} {msg : Bytes}
    (h : st.nonces[n]? = some r) (hm : r.msg1 j = some msg) (g : r.e2 j ≠ none) :
    realHost H expandA L T a s C K key (.inr (.round2 n j e)) st = PMF.pure (none, st) := by
  simp only [realHost, parties, h, hm, if_neg g, lawW_pure]
theorem real_round2 (n : ℕ) (j : Fin N) (e : Fin 308 → Fq) {st : State L N} {r : NonceRec L N} {msg : Bytes}
    (h : st.nonces[n]? = some r) (hm : r.msg1 j = some msg) (g : r.e2 j = none) :
    realHost H expandA L T a s C K key (.inr (.round2 n j e)) st = (padLaw (r.S \ C) (st.pads2 (n, msg, e))).map fun p =>
      (some (((r.share j).1 + 8 • scale (Wrapped.chal H (muOf H (PK.of a (image a.2 s)) msg) (highOfPacked r.d e))
          (weight r.S j • (key j).1),
        (r.share j).2.1 + 16 • a.2.app (scale (Wrapped.chal H (muOf H (PK.of a (image a.2 s)) msg) (highOfPacked r.d e))
          (weight r.S j • (key j).1))) + p j), { st with
        nonces := st.nonces.set n { r with e2 := update r.e2 j (some e) }, pads2 := putAt st.pads2 (n, msg, e) p }) := by
  simp only [realHost, parties, h, hm, if_pos g, digest_fixed, pure_bind, lawW_bind, law_padAt, lawW_pure, PMF.bind_map]
  rfl

/-! ## A nonce's part after a message of round 2 -/

section Part
variable {r : SimNonce L N} {j : Fin N} {msg : Bytes} (hm : r.msg1 j = some msg) (hv : r.v3 j = none) (e : Fin 308 → Fq)
  (out : Vec 5 Fq × Vec 6 Fq) (op : Option ((Vec 5 Fq × Vec 6 Fq) × Option (Vec 5 ℤ)))
include hv in
theorem sent2At_three : ∀ i, r.v3 i ≠ none →
    (r.sent2At j e out op).msg1 i = r.msg1 i ∧ (r.sent2At j e out op).e2 i = r.e2 i := fun i hi =>
  ⟨rfl, update_of_ne (fun h : i = j => hi (h ▸ hv)) _ _⟩
include hm in
theorem dg2_sent2At : dg2 L (r.sent2At j e out op) = update (dg2 L r) j (some (msg, e)) := by
  funext i
  by_cases h : i = j
  · subst h
    rw [update_self, dg2_eq_some]
    exact ⟨hm, update_self _ _ _⟩
  · have h' : (r.sent2At j e out op).e2 i = r.e2 i := update_of_ne h _ _
    rw [update_of_ne h]
    unfold dg2
    rw [h']; rfl
include hm hv in
/-- A nonce's part after a message of round 2, as iterated means: only round 2's pads change. -/
theorem mean_nDraw_sent2 (n : ℕ) (o : GNonce) (fin : Option (Closed L N)) (tbl : D3 × Fin N × L.F → Option (Fin 640 → Fq))
    (G : NData L N → ℝ≥0∞) :
    mean (nDraw H L a s C K key n (r.sent2At j e out op) o fin tbl) G =
      mean (hidLaw o) fun h => mean (fill (r.S \ C) (totalOf L a K r.d h - r.corrupt C)) fun share =>
        mean (unif (Fin N → L.F)) fun gs => mean (unif (Fin N → Fin 640 → Fq)) fun fr =>
          mean (pi (comp1Law L C r share)) fun c1 =>
            mean (pi (gComp (r.S \ C) (update (dg2 L r) j (some (msg, e))) (update r.sent2 j out)
              (known2At H L a s key r share))) fun c2 =>
              mean (pi (comp3Law H L a s C K key r share (seedAt H L a s C K n r fin tbl gs fr))) fun c3 =>
                G ⟨share, pads1Of L C r share c1,
                  gPads (r.S \ C) (update (dg2 L r) j (some (msg, e))) (update r.sent2 j out) (known2At H L a s key r share) c2,
                  pads3Of H L a s C K key r share (seedAt H L a s C K n r fin tbl gs fr) c3,
                  seedAt H L a s C K n r fin tbl gs fr⟩ := by
  have h3 := sent2At_three L hv e out op
  rw [mean_nDraw]
  simp only [comp1Law_eq, pads1Of_eq, comp2Law_eq, pads2Of_eq, dg2_sent2At L hm,
    seedAt_congr' H L a s C K (r' := r.sent2At j e out op) (r := r) rfl rfl rfl h3,
    comp3Law_congr H L a s C K key (r' := r.sent2At j e out op) (r := r) rfl rfl rfl rfl h3,
    pads3Of_congr H L a s C K key (r' := r.sent2At j e out op) (r := r) rfl rfl rfl rfl h3]
  rfl
end Part

section Send
variable {r : SimNonce L N} {j : Fin N} {msg : Bytes} (hj : j ∈ r.S \ C) (hm : r.msg1 j = some msg) (he : r.e2 j = none)
  (hv : r.v3 j = none) (e : Fin 308 → Fq) (n : ℕ) (fin : Option (Closed L N)) (tbl : D3 × Fin N × L.F → Option (Fin 640 → Fq))
include hj hm he hv

omit hj hm hv in
theorem dg2_none : dg2 L r j = none := by
  unfold dg2; rw [he]; cases r.msg1 j <;> rfl

theorem mean_nDraw_open2 (hc : ¬ ∀ i ∈ (r.S \ C).erase j, r.msg1 i = some msg ∧ r.e2 i = some e) (o : GNonce)
    (op : Option ((Vec 5 Fq × Vec 6 Fq) × Option (Vec 5 ℤ))) (F : Vec 5 Fq × Vec 6 Fq → NData L N → ℝ≥0∞) :
    mean (nDraw H L a s C K key n r o fin tbl) (fun b => mean (padLaw (r.S \ C) (b.p2 (msg, e))) fun p =>
      F (known2At H L a s key r b.share (msg, e) j + p j) { b with p2 := putAt b.p2 (msg, e) p }) =
    mean (unif (Vec 5 Fq × Vec 6 Fq)) fun out =>
      mean (nDraw H L a s C K key n (r.sent2At j e out op) o fin tbl) (F out) := by
  simp only [mean_nDraw_sent2 H L a s C K key hm hv]
  rw [mean_nDraw]
  refine Eq.trans ?_ (mean_comm _ _ _)
  refine congrArg _ (funext fun h => ?_)
  refine Eq.trans ?_ (mean_comm _ _ _)
  refine congrArg _ (funext fun share => ?_)
  refine Eq.trans ?_ (mean_comm _ _ _)
  refine congrArg _ (funext fun gs => ?_)
  refine Eq.trans ?_ (mean_comm _ _ _)
  refine congrArg _ (funext fun fr => ?_)
  refine Eq.trans ?_ (mean_comm _ _ _)
  refine congrArg _ (funext fun c1 => ?_)
  refine Eq.trans ?_ (mean_send_open (sent := r.sent2) (known := known2At H L a s key r share) hj (dg2_none L he) (msg, e)
    (fun h => hc fun i hi => (dg2_eq_some L r i _).1 (h i hi)) fun out pads =>
      mean (pi (comp3Law H L a s C K key r share (seedAt H L a s C K n r fin tbl gs fr))) fun c3 =>
        F out ⟨share, pads1Of L C r share c1, pads,
          pads3Of H L a s C K key r share (seedAt H L a s C K n r fin tbl gs fr) c3, seedAt H L a s C K n r fin tbl gs fr⟩)
  rw [comp2Law_eq, pads2Of_eq]
  refine congrArg _ (funext fun c2 => ?_)
  dsimp only
  exact mean_comm _ _ _

theorem mean_nDraw_close2 (hP : (r.S \ C).Nonempty) (hc : ∀ i ∈ (r.S \ C).erase j, r.msg1 i = some msg ∧ r.e2 i = some e)
    {o o' : GNonce} {z : Hidden} (ho : o.hid = some z) (ho' : o'.hid = some z)
    (op : Option ((Vec 5 Fq × Vec 6 Fq) × Option (Vec 5 ℤ))) (out : Vec 5 Fq × Vec 6 Fq)
    (hout : ∀ share : Fin N → Share L N, ∑ i ∈ r.S \ C, share i = totalOf L a K r.d z - r.corrupt C →
      out = ∑ i ∈ r.S \ C, known2At H L a s key r share (msg, e) i - ∑ i ∈ (r.S \ C).erase j, r.sent2 i)
    (F : Vec 5 Fq × Vec 6 Fq → NData L N → ℝ≥0∞) :
    mean (nDraw H L a s C K key n r o fin tbl) (fun b => mean (padLaw (r.S \ C) (b.p2 (msg, e))) fun p =>
      F (known2At H L a s key r b.share (msg, e) j + p j) { b with p2 := putAt b.p2 (msg, e) p }) =
    mean (nDraw H L a s C K key n (r.sent2At j e out op) o' fin tbl) (F out) := by
  rw [mean_nDraw_sent2 H L a s C K key hm hv, mean_nDraw]
  have e0 : hidLaw o = PMF.pure z := by rw [hidLaw, ho]
  have e1 : hidLaw o' = PMF.pure z := by rw [hidLaw, ho']
  rw [e0, e1, mean_pure, mean_pure]
  refine mean_congr _ fun share hs => ?_
  refine congrArg _ (funext fun gs => congrArg _ (funext fun fr => congrArg _ (funext fun c1 => ?_)))
  rw [hout share (fill_sum hP hs)]
  refine Eq.trans ?_ (mean_send_close (sent := r.sent2) (known := known2At H L a s key r share) hj (dg2_none L he) (msg, e)
    (fun i hi => (dg2_eq_some L r i _).2 (hc i hi)) fun out pads =>
      mean (pi (comp3Law H L a s C K key r share (seedAt H L a s C K n r fin tbl gs fr))) fun c3 =>
        F out ⟨share, pads1Of L C r share c1, pads,
          pads3Of H L a s C K key r share (seedAt H L a s C K n r fin tbl gs fr) c3, seedAt H L a s C K n r fin tbl gs fr⟩)
  rw [comp2Law_eq, pads2Of_eq]
  refine congrArg _ (funext fun c2 => ?_)
  dsimp only
  exact mean_comm _ _ _
end Send

/-! ## The shared step -/

/-- The honest holders' state after a message of round 2. -/
theorem assemble_sent2 {u u' : MidSt L N} {n : ℕ} {r : SimNonce L N} {xs ys : List (NData L N)}
    (hr : u.1.1.nonces[n]? = some r) (hx : xs.length = n) {j : Fin N} (hv : r.v3 j = none) (msg : Bytes) (e : Fin 308 → Fq)
    (out : Vec 5 Fq × Vec 6 Fq) (op : Option ((Vec 5 Fq × Vec 6 Fq) × Option (Vec 5 ℤ)))
    (hn : u'.1.1.nonces = u.1.1.nonces.set n (r.sent2At j e out op)) (hT : u'.1.1.table = u.1.1.table) (b : NData L N)
    (p : Fin N → Vec 5 Fq × Vec 6 Fq) :
    assemble L u' (xs ++ { b with p2 := putAt b.p2 (msg, e) p } :: ys) =
      { assemble L u (xs ++ b :: ys) with
        nonces := (assemble L u (xs ++ b :: ys)).nonces.set n ⟨r.d, r.S, b.share, r.msg1, update r.e2 j (some e), r.v3⟩,
        pads2 := putAt (assemble L u (xs ++ b :: ys)).pads2 (n, msg, e) p } := by
  rw [assemble_set L hr hx hn (fun k _ => by rw [hT]) b]
  congr 1
  · funext k; split
    · rename_i h; rw [← assemble_pads1 L (u := u) (ys := ys) hx b k.2, ← h]
    · rfl
  · funext k
    split
    · rename_i h
      obtain ⟨k1, k2⟩ := k
      obtain rfl : k1 = n := h
      by_cases h' : k2 = (msg, e)
      · subst h'; rw [putAt_self]; exact putAt_self _ _ _
      · rw [putAt_ne (d := (k1, msg, e)) _ (by simp [h']), assemble_pads2 L hx]; exact putAt_ne _ h' _
    · rename_i h; rw [putAt_ne _ fun e => h (by rw [e])]
  · funext k; split
    · rename_i h; rw [← assemble_pads3 L (u := u) (ys := ys) hx b k.2, ← h]
    · rfl
  · funext k; split
    · rename_i h
      rw [assemble_table L hr hx b h, hT,
        seedEntry_congr L (r' := r.sent2At j e out op) (r := r) rfl (sent2At_three L hv e out op)]
      rfl
    · rfl

/-- The honest holders' state does not read what was sent in round 2, nor the opening. -/
theorem assemble_sent2_eq {u u' u'' : MidSt L N} {n : ℕ} {r : SimNonce L N} {xs ys : List (NData L N)}
    (hr : u.1.1.nonces[n]? = some r) (hx : xs.length = n) {j : Fin N} {e : Fin 308 → Fq} {out out' : Vec 5 Fq × Vec 6 Fq}
    {op op' : Option ((Vec 5 Fq × Vec 6 Fq) × Option (Vec 5 ℤ))}
    (hn : u'.1.1.nonces = u.1.1.nonces.set n (r.sent2At j e out op))
    (hn' : u''.1.1.nonces = u.1.1.nonces.set n (r.sent2At j e out' op')) (hT : u'.1.1.table = u.1.1.table)
    (hT' : u''.1.1.table = u.1.1.table) (b : NData L N) :
    assemble L u' (xs ++ b :: ys) = assemble L u'' (xs ++ b :: ys) := by
  rw [assemble_set L hr hx hn (fun k _ => by rw [hT]) b, assemble_set L hr hx hn' (fun k _ => by rw [hT']) b, hT, hT']
  rfl

/-- The message that closes round 2 is the honest parts' sum less what the others sent. -/
theorem close2Out_eq {r : SimNonce L N} (hkey : ∑ i ∈ r.S, weight r.S i • (key i).1 = modq s.1) (j : Fin N) {msg : Bytes}
    (e : Fin 308 → Fq) {t : Online.AttemptRec} {z : Hidden} (hmu : t.mu = muOf H (PK.of a (image a.2 s)) msg)
    (ht : (t.shown, t.sig) = outcome H a s r.d t.mu z) {share : Fin N → Share L N}
    (hs : ∑ i ∈ r.S \ C, share i = totalOf L a K r.d z - r.corrupt C) :
    close2Out H L a s C key r j msg e (revealOut H s t (highOfPacked r.d e)) =
      ∑ i ∈ r.S \ C, known2At H L a s key r share (msg, e) i - ∑ i ∈ (r.S \ C).erase j, r.sent2 i := by
  have h1 : ∑ i ∈ r.S \ C, (share i).1 = z.1 - (r.corrupt C).1 := by rw [← Prod.fst_sum, hs]; rfl
  have h2 : ∑ i ∈ r.S \ C, (share i).2.1 = scaled a.2 z.1 (image a.2 z.2.2) z.2.1 - (r.corrupt C).2.1 := by
    rw [← Prod.fst_sum, ← Prod.snd_sum, hs]; rfl
  have h := round2_sum L a.2 s (chalAt H L a s r msg e) hkey h1 h2
  rw [revealOut_eq H a s ht, close2Out, openAt, hmu]
  exact congrArg (· - ∑ i ∈ (r.S \ C).erase j, r.sent2 i) h.symm

/-- **The shared step at round 2.** -/
theorem stepOK_round2 (hkey : KeysFit L T a s K key) {u : MidSt L N} (hu : MidInv H L T a s C key u) (n : ℕ) (j : Fin N)
    (e : Fin 308 → Fq) : StepOK H expandA L T a s C K key (.inr (.round2 n j e)) u := by
  have hmid : midHostK H expandA L T a s C K key (.inr (.round2 n j e)) u =
    law (viaSim H expandA L T a s C K key (.inr (.round2 n j e)) u) := rfl
  rcases hr : u.1.1.nonces[n]? with _ | r
  · refine stepOK_of_refused H expandA L T a s C K key _ none (hmid.trans (law_round2_none H expandA L T a s C K key n j e u hr))
      fun ds _ => real_round2_none H expandA L T a s C K key n j e ?_
    simp only [assemble, List.getElem?_zipWith, hr]
  have hl : n < u.1.1.nonces.length := (List.getElem?_eq_some_iff.1 hr).1
  have hrec (ds : List (NData L N)) (hds : ds.length = u.1.1.nonces.length) :
      (assemble L u ds).nonces[n]? = some ⟨r.d, r.S, (ds[n]'(by omega)).share, r.msg1, r.e2, r.v3⟩ := by
    have hb : ds[n]? = some (ds[n]'(by omega)) := List.getElem?_eq_getElem (by omega)
    simp only [assemble, List.getElem?_zipWith, hr, hb]
  rcases hm : r.msg1 j with _ | msg
  · exact stepOK_of_refused H expandA L T a s C K key _ none
      (hmid.trans (law_round2_early H expandA L T a s C K key n j e u hr hm))
      fun ds hds => real_round2_early H expandA L T a s C K key n j e (hrec ds hds) hm
  by_cases g : r.e2 j = none
  swap
  · exact stepOK_of_refused H expandA L T a s C K key _ none
      (hmid.trans (law_round2_again H expandA L T a s C K key n j e u hr hm g))
      fun ds hds => real_round2_again H expandA L T a s C K key n j e (hrec ds hds) hm g
  obtain ⟨o, ho, hi⟩ := hu.nonce hr
  have hj : j ∈ r.S \ C := hi.honest hm
  have hv := hi.v3_none g
  have hreal (xs ys : List (NData L N)) (hx : xs.length = n) (F : Option (Vec 5 Fq × Vec 6 Fq) × State L N → ℝ≥0∞)
      (b : NData L N) :
      mean (realHost H expandA L T a s C K key (.inr (.round2 n j e)) (assemble L u (xs ++ b :: ys))) F =
      mean (padLaw (r.S \ C) (b.p2 (msg, e))) fun p => F (some (known2At H L a s key r b.share (msg, e) j + p j),
        assemble L (u.setSim n (r.sent2At j e (known2At H L a s key r b.share (msg, e) j + p j) r.opened))
          (xs ++ { b with p2 := putAt b.p2 (msg, e) p } :: ys)) := by
    rw [real_round2 H expandA L T a s C K key n j e (assemble_nonce L hr hx b) hm g, mean_map, assemble_pads2 L hx]
    refine congrArg _ (funext fun p => ?_)
    rw [assemble_sent2 L (u' := u.setSim n (r.sent2At j e (known2At H L a s key r b.share (msg, e) j + p j) r.opened))
      hr hx hv msg e _ r.opened rfl rfl]
    rfl
  by_cases hc : ∀ i ∈ (r.S \ C).erase j, r.msg1 i = some msg ∧ r.e2 i = some e
  · obtain ⟨t, z, ho', ht, -, hmu, hout, -⟩ := hu.online_of_close2 hr hm g hc
    have hm' := hmid.trans (law_round2_close H expandA L T a s C K key n j e u hr hm g hc ho' ht)
    refine stepOK_of_local H expandA L T a s C K key _ hr (fun ρ => (ρ.2.1.1.nonces[n]?).getD r) (fun ρ hρ => ?_)
      fun xs ys hx F => ?_
    · rw [hm', PMF.support_pure] at hρ
      obtain rfl := Set.mem_singleton_iff.1 hρ
      refine ⟨?_, gAt_set_ne L rfl, fun _ _ => rfl, fun _ _ => rfl⟩
      show _ = u.1.1.nonces.set n (((u.1.1.nonces.set n _)[n]?).getD r)
      rw [getElem?_set_at hr]; rfl
    · rw [hm', mean_pure]
      simp only [hreal xs ys hx F]
      have hg : (gAt L u n).hid = some z := by rw [gAt, ho']; rfl
      refine (mean_nDraw_close2 H L a s C K key hj hm g hv e n (finOf L u n) u.1.1.table hi.nonempty hc hg
        (o' := ⟨r.d, some { t with opened := some (highOfPacked r.d e) }, some z⟩) rfl
        (some (revealOut H s t (highOfPacked r.d e))) (close2Out H L a s C key r j msg e (revealOut H s t (highOfPacked r.d e)))
        (fun share hs => close2Out_eq H L a s C K key (hkey.1 r.S hi.card) j e hmu hout hs)
        fun out b' => F (some out, assemble L (u.setSim n (r.sent2At j e out r.opened)) (xs ++ b' :: ys))).trans ?_
      have e1 : ((afterClose2 H L a s C key u n r j msg e r.d t (some z)).1.1.nonces[n]?).getD r = r.sent2At j e
          (close2Out H L a s C key r j msg e (revealOut H s t (highOfPacked r.d e)))
          (some (revealOut H s t (highOfPacked r.d e))) := by
        show ((u.1.1.nonces.set n _)[n]?).getD r = _
        rw [getElem?_set_at hr]; rfl
      have e2 : gAt L (afterClose2 H L a s C key u n r j msg e r.d t (some z)) n =
          ⟨r.d, some { t with opened := some (highOfPacked r.d e) }, some z⟩ := by
        show ((u.1.2.nonces.set n _)[n]?).getD _ = _
        rw [getElem?_set_at ho']; rfl
      rw [e1, kf, e2]
      refine congrArg _ (funext fun b' => ?_)
      rw [assemble_sent2_eq L hr hx (u' := u.setSim n _) (u'' := afterClose2 H L a s C key u n r j msg e r.d t (some z))
        rfl rfl rfl rfl]
  · have hm' := hmid.trans (law_round2_open H expandA L T a s C K key n j e u hr hm g hc)
    refine stepOK_of_local H expandA L T a s C K key _ hr (fun ρ => (ρ.2.1.1.nonces[n]?).getD r) (fun ρ hρ => ?_)
      fun xs ys hx F => ?_
    · rw [hm', PMF.mem_support_map_iff] at hρ
      obtain ⟨out, -, rfl⟩ := hρ
      refine ⟨?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
      show _ = u.1.1.nonces.set n (((u.1.1.nonces.set n _)[n]?).getD r)
      rw [getElem?_set_at hr]; rfl
    · rw [hm', mean_map]
      simp only [hreal xs ys hx F]
      refine (mean_nDraw_open2 H L a s C K key hj hm g hv e n (finOf L u n) u.1.1.table hc (gAt L u n) r.opened
        fun out b' => F (some out, assemble L (u.setSim n (r.sent2At j e out r.opened)) (xs ++ b' :: ys))).trans ?_
      refine congrArg _ (funext fun out => ?_)
      have e1 : ((u.setSim n (r.sent2At j e out r.opened)).1.1.nonces[n]?).getD r = r.sent2At j e out r.opened := by
        show ((u.1.1.nonces.set n _)[n]?).getD r = _
        rw [getElem?_set_at hr]; rfl
      rw [e1]
      rfl

end Round2
end GyreHelped.Layer
