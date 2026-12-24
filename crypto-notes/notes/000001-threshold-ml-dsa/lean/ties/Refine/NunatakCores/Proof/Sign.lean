import Refine.NunatakCores.Statement.Sign
import Refine.NunatakCores.Proof.Sign.Digests
import Refine.NunatakCores.Proof.Sign.Top
import Refine.NunatakCores.Proof.Sign.Nonce
import Refine.NunatakCores.Proof.Sign.Release
import Refine.NunatakCores.Proof.Profile.Chains
import Refine.NunatakCores.Proof.Values.Lanes
import Refine.NunatakCores.Proof.Keys.Write
/-! # The claims on a signer's messages -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine nunatak_cores Refine.SeedEngine Refine.SeedEngine.Proof
open Refine.SeedEngine.Batch (listed)
open Sign
set_option linter.unusedSectionVars false
variable [X : nunatak_cores.Ext]

theorem digests_holds : Digests := ⟨layer_spec, approval_spec, first_spec, next_spec⟩

section
variable {sh : key.Share} {layer : Slice (Std.Array U8 32#usize)} {L : view.Limits} {t} {st : sign.Step} {out : alloc.vec.Vec U8}
theorem ready (h : FitShare sh) (hl : layer.val.length = sh.group.profile.n.val) (hS : Signs sh.group.profile sh.me.val st.signers.val)
    (hn : st.number.val ≤ sh.group.profile.stages.val + 2) : Ready st sh layer sh.group.profile.n.val :=
  have := h.group.row.block_eq
  ⟨h.group.row.n_le.2, h.me, hl, hS.2.1, by omega, by omega⟩
theorem _root_.Refine.NunatakCores.Row.n_lt {p} (h : Row p) : p.n.val < 2 ^ deg p := by
  have := h.degree.2; have := h.slots_le.1; omega

theorem top_spec (W : Words64) (a : items.Attempt) (h : FitShare sh) (hL : IsLimits L sh.group.profile t)
    (hl : layer.val.length = sh.group.profile.n.val) (hS : Signs sh.group.profile sh.me.val st.signers.val) (ho : out.val.length < 2 ^ 59)
    (ha : FitAttempt sh.group.profile a) (h0 : st.number.val = 0) : sign.Step.top st sh layer L a out
      ⦃ r => bytes r.val = bytes out.val ++ topMessage sh (keyBytes layer.val) st.signers.val (bytes st.d.val) a ⦄ :=
  have row := h.group.row
  top_raw W (ready h hl hS (by omega)) L a out h0 row.n_lt (small_spec row) (fun s hs => slotE_spec s row hs) hL.slots
    (fun s hs => by rw [getElem!_pos L.slots.val s (hL.slots ▸ hs)]; exact (hL.slot s (hL.slots ▸ hs)).2)
    (fun l _ => row.slotOf_lt (.inr rfl) _) ha.w (by omega)

theorem shifted_take {ξ c s a w} {n : ℕ} (h : ξ.length ≤ 256 * n) : shifted ξ c (s.take n) a w = shifted ξ c s a w := by
  refine List.ext_getElem (by simp [shifted_length]) fun i h1 h2 => ?_
  have hi : i < ξ.length := by rwa [shifted_length] at h1
  rw [← getElem!_pos (shifted ξ c (s.take n) a w) i h1, ← getElem!_pos (shifted ξ c s a w) i h2, shifted_get hi, shifted_get hi,
    show (s.take n)[i / 256]! = s[i / 256]! by simp [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt (show i / 256 < n by omega)]]

theorem blockStep_spec (W : Words64) (v : view.View) (x : items.Item) {b} (h : FitShare sh)
    (hl : layer.val.length = sh.group.profile.n.val) (hS : Signs sh.group.profile sh.me.val st.signers.val) (ho : out.val.length < 2 ^ 59)
    (hv : FitView v) (hx : FitItem sh.group.profile sh.me.val x) (hp : x.part.val ≠ 0) (h1 : 1 ≤ st.number.val)
    (h2 : st.number.val ≤ sh.group.profile.stages.val)
    (e : blockMessage sh (keyBytes layer.val) st.signers.val (bytes st.d.val) st.number.val (shown v).c x = some b) :
    sign.Step.block st sh layer L v x out ⦃ r => bytes r.val = bytes out.val ++ b ⦄ := by
  have row := h.group.row
  obtain ⟨b1, ⟨n', b2⟩, -, -, -, b6⟩ := row.block_eq
  have lx : x.points.val.length = 256 * n' := by rw [hx.points.1, if_neg hp, b2]
  have six : sh.group.profile.stages.val * n' = 6 := by rw [b2] at b1; nlinarith
  have fits : (st.number.val - 1) * n' + n' ≤ 6 := by
    rw [← six, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have ls := h.s2.1
  have := row.n_le; have := h.me
  unfold sign.Step.block sign.transform
  step as ⟨n, en⟩
  have en : n.val = n' := by rw [en]; simp [lx]
  step as ⟨i1, e1⟩
  have e2' : i1.val * n.val = (st.number.val - 1) * n' := by rw [e1, en]
  step as ⟨i2, e2⟩
  step as ⟨s, es, _⟩
  have ls' : n.val ≤ s.val.length := by rw [es, List.length_drop]; omega
  step as ⟨s1, es1, _⟩
  have es1 : s1.val = (sh.s2.val.drop ((st.number.val - 1) * n')).take n' := by rw [es1, es, e2, e2', en]; simp [List.slice]
  have l1 : s1.val.length = n' := by rw [es1]; simp; omega
  refine spec_bind (lagrangeQ_spec _ _ (by omega)) fun w hw => spec_bind (Mldsa.ntt_spec v.c hv.c.1) fun ch ⟨rc, ec⟩ => ?_
  refine spec_bind (Pₘ := fun r => IsQ r (-16)) ?_ fun f hf => ?_
  · unfold mldsa.ring.Q
    step as ⟨f, ef⟩
    exact ⟨by rw [ef]; decide, by rw [res, ef]; decide +kernel⟩
  refine spec_bind (shifted_spec _ ch s1 f w (c := Mldsa.rq v.c) (by simpa using hx.points.2) (by simp [lx, l1]) ⟨le_rfl, fun i hi => ?_⟩ rc ec hf hw)
    fun vals hvals => ?_
  · have := h.s2.2.2 ((st.number.val - 1) * n' + i) (by omega)
    rwa [es1, show ((sh.s2.val.drop ((st.number.val - 1) * n')).take n')[i]! = sh.s2.val[(st.number.val - 1) * n' + i]! by
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt (show i < n' by omega)]]
  rw [deref_val, es1, shifted_take lx.le] at hvals
  refine send_residues_spec W (ready h hl hS (by omega)) L vals out hvals (by rw [shifted_length, lx]; omega) (by omega) ?_
  rw [stepName, if_neg (by omega), if_pos h2, ← e, blockMessage, b2, Nat.mul_div_cancel_left _ (by norm_num)]
  rfl

theorem nonce_spec (W : Words64) (v : view.View) (a : items.Attempt) (x : items.Item) {b own} (h : FitShare sh)
    (hl : layer.val.length = sh.group.profile.n.val) (hS : Signs sh.group.profile sh.me.val st.signers.val) (ho : out.val.length < 2 ^ 59)
    (hv : FitView v) (ha : FitAttempt sh.group.profile a) (hx : FitItem sh.group.profile sh.me.val x) (hp : x.part.val = 0)
    (hn : st.number.val = sh.group.profile.stages.val + 1)
    (e : nonceMessage sh (keyBytes layer.val) st.signers.val (bytes st.d.val) (shown v).c a x = some (b, own)) :
    sign.Step.nonce st sh layer L v a x out ⦃ r o => IsPair r own ∧ bytes o.val = bytes out.val ++ b ⦄ := by
  have row := h.group.row
  have := row.n_le; have := h.me
  obtain ⟨b1, e1, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨⟨b2, own'⟩, e2, e⟩ := Option.bind_eq_some_iff.1 e
  cases e
  have ll : (listed st.signers.val).length = T sh.group.profile := (Batch.Proof.listed_length _).trans hS.1
  refine nonce_raw W (ready h hl hS (by omega)) L v a x out row.n_lt (small_spec row) (Batch.Proof.mem_listed.2 ⟨by omega, hS.2.2⟩) hv.c.1
    ⟨by rw [hx.points.1, if_pos hp], hx.points.2⟩ h.s1 h.sigmas (ll ▸ ha.zeta) (ll ▸ ha.bitZeta) ha.shown ho ?_ e2
  rw [hn, stepName, if_neg (by omega), if_neg (by omega), if_pos rfl]
  exact e1

theorem release_spec (W : Words64) (a : items.Attempt) (u : Slice U8) {b} (h : FitShare sh)
    (hl : layer.val.length = sh.group.profile.n.val) (hS : Signs sh.group.profile sh.me.val st.signers.val) (ho : out.val.length < 2 ^ 59)
    (ha : FitAttempt sh.group.profile a) (hu : u.val.length = 1280) (hn : st.number.val = sh.group.profile.stages.val + 2)
    (e : releaseMessage sh (keyBytes layer.val) st.signers.val (bytes st.d.val) a (bytes u.val) = some b) :
    sign.Step.release st sh layer L a u out ⦃ r => bytes r.val = bytes out.val ++ b ⦄ := by
  have row := h.group.row
  have rd := ready h hl hS (st := st) (by omega)
  have nm : stepName sh.group.profile.stages.val st.number.val = "nunatak-cores/release" := by
    rw [hn, stepName, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  obtain ⟨o, eo, ho'⟩ := spec_imp_exists (release_bits_spec W row)
  unfold releaseMessage at e
  dsimp only at e
  cases o with
  | none =>
    have c : releaseBits sh.group.profile = none := ho'.symm
    rw [c] at e
    exact release_q_raw W rd L a u out eo ⟨ha.mask, (ha.joint c).1⟩ hu (ha.joint c).2 (by omega) (by rw [nm, hn]; exact e)
  | some w =>
    have c : releaseBits sh.group.profile = some w.val := ho'.symm
    have := row.release.1 _ c
    rw [c] at e
    cases e
    refine spec_mono (release_bits_raw W rd L a u out w eo (by omega) (by omega) ha.mask hu (by omega)) fun r hr => ?_
    rw [hr, nm, hn]; rfl
end

theorem sends_holds : Sends := fun W _ _ _ _ _ _ h hL hl hS ho =>
  ⟨fun a ha h0 => top_spec W a h hL hl hS ho ha h0, fun v x _ hv hx hp h1 h2 e => blockStep_spec W v x h hl hS ho hv hx hp h1 h2 e,
    fun v a x _ _ hv ha hx hp hn e => nonce_spec W v a x h hl hS ho hv ha hx hp hn e,
    fun a u _ ha hu hn e => release_spec W a u h hl hS ho ha hu hn e⟩

theorem others_length {p} {P : Pads} (hn : p.n.val ≤ 31) (h : Signs p P.j P.S) : P.others.length = p.f.val := by
  have hj : P.j < 32 := by
    by_contra c
    have := h.2.2
    rw [Nat.testBit_lt_two_pow (h.2.1.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at this
    exact absurd this (by simp)
  have m : P.j ∈ listed P.S := Batch.Proof.mem_listed.2 ⟨hj, h.2.2⟩
  have e : P.others = (listed P.S).erase P.j := by
    rw [Pads.others, (Batch.Proof.listed_nodup _).erase_eq_filter]; exact List.filter_congr fun x _ => by by_cases c : x = P.j <;> simp [c]
  rw [e, List.length_erase_of_mem m, Batch.Proof.listed_length, h.1, T]; rfl
theorem fold_values {P : Pads} {s i w} : ∀ (L : List ℕ) (x : List ℤ), (L.foldl (fun x l => List.zipWith (fun (v : ℤ) (p : ℕ) => v + P.sign l * p) x
    (split w x.length (number (Mldsa.read (P.tape s i l) 0 (x.length * w / 8))))) x).length = x.length
  | [], _ => rfl
  | l :: L, x => by rw [List.foldl_cons, fold_values L]; simp [split]
theorem lengths_holds : Lengths := by
  intro sh keys S d p row hS
  obtain ⟨b1, ⟨n', b2⟩, -, -, b5, -⟩ := row.block_eq
  refine ⟨fun a => ?_, fun i c x hx hp h1 h2 b e => ?_, fun c a x hx hp b e => ?_, fun a u ha hu b e => ?_⟩
  · simp [topMessage, Pads.bits, sentBytes, replyBytes]
  · rw [residues_length e, shifted_length, hx.points.1, if_neg hp, sentBytes, if_pos h2, replyBytes, if_neg (by omega), if_pos h2, b2]
    omega
  · obtain ⟨b1, e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨⟨b2, own⟩, e2, e⟩ := Option.bind_eq_some_iff.1 e
    cases e
    obtain ⟨sent, es, e2⟩ := Option.bind_eq_some_iff.1 e2
    obtain ⟨mine, -, e2⟩ := Option.bind_eq_some_iff.1 e2
    cases e2
    obtain ⟨-, rfl⟩ := mapM_some _ (0, 0) es
    rw [List.length_append, residues_length e1, shifted_length, hx.points.1, if_pos hp,
      Batch.length_flatMap (n := 64) (fun x => by rw [List.length_append, fBytes_length, kBytes_length]), List.length_map,
      others_length (P := padsOf sh keys S d) row.n_le.2 hS, sentBytes, if_neg (by omega), if_pos rfl]
  · have lr : (released a u).length = 1280 := by simp [released, ha.mask, hu]
    rw [sentBytes, if_neg (by omega), if_neg (by omega)]
    unfold releaseMessage at e
    dsimp only at e
    cases c : releaseBits p with
    | none =>
      rw [c] at e
      rw [residues_length e, List.length_zipWith, lr, (ha.joint c).2.1]; rfl
    | some w =>
      rw [c] at e
      cases e
      rw [Pads.values, pack, le_length, List.length_map, fold_values, lr, Option.getD_some]; omega

theorem check_spec (W : Words64) {sh : key.Share} {L t} (v : view.View) (own sums : fq.F × k.K) {x y} (h : FitShare sh)
    (hL : IsLimits L sh.group.profile t) (hv : FitView v) (hx : IsPair own x) (hy : IsPair sums y) :
    sign.check sh L v own sums ⦃ r => (r = true ↔ Check sh (shown v) x y) ⦄ := by
  have row := h.group.row
  have := row.slots_le; have := row.f_le; have := row.block_eq
  refine spec_mono (check_raw W sh L v own sums (places := inSlot sh.group.profile (block sh.group.profile)) (slotF := slotF)
    (fun a b s ha hb hs => slot_spec a b s ha hb hs) (block_spec row) row.block_eq.1 (by omega) hL.slots (fun s hs => ?_) hv.psi hv.low
    (by have := hv.top; omega) h.tag h.bitTag hx.1.1 hy.1.1) fun r hr => ?_
  · have hs' : s < L.slots.val.length := hL.slots ▸ hs
    have e := (hL.slot s hs').1
    have sp := row.spread_runs (.inr rfl) hs
    have short : (inSlot sh.group.profile (block sh.group.profile) s).length ≤ block sh.group.profile :=
      (List.length_filter_le ..).trans (by simp)
    rw [getElem!_pos L.slots.val s hs', ← sp, ← e]
    rw [← sp, ← e] at short
    refine ⟨count_spec W _ (by omega), short, fun part all i j h1 h2 h3 h4 h5 => ?_⟩
    refine spec_mono (gather_bits_spec W part.val.length all.val.length part i all j 1#usize _ (by simp) (by simp) (by simp) (by simpa using h1)
      (by simpa using h2) h3 (fun z hz => by have := row.within (.inr rfl) hs z (e ▸ hz); omega) fun c hc m hm => ?_) fun r hr => ⟨hr.1, fun m hm => ?_⟩
    · obtain rfl : c = 0 := by simpa using hc
      simpa [plane] using h5 m hm
    · simpa [plane] using hr.2 0 (by simp) m hm
  · rw [hr, Check, hx.1.2, hx.2, hy.1.2, hy.2]; rfl
theorem checks_holds : Checks := fun W _ _ _ v own sums _ _ h hL hv hx hy => check_spec W v own sums h hL hv hx hy

end Refine.NunatakCores.Proof
