import Gyre.Async.Proof.Keys.Chance
import Gyre.Async.Quantum.Proof.Hashed.DoomChain
import Gyre.Async.Quantum.Proof.Hashed.DoomLaterTook
import Gyre.Async.Quantum.Proof.Hashed.DoomSteps
import Gyre.Async.Quantum.Proof.Hashed.DoomTwinBad
import Gyre.Async.Quantum.Proof.Hashed.Local
import Gyre.Async.Quantum.Proof.Hashed.Opens
open Gyre.Async.Coupling.Luck Gyre.Async.Game Common
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 600
noncomputable section
namespace Gyre.Async.Hashed.Doom
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Gyre.Async.Luck Gyre.Async.Hiding Classical
open Gyre.Async.Coupling.Luck
open Gyre.Async.Base.Luck (callM noChk topK preK rnds preM roundsM isM)
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L] {S : Scene L}

namespace After
theorem mem_D {y} (hy : y ∈ (S.at' S.l.length).2) : (y, S.h y) ∈ S.D :=
  (@List.mem_toFinset _ (_) _ _).2 (List.mem_map.2 ⟨y, hy, rfl⟩)
theorem cN_eq (d : S.p.Dims) : cx (S.env d) S.H S.τN = S.cN := rfl
theorem fit (h : S.Ok) : (S.env h.ok.dims).Fit := ⟨h.ok, h.binds⟩
theorem badOn_env (d : S.p.Dims) : badOn (S.env d) = badOn (S.base d).U := rfl
theorem badM_env : badM S.q = badM S.p := rfl
theorem noMul_later (p : Game.Setup L) (c τ υ) : noMul p c τ = withLater (proved₃ p τ υ c) (noMul p c τ) := by
  rw [proved_set]
  generalize noMul p c τ = N
  rfl
theorem check_len {E : EnvU L} {H τ s st j dg hs ts v} (hl : (cx E H τ).LuckyCheck s st j ⟨some dg, hs, ts, v⟩) :
    v.length = 2 * mK E s (Chk.η (noChk (cx E H τ)) s dg) st + 2 := by
  by_contra hv
  obtain ⟨dg', vals, e, -, -, -, -, hmeet, -⟩ := hl
  cases e
  simp only [Ctx.endsOn, if_true, Ctx.chkEnds] at hmeet
  have hv' : ¬ v.length = 2 * mK E s ((cx E H τ).shape .none s 1 dg.deal) st + 2 := hv
  rw [shapeOn_one, endsMeet_range, cx_chkForms, cx_chkForms, cx_chkForms] at hmeet
  simp [Form.ev, hv'] at hmeet
theorem proof_len {p : Game.Setup L} {τ υ c s st j k ds pf xs} (hl : (proved₃ p τ υ c).LuckyVec s st j k ds pf xs) :
    pf.masked.length = 2 * mM p s ((proved₃ p τ υ c).shapes .none s ds) st + 2 ∧ ds ≠ [] ∧ ds.length ≤ 3 := by
  obtain ⟨vals, -, hr, hmeet, -⟩ := hl
  have h3 : ((proved₃ p τ υ c).shapes .none s ds).length = _ := of_decide_eq_true hr
  rw [Ctx.shapes, List.length_map, List.length_zipIdx] at h3
  refine ⟨by_contra fun hv => ?_, fun e => ?_, ?_⟩
  · simp only [Ctx.endsOn, Ctx.endVals, show (2 : ℕ) ≠ 1 by decide, if_false] at hmeet
    rw [endsMeet_range, proved_mulForms, if_neg hv] at hmeet
    simp [Form.ev] at hmeet
  · subst e
    split_ifs at h3
  · split_ifs at h3 <;> omega
attribute [local irreducible] cx Scene.cN Base.at' Scene.τN Scene.υN Scene.N Base.c badOn badM
variable (gr : Grounded L) (he : Held L) (h : S.Ok) (fine : DealsFine S)
include gr he h fine
theorem sums {dg} (ht : (S.N S.last).Had (.tookSums dg)) (hl : S.cN.LuckySums dg) :
    ∃ x, (x, S.h x) ∈ S.D ∧ (S.base h.ok.dims).BadG S.D x (S.h x).2 := by
  obtain ⟨hI, -, -, -, -, -, gK, -, -, -, fS, -⟩ := gr S h
  obtain ⟨dg', ht', rfl⟩ := fS dg ht
  have b := last_G (fit h) hI ht (cN_eq h.ok.dims ▸ hl)
  obtain ⟨ho, tw⟩ := he S h fine dg'.sid [dg'.deal] 0 (by simp) (fun b X e => by
    rcases b with _ | b
    · cases e
      exact Took.on_held hI.good hI.run (Took.need _ hI.reach _ ht)
    · cases e) (Own.took_joined _ hI.reach _ ht (.inl ⟨_, rfl⟩) rfl)
  refine ⟨_, mem_D ((S.met h.ok _).sums dg' ht'), dg', rfl, ho, b.1, ?_⟩
  have b2 := b.2
  rw [gK, cN_eq] at b2
  have e : thetaIn (degree dg'.sid.committee) 28 (inField sidOf (calls S.h S.τ) (.kings dg')) =
      thetaIn _ 28 (S.h (.kings dg')).2 := congrArg (Luck.thetaOf 28) (down_drop _)
  exact e ▸ Twin.sums (dg := ((S.base h.ok.dims).O S.D).dg dg') (tw.left (d := noChk S.cN) rfl) b2
theorem check {s st j pf} (ht : (S.N S.last).Had (.tookCheck s st j pf)) (hl : S.cN.LuckyCheck s st j pf) :
    ∃ x, (x, S.h x) ∈ S.D ∧ (S.base h.ok.dims).BadK S.D x (S.h x).2 := by
  obtain ⟨hI, -, -, -, -, -, gK, gC, -, -, -, fC, -⟩ := gr S h
  obtain ⟨⟨o, hs, ts, v⟩, ht', rfl⟩ := fC s st j pf ht
  let O := (S.base h.ok.dims).O S.D
  obtain ⟨dg, rfl, rfl⟩ : ∃ dg, o = some dg ∧ dg.sid = s := by
    obtain ⟨dg, -, e, e', -⟩ := hl
    obtain ⟨d, rfl, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨d, rfl, e'⟩
  rw [← cN_eq h.ok.dims] at hl
  have hj := Own.took_joined (s := dg.sid) _ hI.reach _ ht (.inr ⟨_, _, _, rfl⟩) rfl
  have hv := check_len (dg := O.dg dg) (hs := hs) (ts := ts) (v := v) hl
  have hm : mK (S.env h.ok.dims) dg.sid (Chk.η (noChk (cx (S.env h.ok.dims) S.H S.τN)) dg.sid (O.dg dg)) st ≤ 28 :=
    lg_le (len_le (fit h) hI hj _ _)
  obtain ⟨z, hz, hb⟩ := last_K (fit h) hI ht hl
  rw [cN_eq] at hv hm
  generalize em : mK (S.env h.ok.dims) dg.sid (Chk.η (noChk S.cN) dg.sid (O.dg dg)) st = m at hv hm
  obtain ⟨n, h1, h2, rfl⟩ : ∃ n, 1 ≤ n ∧ n ≤ m + 1 ∧
      z = .check dg.sid st j (decide (m < n)) ⟨some (O.dg dg), [], ts, v.take (2 * n)⟩ := by
    change z ∈ preK (topK (dg.sid, st, j, some (O.dg dg), ts, v)) ++ [topK (dg.sid, st, j, some (O.dg dg), ts, v)] at hz
    rw [show topK (dg.sid, st, j, some (O.dg dg), ts, v) = .check dg.sid st j true ⟨some (O.dg dg), [], ts, v⟩ from
      if_pos (by show v.length ≤ 58; omega)] at hz
    rcases List.mem_append.1 hz with hz | hz
    · obtain ⟨b, hr, rfl⟩ := List.mem_map.1 hz
      have : b < (v.length - 1) / 2 := List.mem_range.1 hr
      exact ⟨b + 1, by omega, by omega, by rw [decide_eq_false (by omega)]; rfl⟩
    · exact ⟨m + 1, by omega, le_rfl, by rw [decide_eq_true m.lt_succ_self, List.take_of_length_le (by omega)]; exact List.mem_singleton.1 hz⟩
  have pts := (S.met h.ok _).check _ _ _ _ (.inr ht')
  simp only [ptsK, Option.elim, List.forall_mem_cons, List.take_of_length_le (show v.length ≤ 58 by omega)] at pts
  obtain ⟨ws, es, x, k1, k2, k3, k4, k5, k6, k7, -⟩ := Chain.link (D := S.D) n v .zero (mem_D pts.2.1)
    (fun y hy => mem_D (pts.2.2 y hy)) (by omega)
  obtain ⟨d, e, on⟩ := Took.need _ hI.reach _ ht
  cases e
  obtain ⟨ho, tw⟩ := he S h fine dg.sid [dg.deal] (fun u => algebraMap L _ (digestWeight 28
    (Luck.thetaOf 28 (drop (degree dg.sid.committee) (S.h (.kings dg)).2)) u)) (by simp) (fun b X e => by
      rcases b with _ | b
      · cases e
        exact Took.on_held hI.good hI.run on
      · cases e) hj
  have tw' := tw.left (d := noChk S.cN) rfl
  have val (b w) : S.τN (.check dg.sid st j b ⟨some (O.dg dg), [], ts, w⟩) = drop (degree dg.sid.committee)
      (link S.h (S.h (.check dg.sid st j dg.deal (S.h (.kings dg)).1 ts)) 1 w).2 := gC dg.sid st j b ⟨some dg, [], ts, w⟩
  refine ⟨x, k2, dg.sid, st, j, dg, S.h (.kings dg), ts, ws, es, k1, mem_D pts.1, k4, fun e => by rw [e, List.length_nil] at k3; omega,
    by omega, ho, ?_⟩
  rw [badK, cN_eq, val, badOn_env] at hb
  intro c dg'
  have eη : Chk.η c dg.sid dg' = Chk.η (noChk S.cN) dg.sid (O.dg dg) := tw'.shape
  rw [eη, show mK (S.base h.ok.dims).U dg.sid _ st = m from em, k3, k5, k6]
  refine badOn_twin (dg := O.dg dg) (dg' := dg') tw' ?_ (fun b hb => ?_) hb
  · refine funext fun u => Eq.trans ?_ (((congrArg (fun c => c.digestW (O.dg dg) u) (cN_eq h.ok.dims)).symm.trans
      (cx_digestW ..)).trans (by rw [gK])).symm
    unfold c Base.at'
    rfl
  · rw [List.length_take] at hb
    rw [val, List.take_take, min_eq_left (by omega)]
    exact (congrArg (ans dg.sid es) (show _ = b + 1 by simp only [List.length_take]; omega)).trans (ans_of (k7 (b + 1) (by omega)))
theorem vec {s st j k ds pf xs} (ht : (S.N S.last).Had (.took s st j k ds pf xs)) (hc : S.cN.honest s j = false)
    (hl : S.cN.LuckyVec s st j k ds pf xs) : ∃ x, (x, S.h x) ∈ S.D ∧ (S.base h.ok.dims).BadM S.D x (S.h x).2 := by
  obtain ⟨hI, -, -, hυ, -, -, -, -, gM, -, -, -, fT⟩ := gr S h
  obtain ⟨ds', ⟨o, hs, ts, v⟩, ht', rfl, rfl⟩ := fT s st j k ds pf xs ht
  let O := (S.base h.ok.dims).O S.D
  obtain ⟨hk, hj⟩ := took_member hI.reach ht
  obtain ⟨hR, hr⟩ := hI.sizes s hj
  have hm := (Basic.openOk_spec (Ctx.always_joinedOk _ hI.good _ hI.run s hj).2.2.1).2.2.2
  have hp : ¬ S.p.pair s j j := fun hp => by
    unfold Scene.cN at hc
    exact absurd (hp j List.mem_cons_self) (Bool.eq_false_iff.1 hc)
  have ec : S.cN = proved₃ S.q S.τN S.υN (Coupling.Luck.bare (S.env h.ok.dims) S.H S.τN) := (cN_eq h.ok.dims).symm.trans (cx_bare ..)
  rw [ec] at hl
  obtain ⟨hv, hne, h3⟩ := proof_len hl
  obtain ⟨h58, z, hz, hb⟩ := last_M (p := S.q) (e := S.p.eps) (u := S.u) (H := S.H) rfl hk hR hυ ⟨(Nat.mul_le_mul_right _
    ((Nat.mul_le_mul_left 28 (hm.trans (Nat.le_self_pow two_ne_zero _))).trans (Nat.le_mul_of_pos_right _ (Luck.choose_one ..)))).trans hr, hI.low hj⟩ hp hl
  obtain ⟨pub, hu, e⟩ := Took.need _ hI.reach _ ht
  obtain ⟨ho, tw⟩ := he S h fine s ds' 0 (by simpa using h3) (fun b X e' => (Took.used_held hI.good hI.run hu).2 b _
    (by rw [e, List.getElem?_map, e']; rfl)) hj
  have tw' := tw.left (d := noMul S.q (Coupling.Luck.bare (S.env h.ok.dims) S.H S.τN) S.τN) (by rw [ec]; exact noMul_later ..)
  rw [← ec, ← tw.shapes] at hv
  rw [badM_env] at hb
  have pts := ((S.met h.ok _).took _ _ _ _ _ _ _ ht').1
  change v.length ≤ 58 at h58
  change v.length = 2 * mM S.p s _ st + 2 at hv
  simp only [ptsM, List.forall_mem_cons, List.take_of_length_le h58] at pts
  have val (n ts w) : S.υN (callM s (ds'.map O.sts) st j (O.hashes s st j hs) ts w n) = drop (degree s.committee)
      (muls S.h ⟨s, ds', st, j, n, ⟨none, hs, ts, w⟩⟩) := gM s ds' st j n ⟨none, hs, ts, w⟩ hp
  change z ∈ preM (callM s (ds'.map O.sts) st j (O.hashes s st j hs) ts v 3) ++ [callM s (ds'.map O.sts) st j (O.hashes s st j hs) ts v 3] at hz
  generalize em : mM S.p s _ st = m at hv
  obtain rfl | ⟨n, hn, rfl⟩ : z = callM s (ds'.map O.sts) st j (O.hashes s st j hs) [] [] 0 ∨ ∃ n ≤ m + 1,
      z = callM s (ds'.map O.sts) st j (O.hashes s st j hs) ts (v.take (2 * n)) (if n = 0 then 1 else if n ≤ m then 2 else 3) := by
    simp only [preM, roundsM, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, if_false, List.cons_append, List.mem_cons,
      List.mem_append, List.mem_map, List.mem_range, List.not_mem_nil, or_false] at hz
    rcases hz with hz | hz | ⟨b, hb, rfl⟩ | hz
    · exact .inl hz
    · exact .inr ⟨0, by omega, hz⟩
    · exact .inr ⟨b + 1, by omega, by rw [if_neg (by omega), if_pos (by omega)]; rfl⟩
    · exact .inr ⟨m + 1, le_rfl, by rw [if_neg (by omega), if_neg (by omega), List.take_of_length_le (by omega)]; exact hz⟩
  · rw [val] at hb
    obtain ⟨i, hi, y, e1, e2, e3⟩ := badM_zero (υ' := tabM s []) tw' hne hb
    have i1 := Dealing.members_bounds hi
    have one {n e} (k : (List.replicate (i - 1) (([], 0) : List (V L) × ℕ) ++ [y])[n]? = some e) (ne : e.1 ≠ []) :
        n = i - 1 ∧ e = y := by
      rcases lt_trichotomy n (i - 1) with l | rfl | l
      · rw [List.getElem?_append_left (by simpa using l), List.getElem?_replicate, if_pos l] at k
        cases k
        exact absurd rfl ne
      · exact ⟨rfl, by simpa using k.symm⟩
      · rw [List.getElem?_eq_none (by simp; omega)] at k
        cases k
    refine ⟨_, mem_D pts.1, s, ds', st, j, hs, _, [], [], .zero, by simp, by simp, ho, fun n e k ne => ?_,
      fun n n' e e' k k' a a' => (one k a).1.trans (one k' a').1.symm, fun k => absurd rfl k, e3⟩
    obtain ⟨rfl, rfl⟩ := one k ne
    rw [Opn.hashes, List.getElem?_mapIdx] at e1
    obtain ⟨⟨ys, d⟩, e0, e1⟩ := Option.map_eq_some_iff.1 e1
    change openVec S.D s st j (i - 1 + 1) (ys, d) = e at e1
    by_cases hy : ys = []
    · subst hy
      rcases Opening.openVec_cases (D := S.D) (s := s) (st := st) (j := j) (k := i - 1 + 1) d with a | ⟨e', f, -, a⟩
      · exact absurd (congrArg Prod.fst (e1.symm.trans a)) ne
      · obtain rfl := e1.symm.trans a
        obtain ⟨y, hy, rfl⟩ := Opening.find_mem f
        exact .inr ⟨by have := ho.1; omega, y, e0, hy⟩
    · unfold openVec at e1
      rw [if_neg hy] at e1
      split_ifs at e1
      · exact absurd (congrArg Prod.fst e1.symm) ne
      · exact .inl (e1 ▸ e0)
  · obtain ⟨ws, es, x, k1, k2, k3, k4, k5, k6, k7, -⟩ := Chain.link (D := S.D) n v (Chain.zero.step ts (mem_D pts.1))
      (mem_D pts.2.1) (fun y hy => mem_D (pts.2.2 y hy)) (by omega)
    have n0 : (if n = 0 then 1 else if n ≤ m then 2 else 3) ≠ 0 := by split_ifs <;> decide
    rw [val, muls, if_neg n0] at hb
    refine ⟨x, k2, s, ds', st, j, hs, [], ts :: ws, _, k1, k4, by simp; omega, ho, by simp, by simp, fun _ => rfl, ?_⟩
    intro c ds₁ m'
    rw [show m' = m from em, List.headD_cons, List.tail_cons, k5, k6, List.length_cons, k3,
      show (if n + 1 ≤ 1 then n + 1 else if n + 1 ≤ m + 1 then 2 else 3) = if n = 0 then 1 else if n ≤ m then 2 else 3 by
        split_ifs <;> omega]
    refine badM_twin (hs := O.hashes s st j hs) tw' hne n0 ?_ (fun n1 => ?_) (fun b hb => ?_) hb
    · rw [val]
      exact ans_of (i := 0) rfl
    · rw [val]
      exact ans_of (i := 1) (k7 0 (by by_contra; exact n1 (if_pos (by omega))))
    · rw [List.length_take] at hb
      rw [val, List.take_take, min_eq_left (by omega)]
      refine (congrArg (ans s _) (show _ = b + 1 + 1 by simp only [List.length_take]; rw [if_neg (by omega)]; omega)).trans ?_
      exact ans_of (k7 (b + 1) (by omega))
end After
theorem later (gr : Grounded L) (he : Held L) : Later L := fun _ h fine =>
  ⟨fun _ => After.sums gr he h fine, fun _ _ _ _ => After.check gr he h fine, fun _ _ _ _ _ _ _ => After.vec gr he h fine⟩
end Gyre.Async.Hashed.Doom
