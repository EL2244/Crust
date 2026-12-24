import Gyre.Async.Proof.Fallback.MapTabHead
import Gyre.Async.Proof.Keys.GoodAll
import Gyre.Async.Proof.Keys.MapDef
import Gyre.Async.Proof.Keys.MapStepSub
import Gyre.Async.Proof.Lemmas.Chi
import Gyre.Async.Proof.Signing.MapTabBase
open Gyre.Async.Fallback Gyre.Async.Game Common
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Whole Gyre.Async.Luck.Deal Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L]

section Proved
variable (p : Game.Setup L) (u : Public) (τ : Place (V L) → V L) (υ : MulCall (V L) → V L) (π : PadName L → V L)
  (circ : Circ Fq (V L) ℕ) (strm : Sd L → ℕ → ℕ → ℕ → V L → Use → V L) (c : Ctx Fq (V L) ℕ) (s : Sd L) (i : ℕ)
  (prev : List Shape) (N : List ℕ) (ro : List (List (Leaf ℕ (V L))))
def xForm (t : ℕ) : AForm Fq (V L) Val :=
  dealW (boxOf p τ υ c.circ) s i prev N ro t • (tripleAt (coordClaims c (inAll Fq L) s i prev) t).1
theorem params_masked (hp : s.proves prev = true) : (p.params u τ υ π circ strm).masked s i prev N ro =
    chainMasked (rounds s prev) (dealChain τ s i prev N ro).rnd
      (xForm p τ υ (p.encrypted u τ υ π strm circ) s i prev N ro) (yForm (p.encrypted u τ υ π strm circ) s i prev) .mask :=
  if_pos hp
theorem params_forms (hp : s.proves prev = true) {ms : List (V L)} (h : ms.length = 2 * rounds s prev + 2) : ∃ S0, ∀ e,
    (p.params u τ υ π circ strm).forms s i prev N ro ms e = chainForm (half (p.encrypted u τ υ π strm circ)) (rounds s prev)
      (dealChain τ s i prev N ro).rnd (dealChain τ s i prev N ro).zeta
      (xForm p τ υ (p.encrypted u τ υ π strm circ) s i prev N ro) (yForm (p.encrypted u τ υ π strm circ) s i prev) S0 .mask ms e :=
  ⟨_, fun e => (if_pos (by rw [masks, if_pos hp]; omega)).trans (congrFun (congrFun (if_pos hp) ms) e)⟩
theorem params_none (hp : ¬ s.proves prev = true) : (∀ x, (p.params u τ υ π circ strm).masked s i prev N ro x = []) ∧
    ∀ ms e, ((p.params u τ υ π circ strm).forms s i prev N ro ms e).lin = 0 := by
  refine ⟨fun x => congrFun (if_neg hp) x, fun ms e => ?_⟩
  by_cases h : ms.length = masks s prev - 2
  · refine (congrArg Form.lin (if_pos h)).trans ?_
    simp only [Ctx.withBoxPOn, dealForms, if_neg hp]
  · exact congrArg Form.lin (if_neg h)
theorem forms_congr {x y : Val → V L} (ho : prev = [] → ∀ k < s.chunks, x (.opn k) = y (.opn k)) (t : ℕ) :
    evL x (xForm p τ υ c s i prev N ro t) = evL y (xForm p τ υ c s i prev N ro t) ∧
      evL x (yForm c s i prev t) = evL y (yForm c s i prev t) := by
  simp only [xForm, yForm, map_smul]
  rcases Fallback.coord_cases c s i prev t with ⟨h1, h2⟩ | ⟨hp, k, hk, q, h⟩
  · simp [h1, h2]
  · rw [(h x).1, (h x).2, (h y).1, (h y).2, ho hp k hk]
    exact ⟨rfl, rfl⟩
theorem forms_inE (hτ : Lies sidOf τ) {x : Val → V L}
    (ho : prev = [] → ∀ k < s.chunks, ∀ q, (diag (x (.opn k) q) : V L) ∈ inE L (degree s.committee)) (t : ℕ) :
    evL x (xForm p τ υ c s i prev N ro t) ∈ inE L (degree s.committee) ∧
      evL x (yForm c s i prev t) ∈ inE L (degree s.committee) := by
  have hw : dealW (boxOf p τ υ c.circ) s i prev N ro t ∈ inE L (degree s.committee) := by
    unfold dealW bitProd
    refine prod_mem fun b _ => ?_
    split_ifs
    exacts [diag_inE (hτ.nth_mem (.deal s i 0 ⟨prev, N, ro.take s.n, [], []⟩) b), one_mem _]
  simp only [xForm, yForm, map_smul, smul_eq_mul]
  rcases Fallback.coord_cases c s i prev t with ⟨h1, h2⟩ | ⟨hp, k, hk, q, h⟩
  · simp [h1, h2]
  · rw [(h x).1, (h x).2, map_sub, map_one]
    exact ⟨mul_mem hw (ho hp k hk q), sub_mem (ho hp k hk q) (one_mem _)⟩
end Proved

theorem diag_bit (S : Subalgebra Fq (V L)) {y : L} (h : y * y = y) : (diag y : V L) ∈ S := by
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 h with rfl | rfl
  · rw [diag, map_zero]; exact zero_mem _
  · rw [diag, map_one]; exact one_mem _
def KeptIn (S : Subalgebra Fq (V L)) (c : Ctx Fq (V L) ℕ) (s : Sid ℕ (V L)) (i : ℕ) (H : Header ℕ (V L)) (d : Val → V L) : Prop :=
  c.masked s i H.prev H.N H.roots (c.truePt s 0 i H) = H.masked ∧
    (∀ e < 2, (c.forms s i H.prev H.N H.roots H.masked e).ev (c.truePt s 0 i H) = (H.shown.getD e []).headD 0) ∧
    ∃ δ : ℕ → V L, (∀ n, δ n ∈ S) ∧ ∀ y d' : Val → V L,
      (∀ v ∈ c.layout s H.prev, (∀ n, v ≠ .mask n) → y v = c.truePt s 0 i H v) →
      c.masked s i H.prev H.N H.roots y = H.masked →
      (∀ e < 2, (c.forms s i H.prev H.N H.roots H.masked e).ev y = (H.shown.getD e []).headD 0) →
      (∀ v, (∀ n, v ≠ .mask n) → d' v = d v) → (∀ n < c.nmask s H.prev, d' (.mask n) = δ n) →
      c.masked s i H.prev H.N H.roots (y + d') = H.masked ∧
        ∀ e < 2, (c.forms s i H.prev H.N H.roots H.masked e).lin d' = 0
theorem keptIn_of (S : Subalgebra Fq (V L)) {s : Sd L} {i : ℕ} {H : Header ℕ (V L)} {ks sh} {c : Ctx Fq (V L) ℕ} (hG : c.Good) (hw : Dealing.HonestWith c s i H ks sh)
    {m : ℕ} {h : V L} {cl : Calls (V L)} {xw yw : ℕ → AForm Fq (V L) Val} (hm : c.nmask s H.prev = 2 * m + 4)
    (hM : c.masked s i H.prev H.N H.roots = chainMasked m cl.rnd xw yw .mask)
    (hF : ∀ ms : List (V L), ms.length = 2 * m + 2 → ∃ S0, ∀ e,
      c.forms s i H.prev H.N H.roots ms e = chainForm h m cl.rnd cl.zeta xw yw S0 .mask ms e)
    (hc : ∀ v, cl.rnd v ∈ S ∧ cl.zeta v ∈ S ∧ IsUnit (1 - cl.zeta v) ∧ Ring.inverse (1 - cl.zeta v) ∈ S)
    (hcong : ∀ x y : Val → V L, (H.prev = [] → ∀ k < s.chunks, x (.opn k) = y (.opn k)) →
      ∀ t, evL x (xw t) = evL y (xw t) ∧ evL x (yw t) = evL y (yw t))
    (hcon : ∀ x : Val → V L, (H.prev = [] → ∀ k < s.chunks, ∀ q, (diag (x (.opn k) q) : V L) ∈ S) → ∀ t,
      evL x (xw t) ∈ S ∧ evL x (yw t) ∈ S)
    (hs : ∀ b l key v, v.free = true → c.strm s b i l key (.point v) ∈ S) (d : Val → V L)
    (ho : ∀ k q, (diag (d (.opn k) q) : V L) ∈ S) : KeptIn S c s i H d := by
  obtain ⟨e1, hsh⟩ := mkHeader_parts c hw.hd
  have h0 : (fun v => c.dealPt s i H.prev H.N ks sh v 0) = c.dealTot s i H.prev H.N ks sh :=
    funext fun v => Dealing.dealPt_zero hw.ros hw.hN v
  have hfree : ∀ v, v.free = true → c.dealTot s i H.prev H.N ks sh v ∈ S := fun v hv => by
    have : c.dealTot s i H.prev H.N ks sh v = c.freePt s i H.prev H.N ks v 0 := by
      cases v <;> first | rfl | simp [Val.free] at hv
    rw [this]
    exact list_sum_mem fun _ hy => by
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 hy
      exact Subalgebra.smul_mem _ (hs _ l _ v hv) _
  have hxz : ∀ v ∈ c.layout s H.prev, c.truePt s 0 i H v = c.dealTot s i H.prev H.N ks sh v := fun v hv => by
    have := hw.truePt hG (v := v) hv 0
    rwa [Dealing.dealPt_zero hw.ros hw.hN] at this
  have e2 : ∀ e < 2, (c.forms s i H.prev H.N H.roots H.masked e).ev (c.dealTot s i H.prev H.N ks sh) =
      (H.shown.getD e []).headD 0 := fun e he => by
    rw [hsh e (by omega), ← h0, Dealing.headD_range_map]
  have hz : ∀ k < s.chunks, ∀ q, (diag (c.dealTot s i H.prev H.N ks sh (.opn k) q) : V L) ∈ S := fun k hk q =>
    diag_bit S (congrFun (hw.hshare k hk).1 q)
  unfold KeptIn
  generalize c.dealTot s i H.prev H.N ks sh = z at *
  generalize c.truePt s 0 i H = x at *
  have inO : H.prev = [] → ∀ k < s.chunks, Val.opn k ∈ c.layout s H.prev := fun hp k hk => by simp [Ctx.layout, hp, hk]
  have inM : ∀ n < 2 * m + 4, Val.mask n ∈ c.layout s H.prev := fun n hn => by
    simp [Ctx.layout, hm, hn.le]
  have hlen : H.masked.length = 2 * m + 2 := by rw [← e1, hM, chainMasked_length]
  obtain ⟨S0, hf⟩ := hF _ hlen
  have hxO : H.prev = [] → ∀ k < s.chunks, ∀ q, (diag (x (.opn k) q) : V L) ∈ S := fun hp k hk q =>
    hxz _ (inO hp k hk) ▸ hz k hk q
  refine ⟨?_, fun e he => ?_, ?_⟩
  · rw [← e1, hM]
    exact chainMasked_congr _ _ _ _ _ (hcong x z fun hp k hk => hxz _ (inO hp k hk))
      fun n hn => hxz _ (inM n hn)
  · rw [← e2 e he, Form.ev, Form.ev, hG.forms_dealt s i H.prev H.N H.roots H.masked e x z hxz]
  · obtain ⟨δ, h1, h2⟩ := chain_keep S h m xw yw S0
      Val.mask (fun v => (hc v).2.2.1) (fun v => (hc v).1) (fun v => (hc v).2.1) (fun v => (hc v).2.2.2)
      (fun v => v ∈ c.layout s H.prev ∧ ∀ n, v ≠ .mask n)
      (fun y y' h => hcong y y' fun hp k hk => h _ ⟨inO hp k hk, by simp⟩) x d
      (hcon x hxO) (hcon _ fun hp k hk q => by
        rw [Pi.add_apply, Pi.add_apply, diag, map_add]
        exact add_mem (hxO hp k hk q) (ho k q))
      H.masked (fun e => (H.shown.getD e []).headD 0) fun e he => by
        rw [← e2 e he, hf]
        exact chainForm_mem S _ _ _ _ _ _ (fun v => (hc v).1) (fun v => (hc v).2.1)
          (hcon z fun _ => hz) (fun n _ => hfree _ rfl) _ e he
    refine ⟨δ, h1, fun y d' a1 a2 a3 a4 a5 => ?_⟩
    simp only [hf, hM] at a2 a3 ⊢
    exact h2 y d' (fun v hv => a1 v hv.1 hv.2) a2 a3 (fun v hv => a4 v hv.2) (hm ▸ a5)
theorem keptIn_none (S : Subalgebra Fq (V L)) {s : Sd L} {i : ℕ} {H : Header ℕ (V L)} {ks sh} {c : Ctx Fq (V L) ℕ}
    (hw : Dealing.HonestWith c s i H ks sh) (h1 : ∀ x, c.masked s i H.prev H.N H.roots x = [])
    (h2 : ∀ ms e, (c.forms s i H.prev H.N H.roots ms e).lin = 0) (d : Val → V L) : KeptIn S c s i H d := by
  obtain ⟨e1, hsh⟩ := mkHeader_parts c hw.hd
  refine ⟨by rw [← e1, h1, h1], fun e he => ?_, 0, fun _ => zero_mem _, fun y d' _ _ _ _ _ =>
    ⟨by rw [← e1, h1, h1], fun e _ => by rw [h2]; rfl⟩⟩
  rw [hsh e (by omega), Dealing.headD_range_map]
  simp only [Form.ev, h2, LinearMap.zero_apply]
theorem kept_params {p : Game.Setup L} {u τ υ π circ strm} {s : Sd L} {i : ℕ} {H : Header ℕ (V L)} {ks sh}
    (hτ : Lies sidOf τ) (hs : ∀ b l key v c, strm s b i l key v c ∈ field L (degree s.committee))
    (hG : (p.params u τ υ π circ strm).Good) (hw : Dealing.HonestWith (p.params u τ υ π circ strm) s i H ks sh)
    (d : Val → V L) (ho : ∀ k, InRange (.opn k) (d (.opn k))) :
    KeptIn (inE L (degree s.committee)) (p.params u τ υ π circ strm) s i H d :=
  if hp : s.proves H.prev = true then keptIn_of _ hG hw (cl := dealChain τ s i H.prev H.N H.roots) (if_pos hp)
    (params_masked p u τ υ π circ strm s i H.prev H.N H.roots hp)
    (fun _ h => params_forms p u τ υ π circ strm s i H.prev H.N H.roots hp h)
    (fun v => by
      have h := chain_inE (e := degree s.committee)
        (x := fun last v => τ (.deal s i (if last then 2 else 1) ⟨H.prev, H.N, H.roots, v, []⟩))
        (fun last v c => hτ (.deal s i (if last then 2 else 1) ⟨H.prev, H.N, H.roots, v, []⟩) c) v
      exact ⟨h.1, h.2.1, h.2.2.2, h.2.2.1⟩)
    (fun _ _ => forms_congr p τ υ (p.encrypted u τ υ π strm circ) s i H.prev H.N H.roots)
    (fun _ => forms_inE p τ υ (p.encrypted u τ υ π strm circ) s i H.prev H.N H.roots hτ)
    (fun b l key v hv => by
      cases v with
      | a r => exact alg_inE _
      | mask n => exact diag_inE (hs b l key _ 0)
      | _ => simp [Val.free] at hv) d
    fun k q => by
      obtain ⟨w, hw⟩ := ho k
      rw [hw]
      exact diag_inE (algebraMap_mem _ _)
  else keptIn_none _ hw (params_none p u τ υ π circ strm s i H.prev H.N H.roots hp).1
    (params_none p u τ υ π circ strm s i H.prev H.N H.roots hp).2 d

omit [Algebra Fq L] in
theorem bitProd_zero (m : ℕ) (θ : ℕ → V L) : bitProd m θ 0 = 1 := by simp [bitProd]
theorem bitProd_mem (S : Subalgebra Fq (V L)) (m : ℕ) {θ : ℕ → V L} (h : ∀ b, θ b ∈ S) (t : ℕ) : bitProd m θ t ∈ S :=
  prod_mem fun b _ => by split_ifs; exacts [h b, one_mem _]
theorem colWeight_mem (S : Subalgebra Fq (V L)) {θ : ℕ → V L} (h : ∀ b, θ b ∈ S) {u0 u : ℕ} {x : V L}
    (h1 : u < u0 → x ∈ S) (h2 : ∀ q, (diag (x q) : V L) ∈ S) : colWeight θ u0 u x ∈ S := by
  unfold colWeight
  split_ifs with hu
  · exact mul_mem (bitProd_mem S _ h _) (h1 hu)
  · rw [LinearMap.sum_apply]
    exact sum_mem fun q _ => mul_mem (bitProd_mem S _ h _) (h2 q)
def KeptAll (S : Subalgebra Fq (V L)) (c : Ctx Fq (V L) ℕ) (s : Sid ℕ (V L)) (i : ℕ) (H : Header ℕ (V L)) (d : Val → V L) : Prop :=
  ∃ δ : ℕ → V L, (∀ n, δ n ∈ S) ∧ ∀ y d' : Val → V L,
    (∀ v ∈ c.layout s H.prev, (∀ n, v ≠ .mask n) → y v = c.truePt s 0 i H v) →
    c.masked s i H.prev H.N H.roots y = H.masked →
    (∀ e < 2, (c.forms s i H.prev H.N H.roots H.masked e).ev y = (H.shown.getD e []).headD 0) →
    (∀ v, (∀ n, v ≠ .mask n) → d' v = d v) → (∀ n, d' (.mask n) = δ n) →
    c.masked s i H.prev H.N H.roots (y + d') = H.masked ∧
      (∀ e < 2, (c.forms s i H.prev H.N H.roots H.masked e).lin d' = 0) ∧
      c.score s i H (c.total (c.weighs s i H) s H.prev d') = 0
theorem keptAll_of {S : Subalgebra Fq (V L)} {c : Ctx Fq (V L) ℕ} {s : Sid ℕ (V L)} {i : ℕ} {H : Header ℕ (V L)}
    {d : Val → V L} (h : KeptIn S c s i H d) (hw : c.coefW s i H.prev H.N H.roots 0 = 1) (hW : ∀ a, c.weighs s i H 0 a = a)
    (hS : ∀ x : Val → V L, (∀ v, (∀ n, v ≠ .mask n) → x v = d v) → (∀ n, x (.mask n) ∈ S) →
      Slices.scoreL c s H.prev (c.coefW s i H.prev H.N H.roots) (c.weighs s i H) x ∈ S) : KeptAll S c s i H d := by
  obtain ⟨-, -, δ, k3, k4⟩ := h
  let d₀ : Val → V L := fun v => match v with | .mask n => δ n | v => d v
  let a := -Slices.scoreL c s H.prev (c.coefW s i H.prev H.N H.roots) (c.weighs s i H)
    (Function.update d₀ (c.chi s H.prev) 0)
  have ha : a ∈ S := neg_mem (hS _ (fun v hv => by
      rw [Function.update_of_ne (show v ≠ c.chi s H.prev from hv _)]
      cases v <;> first | rfl | exact absurd rfl (hv _)) fun n => by
    by_cases hn : Val.mask n = c.chi s H.prev
    · rw [hn, Function.update_self]; exact zero_mem _
    · rw [Function.update_of_ne hn]; exact k3 n)
  refine ⟨fun n => if n = c.nmask s H.prev then a else δ n, fun n => by beta_reduce; split_ifs; exacts [ha, k3 n],
    fun y d' a1 a2 a3 a4 a5 => ?_⟩
  obtain ⟨b1, b2⟩ := k4 y d' a1 a2 a3 a4 fun n hn => (a5 n).trans (if_neg hn.ne)
  refine ⟨b1, b2, Slices.score_cancel c s H.prev hw hW (d := d₀) (fun v hv => ?_) ((a5 _).trans (if_pos rfl))⟩
  cases v with
  | mask n => exact (a5 n).trans (if_neg fun e => hv (by rw [e]; rfl))
  | _ => exact a4 _ nofun
theorem keptAll_params {p : Game.Setup L} {u τ υ π circ strm} {s : Sd L} {i : ℕ} {H : Header ℕ (V L)}
    (hτ : Lies sidOf τ) {d : Val → V L} (hd : ∀ v, InRange v (d v) ∨ ∃ n, v = .mask n)
    (h : KeptIn (inE L (degree s.committee)) (p.params u τ υ π circ strm) s i H d) :
    KeptAll (inE L (degree s.committee)) (p.params u τ υ π circ strm) s i H d := by
  refine keptAll_of h (bitProd_zero ..) (fun a => ?_) fun x h1 h2 => Slices.score_mem _ s H.prev _
    (fun g => bitProd_mem _ _ (fun b => diag_inE (hτ.nth_mem (.deal s i 3 ⟨H.prev, H.N, H.roots, [], []⟩) b)) g)
    fun w g v hv => colWeight_mem _
      (fun b => diag_inE (hτ.nth_mem (.deal s i 0 ⟨H.prev, H.N, H.roots.take s.n, [], []⟩) (28 + b))) (fun hw => ?_) fun q => ?_
  · show colWeight _ _ 0 a = a
    rw [colWeight, if_pos (Nat.lt_add_right _ Nat.one_pos), bitProd_zero]
    exact one_mul a
  · have hf := Slices.place_free _ s H.prev hw hv
    cases v with
    | a r => obtain ⟨z, e⟩ := (hd (.a r)).resolve_right (by simp); rw [h1 _ (by simp), e]; exact alg_inE z
    | mask n => exact h2 n
    | _ => simp [Val.free] at hf
  · cases v with
    | a r => obtain ⟨z, e⟩ := (hd (.a r)).resolve_right (by simp); rw [h1 _ (by simp), e]; exact diag_inE (algebraMap_mem _ z)
    | mask n => obtain ⟨z, hz, e⟩ := Subalgebra.mem_map.1 (h2 n); rw [← e]; exact diag_inE hz
    | share k => obtain ⟨z, e⟩ := (hd (.share k)).resolve_right (by simp); rw [h1 _ (by simp), e]; exact diag_inE (algebraMap_mem _ _)
    | opn k => obtain ⟨z, e⟩ := (hd (.opn k)).resolve_right (by simp); rw [h1 _ (by simp), e]; exact diag_inE (algebraMap_mem _ _)
end Gyre.Async.Coupling
