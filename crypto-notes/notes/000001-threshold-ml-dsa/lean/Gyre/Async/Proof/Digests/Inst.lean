import Gyre.Async.Proof.Digests.BaseMaps
import Gyre.Async.Proof.Digests.Plan
import Gyre.Async.Proof.Signing.AgreeDealCore
open Gyre.Async.Game Common
noncomputable section
namespace Gyre.Async.Digests
open Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Rename Gyre.Async.Dealing Gyre.Async.Hiding Classical
variable {L : Type} [Field L] [Algebra Fq L] {p : Game.Setup L} {t : Tabs L}

theorem first_cor : (first p t).cor = p.cor := rfl

section Compose
variable {P A : Type} {g g' : Leaf P A → Leaf P A}
theorem onHd_comp (H : Header P A) : onHd g (onHd g' H) = onHd (g ∘ g') H := by
  simp [onHd, Function.comp_def]
theorem onStmt_comp (st : Stmt P A) : onStmt g (onStmt g' st) = onStmt (g ∘ g') st := by
  have : onSay g ∘ onSay g' = onSay (g ∘ g') := funext fun y => by simp [onSay, onHd_comp]
  simp only [onStmt, List.map_map, Option.map_comp_map, this]
theorem onSts_comp (D : Stmts P A) : onSts g (onSts g' D) = onSts (g ∘ g') D := by
  simp [onSts, onStmt_comp]
theorem onHd_id (H : Header P A) : onHd id H = H := by simp [onHd]
theorem onStmt_id (st : Stmt P A) : onStmt id st = st := by
  have : onSay (id : Leaf P A → _) = id := funext fun y => by simp [onSay, onHd_id]
  simp [onStmt, this]
theorem onSts_id (D : Stmts P A) : onSts id D = D := by simp [onSts, onStmt_id]
theorem onSts_back (h : g ∘ g' = id) (D : Stmts P A) : onSts g (onSts g' D) = D := by rw [onSts_comp, h, onSts_id]
theorem onDigest_back (h : g ∘ g' = id) (dg : Digest P A) : onDigest g (onDigest g' dg) = dg := by
  simp [onDigest, onSts_back h]
theorem roots_back (h : g ∘ g' = id) (ro : List (List (Leaf P A))) : (ro.map (·.map g')).map (·.map g) = ro := by
  simp [Function.comp_def, show (fun x => g (g' x)) = id from h]
theorem deals_back (h : g ∘ g' = id) (ds : List (Stmts P A)) : (ds.map (onSts g')).map (onSts g) = ds := by
  simp [Function.comp_def, onSts_back h]
end Compose

theorem moves_corner {s : Sd L} (h : Moves p s) : Positions nodes.N (p.corner s) ∧ (p.corner s).length = s.f := by
  obtain ⟨hn, hf, hc⟩ := h
  unfold Few at hc
  have hN : nodes.N = 256 := rfl
  refine ⟨⟨List.nodup_append.2 ⟨positions_nodup.filter _, List.nodup_range' .., ?_⟩, fun j hj => ?_, fun j hj => ?_⟩, ?_⟩
  · intro a ha b hb
    have h1 := (mem_positions.1 (List.mem_filter.1 ha).1).2
    have h2 := (List.mem_range'_1.1 hb).1
    omega
  · rcases List.mem_append.1 hj with h | h
    · exact (mem_positions.1 (List.mem_filter.1 h).1).1
    · have := (List.mem_range'_1.1 h).1; omega
  · rcases List.mem_append.1 hj with h | h
    · have := (mem_positions.1 (List.mem_filter.1 h).1).2; omega
    · have := (List.mem_range'_1.1 h).2; omega
  · simp only [Setup.corner, List.length_append, List.length_range']; omega
theorem lag_interp {s : Sd L} (h : Moves p s) {hs : List ℕ} (hn : hs.Nodup) (hl : hs.length = s.f + 1)
    (hh : ∀ z ∈ hs, z ≤ s.n) (a : V L) (x : ℕ) : nodes.interp hs (fun z => p.lag s z • a) x = p.lag s x • a :=
  interp_of_isPoly nodes hn (fun z hz => (hh z hz).trans (h.1.trans (by decide)))
    (lag_isPoly nodes (moves_corner h).1 (moves_corner h).2.le a) (by omega) x
theorem lag_off {s : Sd L} (h : Moves p s) {z : ℕ} (hz : z ∈ s.positions) (hh : ¬ p.pair s z z) : p.lag s z = 0 := by
  refine lag_mem nodes (moves_corner h).1 (List.mem_append_left _ (List.mem_filter.2 ⟨hz, ?_⟩))
  obtain ⟨q, hq⟩ := party_of_position hz
  simpa [Setup.pair, hq] using hh
theorem pair_iff {c : Ctx Fq (V L) ℕ} (hc : c.cor = p.cor) {s : Sd L} {i l : ℕ} :
    p.pair s i l ↔ c.honest s i = true ∧ c.honest s l = true := by
  simp [Setup.pair, Ctx.honest, hc]
theorem at_iff {c : Ctx Fq (V L) ℕ} (hc : c.cor = p.cor) {τ} {s : Sd L} {i l : ℕ} :
    (mover p τ c).At s i l ↔ Moves p s ∧ p.pair s i l := by
  rw [pair_iff hc]; rfl
theorem moves_of_ok {c : Ctx Fq (V L) ℕ} (hc : c.cor = p.cor) {s : Sd L} (hr : c.committeeOk s.committee = true) : Moves p s := by
  obtain ⟨hf1, hft, htn, -⟩ := sized hr
  refine ⟨?_, by omega, corrupt_le hr (positions_nodup.filter _) (fun x hx => (List.mem_filter.1 hx).1) fun x hx => ?_⟩
  · simp only [Ctx.committeeOk, Bool.and_eq_true, decide_eq_true_eq] at hr
    exact hr.1.1.1.2.2
  · obtain ⟨q, hq⟩ := party_of_position (List.mem_filter.1 hx).1
    have := (List.mem_filter.1 hx).2
    simp only [hq, Option.any_some] at this
    simp [Ctx.honest, hq, hc, this]

theorem back_leaf (c : Ctx Fq (V L) ℕ) (hc : c.cor = p.cor) (τ lf) : back p τ ((mover p τ c).leaf lf) = lf := by
  by_cases h : Moves p lf.sid ∧ p.pair lf.sid lf.i lf.l ∧ (lf.h = 0 ∨ lf.h ∈ lf.sid.positions)
  · rw [Mv.leaf, if_pos ⟨(at_iff hc).2 ⟨h.1, h.2.1⟩, h.2.2⟩, back, if_pos (by exact h)]
    simp [mover]
  · rw [Mv.leaf, if_neg fun e => h ⟨((at_iff hc).1 e.1).1, ((at_iff hc).1 e.1).2, e.2⟩, back, if_neg h]
theorem back_mv : back p t.τ ∘ (mv p t).leaf = id := funext (back_leaf _ first_cor _)
theorem digest_leaf (lf) : digest p ((mv p t).leaf lf) = digest p lf := by
  unfold Mv.leaf
  split
  · rename_i h
    have h1 := (at_iff first_cor).1 h.1
    by_cases hh : Hidden p lf
    · unfold digest
      rw [if_pos hh, if_pos (by exact hh)]
    · have : (mv p t).lag lf.sid lf.h = 0 :=
        lag_off h1.1 (h.2.resolve_left fun e => hh ⟨h1.2, .inl e⟩) fun e => hh ⟨h1.2, .inr e⟩
      rw [this, zero_smul, add_zero]
  · rfl

section Fields
variable (u : Public) {τ τ' : Place (V L) → V L} {υ υ' : MulCall (V L) → V L} (π : PadName L → V L)
  (z : Circ Fq (V L) ℕ) (S S' : Sd L → ℕ → ℕ → ℕ → V L → Use → V L)
def dealBox (θ : ℕ → V L) (C : Whole.Calls (V L)) : Whole.BoxP (V L) ℕ :=
  ⟨rounds, 0, fun _ _ _ _ _ _ => .key 0, fun _ _ _ _ _ => θ, fun _ _ _ _ _ => C, fun _ _ _ _ _ _ _ => ⟨0, 0⟩, 0,
    fun _ _ _ _ _ _ _ => ⟨0, 0⟩⟩
def chkTab (f : Bool → List (V L) → V L) (w : V L) : Place (V L) → V L
  | .check _ _ _ last pf => f last pf.masked | .kings _ => w | _ => 0
def mulTab (f : ℕ → List (V L) → List (V L) → V L) (x : MulCall (V L)) : V L := f x.n x.pf.ts x.pf.masked
theorem deal_congr {s i prev N ro ro'}
    (h0 : τ' (.deal s i 0 ⟨prev, N, List.take s.n ro', [], []⟩) = τ (.deal s i 0 ⟨prev, N, List.take s.n ro, [], []⟩))
    (h : ∀ n v, τ' (.deal s i n ⟨prev, N, ro', v, []⟩) = τ (.deal s i n ⟨prev, N, ro, v, []⟩)) :
    (p.params u τ' υ' π z S').masked s i prev N ro' = (p.params u τ υ π z S).masked s i prev N ro ∧
      (p.params u τ' υ' π z S').forms s i prev N ro' = (p.params u τ υ π z S).forms s i prev N ro := by
  let c₀ := p.params u 0 0 π z 0
  let B (τ : Place (V L) → V L) ro := dealBox (fun b => diag (nth (τ (.deal s i 0 ⟨prev, N, List.take s.n ro, [], []⟩)) b))
    (chain fun last v => τ (.deal s i (if last then 2 else 1) ⟨prev, N, ro, v, []⟩))
  let cl := Luck.Deal.coordClaims c₀ (Luck.Deal.inAll (N := 3584) Fq L)
  have e τ υ S ro : (p.params u τ υ π z S).masked s i prev N ro = Whole.dealMasked (B τ ro) cl s i prev N [] ∧
      (p.params u τ υ π z S).forms s i prev N ro = fun ms e => if ms.length = masks s prev - 2 then
        Whole.dealForms c₀ (B τ ro) cl s i prev N [] ms e else ⟨0, if e = 2 then 1 else 0⟩ := ⟨rfl, rfl⟩
  have b : B τ' ro' = B τ ro := by simp only [B, h0, h]
  rw [(e τ' ..).1, (e τ' ..).2, (e τ ..).1, (e τ ..).2, b]
  exact ⟨rfl, rfl⟩
theorem chkMasked_congr {s η y y' st j dg dg'} (hv : y'.vals = y.vals) (hw : τ' (.kings dg') = τ (.kings dg))
    (h : ∀ b ts v, τ' (.check s st j b ⟨some dg', [], ts, v⟩) = τ (.check s st j b ⟨some dg, [], ts, v⟩)) :
    (p.params u τ' υ' π z S').chkMasked s η y' st j dg' = (p.params u τ υ π z S).chkMasked s η y st j dg := by
  funext a
  have e τ υ S (y : Pub ℕ (V L)) dg' : (p.params u τ υ π z S).chkMasked s η y st j dg' a = (p.params u
      (chkTab (fun b v => τ (.check s st j b ⟨some dg', [], [a], v⟩)) (τ (.kings dg'))) 0 π z 0).chkMasked s η
        ⟨[], [], none, y.vals⟩ st j dg a := rfl
  rw [e τ', e τ, hv, hw, funext₂ fun b v => h b [a] v]
theorem chkForms_some {s η y y' st j dg dg' hs ts ms} (hv : y'.vals = y.vals) (hw : τ' (.kings dg') = τ (.kings dg))
    (h : ∀ b ts v, τ' (.check s st j b ⟨some dg', [], ts, v⟩) = τ (.check s st j b ⟨some dg, [], ts, v⟩)) :
    (p.params u τ' υ' π z S').chkForms s η y' st j ⟨some dg', hs, ts, ms⟩ =
      (p.params u τ υ π z S).chkForms s η y st j ⟨some dg, hs, ts, ms⟩ := by
  have e τ υ S (y : Pub ℕ (V L)) dg' : (p.params u τ υ π z S).chkForms s η y st j ⟨some dg', hs, ts, ms⟩ = (p.params u
      (chkTab (fun b v => τ (.check s st j b ⟨some dg', [], ts, v⟩)) (τ (.kings dg'))) 0 π z 0).chkForms s η
        ⟨[], [], none, y.vals⟩ st j ⟨some dg, hs, ts, ms⟩ := rfl
  rw [e τ', e τ, hv, hw, funext₂ fun b v => h b ts v]
theorem chkForms_none {s η y y' st j hs ts ms} (hv : y'.vals = y.vals)
    (h : ∀ b ts v, τ' (.check s st j b ⟨none, [], ts, v⟩) = τ (.check s st j b ⟨none, [], ts, v⟩)) :
    (p.params u τ' υ' π z S').chkForms s η y' st j ⟨none, hs, ts, ms⟩ =
      (p.params u τ υ π z S).chkForms s η y st j ⟨none, hs, ts, ms⟩ := by
  have e τ υ S (y : Pub ℕ (V L)) : (p.params u τ υ π z S).chkForms s η y st j ⟨none, hs, ts, ms⟩ = (p.params u
      (chkTab (fun b v => τ (.check s st j b ⟨none, [], ts, v⟩)) 0) 0 π z 0).chkForms s η
        ⟨[], [], none, y.vals⟩ st j ⟨none, hs, ts, ms⟩ := rfl
  rw [e τ', e τ, hv, funext₂ fun b v => h b ts v]
theorem mul_congr {s ys y y' st j hs} (hv : y'.vals = y.vals) (h : ∀ n ts v,
      υ' ⟨s, y'.deals, st, j, n, ⟨none, p.veiled s j hs, ts, v⟩⟩ = υ ⟨s, y.deals, st, j, n, ⟨none, p.veiled s j hs, ts, v⟩⟩) :
    (p.params u τ' υ' π z S').mulMasked s ys y' st j hs = (p.params u τ υ π z S).mulMasked s ys y st j hs ∧
      ∀ dg dg' ts ms, (p.params u τ' υ' π z S').mulForms s ys y' st j ⟨dg', hs, ts, ms⟩ =
        (p.params u τ υ π z S).mulForms s ys y st j ⟨dg, hs, ts, ms⟩ := by
  have e τ υ S (y : Pub ℕ (V L)) : (p.params u τ υ π z S).mulMasked s ys y st j hs = (p.params u 0
      (mulTab fun n ts v => υ ⟨s, y.deals, st, j, n, ⟨none, p.veiled s j hs, ts, v⟩⟩) π z 0).mulMasked s ys
        ⟨[], [], none, y.vals⟩ st j hs := rfl
  have e' τ υ S (y : Pub ℕ (V L)) dg ts ms : (p.params u τ υ π z S).mulForms s ys y st j ⟨dg, hs, ts, ms⟩ = (p.params u 0
      (mulTab fun n ts v => υ ⟨s, y.deals, st, j, n, ⟨none, p.veiled s j hs, ts, v⟩⟩) π z 0).mulForms s ys
        ⟨[], [], none, y.vals⟩ st j ⟨none, hs, ts, ms⟩ := rfl
  refine ⟨?_, fun dg dg' ts ms => ?_⟩
  · rw [e τ', e τ, hv, funext₃ h]
  · rw [e' τ', e' τ, hv, funext₃ h]
theorem params_same : p.params u τ' υ' π z S' = withCalls (p.params u τ υ π z S) (p.params u τ' υ' π z S') := rfl
theorem params_strm (s b i l κ) : (p.params u τ υ π z S).strm s b i l κ = fun v => p.draw (S s b i l κ v) v := rfl
theorem params_digestW (dg) : (p.params u τ υ π z S).digestW dg =
    Whole.bitProd 28 fun b => diag (nth (τ (.kings dg)) b) := rfl
theorem params_colW (s i prev N ro) : (p.params u τ υ π z S).colW s i prev N ro =
    colWeight (fun b => diag (nth (τ (.deal s i 0 ⟨prev, N, ro, [], []⟩)) (28 + b)))
      (1 + (z.rows s prev + masks s prev + s.f) / (s.f + 1)) := rfl
theorem params_coefW (s i prev N ro) : (p.params u τ υ π z S).coefW s i prev N ro =
    Whole.bitProd 28 fun b => diag (nth (τ (.deal s i 3 ⟨prev, N, ro, [], []⟩)) b) := rfl
theorem params_weight (s ds) : (p.params u τ υ π z S).weight s ds = fun st j hs v =>
    let θ b := diag (nth (υ ⟨s, ds, st, j, 0, ⟨none, p.veiled s j hs, [], []⟩⟩) b); θ 27 * Whole.bitProd 27 θ v := rfl
end Fields

theorem retable_deal (s i n prev N ro v) : retable p t.τ t.τ (.deal s i n ⟨prev, N, ro.map (·.map (mv p t).leaf), v, []⟩) =
    plain t.τ (.deal s i n ⟨prev, N, ro, v, []⟩) := by
  simp only [retable, onPlace, plain, onHd, roots_back back_mv]
theorem retable_kings (dg) : retable p t.τ t.τ (.kings (onDigest (mv p t).leaf dg)) = plain t.τ (.kings dg) := by
  simp only [retable, onPlace, plain, onDigest_back back_mv]
theorem retable_check (s st j b dg ts v) :
    retable p t.τ t.τ (.check s st j b ⟨some (onDigest (mv p t).leaf dg), [], ts, v⟩) =
      plain t.τ (.check s st j b ⟨some dg, [], ts, v⟩) := by
  simp only [retable, onPlace, plain, onProof, Option.map_some, onDigest_back back_mv]
theorem reMul_deals (s ds st j n hs ts v) :
    reMul p t.τ t.υ ⟨s, ds.map (onSts (mv p t).leaf), st, j, n, ⟨none, hs, ts, v⟩⟩ = t.υ ⟨s, ds, st, j, n, ⟨none, hs, ts, v⟩⟩ := by
  simp only [reMul, onMul, onProof, Option.map_none, deals_back back_mv]

def strmOf (p : Game.Setup L) (τ : Place (V L) → V L) : Sd L → ℕ → ℕ → ℕ → V L → Use → V L := fun s b i l key v =>
  τ (.stream s b i l (if p.pair s i l then key + diag (τ (.offset s b i l) 0) else key) v)
theorem mv_params : (mv p t).c = p.params t.u (plain t.τ) t.υ t.π (p.circuit t.u t.H) (strmOf p (plain t.τ)) := rfl
theorem second_params : second p t = p.params t.u (retable p t.τ t.τ) (reMul p t.τ t.υ) t.π (p.circuit t.u t.H)
    (strmOf p (retable p t.τ t.τ)) := rfl
theorem tag_leaf (hB : Blind p) (D) : p.tag (onSts (mv p t).leaf D) = p.tag D := by
  rw [hB, onSts_comp, show digest p ∘ (mv p t).leaf = digest p from funext digest_leaf, ← hB]
theorem params_tag (u τ υ π z S) : (p.params u τ υ π z S).dealTag = p.tag := rfl

theorem rel (hB : Blind p) : Rename.Rel (mv p t) (second p t) := by
  refine ⟨?_, fun _ => moves_of_ok first_cor, fun _ h => lag_zero nodes (moves_corner h).1, fun s z h hz hh => ?_,
    fun _ _ x a h hn hl hh _ => lag_interp h hn hl hh a x, fun _ h => h.2.1, fun s b i l κ h => ?_, fun D => ?_,
    fun s i prev N ro => ?_, fun s i prev N ro => ?_, fun s i prev N ro => ?_, fun s i prev N ro => ?_, fun dg => ?_,
    fun s η y st j dg => ?_, fun s η y st j pf => ?_,
    fun s ds => ?_, fun s ys y => ?_, fun s ys y st j pf => ?_⟩
  · rw [mv_params, second_params]
    exact params_same ..
  · refine lag_off h hz fun e => ?_
    rw [((pair_iff (p := p) (c := (mv p t).c) first_cor).1 e).1] at hh
    cases hh
  · have e : (mv p t).At s i l ↔ p.pair s i l := (at_iff first_cor).trans (and_iff_right h)
    have d : (mv p t).d s b i l = -diag (t.τ (.offset s b i l) 0) := rfl
    rw [mv_params, second_params, params_strm, params_strm, d]
    by_cases hp : p.pair s i l
    · simp [e, hp, strmOf, retable, onPlace, plain, diag]
    · simp [e, hp, strmOf, retable, onPlace, plain]
  · rw [mv_params, params_tag, tag_leaf hB]
  · rw [mv_params, second_params]
    exact (deal_congr _ _ _ _ _ (by rw [← List.map_take, retable_deal]) fun n v => retable_deal s i n prev N ro v).1
  · rw [mv_params, second_params]
    exact (deal_congr _ _ _ _ _ (by rw [← List.map_take, retable_deal]) fun n v => retable_deal s i n prev N ro v).2
  · rw [mv_params, second_params, params_colW, params_colW, retable_deal]
  · rw [mv_params, second_params, params_coefW, params_coefW, retable_deal]
  · rw [mv_params, second_params, params_digestW, params_digestW, retable_kings]
  · rw [mv_params, second_params]
    exact chkMasked_congr _ _ _ _ _ rfl (retable_kings dg) fun b ts v => retable_check s st j b dg ts v
  · rw [mv_params, second_params]
    obtain ⟨_ | dg, hs, ts, ms⟩ := pf
    · exact chkForms_none (y := y) (y' := (mv p t).pub y) _ _ _ _ _ rfl fun _ _ _ => by
        simp only [retable, onPlace, plain, onProof, Option.map_none]
    · exact chkForms_some (y := y) (y' := (mv p t).pub y) _ _ _ _ _ rfl (retable_kings dg)
        fun b ts v => retable_check s st j b dg ts v
  · rw [mv_params, second_params, params_weight, params_weight]
    simp only [reMul_deals]
  · rw [mv_params, second_params]
    funext st j hs
    exact (mul_congr (y := y) (y' := (mv p t).pub y) _ _ _ _ _ rfl fun n ts v => reMul_deals s y.deals st j n _ ts v).1
  · rw [mv_params, second_params]
    obtain ⟨dg, hs, ts, ms⟩ := pf
    exact (mul_congr (y := y) (y' := (mv p t).pub y) _ _ _ _ _ rfl fun n ts v => reMul_deals s y.deals st j n _ ts v).2
      dg (dg.map (onDigest (mv p t).leaf)) ts ms

theorem keys_retable (s b i) : keys (retable p t.τ t.τ) s b i = (mv p t).keys s b i (keys (plain t.τ) s b i) := by
  refine List.ext_getElem (by simp [keys, Mv.keys]) fun n h1 _ => ?_
  have hl : s.positions[n]'(by simpa [keys] using h1) = n + 1 := by simp [Sid.positions, Nat.add_comm]
  simp only [keys, Mv.keys, List.getElem_map, List.getElem_mapIdx, hl, Mv.key]
  have e : (mv p t).At s i (n + 1) ↔ Moves p s ∧ p.pair s i (n + 1) := at_iff first_cor
  by_cases h : Moves p s ∧ p.pair s i (n + 1)
  · rw [if_pos (e.2 h)]
    refine List.ext_getElem (by simp) fun x hx _ => ?_
    have hx' : x < 3584 := by
      have := h.1.1; have := h.1.2.1
      simp at hx; omega
    simp only [List.getElem_map, List.getElem_mapIdx, List.getElem_range, nth, dif_pos hx', retable, if_pos h, plain, mv,
      mover, diag, smul_neg, sub_eq_add_neg]
    congr 2
  · rw [if_neg (mt e.1 h)]
    simp only [retable, if_neg h, sub_zero, plain]
theorem right_retable {s} (h : Few p s) (b i l z x) :
    p.Right (retable p t.τ t.τ) s b i l z x ↔ p.Right (plain t.τ) s b i l z x := by
  unfold Setup.Right
  refine and_congr_right fun hn => and_congr_right fun hf => and_congr_right fun hp => and_congr_right fun _ => ?_
  have hm : Moves p s := ⟨hn, hf, h⟩
  have hl : 1 ≤ l ∧ l ≤ s.n := by
    have := hp l (by simp)
    obtain ⟨q, hq, -⟩ := (Option.any_eq_true _ _).1 this
    simp only [Sid.party, Committee.party] at hq
    split at hq
    · cases hq
    · have := (List.getElem?_eq_some_iff.1 hq).1
      change _ ∧ l ≤ s.committee.ps.length
      omega
  have hk : ∀ y ∈ List.range (s.f + 1), (Ctx.keyOf (keys (retable p t.τ t.τ) s b i) l).getD y 0 =
      (Ctx.keyOf (keys (plain t.τ) s b i) l).getD y 0 + p.lag s y • -diag (t.τ (.offset s b i l) 0) := by
    intro y hy
    have hy := List.mem_range.1 hy
    have e : l - 1 + 1 = l := by omega
    have hlt : l - 1 < s.n := by omega
    rw [keys_retable]
    simp [Ctx.keyOf, Mv.keys, keys, Sid.positions, List.getD_eq_getElem?_getD, hlt, e, Mv.key,
      show (mv p t).At s i l from (at_iff first_cor).2 ⟨hm, hp⟩, hy]
    exact smul_neg _ _
  rw [interp_congr nodes hk, interp_add, lag_interp hm List.nodup_range List.length_range
    (fun y hy => by have := List.mem_range.1 hy; omega)]
  simp [retable, onPlace, plain, diag]
end Gyre.Async.Digests
