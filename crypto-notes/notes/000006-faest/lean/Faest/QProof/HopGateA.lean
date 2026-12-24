import Faest.QProof.HopGateEv
import Faest.Proof.VoleReg
import Faest.Proof.TreeLeaves
import Faest.Proof.SimBadBody
/-! The hidden labels are unpredictable, and programming them matches resampling. -/
namespace Faest
open Prog hiding pure bind
namespace HG0
variable {m d : Nat} {α : Type}

theorem Es_ev (L) (p : Prog (RO m) α) (B : Fn m) (f : Fn m → α → Rat) (H0) :
    Es L (fun H => p.ev B (f H)) H0 = p.ev B fun a => Es L (fun H => f H a) H0 := by
  induction p with
  | pure a => rfl
  | unif n k ih => simp only [Prog.ev]; rw [Es_avg]; simp only [ih]
  | query q k ih => exact ih _

theorem tri_ev (p : Prog (RO m) α) (B : Fn m) {f g h : α → Rat} {c} (k : ∀ a, Tri (f a) (g a) c (h a)) :
    Tri (p.ev B f) (p.ev B g) c (p.ev B h) := by
  induction p with
  | pure a => exact k a
  | unif n k ih => exact Tri.avg ih
  | query q k ih => exact ih _

theorem ev_QF (p : Prog (RO m) α) (B : Fn m) {K : α → QState d → Rat} (h : ∀ a, QF (K a)) :
    QF fun ψ => p.ev B fun a => K a ψ where
  nonneg ψ := ev_const p B 0 ▸ ev_mono p B fun a => (h a).nonneg ψ
  le ψ := ev_const p B (qnorm ψ) ▸ ev_mono p B fun a => (h a).le ψ
  tri ψ χ := tri_ev p B fun a => (h a).tri ψ χ
  neg ψ := by simp only [fun a => (h a).neg ψ]

theorem wr_of_none {W : Cache m} {q} (h : ∀ e ∈ W, e.1 ≠ q) (H : Fn m) : wr W H q = H q := by
  induction W with
  | nil => rfl
  | cons e W ih =>
    obtain ⟨x, a⟩ := e
    rw [wr_cons, upd_ne _ _ (Ne.symm (h _ List.mem_cons_self)), ih fun e he => h e (List.mem_cons_of_mem _ he)]

theorem wr_upd {W : Cache m} {x} (h : ∀ e ∈ W, e.1 ≠ x) (H : Fn m) (a) :
    wr W (upd H x a) = upd (wr W H) x a := by
  induction W with
  | nil => rfl
  | cons e W ih =>
    obtain ⟨y, b⟩ := e
    rw [wr_cons, wr_cons, ih fun e he => h e (List.mem_cons_of_mem _ he),
      upd_comm _ (Ne.symm (h _ List.mem_cons_self))]

theorem Es_wr (pt : Nat → Query) (n : Nat) (hi : ∀ i j, i < n → j < n → pt i = pt j → i = j)
    (f : Fn m → Rat) (H : Fn m) :
    Es ((List.range n).map pt) f H = avg fun v : Vector (BitVec m) n =>
      f (wr ((List.range n).map fun e => (pt e, v.getD e 0)) H) := by
  induction n generalizing f with
  | zero => rw [avg_vec_zero]; rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, Es_append, ih fun i j a b => hi i j (by omega) (by omega),
      avg_vec_succ]
    refine avg_congr fun v => avg_congr fun a => ?_
    have e : (List.range n).map (fun e => (pt e, (v.push a).getD e 0)) =
        (List.range n).map fun e => (pt e, v.getD e 0) := List.map_congr_left fun e he => by
      have := List.mem_range.1 he
      rw [vec_getD_eq _ _ (by omega), vec_getD_eq _ _ this, Vector.getElem_push_lt this]
    rw [List.map_append, e, wr_append]
    simp only [List.map_cons, List.map_nil, wr_cons, wr_nil, Es_nil]
    rw [wr_upd, vec_getD_eq _ _ (by omega), Vector.getElem_push_eq]
    intro e he
    obtain ⟨i, hi', rfl⟩ := List.mem_map.1 he
    have := List.mem_range.1 hi'
    intro h; have := hi i n (by omega) (by omega) h; omega

theorem wr_pt (pt : Nat → Query) (g : Nat → BitVec m) (n : Nat)
    (hi : ∀ i j, i < n → j < n → pt i = pt j → i = j) (H : Fn m) {e} (he : e < n) :
    wr ((List.range n).map fun e => (pt e, g e)) H (pt e) = g e := by
  induction n generalizing H with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.map_append, wr_append]
    by_cases h : e < n
    · exact ih (fun i j a b => hi i j (by omega) (by omega)) _ h
    · obtain rfl : e = n := by omega
      rw [wr_of_none]
      · simp [wr_cons]
      · intro x hx
        obtain ⟨i, hi', rfl⟩ := List.mem_map.1 hx
        have := List.mem_range.1 hi'
        intro h; have := hi i e (by omega) (by omega) h; omega

theorem mix_wr {LT : List Query} {W : Cache m} (h : ∀ e ∈ W, e.1 ∈ LT) (B H : Fn m) :
    mix LT B (wr W H) = wr W (mix LT B H) := by
  funext q
  by_cases hq : q ∈ LT
  · simp only [mix, hq, ite_true, wr, ovr]
  · rw [wr_of_none fun e he (k : e.1 = q) => hq (k ▸ h e he)]; simp only [mix, hq, ite_false]

theorem det_mapList {β : Type} (H : Fn m) (f : α → Prog (RO m) β) (l : List α) :
    det H (mapList f l) = l.map fun a => det H (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [mapList, det_bind, ih, List.map_cons]; rfl
end HG0

namespace Ctx
namespace HG
open HG0
variable {C : Ctx}

def isH5 (q : Query) : Bool := q.tag = .H5

theorem hidPt_inj (hP : ParamsOK C.P) (iv kn off) (i j : Nat) (hi : i < C.P.nmult) (hj : j < C.P.nmult)
    (h : hidPt C iv kn off i = hidPt C iv kn off j) : i = j :=
  have := hP.nmult_lt
  (h5Input_inj (by omega) (by omega) (congrArg Query.inp h)).2.1

theorem known_length (δ) (pre : Pre C) : (known C δ pre).length = C.P.nmult := by
  simp [known, labels_length]

theorem known_getD (δ) (pre : Pre C) {e} (he : e < C.P.nmult) :
    (known C δ pre).getD e 0 = if (C.gamma δ).getLsbD e then (C.labels pre.Y).getD e 0 ^^^ pre.u.setWidth _
      else (C.labels pre.Y).getD e 0 := by
  unfold known; rw [getD_zipIdx_map _ _ _ (by rwa [labels_length]) 0]

theorem det_h5 (H : Fn C.P.M) (iv e l) :
    det H (C.h5 iv e l) = (H ⟨.H5, C.h5Input iv e l⟩).setWidth 10 := rfl

theorem gates_eq (hP : ParamsOK C.P) (G : Fn C.P.M) (iv δ) (pre : Pre C)
    (h0 : (pre.u.setWidth _ : C.Key) ≠ 0) (tail) :
    det (wr (hidW C iv (known C δ pre) (pre.u.setWidth _) tail) G)
        (C.gatesReal iv (pre.u.setWidth _) (C.labels pre.Y).zipIdx) =
      det G (gates4 C iv δ tail (known C δ pre)) := by
  have hn := hP.nmult_lt
  unfold gatesReal gates4
  rw [det_mapList, det_mapList]
  apply List.ext_getElem (by simp [known_length, labels_length])
  intro e h1 h2
  have he : e < C.P.nmult := by simpa [labels_length] using h1
  have hk := known_getD δ pre he
  have hid := wr_pt (hidPt C iv (known C δ pre) (pre.u.setWidth _)) (fun e => tail.getD e 0) _
    (hidPt_inj hP iv _ _) G he
  have hkn : wr (hidW C iv (known C δ pre) (pre.u.setWidth _) tail) G
      ⟨.H5, C.h5Input iv e ((known C δ pre).getD e 0)⟩ = G ⟨.H5, C.h5Input iv e ((known C δ pre).getD e 0)⟩ := by
    apply wr_of_none
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    have := List.mem_range.1 hi
    intro h
    obtain ⟨_, rfl, h3⟩ := h5Input_inj (by omega) (by omega) (congrArg Query.inp h)
    apply h0
    have := congrArg ((known C δ pre).getD i 0 ^^^ ·) h3
    simpa [← BitVec.xor_assoc] using this
  have e1 : (C.labels pre.Y)[e]'(by rwa [labels_length]) = (C.labels pre.Y).getD e 0 := by
    simp [List.getD_eq_getElem?_getD, labels_length, he]
  have e2 : (known C δ pre)[e]'(by rwa [known_length]) = (known C δ pre).getD e 0 := by
    simp [List.getD_eq_getElem?_getD, known_length, he]
  simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, det_bind, det_h5, det, e1, e2]
  unfold hidW at hkn ⊢
  unfold hidPt at hid hkn ⊢
  rw [← hkn, ← hid]
  cases hg : (C.gamma δ).getLsbD e <;> simp only [hk, hg, ite_true, ite_false, Bool.false_eq_true] <;>
    simp [BitVec.xor_assoc]

end HG
end Ctx
end Faest
