import Model.AW.OnDef
import Model.PW.TopC
/-! Facts for the jobs of step L1. -/
namespace E2E.AW.Dl.Jb
open Lean.Grind MM Fields Classical Skel Skel.U Skel.Dist Skel.Prog PF2 PW PB PB.Alg
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] unifT phNo HBat.v HBat.z Sig.sumTo bShare vShare zShare firstChalIx pickSeed muProg
variable {N : Nat} {O : Bytes → Y} {E : Env} {k : FKey} {n : Nat} {r : StS} {s : SL} {z : S3}

theorem find_map {α β : Type} (g : α → β) (p : β × Nat → Bool) (q : α × Nat → Bool) : ∀ (l : List α) (o : Nat), (∀ x ∈ l, ∀ j, p (g x, j) = q (x, j)) →
    ((l.map g).zipIdx o).find? p = ((l.zipIdx o).find? q).map fun x => (g x.1, x.2)
  | [], _, _ => rfl
  | x :: l, o, h => by
    simp only [List.map_cons, List.zipIdx_cons, List.find?_cons, h x List.mem_cons_self]
    cases q (x, o)
    · exact find_map g p q l _ fun y m => h y (List.mem_cons_of_mem _ m)
    · rfl
theorem look3 {l : List (PhH × Ph × P3)} (e1 : r.h.phs = l.map (·.1)) (e2 : s.phs = l.map (·.2.1)) (e3 : z.1.phs = l.map (·.2.2))
    (e4 : ∀ x ∈ l, PRel O E k r x) (zb : z.1.bats = r.h.bats) {b B m d V sh} (c1 : r.h.bats[b]? = some B) (c2 : r.rd b = some (m, d, V))
    (c3 : r.h.kr.e = some sh) (I : List Nat) : (r.h.at b I = none ∧ s.at b I = none) ∨ ∃ φ p t j, r.h.at b I = some (φ, j) ∧ s.at b I = some (p, j) ∧
      z.1.at b I = some (B, t, j) ∧ l[j]? = some (φ, p, t) ∧ φ.b = b ∧ φ.I = I ∧ PhRel O E k sh B V φ p t := by
  have a1 := find_map (·.1) (fun x : PhH × Nat => decide (x.1.b = b ∧ x.1.I = I)) (fun x => decide (x.1.1.b = b ∧ x.1.1.I = I)) l 0 fun _ _ _ => rfl
  have a2 := find_map (·.2.1) (fun x : Ph × Nat => decide (x.1.b = b ∧ x.1.I = I)) (fun x => decide (x.1.1.b = b ∧ x.1.1.I = I)) l 0 fun x q _ => by
    obtain ⟨_, _, _, _, _, _, _, _, w⟩ := e4 x q; simp only [w.b.1, w.I.1]
  have a3 := find_map (·.2.2) (fun x : P3 × Nat => decide (x.1.b = b ∧ x.1.I = I)) (fun x => decide (x.1.1.b = b ∧ x.1.1.I = I)) l 0 fun x q _ => by
    obtain ⟨_, _, _, _, _, _, _, _, w⟩ := e4 x q; simp only [w.b.2, w.I.2]
  unfold StH.at SL.at St3.at
  rw [e1, e2, e3, a1, a2, a3, zb, c1]
  cases e : l.zipIdx.find? fun x => decide (x.1.1.b = b ∧ x.1.1.I = I) with
  | none => exact .inl ⟨rfl, rfl⟩
  | some x =>
    have g := List.mem_zipIdx_iff_getElem?.1 (List.mem_of_find?_eq_some e)
    have y := _root_.of_decide_eq_true (List.find?_some (p := fun x : (PhH × Ph × P3) × Nat => decide (x.1.1.b = b ∧ x.1.1.I = I)) e)
    obtain ⟨B', m', d', V', sh', b1, b2, b3, w⟩ := e4 _ (List.mem_of_getElem? g)
    rw [y.1] at b1 b2
    cases c1.symm.trans b1; cases c2.symm.trans b2; cases c3.symm.trans b3
    exact .inr ⟨_, _, _, _, rfl, rfl, rfl, g, y.1, y.2, w⟩
theorem log_mono {L : List (Us N → Ob)} (h : ∀ o ∈ L, Stable E k r s o) (p t M) (q : List Ph)
    (e : ∀ x ∈ s.phs, ∃ x' ∈ q, x'.b = x.b ∧ x'.I = x.I ∧ ∀ y, x.y = some y → x'.y = some y) :
    ∀ o ∈ L, Stable E k { r with h := { r.h with phs := p, ret := t, msgs := M } } { s with phs := q } o := fun o m =>
  (h o m).mono fun x F c => by
    obtain ⟨_ | _, b⟩ := x
    · exact ⟨⟨F.a, c⟩, fun _ w => w, fun φ ⟨a, w, d, g⟩ => ⟨a, w, d, by cases w <;> exact g⟩⟩
    · refine ⟨⟨F.a, c⟩, fun _ w => w, fun φ w => w.imp id fun ⟨x, a1, a2, a3⟩ => ?_⟩
      obtain ⟨x', b1, b2, b3, b4⟩ := e x a1
      exact ⟨x', b1, b2.trans a2, b3 ▸ a3.imp id fun ⟨cs, v, js, y, B, w, d1, d2⟩ => ⟨cs, v, js, y, B, w, b4 _ d1, d2⟩⟩
theorem rows_self (B : HBat) (V : Views) (I cs) : rowsOf k B I ((V.vt.drop (3 * phNo I)).take (nonces I).length)
    (((V.vt.drop (3 * phNo I)).take (nonces I).length).map B.d.nonceKit) cs = rowsT k B V I cs := by
  have e : ∀ ts : List Nat, setKit B.d.nonceKit ts (ts.map B.d.nonceKit) = B.d.nonceKit := fun ts => funext fun t => by
    unfold setKit; split
    · next m =>
      have l := List.idxOf_lt_length_of_mem m
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem l, List.getElem_idxOf]; rfl
    · rfl
  unfold rowsOf; simp only [e]; rfl
theorem ts_mem {vt : List Nat} {p c t : Nat} (h : c ≤ 3) (m : t ∈ (vt.drop (3 * p)).take c) : ∃ j, j < 3 ∧ vt[3 * p + j]? = some t := by
  obtain ⟨j, e⟩ := List.getElem?_of_mem m
  rw [List.getElem?_take] at e
  split at e
  · exact ⟨j, by omega, by rwa [List.getElem?_drop] at e⟩
  · cases e
theorem psi_ok (h : Ps O E k r s z) {b B m d V a} (c : Rdy r s b B m d V a) (K : B.K = 32) {I : List Nat} (g : Shape I ∧ phNo I < min nPh (V.vt.length / 3) ∧
    (∀ φ ∈ r.h.phs, φ.b = b → ∀ c ∈ I, c ∉ φ.I) ∧ ∀ c ∈ I.dropLast, 32 ≤ c → (b, c) ∈ r.h.ret) :
    PsiOk B.K b I ((V.vt.drop (3 * phNo I)).take (nonces I).length) (z.1.phs.map fun φ => (φ.b, φ.I, φ.ts)) z.1.ret := by
  obtain ⟨g1, g2, g3, g4⟩ := g
  obtain ⟨l, e1, -, e3, e4⟩ := h.phs
  have n3 := Tp.nonces_le g1
  refine ⟨g1, by omega, fun x q => ?_, by rw [List.length_take, List.length_drop]; omega,
    (c.ok.vt.1.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _),
    fun t q => (c.ok.vt.2 t (List.mem_of_mem_drop (List.mem_of_mem_take q))).1, fun y q e => ?_, h.ret ▸ g4⟩
  · obtain ⟨w, -, rfl⟩ := List.mem_map.1 q; omega
  · obtain ⟨t, q1, rfl⟩ := List.mem_map.1 q
    have sp := h.codes.shape t q1
    rw [e3] at q1
    obtain ⟨x, q2, rfl⟩ := List.mem_map.1 q1
    obtain ⟨B', m', d', V', sh, -, b2, -, w⟩ := e4 x q2
    have eb : x.1.b = b := w.b.2.symm.trans e
    rw [eb] at b2; cases c.l.symm.trans b2
    have dj := g3 x.1 (e1 ▸ List.mem_map_of_mem q2) eb
    rw [w.I.2] at sp
    refine ⟨w.I.2 ▸ dj, fun t m1 m2 => ?_⟩
    dsimp only at m2; rw [w.ts] at m2
    obtain ⟨j1, l1, f1⟩ := ts_mem n3 m1
    obtain ⟨j2, l2, f2⟩ := ts_mem (Tp.nonces_le sp) m2
    obtain ⟨c1, c2⟩ := List.getElem?_eq_some_iff.1 f1
    obtain ⟨d1, d2⟩ := List.getElem?_eq_some_iff.1 f2
    have := (List.getElem_inj c.ok.vt.1).1 (c2.trans d2.symm)
    exact dj _ (Bk.shape_last g1) (Bk.last_eq g1 sp (by omega) ▸ Bk.shape_last sp)
theorem e_psi {b B sh I M ts} (V : Views) (hb : z.1.bats[b]? = some B) (he : z.2.1.e = some sh)
    (ok : PsiOk B.K b I ts (z.1.phs.map fun φ => (φ.b, φ.I, φ.ts)) z.1.ret) (G : A2 × S3 → Rat) :
    (under O (fun3e E k n z (.psi b I M V.kn ts))).E G = G (.p (tab 10 fun e => (B.d.ex (8192 * phNo I + e) : FP)),
      { z.1 with phs := z.1.phs ++ [⟨b, I, ts, (Tp.picked O E k sh B V M (tab 10 fun e => (B.d.ex (8192 * phNo I + e) : FP)) I).map
        (rowsOf k B I ts (ts.map B.d.nonceKit))⟩] }, z.2.1, M :: z.2.2) := by
  simp only [fun3e, hb, he]
  rw [if_neg (not_not_intro ok), under_map, under_bind, Tp.under_mu, under_pickSeed]
  simp only [Tp.picked, Option.map_map]; rfl
theorem e_chalIx {b I B t j w} (h : z.1.at b I = some (B, t, j)) (e : t.rows = some w) (G : A2 × S3 → Rat) :
    (under O (fun3e E k n z (.chalIx b I))).E G = G (.terms (w.map Prod.fst) (firstChalIx (w.map (·.2.1))) (zOpen w), z) := by
  simp only [fun3e, fun3, St3.chalIx, h, Option.bind_some, e, Option.map_some, via, under_map, under_ret]
theorem e_key {b I B t j w g} (h : z.1.at b I = some (B, t, j)) (e : t.rows = some w) (c : firstChalIx (w.map (·.2.1)) = some g) (G : A2 × S3 → Rat) :
    (under O (fun3e E k n z (.key b I g))).E G = G (.bit true, { z.1 with ret := (back I g).map (b, ·) ++ z.1.ret }, z.2) := by
  simp only [fun3e, fun3, St3.key, h, Option.bind_some, e, c, if_true, via, under_map, under_ret]
theorem chalIx_eq (B : HBat) (V : Views) (I cs) : chalIxOf k B V I cs = firstChalIx ((rowsT k B V I cs).map (·.2.1)) := by
  unfold chalIxOf rowsT; rw [List.map_map]; rfl
attribute [local irreducible] tab
theorem forms_low (F : Lin → Vec) (I cs L js) {j : Nat} (h : j < 3) (o : sOf js j / 3 = j) : ((forms I cs L js).map F).getD j .nil = F (.bit L j) := by
  rw [forms, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_append_left (by rw [tab_len]; exact h)]
  unfold tab
  rw [List.getElem?_map, List.getElem?_range h]
  simp only [Option.map_some, Option.getD_some, if_pos o]
theorem forms_high (F : Lin → Vec) (I cs L js) (j : Nat) : ((forms I cs L js).map F).getD (3 + j) .nil =
    ((js.toList.map fun g => F (.zed ((nonces I).getD (g / 2) 0) (cs.getD g 0)))[j]?).getD .nil := by
  rw [forms, List.getD_eq_getElem?_getD, List.map_append, List.getElem?_append_right (by rw [List.length_map, tab_len]; omega), List.length_map,
    tab_len, Nat.add_sub_cancel_left, List.map_map]; rfl
theorem ar_d (e : FP) : 0 - 0 = 0 + 0 * e := by grind
/-- The answer of data. -/
theorem data_eq {B : HBat} {V : Views} (K : B.K = 32) (rg : ∀ t c, (B.d.nonceKit t).r c < 16291530649) {I cs} (n3 : (nonces I).length ≤ 3)
    (l : cs.length = 2 * (nonces I).length) (lw : ∀ y ∈ V.rows I cs, y.1 < 32 ∧ y.2.1 < 160 ∧ V.live (y.2.1 / 2) = true) (v kv : Id → Sec) (C : List Id)
    {L js} (hL : L = ((V.rows I cs).map (·.2.1)).zip ((rowsT k B V I cs).map (·.1))) (hj : js = firstChalIx ((rowsT k B V I cs).map (·.2.1))) :
    dataOf (fun j => (v j).add ((hidB k B.f B.K V.live V.ins B.xk B.d).at C j)) (fun j => (kv j).add ((hk k).at C j)) I cs (V.opens k B I cs) js =
      ⟨cs, L, js, fun j i => if sOf js j / 3 = j then (((forms I cs L js).map (Lin.ev E (v i) (kv i))).getD j .nil).p.headD 0 +
        cOf (sOf js j) * ell ptP C (ptP i) else 0,
       fun i => ((((forms I cs L js).map (Lin.ev E (v i) (kv i))).getD 3 .nil).plus ⟨[], zOpen (rowsT k B V I cs)⟩ C i).q⟩ := by
  have e1 : V.opens k B I cs = L := by rw [hL, rowsT, List.map_map, List.zip_map']; rfl
  have bt : ∀ c ∈ (rowsT k B V I cs).map (·.2.1), c = 0 ∨ c = 1 := fun c q => by
    simp only [rowsT, List.map_map, List.mem_map] at q
    obtain ⟨w, -, rfl⟩ := q
    simp only [Function.comp, HBat.bit, Sig.iv]; split <;> simp
  have ln : (V.rows I cs).length = cs.length := by simp only [Views.rows, withKits, List.length_map, List.length_zipIdx]
  have op : ∀ g, js = some g → g < cs.length := fun g q => Nat.lt_of_not_le fun c => by
    have := chalIx_one bt (hj.symm.trans q)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp only [rowsT, List.length_map, ln]; exact c)] at this
    exact absurd (show (0 : FP) = 1 from this) (by decide)
  unfold dataOf
  rw [e1]
  refine congr (congrArg _ (funext fun j => funext fun i => ?_)) (funext fun i => ?_)
  · split
    · next o =>
      by_cases c : j < 3
      · have b := bits_of bt c (hj ▸ o)
        rw [← hj, rowsT, List.map_map] at b
        rw [forms_low _ _ _ _ _ c o, ← b, ← e1]
        simp only [Lin.ev, List.headD_cons, Views.opens, List.map_map]
        rw [← Fm.bOf_lc]
        exact congrArg (bOf · j) (List.map_congr_left fun x q => (bShare_lc' (v i) _ (hidB k B.f B.K V.live V.ins B.xk B.d) _ (fun _ _ => rfl) _
          (by have := lw x q; show x.2.1 < 160; omega)).trans (congrArg (_ + · * _) (hid_b' k B _ _ _ ⟨by have := lw x q; omega, (lw x q).2.2⟩ (rg _ _))))
      · have ll : L.length ≤ 6 := by rw [← e1, Views.opens, List.length_map, ln]; omega
        cases js with
        | some g => have := op g rfl; simp only [sOf] at o; split at o <;> omega
        | none =>
          have := forms_high (Lin.ev E (v i) (kv i)) I cs L none (j - 3)
          rw [show 3 + (j - 3) = j by omega] at this
          rw [this, bOf, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [List.length_map]; omega),
            List.getElem?_eq_none (by rw [List.length_map]; omega), show cOf (sOf none j) = 0 from if_pos (by simp only [sOf]; omega)]
          exact ar_d _
    · rfl
  · rw [forms_high _ _ _ _ _ 0]
    cases js with
    | none => rfl
    | some g =>
      have a := congrArg Vec.q (entry (E := E) (.zed ((nonces I).getD (g / 2) 0) (cs.getD g 0)) trivial (v i) (kv i)
        (hidB k B.f B.K V.live V.ins B.xk B.d) (hk k) C i)
      obtain ⟨t, q⟩ := Fm.z_at I ((V.vt.drop (3 * phNo I)).take (nonces I).length) cs
        (fun x => (B.v k x.1 x.2.1 x.2.2, B.bit k x.1 x.2.1 x.2.2, B.z k x.1 x.2.2)) (op g rfl)
      have y : zOpen (rowsT k B V I cs) = tab 1792 (B.z k ((nonces I).getD (g / 2) 0) (cs.getD g 0)) := by
        unfold zOpen; rw [← hj]; exact congrArg (tab 1792) q
      rw [y, ← hid_z' k B V.live V.ins (K ▸ getD_lt (fun y q => by obtain ⟨w, -, rfl⟩ := List.mem_map.1 q; omega) (by decide) _)]
      exact a

end E2E.AW.Dl.Jb
