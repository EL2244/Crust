import FreeLane.IsolationCoinLift
/-! The tree VI follows refI and is sound. -/
open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace TowerProofs.ReferenceVerifier
open IP IndexMaps Cx Fmt
attribute [local irreducible] instFintypeQ
variable {Msg Cell γ : Type} [Fintype Cell] {C : Cx Msg Cell}
theorem gt_D (A : Array Tm) (i) : gt (A.map C.D) i = C.D (gt A i) := by simp only [gt, Array.getD_eq_getD_getElem?, Array.getElem?_map]; cases A[i]? <;> rfl
theorem ex1_D : ∀ p (A : Array Tm), ex1 p (A.map C.D) = (ex1 p A).map C.D
  | [], _ => rfl
  | o :: p, A => by
    have := fun x => ex1_D p (A.push x)
    simp only [ex1, List.foldl_cons, Array.map_push] at this ⊢; rw [← this]; congr 2
    cases o <;> simp only [Al.con, Al.sum, Al.view, Al.frb, Al.dot, D_sum, D_dot, D_fr, List.map_map, Function.comp_def, gt_D, funext (gt_D A)] <;> rfl
theorem ex2_D (O : Array Tm) : ∀ p (A : Array Tm), ex2 (O.map C.D) p (A.map C.D) = (ex2 O p A).map C.D
  | [], _ => rfl
  | o :: p, A => by
    have := fun x => ex2_D O p (A.push x)
    simp only [ex2, List.foldl_cons, Array.map_push] at this ⊢; rw [← this]; congr 2
    simp only [Al.con, Al.dot, D_dot, List.map_map, Function.comp_def, gt_D]; rfl
theorem ph_D (t : LV) (a) : ph (C.dl t) (C.D a) = C.D (ph t a) := by
  simp only [ph, Al.con, Al.dot, Al.view, D_dot, dl, ← List.map_take, List.zipIdx_map, List.map_map, Function.comp_def, Prod.map, id, List.map_nil, List.sum_nil, zero_add]; rfl
def sD (C : Cx Msg Cell) (s : Array Tm × (ℕ → Tm)) : Array Q × (ℕ → Q) := (s.1.map C.D, fun i => C.D (s.2 i))
theorem upd_D (d : Dr) {m : LV} (l : m.length = d.nw) (c s) : upd d ((R d.nw).map (C.dK (C.enc (C.dl m)))) (C.D c) (sD C s) = sD C (upd d m c s) := by
  rw [show (R d.nw).map (C.dK (C.enc (C.dl m))) = C.dl m from List.ext_getElem (by simp [R, dl, l]) fun i _ u => by simp [R, C.dec, u]]
  simp only [upd, sD, dl, apply_ite C.D]; congr 1; apply Array.ext'; simp
theorem seg_tr : ∀ l s, C.Tr γ (segG l s) (segT C.c C.dK l (sD C s)) fun a b => b = sD C a
  | [], _ => tr_ret rfl
  | d :: l, s => tr_snd fun m e => tr_raw (lab := 0) (π := (· 0)) fun o _ w hw => by rw [hw 0 one_pos, upd_D d e]; exact seg_tr l _
namespace Vk
variable (k : Vk) (J : Lnx)
def lanesI (z : (ℕ → List (ℕ × Tm)) × LV) (s : St) (e nu : Array Tm) (io : ℕ) (wz : LV) : LV := (R 25).map fun l => dot ((k.mle (z.1 io) e l, cm (ip z.2 wz)) :: (grp ((k.grK s e nu).flatMap fun q => let x := dot q.2
  q.1.tail.zipIdx.filterMap fun (l, u) => if l = 2 ^ 32 - 1 then none else some ([l, q.1.head!, u / 2], x))).filterMap fun q =>
    if q.1.head! = 2 * l + io then some (sum q.2, cm (sum (wz.zipIdx.map fun (w, z) => .sc (k.P.mp[q.1[1]!]!)[64 * q.1[2]! + z]! w))) else none)
def frontI (S : LV) : G (Tm × (LV → Tm)) := k.swG J >>= fun z =>
  rep (fun i => k.stage (k.DM - i)) k.DM 0 (z.1.take (k.f.gg + 3), z.2.1, k.P.az.zipIdx.foldl (fun a (w, i) => a.modify w ((k.nuT z.1)[i]! :: ·)) (k.P.w.map fun _ => []), k.P.w.map fun _ => []) >>= fun x =>
  let p := k.pull 0 x.2.1 x.2.2; k.f.rounds (k.LC + 6) (k.vT S x.1 (k.nuT z.1) p.1 p.2) >>= fun r => let rb := r.1.reverse; let ln := k.lanesI z.2.2 p.2 (eqt rb (64 * k.f.nU)).toArray (k.nuT z.1)
  rcv 1 >>= fun v1 => (k.laur (r.2 + g v1 0) >>= fun t => k.klay 24 t.1 t.2.1 (kaps t.2.2 (ln 1 (pw t.2.2 64))) (eqt (x.1.drop (k.f.gg + 1))) (eqt (sl rb k.LC 6 ++ [g x.1 k.f.gg])) (x.1.take k.f.gg ++ rb.take k.LC)
    ((eqt (rb.take k.LC) k.f.nU).take k.f.neu)) >>= fun y => k.f.ch 0 >>= fun m => k.f.rounds 11 (dot [(m, y.1)] (g v1 0)) >>= fun xi => rcv 2 >>= fun a =>
  ck [(ip (eqt (xi.1.take 5) 25) (ln 0 (eqt (xi.1.drop 5))), g a 0), (m * ip (eqt (xi.1.take 5) 25) (lt y.2[0]! ((R 64).map fun i => ip (y.2[1]!.rotateLeft i) (eqt (xi.1.drop 5)))), g a 1)] xi.2 >>= fun _ =>
  k.f.ch 0 >>= fun n => rcv 32 >>= fun s => ck [(n, g a 1)] (ip (eqt ([3, 4, 8, 9, 10].map (g xi.1))) s + g a 0) >>= fun _ => k.f.coins 0 32 >>= fun sg => pure (k.f.v0 s sg, k.cjT x.1 rb xi.1 sg n y.2)
def run3 (q : Lv) : G (LV × LV × LV) := k.f.pins 0 0 q >>= fun P => new k.f.ns (.stm 1 · k.f.ns) >>= fun S => say (.lag 128) >>= fun _ => k.frontI J S >>= fun b =>
  (k.f.levels k.f.lv 0 P [] b.1 >>= k.f.tl (fun _ => []) fun GV => [(1, b.2 GV)]) >>= fun z => pure (S, z)
attribute [local irreducible] grp eqt levels klay rep pw pull Vk.fin Fmt.rounds Fmt.pins laur lt kaps Fmt.pubs R mat swG Vk.mle in
theorem runI_eq : k.runI J = k.run3 J (k.f.lv.headD ⟨0, 0, 0, 0, 0, 0, 0⟩) >>= fun z => pure z.1 := by
  unfold runI run3 frontI pcs tl v0 vT nuT hfT lanesI grK lwT cjT etT T0 icT
  simp only [G.assoc, G.pure_bind, List.nil_append]; rfl
noncomputable def VI (c : Coin Cell) (dK : Msg → ℕ → Q) (q : Lv) (r : List Lv) (p : LvC ⊕ UdC) (s : List LvC) :=
  (k.rk c dK).VXP (k.core c dK (lv0 c dK k.f q p) (lvs c dK k.f 1 r s)) k.f.X (k.preT c dK J) (lv0 c dK k.f q p) (lvs c dK k.f 1 r s)
variable {k J} {q r p s}
theorem sw_tr : C.Tr γ (k.swG J) (k.preT C.c C.dK J) fun z p => z.1.length = k.f.gg + 3 + k.NRB ∧ p = k.post (C.dl z.1, C.D z.2.1, fun io => (z.2.2.1 io).map fun x => (x.1, C.D x.2), C.dl z.2.2.2) := by
  have := seg_tr (C := C) (γ := γ) J.a (#[], fun _ => 0); rw [show sD C (#[], fun _ => 0) = (#[], fun _ => 0) by simp [sD]] at this
  refine this.bind ?_
  rintro s _ rfl
  refine tr_snd fun m e => tr_raw (lab := 0) (π := (· 0)) fun o _ w hw => ?_
  rw [hw 0 one_pos, upd_D _ e]
  refine (seg_tr _ _).bind ?_
  rintro u _ rfl
  refine tr_raw (lab := 0) (π := fun w (i : Fin (k.NRB + 1)) => w (if i.1 = 0 then k.NRB else i - 1)) fun n l w hw => tr_ret ⟨by simp [sw, l], congrArg _ ?_⟩
  have e1 : (List.ofFn fun i : Fin (k.NRB + 1) => w (if i.1 = 0 then k.NRB else i - 1)).tail ++ [w (if (0 : Fin (k.NRB + 1)).1 = 0 then k.NRB else (0 : Fin (k.NRB + 1)) - 1)] = C.dl n := List.ext_getElem (by simp [dl, l]) fun i a b => by
    have a : i < k.NRB + 1 := by simpa [dl, l] using b
    rw [← List.getD_eq_getElem _ 0 b, ← D_g, ← hw i a, List.getElem_append]; split
    · simp
    · next y => obtain rfl : i = k.NRB := by simp at y; omega
                simp
  have e2 : (R 128).map (C.D (g o 0) ^ ·) = C.dl (pw (g o 0) 128) := have y := pw_spec (C := C) (g o 0) (show 0 < 128 by omega); List.ext_getElem (by simp [R, dl, y.1]) fun i a b => by
    rw [← List.getD_eq_getElem _ 0 b, ← D_g, y.2 i (by simpa [R] using a)]; simp [R]
  have e3 : ∀ (A : Array Tm) (l : LV), A.map C.D ++ C.dl l = (A ++ l).map C.D := fun A l => Array.ext' (by simp [dl])
  have e4 : ((List.range (k.f.gg + 3)).map fun i => C.D (ph (pw (g o 0) 128) (s.2 i))) = C.dl ((List.range (k.f.gg + 3)).map fun i => ph (pw (g o 0) 128) (s.2 i)) := by simp [dl]
  have e5 : ∀ a b : LV, C.dl a ++ C.dl b = C.dl (a ++ b) := fun _ _ => by simp [dl]
  have e6 : #[(C.dl n).getD k.NRB (Al.con 0)] = #[n.getD k.NRB (Al.con 0)].map C.D := by rw [show (C.dl n).getD k.NRB (Al.con 0) = _ from (D_g n _).symm]; simp [g]; rfl
  dsimp only; rw [e1, e2]
  simp only [sw, sD, ph_D, e4, e5, e3, e6, ex1_D, ex2_D, gt_D, funext (gt_D _)]
  simp only [dl, List.map_append, List.map_take, List.map_map, Function.comp_def]
theorem lanesI_D (z : (ℕ → List (ℕ × Tm)) × LV) (h : k.Sched) {s e nu io l} {wz : LV} {w E : ℕ → Q} (a : ∀ i ∈ k.ord, C.D (fin s i).1 = (k.fw w).2 i) (b : ∀ i < k.fx.size, C.D nu[k.P.az.length + i]! = w (k.P.w.size + i))
    (c : ∀ t < 64 * k.f.nU, C.D e[t]! = E t) (d : wz.length = 64 ∧ l < 25 ∧ io < 2) : C.D (g (k.lanesI z s e nu io wz) l) =
      ∑ y ∈ range 64, (∑ t ∈ range (2 ^ (k.LC + 6)), E t * (k.vw w (50 * t + (2 * l + io)) y + aw (64 * k.f.nU) ((z.1 io).map fun x => (x.1, C.D x.2)) t l * (C.dl z.2).getD y 0)) * C.D (g wz y) := by
  have e1 : C.D (g (k.lanesI z s e nu io wz) l) = C.D (k.mle (z.1 io) e l) * C.D (ip z.2 wz) + C.D (g (k.lanesT s e nu io wz) l) := by
    rw [lanesI, lanesT, R, g_map _ d.2.1, g_map _ d.2.1]; rfl
  have e2 : C.D (k.mle (z.1 io) e l) = ∑ t ∈ range (2 ^ (k.LC + 6)), E t * aw (64 * k.f.nU) ((z.1 io).map fun x => (x.1, C.D x.2)) t l := by
    have := h.az.2.2.2
    rw [Vk.mle, D_dot, D_0, add_zero]
    induction z.1 io with
    | nil => simp [aw]
    | cons x u ih =>
      simp only [aw, List.map_cons, List.sum_cons, mul_add, sum_add_distrib, List.filterMap_cons] at ih ⊢; rw [← ih]
      by_cases y : x.1 / 2 % 25 = l ∧ x.1 / 50 < 64 * k.f.nU
      · simp only [y, and_self, if_true, true_and, mul_ite, mul_zero, sum_ite_eq, mem_range, show x.1 / 50 < 2 ^ (k.LC + 6) by rw [pow_add]; omega, List.map_cons, List.sum_cons, c _ y.2]; rw [mul_comm]
      · simp only [y, if_false, false_and, mul_zero, sum_const_zero, zero_add]
  rw [e1, e2, lanes_D h a b c d, D_ip _ _ _ _ 64 (by omega), D_0, add_zero, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun y _ => by simp only [mul_add, sum_add_distrib, ← mul_assoc, ← sum_mul, D_g z.2]; ring
theorem safeI {c : Coin Cell} (dK : Msg → ℕ → Q) (h : k.GoodU q r p s) (m : 4096 ≤ c.n) (hJ : k.lnOk J = true) : IOP.Safe (1 / 2 ^ (128 + k.f.X)) (fun T o => let N := k.core c dK (lv0 c dK k.f q p) (lvs c dK k.f 1 r s)
    (T[1]?.bind fun t => t 0) = some o.1 ∧ ∀ j < 2 ^ (k.f.gg + 3), let ln := lnOf ((k.rk c dK).In N (N.X T o) j) ((k.rk c dK).Out N (N.X T o) j)
      k.P.Sat ln (pubK (dK o.1) (k.ni * k.nat j)) (k.wval ln (pubK (dK o.1) (k.ni * k.nat j))) ∧ ∀ t < 64 * k.f.neu, (KeccakPrograms.gate ln t).2 = KeccakPerm.f (KeccakPrograms.gate ln t).1) (k.VI J c dK q r p s) [] := by
  have n := h.num; have S := h.sch
  obtain ⟨o, ex⟩ : (k.core c dK (lv0 c dK k.f q p) (lvs c dK k.f 1 r s)).OK (1 / 2 ^ (128 + k.f.X)) ∧ ∀ l ∈ lv0 c dK k.f q p :: lvs c dK k.f 1 r s, l.Exact := by
    have b := h.lv.2.2
    cases p with
    | inl p =>
      obtain ⟨a, b, _, d, e, x, y, u⟩ := b
      have o := Coin.lvC_ok (fun s => decQ k.f 0 7 (dK s)) a b d (e.fit m)
      have i := lvs_ok dK m 1 r s (lv0 c dK k.f q (.inl p)).toLv (by show Up k.f p.k (8 + 2 + (p.nv - 10)) r s; rwa [Nat.add_sub_cancel' d])
      exact ⟨c.core_ok n.1 m ⟨n4_bits _ _ _, Nat.zero_le _⟩ ⟨rfl, by show p.R + (8 + 2 + (p.nv - 10)) = 6 + (k.f.LN + 10); omega⟩ (fun _ _ => decQ_fix k.f h.con.1 7 _ _) (e.1 ▸ o.1) i.1, List.forall_mem_cons.mpr ⟨o.2, i.2⟩⟩
    | inr p =>
      obtain ⟨a, _, e, x, y, u⟩ := b
      have o := Coin.lvF_ok (fun s => decQ k.f 0 p.R (dK s)) a (e.fit m)
      have i := lvs_ok dK m 1 r s (lv0 c dK k.f q (.inr p)).toLv u
      exact ⟨c.core_ok n.1 m ⟨n4_bits _ _ _, Nat.zero_le _⟩ ⟨rfl, by show p.R + p.nv = 6 + (k.f.LN + 10); omega⟩ (fun _ _ => decQ_fix k.f h.con.1 7 _ _) (e.1 ▸ o.1) i.1, List.forall_mem_cons.mpr ⟨o.2, i.2⟩⟩
  have ro := rk_ok dK h m (lv0 c dK k.f q p) (lvs c dK k.f 1 r s)
  refine IOP.Safe.mono le_rfl (fun T a _ y => ⟨y.1, fun j l => ?_⟩) (RK.vxp_sim _ _ _ o (fun _ _ => rfl) rfl rfl ex _ _ _ (RK.soundF o (RK.frontP_safe ro o (pre_ok c dK hJ n.1 m))))
  generalize k.core c dK _ _ = N at *
  have hW : ∀ J u, Bit (N.X T a J u) := fun _ _ => o.cd _ _
  generalize N.X T a = W at *
  intro ln
  have row : ∀ i < 2 ^ k.NRB, ∀ t < k.P.w.size + k.P.fx.length, (if i < k.P.az.length then k.P.az.getD i 0 else k.P.w.size + (i - k.P.az.length)) = t → k.tabl ln (pubK (dK a.1) (k.ni * k.nat j)) k.DM t = 0 := fun i u t v e => by
    have := y.2 j l i u; simp only [rk, e, TowerProofs.dot, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_range, v, if_true, R, List.length_map, List.length_range] at this; exact this
  have az := S.az
  refine ⟨⟨fun i x e => wval_eq S _ _ e, fun i u => ?_, fun x u => ?_⟩, fun t u => funext fun i => BitVec.eq_of_getLsbD_eq fun z v => ?_⟩
  · obtain ⟨t, v, rfl⟩ := List.getElem_of_mem u
    rw [← tabl_val S _ _ (l := k.DM) (az.1 _ u) (by simp [Pl])]; exact row t (by omega) _ (by have := lt_size S (az.1 _ u); omega) (by simp [v])
  · obtain ⟨t, v, rfl⟩ := List.getElem_of_mem u
    simpa [tabl, v, CharTwo.add_eq_zero] using row (k.P.az.length + t) (by omega) (k.P.w.size + t) (by omega) (by simp)
  have lb := fun L z (v : z < 64) => lnOf_bit (a := (k.rk c dK).In N W j) (b := (k.rk c dK).Out N W j) (fun _ _ => rd_bit hW _ _) (fun _ _ => RK.St_bit ro hW ..) L v
  have pl : (k.rk c dK).pl ((k.rk c dK).fi j t).1 ((k.rk c dK).fi j t).2.1 ((k.rk c dK).fi j t).2.2 = (k.rk c dK).pi j t ∧ ((k.rk c dK).pi j t).isSome := by
    simp only [rk, dm (brev_lt k.f.gg _), brev_brev (show t / 64 < 2 ^ k.LC by omega), brev_brev (Nat.mod_lt j (Nat.two_pow_pos _)), if_pos (show t / 64 < k.f.neu by omega), if_pos (show t / 64 < k.f.nU by omega)]; simp
  have := RK.kec_join (isKec dK) (N := N) (W := W) (pl.1 ▸ pl.2) (l := List.ofFn (KeccakPrograms.gate ln t).1) (fun u w z v => by
    rw [List.getD_eq_getElem _ _ (by simpa using w), List.getElem_ofFn, RK.St]; dsimp only; rw [pl.1]
    refine ((lb _ z v).trans ?_).symm
    rw [if_pos (by simp only; omega), show (50 * t + 2 * u) / 50 = t by omega, show (50 * t + 2 * u) % 50 / 2 = u by omega]; rfl) i i.2 z v
  have e := lb (50 * t + 2 * i + 1) z v
  rw [if_neg (by omega), show (50 * t + 2 * i + 1) / 50 = t by omega, show (50 * t + 2 * i + 1) % 50 / 2 = i by omega] at e
  have inj : ∀ x y : Bool, (toK x : Q) = toK y → x = y := fun x y => by cases x <;> cases y <;> simp [toK]
  exact inj _ _ (e.trans this)
attribute [local irreducible] grp eqt klay pw pull Vk.fin laur lt kaps Fmt.pubs mat lanesI aw swG preT stages TowerProofs.laur kcore RK.layers vw pullQ eql prm IX in
set_option maxHeartbeats 400000 in
theorem frontI_tr (h : k.GoodU q r p s) (kl : k.KlayTr C γ) (L0 Ls) {S : LV} (lS : S.length = k.f.ns) (hS : ∀ i < k.f.ns, C.dK C.x i = C.D (g S i)) :
    C.Tr γ (k.frontI J S) ((k.rk C.c C.dK).frontPX (k.core C.c C.dK L0 Ls) k.f.X (k.preT C.c C.dK J) C.x) fun b z => z.2 = C.D b.1 ∧ ∀ GV : LV, GV.length = k.f.LN + 16 → z.1 (C.dl GV) = C.D (b.2 GV) := by
  have n := h.num; have H := h.sch; have az := H.az
  unfold frontI RK.frontPX RK.tailX
  generalize hl : (k.rk C.c C.dK).layers (k.core C.c C.dK L0 Ls) = LY
  dsimp only [rk, core, Coin.core]
  refine Tr.bind sw_tr ?_
  rintro ⟨rc, v0', wl, zl⟩ _ ⟨l, rfl⟩
  dsimp only [post] at l ⊢
  have e0 : ((R (k.f.gg + 3)).map fun i => (C.dl rc).getD (if i < k.f.gg then k.f.gg - 1 - i else i) 0) = prm C k.f.gg (rc.take (k.f.gg + 3)) := by
    unfold prm; exact List.map_congr_left fun i m => by have := List.mem_range.1 m; rw [D_g, dl, dl, List.map_take, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by split <;> omega)]
  obtain ⟨n1, n2⟩ := nu_D (C := C) (rc := rc) (o := k.f.gg + 3) (k.P.az.length + k.fx.size - 1) (by rw [l, Nat.add_sub_cancel_left]; omega)
  change ∀ i ≤ _, C.D (k.nuT rc)[i]! = _ at n2
  rw [e0]
  generalize k.nuT rc = nu, ten (mon ((C.dl rc).drop (k.f.gg + 3))) = t at n2 ⊢
  generalize hW : (fun u => ∑ i ∈ range (2 ^ k.NRB), t i * if (if i < k.P.az.length then k.P.az.getD i 0 else k.P.w.size + (i - k.P.az.length)) = u then 1 else 0) = W
  have za : ∀ i < k.P.az.length, k.P.az.getD i 0 < k.P.w.size := fun i o => lt_size H (az.1 _ (by simp [o]))
  have fx : ∀ i < k.fx.size, C.D nu[k.P.az.length + i]! = W (k.P.w.size + i) := fun i o => by
    rw [n2 _ (by omega), ← hW]; dsimp only
    rw [sum_eq_single (k.P.az.length + i) (fun j _ e => by rw [if_neg (by split_ifs with y; exacts [by have := za j y; omega, by omega]), mul_zero]) fun e => absurd (mem_range.mpr (by omega)) e]; simp
  obtain ⟨f1, f2⟩ := fold_mod C.D (·.1) (fun x : ℕ × ℕ => nu[x.2]!) k.P.az.zipIdx (k.P.w.map fun _ => [])
  have st := stages_tr (C := C) (γ := γ) H (w0 := fun i => W (k.P.w.size + i)) k.DM le_rfl (rc.take (k.f.gg + 3), v0', _, k.P.w.map fun _ => []) W (by simp [l]) ⟨⟨f1.trans (by simp), by simp⟩, fun _ => rfl, fun i o => ⟨by
    dsimp only; rw [(f2 i (by simpa using o)).1, WeightExact.zi_sum 0 fun x j => if x = i then C.D nu[j]! else 0, ← hW]; dsimp only
    rw [← sum_subset (range_mono (show k.P.az.length ≤ _ by omega)) fun j _ m => by rw [if_neg (mt mem_range.mpr m), if_neg (by omega), mul_zero]]
    simp only [o, SS, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem, Option.map_some, Option.getD_some, List.map_nil, List.sum_nil, zero_add, add_zero] at n2 ⊢
    exact sum_congr rfl fun j m => by have := mem_range.mp m; rw [if_pos this, n2 _ (by omega), mul_ite, mul_one, mul_zero], by simp [Pl]⟩⟩
  simp only [Nat.sub_self, D_0] at st
  refine Tr.bind (R := fun a b => a.1.length = k.f.gg + 3 ∧ b.1 = prm C k.f.gg a.1 ∧ b.2.2 = C.D a.2.1 ∧ Inv C k (fun i => W (k.P.w.size + i)) (k.Pl 0) a.2.2 b.2.1) (by exact st) ?_
  clear st f1 f2 n2 hW e0
  rintro x ⟨c1, w', c2'⟩ ⟨lx, h1, h2, iv⟩
  dsimp only at h1 h2 iv ⊢; subst h1 h2
  obtain ⟨p1, p2⟩ := pull_D H (v := x.2.1) (Nat.zero_le _) iv
  have fd := fun i (m : i ∈ k.ord) => fin_D p1 (lt_size H m)
  simp only [← iv.2.1] at fx
  have pe := prm_eq (C := C) lx
  have lt : ((C.dl x.1).take k.f.gg).reverse.length = k.f.gg := by simp [dl, lx]
  refine Tr.bind (R := C.RR (k.LC + 6)) ?_ ?_
  · have cs := fun a => (mle_cmul (prm C k.f.gg x.1) a fun _ => 1).trans (by rw [mle_one])
    simp only [mul_one] at cs
    refine rounds_tr _ _ ?_
    rw [vT, D_dot, D_sum, List.map_cons, List.sum_cons, p2, TowerProofs.mle, mle_add, ← TowerProofs.mle, ← TowerProofs.mle, cs, mle_ls, List.map_map, ← add_assoc, ← add_assoc, add_comm]
    refine congrArg₂ _ ?_ (congrArg _ (Eq.trans (sum_congr rfl fun i m => by rw [zero_add, fx i (az.2.2.1 ▸ mem_range.mp m)]) (WeightExact.zi_sum _ (fun (y : List ℕ × List ℕ × Q) i => y.2.2 * C.D nu[k.P.az.length + i]!) _ 0).symm))
    have fe : ∀ (f : ℕ → Option (Tm × Tm)) (F : Tm × Tm → Q) (l : List ℕ), ((l.filterMap f).map F).sum = (l.map fun x => (f x).elim 0 F).sum := fun f F l => by
      induction l with
      | nil => rfl
      | cons a l ih => rw [List.filterMap_cons, List.map_cons, List.sum_cons, ← ih]; cases f a <;> simp
    rw [fe]; refine congrArg _ (List.map_congr_left fun i m => ?_)
    obtain ⟨y, e, u⟩ := H.ord.2 i m
    cases y <;> simp only [e, Option.elim_none, Option.elim_some, cs]
    rename_i j
    rw [mle_cmul, fd i m]; congr 1
    rw [show ∀ l : LV, g l.tail j = g l (j + 1) from fun l => by cases l <;> rfl]
    refine Eq.trans ?_ ((WeightExact.d_pubs C.tv C.ρ { k.f with nm := 0, np := 4 * k.ni } (Nat.zero_le _)).2 (j + 1)).symm
    have := sum_app ((C.dl x.1).take k.f.gg).reverse ((C.dl x.1).drop k.f.gg) (n := 3) lt fun v a => v * SlotProgramsModel.q2 (pubK (C.dK C.x) (k.ni * k.nat a) j) 0
    rw [if_neg (Nat.succ_ne_zero _), mle_eq, TowerProofs.ip, prm_len, pe, this, lx, add_comm k.f.gg, pow_add, sum_split, sum_comm]
    refine sum_congr rfl fun a o => Eq.trans (sum_congr rfl fun b _ => by rw [nat, (dm (mem_range.mp o) b).1, (dm (mem_range.mp o) b).2]; rfl)
      ((sum_et ((C.dl x.1).drop k.f.gg) (by simp [dl, lx]) fun v b => et ((C.dl x.1).take k.f.gg) a * v * SlotProgramsModel.q2 (pubK (C.dK C.x) (k.ni * (b + 8 * a)) j) 0).trans (sum_congr rfl fun b z => ?_))
    have o := mem_range.mp o; have z := mem_range.mp z; have ns : 2 * (k.ni * (b + 8 * a)) + 2 * k.ni ≤ k.f.ns := by have := Nat.mul_le_mul_left k.ni (show 2 * (b + 8 * a) + 2 ≤ 2 ^ (k.f.gg + 4) by rw [pow_add]; omega); have := n.2.2.2.2.1; linarith
    have ee : (b + 2 ^ 3 * a) * (4 * k.ni) = 4 * (k.ni * (b + 8 * a)) := by ring
    rw [et_blk (by simp [lx]) _ _ z, List.length_map, lx, Nat.add_sub_cancel, mul_comm (et _ b), WeightExact.pubV, if_neg (by simp), if_pos (by simp; omega), ← WeightExact.d_g, g_flat (fun i => .view (hfT i)) _ _ (by simp only [ee]; omega)]
    refine congrArg _ (Eq.trans ?_ (view_hf _ _ (by omega)).symm)
    rw [pubK, hS _ (by omega)]; dsimp only
    rw [ee, show (0 + 4 * (k.ni * (b + 8 * a)) + (j + 1 - 1 - 0)) / 2 = 2 * (k.ni * (b + 8 * a)) + j / 2 by omega, show (0 + 4 * (k.ni * (b + 8 * a)) + (j + 1 - 1 - 0)) % 2 = j % 2 by omega]
  rintro b _ ⟨rfl, lb⟩
  have ln := fun io l wz d => lanesI_D (C := C) (wl, zl) H (e := (eqt b.1.reverse (64 * k.f.nU)).toArray) (io := io) (l := l) (wz := wz) (E := eqT (C.dl b.1)) fd fx (fun t o => by
    have := WeightExact.d_eql C.tv C.ρ b.1 o
    have lt : t < (eqt b.1.reverse (64 * k.f.nU)).length := by rw [WeightExact.l_eqt _ (by omega), List.length_reverse, lb, pow_add]; omega
    exact (congrArg C.D (by simp [g, eql, lt])).trans this) d
  have r0 : ((prm C k.f.gg x.1).take k.f.gg).reverse ++ ((C.dl b.1).drop 6).reverse = C.dl (x.1.take k.f.gg ++ b.1.reverse.take k.LC) := by
    rw [pe, List.take_left' lt, List.reverse_reverse]; simp [dl, List.take_reverse, lb]
  have q0 : ((prm C k.f.gg x.1).drop k.f.gg).take 1 ++ (C.dl b.1).take 6 = (C.dl (sl b.1.reverse k.LC 6 ++ [g x.1 k.f.gg])).reverse := by
    rw [pe, List.drop_left' lt, TowerProofs.Lv.drop_cons (by simp [dl, lx])]; simp [dl, sl, List.drop_reverse, lb, D_g, List.take_of_length_le]
  have t0 : (prm C k.f.gg x.1).drop (k.f.gg + 1) = C.dl (x.1.drop (k.f.gg + 1)) := by rw [pe, ← List.drop_drop, List.drop_left' lt]; simp [dl]
  have l7 : (sl b.1.reverse k.LC 6 ++ [g x.1 k.f.gg]).length = 7 := by simp [sl, lb]
  have l2 : (x.1.drop (k.f.gg + 1)).length = 2 := by simp [lx]
  have lr : (x.1.take k.f.gg ++ b.1.reverse.take k.LC).length = k.f.gg + k.LC := by simp [lx, lb]
  have dr : (C.dl (x.1.take k.f.gg ++ b.1.reverse.take k.LC)).drop k.f.gg = C.dl (b.1.reverse.take k.LC) := by rw [dl, List.map_append, List.drop_left' (by simp [lx])]; rfl
  have T0 := eqt_spec (C := C) (b.1.reverse.take k.LC) (show 0 < k.f.nU by omega)
  rw [show (b.1.reverse.take k.LC).length = k.LC by simp [lb], min_eq_left az.2.2.2] at T0
  have ins := fun X => RK.inst_ok (R := k.rk C.c C.dK) rfl X (prm_len (C := C) _ x.1) ((dl_len (C := C) b.1).trans (lb.trans (add_comm _ _)))
  rw [r0, q0, t0] at ins
  refine tr_snd (n := 1) fun v1 _ => ?_
  simp only [r0, q0, t0, dK_enc, ← D_add]; subst hl
  refine Tr.bind (R := k.KO C) ?_ ?_
  refine (kl L0 Ls 23 (by norm_num) _ (fun ti => k.lanesI (wl, zl) _ _ nu 1 (pw ti 64)) _ _ _ _ _ _ _ (fun i o => ((eqt_full _).2 i (by rwa [l2])).symm) ⟨by rw [(eqt_full (C := C) _).1, l7]; norm_num, fun d o => ((eqt_full _).2 d (by rwa [l7])).symm⟩
    (by simpa only [dl_len, l2, Nat.reducePow] using WeightExact.et_one (C.dl (x.1.drop (k.f.gg + 1)))) (by simpa only [dl_len, l7, Nat.reducePow, et] using WeightExact.et_one (C.dl (sl b.1.reverse k.LC 6 ++ [g x.1 k.f.gg]))) lr ?_ fun ti _ i o => ?_)
  · rw [D_sum, sum_g, dr, List.length_take_of_le (by omega)]
    exact sum_congr rfl fun u o => by have := mem_range.mp o; rw [← T0.2 u (by omega)]; simp [g, List.getElem?_take, this]
  · rw [ln 1 i _ ⟨(pw_spec (C := C) _ (by norm_num)).1, o, by norm_num⟩]
    exact sum_congr rfl fun z m => by rw [(pw_spec _ (by norm_num)).2 z (mem_range.mp m), mle_eq, dl_len, lb, brev_brev (n := 6) (mem_range.mp m)]; rfl
  rintro y ⟨_, U, _, _⟩ ⟨h1, h2, apw, E, L, rr, ey, lL, lrr, h3, hU⟩
  dsimp only at h1 h2 h3 hU ⊢; subst h1 h2 h3
  unfold batchX
  refine tr_ch (b := 0) fun mu => Tr.bind (R := C.RR 11) (by exact rounds_tr 11 _ (by simp [sum_range_succ, RK.clX, add_comm])) ?_
  rintro xi _ ⟨rfl, lxi⟩
  refine tr_snd (n := 2) fun a _ => tr_ck (fun z => c2 ?_) (tr_ch (b := 0) fun nn => tr_snd (n := 32) fun s ls => tr_ck (fun z => ?_)
    (tr_raw (b := 0 + k.f.X) (n := 32) (π := fun w (i : Fin 32) => w (if 0 = 1 then 32 - 1 - i else i)) fun sg l3 w hw => tr_ret ⟨?_, fun GV l4 => ?_⟩))
  · have z0 : TowerProofs.mle (C.dl xi.1) 0 = 0 := by simp [mle_eq, TowerProofs.ip]
    have u0 := push_ext IX (fun y => TowerProofs.mle (C.dl b.1) fun s => k.vw w' (50 * s + 2 * y.1) (brev 6 y.2) + aw (64 * k.f.nU) ((wl 0).map fun x => (x.1, C.D x.2)) s y.1 * (C.dl zl).getD (brev 6 y.2) 0) (fun y => some (brev 5 y.1 + 32 * y.2)) 11 0 _ ((dl_len (C := C) xi.1).trans lxi)
    have e5 := eqt_spec (C := C) (xi.1.take 5) (show 0 < 25 by norm_num); have e6 := eqt_full (C := C) (xi.1.drop 5)
    simp only [List.length_take, List.length_drop, lxi, show min 25 (2 ^ min 5 11) = 25 from rfl, pow_zero, pow_one, rd1_eq ((dl_len (C := C) xi.1).trans lxi), Option.elim_some] at e5 e6 u0
    have u1 : C.D (ip (eqt (xi.1.take 5) 25) (k.lanesI (wl, zl) (k.pull 0 x.2.1 x.2.2).2 (eqt b.1.reverse (64 * k.f.nU)).toArray nu 0 (eqt (xi.1.drop 5)))) = _ := Eq.trans (by
      rw [D_ip _ _ _ _ 25 (by omega), D_0, add_zero, IX, sum_product]
      refine sum_congr rfl fun i o => ?_
      have o := mem_range.mp o
      rw [ln 0 i _ ⟨by simpa [lxi] using e6.1, o, two_pos⟩, mul_sum, show range 64 = range (2 ^ 6) from rfl, ← sum_brev]
      refine sum_congr rfl fun z m => ?_
      have := eqT_add (C.dl (xi.1.take 5)) (C.dl (xi.1.drop 5)) (n := 5) (by simp [dl, lxi]) (brev_lt 5 i) z
      rw [dl, dl, ← List.map_append, List.take_append_drop, et_brev (by simp [lxi]) (by omega)] at this
      dsimp only; rw [e5.2 i o, (eqt_full _).2 _ (by simpa [lxi] using brev_lt 6 z), ← et_brev (n := 6) (by simp [dl, lxi]) (brev_lt _ _), brev_brev (mem_range.mp m), show eqT (C.dl xi.1) (brev 5 i + 32 * z) = _ from this, mle_eq, dl_len, lb, TowerProofs.ip]
      simp only [dl, add_zero]; ring) u0
    refine Eq.trans ?_ z; simp only [sum_range_succ, range_zero, sum_empty, if_true, one_ne_zero, if_false, RK.clX, z0, dK_enc, D_prs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, D_mul, u1, ey, List.getElem!_cons_zero,
      List.getElem!_cons_succ, ← hU _ lxi]; ring
  · rw [D_prs, D_add, D_ip _ _ _ _ 32 (by omega)] at z
    rw [sum_congr rfl (s₁ := range 32) fun i t => show _ = C.D (g (eqt ([3, 4, 8, 9, 10].map (g xi.1))) i) ^ 2 ^ 0 * C.D (g s i) by
      rw [dK_enc, (eqt_full ([3, 4, 8, 9, 10].map (g xi.1))).2 i (mem_range.mp t)]; simp [et, dl, split, IndexMaps.pick, D_g]]
    refine c2 (Eq.trans ?_ z); simp only [sum_range_succ _ 1, sum_range_one, dK_enc, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, D_0]; ring
  · simp only [v0, D_dot, List.map_map, Function.comp_def, D_sum, D_sc, D_fr, D_0, add_zero, dK_enc, zero_ne_one, if_false]
    rw [sum_idx fun y j => C.D y * ((s.zipIdx).map fun x => k.f.TF x.2 * C.D x.1 ^ 2 ^ j).sum, l3, sum_range]
    refine sum_congr rfl fun j _ => ?_
    rw [hw _ j.2, sum_idx fun y i => k.f.TF i * C.D y ^ 2 ^ (0 + j.1), ls]
    exact congrArg _ (sum_congr rfl fun i u => by rw [TF, h.con.1, zero_add, zero_add]; rfl)
  · have l5 : (GV.drop 6).length = k.f.LN + 10 := by simp [l4]
    simp only [cjT, zero_ne_one, if_false]
    rw [D_dot, D_0, add_zero, List.map_map, sum_R, sum_range]
    refine sum_congr rfl fun j _ => ?_
    have e : tenE j (eqP (split.xg (C.dl xi.1))) ((C.dl GV).take 6) = C.E j ([0, 1, 2, 5, 6, 7].map (g xi.1)) GV := (tenE_take j _ _).trans (by simp [Cx.E, ee, dl, split, IndexMaps.pick, D_g])
    rw [e, show (C.dl GV).drop 6 = C.dl (GV.drop 6) from List.map_drop.symm]
    generalize GV.drop 6 = RS at l5
    have lp := (dl_len (C := C) RS).trans l5; have ei : C.dl (icT RS) = ic (C.dl RS) := WeightExact.d_ic _ _ _
    have ET : ∀ (a : LV) m (F : ℕ → Q), a.length = m → m ≤ k.f.nU → (∀ u < m, C.D (g a u) = F u) → C.D (ip a (k.etT RS) 0 j) = ∑ u ∈ range m, F u ^ 2 ^ j.1 * eqT ((C.dl RS).drop (9 + k.f.gg)) u := fun a m F x y z => by
      rw [D_ip _ _ _ _ m (by omega), D_0, add_zero]; exact sum_congr rfl fun u o => by have := mem_range.mp o; rw [z u this, et_D l5 n.2.2.2.1 (by omega)]
    have T1 := eqt_spec (C := C) (rr.drop k.f.gg) n.2.2.2.2.2.1
    rw [show (rr.drop k.f.gg).length = k.LC by simp [lrr], min_eq_left (by omega)] at T1
    have pi : push (range (2 ^ (k.LC + 6)) ×ˢ range (2 ^ (k.f.gg + 3))) (fun y => eqT (C.dl b.1) y.1 * eqT (prm C k.f.gg x.1) y.2) (fun y => (k.rk C.c C.dK).pi y.2 y.1) = push _ _ _ := funext fun J => by
      have := ins fun i d e => if (if brev k.LC (e / 2 ^ k.f.gg) < k.f.nU then some (blk k.f.gg (i + 4 * d) (brev k.f.gg (e % 2 ^ k.f.gg)) (brev k.LC (e / 2 ^ k.f.gg))) else none) = some J then 1 else 0
      simp only [RK.fo, mul_ite, mul_one, mul_zero, mle_eq, TowerProofs.ip, dl_len, lb, mul_sum, prm_len] at this
      refine Eq.trans ?_ (this.trans (by unfold push; congr))
      rw [push, sum_product]
      exact sum_congr rfl fun s o => sum_congr rfl fun t _ => by
        simp only [rk, dm (brev_lt k.f.gg _), brev_brev (show s / 64 < 2 ^ k.LC by have := mem_range.mp o; rw [pow_add] at this; omega), brev_brev (Nat.mod_lt t (Nat.two_pow_pos _))]; congr
    simp only [rk] at pi
    simp only [sum_range_succ _ 1, sum_range_one, if_true, one_ne_zero, if_false, RK.clX, pi, ← push_ext _ _ _ _ _ _ lp, rd1_eq lp, rk]
    rw [fo_blk (c := C.c) (dK := C.dK) az.2.2.2 _ _ _ ((dl_len _).trans lr) (by omega), fo_blk (c := C.c) (dK := C.dK) (by omega) k.f.v (fun d => C.D (g L d)) _ ((dl_len _).trans lrr) (by omega)]
    have a2 : C.D (ip L (eql ((icT RS).drop 2)) 0 j) = ∑ d ∈ range 128, C.D (g L d) ^ 2 ^ j.1 * eqT ((ic (C.dl RS)).drop 2) d := by
      rw [D_ip _ _ _ _ 128 (by omega), D_0, add_zero]; exact sum_congr rfl fun d o => by rw [(eql_spec _ (Nat.two_pow_pos _)).2 d (by simpa [icT] using o), dl, List.map_drop, ← dl, ei]
    have a3 : C.D (sum ((R 4).map fun i => .sc (sq j (k.f.v i)) (g (eql ((icT RS).take 2)) i))) = ∑ i ∈ range 4, k.f.v i ^ 2 ^ j.1 * eqT ((ic (C.dl RS)).take 2) i := by
      rw [D_sum, List.map_map, sum_R]; exact sum_congr rfl fun d o => by rw [Function.comp, D_sc, sq_eq, (eql_spec _ (Nat.two_pow_pos _)).2 d (by simpa [icT] using o), dl, List.map_take, ← dl, ei]
    simp only [Function.comp, D_dot, D_m, D_mul, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ey, List.getElem!_cons_zero, List.getElem!_cons_succ, ET _ _ _ T0.1 le_rfl T0.2, ET _ _ _ T1.1 n.2.2.1 T1.2, hw _ j.2,
      a2, a3, D_fr, D_0, D_1, dr]
    have a1 : C.E j (sl b.1.reverse k.LC 6 ++ [g x.1 k.f.gg] ++ x.1.drop (k.f.gg + 1)) (icT RS) = (∑ d ∈ range 128, eqT (C.dl (sl b.1.reverse k.LC 6 ++ [g x.1 k.f.gg])).reverse d ^ 2 ^ j.1 * eqT ((ic (C.dl RS)).drop 2) d) *
        ∑ i ∈ range 4, et (C.dl (x.1.drop (k.f.gg + 1))) i ^ 2 ^ j.1 * eqT ((ic (C.dl RS)).take 2) i := by
      refine Eq.trans ?_ (congrArg₂ (· * ·) (ee_sum j (n := 7) (b := (ic (C.dl RS)).drop 2) ((dl_len (C := C) _).trans l7) rfl) (ee_sum j (n := 2) (b := (ic (C.dl RS)).take 2) ((dl_len (C := C) _).trans l2) rfl)).symm
      rw [Cx.E, ei, dl, List.map_append, List.reverse_append, mul_comm]
      obtain ⟨_, _, e⟩ := List.length_eq_two.mp l2
      rw [e]; simp [ee, eqP, tenE, ic, pick, dl, mul_assoc]
    rw [a1]
    simp only [Cx.E, dl, List.map_take, List.map_drop, List.map_append, List.take_left' (show ((x.1.map C.D).take k.f.gg).length = k.f.gg by simp [lx])]; ring
attribute [local irreducible] frontI tl opnX LvX.comX RK.frontPX
theorem runI_ok (h : k.GoodU q r p s) : ∃ o, C.Run (k.VI J C.c C.dK q r p s) (k.refI J) (C.x, o) := by
  have hL : C.HLs k.f 0 0 q r (lv0 C.c C.dK k.f q p) (lvs C.c C.dK k.f 1 r s) := by
    have b := h.lv.2.2; have fb := h.lv.2.1
    cases p with
    | inl p =>
      obtain ⟨_, _, a, d, e, x, y, u⟩ := b
      exact hLs C h.con.1 _ _ _ _ _ _ (hLC C h.con.1 ⟨e.1, x, fb, e.2.1, e.2.2.1, e.2.2.2.1, a⟩ (by unfold Num at e; omega)) (by show Up k.f p.k (8 + 2 + (p.nv - 10)) r s; rwa [Nat.add_sub_cancel' d])
    | inr p =>
      obtain ⟨_, a, e, x, y, u⟩ := b
      exact hLs C h.con.1 _ _ _ _ _ _ (hLF C h.con.1 ⟨e.1, by simp [fbO, x, fb], e.2.1, e.2.2.1, e.2.2.2.1, a⟩ (by unfold Num at e; omega)) u
  unfold VI; generalize lv0 C.c C.dK k.f q p = L, lvs C.c C.dK k.f 1 r s = Ls at hL
  have key : C.TK (Msg × List (List Q) × (ℕ → Q)) (k.run3 J q) (fun t => L.comX C.dK fun P => .commit 1 <| .read 1 0 fun x => .send (2 * 128) fun _ => ((k.rk C.c C.dK).frontPX (k.core C.c C.dK L Ls) k.f.X (k.preT C.c C.dK J) x).andThen fun b =>
      (opnX C.dK (C.c.src k.f.X) k.f.X Ls L 0 2 P b.1 b.2).bind fun o => t (x, o)) fun z o => o = (C.x, cutL ((L :: Ls).map (·.R)) (C.dl z.2.1), trunc k.f.mf (C.dK (C.enc (C.dl z.2.2)))) := by
    refine TK.bind (pins_tk hL.hd) fun P d p => tk_stm fun S l s => TK.bind (frontI_tr h (klay_tr h.con.1 h.con.2 (h.num.2.2.1.trans h.sch.az.2.2.2) h.num.2.2.2.2.2.1) L Ls l s) ?_
    rintro b ⟨A, _⟩ ⟨rfl, w⟩
    rw [h.lv.1]
    exact TK.bind (levels_tk r Ls 0 q L P d [] _ A _ _ hL p fun u l _ => (w u l).trans (by simp [SS])) fun z o y _ _ _ _ x => x _ (congrArg _ y.2)
  have := key 0 .ret [] _ fun b x => by rw [show b = _ from x]; exact Run.ret
  rw [refI, runI_eq, h.lv.1]
  exact ⟨_, this⟩
#print axioms safeI
#print axioms runI_ok
end Vk
end TowerProofs.ReferenceVerifier
