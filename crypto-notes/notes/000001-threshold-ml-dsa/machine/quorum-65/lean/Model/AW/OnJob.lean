import Model.AW.OnJobA
/-! The jobs of step L1. -/
namespace E2E.AW.Dl
open Lean.Grind MM Fields Classical Skel Skel.U Skel.Dist Skel.Prog PF2 PW PB PB.Alg
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] unifT tab phNo HBat.v HBat.z Sig.sumTo bShare vShare zShare firstChalIx pickSeed muProg fun3e zOpen dataOf chalIxOf forms
namespace Jb
variable {N : Nat} {O : Bytes → Y} {E : Env} {k : FKey} {n : Nat} {u0 : Us N} {r : StS} {s : SL} {x : RS N}

theorem rdy_phs {b B m d V a} (c : Rdy r s b B m d V a) (p t M) (q : List Ph) :
    Rdy { r with h := { r.h with phs := p, ret := t, msgs := M } } { s with phs := q } b B m d V a := ⟨c.l, c.s, c.bat, c.ok, c.sh⟩
theorem rel_see (h : Rel O E k u0 r s x) {b B m d V a} (c : Rdy r s b B m d V a) {l : List Lin} (o : ∀ φ ∈ l, Opened k r s (true, b) φ) :
    Rel O E k u0 r s (x.1, x.2.1, s.see E (true, b) l :: x.2.2) :=
  ⟨h.sh, h.ps, fun y q => (List.mem_cons.1 q).elim (fun e => by rw [e]; exact c.see h.sh o) (h.log y)⟩
theorem rel_add (h : Rel O E k u0 r s x) (φ : PhH) (p : Ph) (t : P3) (cd : Bk.Codes (x.1.1.phs ++ [t]) x.1.1.ret) (w : PRel O E k r (φ, p, t)) :
    Rel O E k u0 { r with h := { r.h with phs := r.h.phs ++ [φ], ret := r.h.ret, msgs := φ.M :: r.h.msgs } } { s with phs := s.phs ++ [p] }
      (({ x.1.1 with phs := x.1.1.phs ++ [t] }, x.1.2.1, φ.M :: x.1.2.2), x.2) := by
  obtain ⟨l, e1, e2, e3, e4⟩ := h.ps.phs
  refine ⟨h.sh.phs .., ⟨h.ps.kr, congrArg (φ.M :: ·) h.ps.msgs, h.ps.ret, h.ps.bats, cd, l ++ [(φ, p, t)],
    by rw [List.map_append, ← e1]; rfl, by rw [List.map_append, ← e2]; rfl, by rw [List.map_append, ← e3]; rfl, fun y q => ?_⟩,
    log_mono h.log _ _ _ _ fun y q => ⟨y, List.mem_append_left _ q, rfl, rfl, fun _ => id⟩⟩
  rcases List.mem_append.1 q with q | q
  · exact e4 y q
  · rw [List.mem_singleton.1 q]; exact w
theorem rel_set (h : Rel O E k u0 r s x) {l : List (PhH × Ph × P3)} (e1 : r.h.phs = l.map (·.1)) (e2 : s.phs = l.map (·.2.1))
    (e3 : x.1.1.phs = l.map (·.2.2)) (e4 : ∀ y ∈ l, PRel O E k r y) {j : Nat} {φ p t} (a4 : l[j]? = some (φ, p, t)) (φ' : PhH) (p' : Ph)
    (w : PRel O E k r (φ', p', t)) (g : p'.b = p.b ∧ p'.I = p.I ∧ ∀ y, p.y = some y → p'.y = some y) :
    Rel O E k u0 { r with h := { r.h with phs := r.h.phs.set j φ', ret := r.h.ret, msgs := r.h.msgs } } { s with phs := s.phs.set j p' } x := by
  have tz : x.1.1.phs[j]? = some t := by rw [e3, List.getElem?_map, a4]; rfl
  have ps : s.phs[j]? = some p := by rw [e2, List.getElem?_map, a4]; rfl
  refine ⟨h.sh.phs .., ⟨h.ps.kr, h.ps.msgs, h.ps.ret, h.ps.bats, h.ps.codes, l.set j (φ', p', t),
    by rw [List.map_set, ← e1], by rw [List.map_set, ← e2], by rw [List.map_set, ← e3]; exact (Tp.set_same tz).symm, fun y q => ?_⟩,
    log_mono h.log _ _ _ _ fun y q => ?_⟩
  · rcases List.mem_or_eq_of_mem_set q with q | rfl
    · exact e4 y q
    · exact w
  · obtain ⟨v, hv⟩ := List.getElem?_of_mem q
    by_cases e : j = v
    · subst e; cases ps.symm.trans hv
      exact ⟨p', List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.1 ps).1), g⟩
    · exact ⟨y, List.mem_of_getElem? ((List.getElem?_set_ne e).trans hv), rfl, rfl, fun _ => id⟩
/-- An entry on an opened form. -/
theorem one_le (h : Rel O E k u0 r s x) {b B m d V a} (c : Rdy r s b B m d V a) (i : Id) {w : What} (hw : w.flat) (o : Opened k r s (true, b) (.w w))
    {v : Vec} (e : form E (hidB k B.f B.K V.live V.ins B.xk B.d) (hk k) w = v) {f : AS × StS → Rat} {f' : (AS × SL) × RS N → Rat}
    (hf : ∀ a r' s' x', Rel O E k u0 r' s' x' → f (a, r') ≤ f' ((a, s'), x')) :
    f (.a (.vec (form E ((r.full k u0 B.f b m d V).out k B i) ((r.full k u0 B.f b m d V).key k i) w)), r) ≤ ev O E k n (one E s (true, b) m i w v) x f' := by
  rw [ev_one, c.out h.sh, c.key h.sh, form_plus' _ _ _ _ _ _ _ _ hw, e]
  exact hf _ _ _ _ (rel_see h c fun φ q => List.mem_singleton.1 q ▸ o)
theorem psi_val {B : HBat} {V : Views} (ok : V.Ok B) {I : List Nat} (p : phNo I < min nPh (V.vt.length / 3)) (M) :
    form E (hidB k B.f B.K V.live V.ins B.xk B.d) (hk k) (.psi I M) = ⟨tab 10 fun e => (B.d.ex (8192 * phNo I + e) : FP), []⟩ := by
  simp only [form]
  exact vec_ext (tab_congr fun e he => by rw [Nat.add_assoc]; exact hid_ex' k B _ _ (ok.ins.1 _ _ (by omega) he)) rfl
attribute [local irreducible] form one ev Views.out Views.key Tp.picked rowsOf Stable under
def Le (O : Bytes → Y) (E : Env) (k : FKey) (n : Nat) (u0 : Us N) (r : StS) (s : SL) (x : RS N) (b : Nat) (B : HBat) (m : Nat) (d : Vec) (V : Views)
    (a : Id → Sec) (sh : Nat → Fq) (i : Id) (f : AS × StS → Rat) (f' : (AS × SL) × RS N → Rat) (w : JL) : Prop :=
  (under O (workL E k sh r.h b B (r.full k u0 B.f b m d V) (r.C m) i w)).E (fun y => f (y.1, { r with h := y.2 })) ≤
    ev O E k n (jobS E s b m (pubB B.f B.H B.d.sh) { V with a := a } i w) x f'
section
variable (h : Rel O E k u0 r s x) {b B m d V a} (c : Rdy r s b B m d V a) {sh} (he : r.h.kr.e = some sh) (i : Id) {f : AS × StS → Rat}
  {f' : (AS × SL) × RS N → Rat} (hf : ∀ a r' s' x', Rel O E k u0 r' s' x' → f (a, r') ≤ f' ((a, s'), x')) (h0 : ∀ y, 0 ≤ f' y)
include h c he hf h0
theorem j_psi (I M) : Le O E k n u0 r s x b B m d V a sh i f f' (.psi I M) := by
  obtain ⟨l, e1, e2, e3, e4⟩ := h.ps.phs
  unfold Le
  rcases look3 e1 e2 e3 e4 h.ps.bats c.bat c.l he I with ⟨a1, a2⟩ | ⟨φ, p, t, j, a1, a2, -, a4, a5, rfl, w⟩
  · simp only [workL, work, jobS, a1, a2, under_map]
    split
    · rw [under_fail]; exact ev_nonneg _ _ h0
    · next g =>
      have g := Classical.not_not.1 g
      have ok := psi_ok h.ps c (h.sh.bat B (List.mem_of_getElem? c.bat)).2.1 g
      rw [under_ret, ev_ask2]
      refine Rat.le_trans ?_ (le_of_eq' (e_psi V (h.ps.bats ▸ c.bat) (h.ps.kr ▸ he) ok _).symm)
      have R := rel_add h { b := b, I := I, M := M } { b := b, I := I, ψ := tab 10 fun e => (B.d.ex (8192 * phNo I + e) : FP) } _
        (Bk.codes_psi h.ps.codes ok ⟨b, I, (V.vt.drop (3 * phNo I)).take (nonces I).length,
          (Tp.picked O E k sh B V M (tab 10 fun e => (B.d.ex (8192 * phNo I + e) : FP)) I).map (rowsT k B V I)⟩ rfl rfl).1
        ⟨B, m, d, V, sh, c.bat, c.l, he, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, g.2.1, rfl, rfl, rfl, rfl, nofun⟩
      rw [funext (rows_self B V I)]
      exact one_le R (rdy_phs c ..) i (w := .psi I M) rfl
        (.inr ⟨_, List.mem_append_right _ List.mem_cons_self, rfl, .inl ⟨M, rfl⟩⟩) (psi_val c.ok g.2.1 M) hf
  · simp only [workL, work, jobS, a1, a2, under_map]
    split
    · rw [under_ret]
      exact one_le h c i rfl (.inr ⟨p, e2 ▸ List.mem_map_of_mem (List.mem_of_getElem? a4), w.b.1.trans a5, .inl ⟨M, by rw [w.I.1]⟩⟩)
        ((psi_val c.ok w.no M).trans (by rw [w.ψ])) hf
    · rw [under_fail]; exact ev_nonneg _ _ h0
theorem j_test (I cs) : Le O E k n u0 r s x b B m d V a sh i f f' (.test I cs) := by
  obtain ⟨l, e1, e2, e3, e4⟩ := h.ps.phs
  unfold Le
  rcases look3 e1 e2 e3 e4 h.ps.bats c.bat c.l he I with ⟨a1, -⟩ | ⟨φ, p, t, j, a1, a2, a3, a4, a5, rfl, w⟩
  · simp only [workL, work, a1, under_map, under_fail]; exact ev_nonneg _ _ h0
  · simp only [workL, work, jobS, a1, a2, under_map]
    rw [under_bind, Tp.under_mu, under_bind, under_pickSeed]
    split
    · rw [under_fail]; exact ev_nonneg _ _ h0
    · next g =>
      have g : Tp.picked O E k sh B V φ.M p.ψ φ.I = some cs := by rw [w.ψ]; unfold Tp.picked; exact Classical.not_not.1 g
      have tz : x.1.1.phs[j]? = some t := by rw [e3, List.getElem?_map, a4]; rfl
      have ps : s.phs[j]? = some p := by rw [e2, List.getElem?_map, a4]; rfl
      have sp : Shape φ.I := w.I.2 ▸ h.ps.codes.shape t (List.mem_of_getElem? tz)
      have K := (h.sh.bat B (List.mem_of_getElem? c.bat)).2.1
      have lw := row_ok c.ok (by have := w.no; omega) (Tp.nonces_le sp) (Tp.picked_cs g)
      have nw := fun q => List.mem_of_getElem? (List.getElem?_set_self (a := q) (List.getElem?_eq_some_iff.1 ps).1)
      rw [under_ret, ev_ask2, e_chalIx a3 (w := rowsT k B V φ.I cs) (by rw [w.rows, g]; rfl)]
      have R := rel_set h e1 e2 e3 e4 a4 { φ with y := some cs } { p with y := some (cs, (rowsT k B V φ.I cs).map (·.1),
          firstChalIx ((rowsT k B V φ.I cs).map (·.2.1)), zOpen (rowsT k B V φ.I cs)) }
        ⟨B, m, d, V, sh, a5 ▸ c.bat, a5 ▸ c.l, he, w.b, w.I, w.no, w.ts, w.ψ, w.rows, rfl, fun _ q => by cases q; exact ⟨g, Tp.picked_cs g⟩⟩
        ⟨rfl, rfl, fun y q => by
          rw [w.y, Option.map_eq_some_iff] at q
          obtain ⟨c', q1, rfl⟩ := q
          cases g.symm.trans (w.cs _ q1).1; rfl⟩
      exact one_le R (rdy_phs c ..) i (w := .v (tab 2816 fun n => (B.d.sh n : FP)) φ.I (V.rows φ.I cs)) rfl
        (.inr ⟨_, nw _, w.b.1.trans a5, .inr ⟨cs, _, _, _, _, _, rfl, c.sbat h.sh, c.s, .inl (by dsimp only; rw [w.I.1]; rfl)⟩⟩)
        (v := ⟨(rowsT k B V φ.I cs).map (·.1), []⟩)
        ((hid_v' E k B _ _ φ.I (V.rows φ.I cs) fun y q => by have := lw y q; exact ⟨by omega, by omega, by omega, this.2.2⟩).trans
          (vec_ext (by rw [rowsT, List.map_map]; rfl) rfl)) hf
theorem j_data (I) : Le O E k n u0 r s x b B m d V a sh i f f' (.data I) := by
  obtain ⟨l, e1, e2, e3, e4⟩ := h.ps.phs
  unfold Le
  rcases look3 e1 e2 e3 e4 h.ps.bats c.bat c.l he I with ⟨a1, -⟩ | ⟨φ, p, t, j, a1, a2, -, a4, a5, rfl, w⟩
  · simp only [workL, a1, Option.bind_none, under_fail]; exact ev_nonneg _ _ h0
  · cases hy : φ.y with
    | none => simp only [workL, a1, Option.bind_some, hy, under_fail]; exact ev_nonneg _ _ h0
    | some cs =>
      have py := w.y
      rw [hy, Option.map_some] at py
      have sp : Shape φ.I := w.I.2 ▸ h.ps.codes.shape t (e3 ▸ List.mem_map_of_mem (List.mem_of_getElem? a4))
      obtain ⟨-, K, rg, -⟩ := h.sh.bat B (List.mem_of_getElem? c.bat)
      have dt := data_eq (E := E) (k := k) K rg (Tp.nonces_le sp) (w.cs _ hy).2 (row_ok c.ok (by have := w.no; omega) (Tp.nonces_le sp) (w.cs _ hy).2)
        (s.vis x.2.1 (true, b)) (s.key x.2.1 (true, b)) (s.C m) rfl rfl
      simp only [workL, jobS, a1, a2, Option.bind_some, hy, py, under_ret]
      rw [ev_see, ev_ret, funext (c.out h.sh), funext (c.key h.sh), chalIx_eq]
      refine Rat.le_trans (le_of_eq' (congrArg (fun y => f (.data y, r)) dt)) (hf _ _ _ _ (rel_see h c fun ψ q => ?_))
      exact .inr ⟨p, e2 ▸ List.mem_map_of_mem (List.mem_of_getElem? a4), w.b.1.trans a5, .inr ⟨cs, _, _, _, _, _, py, c.sbat h.sh, c.s,
        .inr (by rw [w.I.1]; exact q)⟩⟩
theorem j_back (I g) : Le O E k n u0 r s x b B m d V a sh i f f' (.back I g) := by
  obtain ⟨l, e1, e2, e3, e4⟩ := h.ps.phs
  unfold Le
  rcases look3 e1 e2 e3 e4 h.ps.bats c.bat c.l he I with ⟨a1, -⟩ | ⟨φ, p, t, j, a1, a2, a3, a4, a5, rfl, w⟩
  · simp only [workL, a1, Option.bind_none, under_fail]; exact ev_nonneg _ _ h0
  · cases hy : φ.y with
    | none => simp only [workL, a1, Option.bind_some, hy, under_fail]; exact ev_nonneg _ _ h0
    | some cs =>
      simp only [workL, jobS, a1, Option.bind_some, hy]
      split
      · next q =>
        rw [chalIx_eq] at q
        have tr : t.rows = some (rowsT k B V φ.I cs) := by rw [w.rows, (w.cs _ hy).1]; rfl
        have cd := Bk.codes_key h.ps.codes (e3 ▸ List.mem_map_of_mem (List.mem_of_getElem? a4)) tr q
        rw [w.b.2, w.I.2, a5] at cd
        rw [under_ret, ev_ask2, e_key a3 tr q, ev_ret]
        exact hf _ _ _ _ ⟨h.sh.phs r.h.phs _ r.h.msgs s.phs, ⟨h.ps.kr, h.ps.msgs, congrArg _ h.ps.ret, h.ps.bats, cd, l, e1, e2, e3, e4⟩,
          log_mono h.log r.h.phs _ r.h.msgs s.phs fun y q => ⟨y, q, rfl, rfl, fun _ => id⟩⟩
      · rw [under_fail]; exact ev_nonneg _ _ h0
end
end Jb
open Jb in
theorem step_job {N : Nat} (O E k n) (u0 : Us N) (b i w) : StepAt O E k n u0 (.job b i w) := fun r s x h f f' hf h0 => by
  unfold funL funG
  dsimp only
  split
  · next B m d V sh e1 e2 e3 =>
    obtain ⟨B', a, c⟩ := h.sh.rdy e2
    cases c.bat.symm.trans e1
    split
    · have key : Le O E k n u0 r s x b B m d V a sh i f f' w := by
        cases w with
        | psi I M => exact j_psi h c e3 i hf h0 I M
        | test I cs => exact j_test h c e3 i hf h0 I cs
        | data I => exact j_data h c e3 i hf h0 I
        | back I g => exact j_back h c e3 i hf h0 I g
      simp only [shareS, c.sbat h.sh, c.s, under_map]
      exact key
    · rw [under_fail]; exact ev_nonneg _ _ h0
  · rw [under_fail]; exact ev_nonneg _ _ h0

end E2E.AW.Dl
