import Model.AW.OnVals
import Model.PB.TrKeep
/-! The steps hash, kg, share, sample. -/
namespace E2E.AW.Dl
open Lean.Grind MM Fields Classical Skel Skel.U Skel.Dist Skel.Prog PF2 PW PB PB.Alg
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] unifT tab phNo Tp.picked batchDraw draws PF2.wsOf PB.wsOf tOf Sig.sumTo
variable {N : Nat} {O : Bytes → Y} {E : Env} {k : FKey} {n : Nat} {u0 u : Us N} {r r' : StS} {s s' : SL} {z z' : S3}

theorem opened_mono (l : ∀ w, LinOk k r none w → LinOk k r' none w) (p : s'.phs = s.phs) (b : ∀ (b : Nat) B, s.bats[b]? = some B → s'.bats[b]? = some B)
    (d : ∀ b y, s.rd b = some y → ∃ y', s'.rd b = some y' ∧ y'.2.2.vt = y.2.2.vt) (x φ) (h : Opened k r s x φ) : Opened k r' s' x φ := by
  obtain ⟨_ | _, c⟩ := x
  · exact ⟨h.1, let ⟨w, a, e⟩ := h.2; ⟨w, a, l w e⟩⟩
  · refine h.imp id fun ⟨q, a1, a2, a3⟩ => ⟨q, p ▸ a1, a2, a3.imp id fun ⟨cs, v, js, t, B, y, e1, e2, e3, e4⟩ => ?_⟩
    obtain ⟨y', f1, f2⟩ := d c y e3
    exact ⟨cs, v, js, t, B, y', e1, b c B e2, f1, by simpa only [Views.rows, f2] using e4⟩
theorem Ps.grow (h : Ps O E k r s z) (p : r'.h.phs = r.h.phs ∧ s'.phs = s.phs ∧ z'.1.phs = z.1.phs) (t : r'.h.ret = r.h.ret ∧ z'.1.ret = z.1.ret)
    (e : z'.2.1 = r'.h.kr ∧ z'.2.2 = r'.h.msgs ∧ z'.1.bats = r'.h.bats) (b : ∀ (b : Nat) B, r.h.bats[b]? = some B → r'.h.bats[b]? = some B)
    (d : ∀ b y, r.rd b = some y → r'.rd b = some y) (c : ∀ y, r.h.kr.e = some y → r'.h.kr.e = some y) : Ps O E k r' s' z' :=
  ⟨e.1, e.2.1, by rw [t.1, t.2, h.ret], e.2.2, by rw [p.2.2, t.2]; exact h.codes, let ⟨l, a1, a2, a3, a4⟩ := h.phs
    ⟨l, p.1.trans a1, p.2.1.trans a2, p.2.2.trans a3, fun x m => let ⟨B, m', d', V, sh, f1, f2, f3, f4⟩ := a4 x m
      ⟨B, m', d', V, sh, b _ _ f1, d _ _ f2, c _ f3, f4⟩⟩⟩
/-- A family is added, or none. -/
theorem tru_grow {h h' T T'} (t : Tru s h T u0 u) (own : ∀ (m : Nat) F, s'.shs[m]? = some F → F.m = m)
    (a : ∀ x F, s'.fam x = some F → (s.fam x = some F ∧ s'.hid h' x = s.hid h x ∧ s'.C F.m = s.C F.m ∧ T' x = T x) ∨
      (s.fam x = none ∧ ∀ j, T' x j = (F.vis u0 x j).add ((s'.hid h' x).at (s'.C F.m) j))) (b : ∀ x, s'.fam x = none → s.fam x = none) :
    Tru s' h' T' u0 u := by
  refine ⟨own, fun x F e j => ?_, fun x e => t.new x (b x e)⟩
  rcases a x F e with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2⟩
  · rw [c2, c3, c4]; exact t.tru x F c1 j
  · rw [c2]; unfold Fam.vis; rw [t.new x c1]
theorem step_hash (x) : StepAt O E k n u0 (.hash x) := fun r s y h f f' hf _ => by
  simp only [funL, funG, shareS, ev_ask2, fun3e, fun3, askH, liftP, Prog.map, Prog.bind, via, under_ask, under_ret, ev_ret]
  exact hf _ _ _ _ h
theorem kg_rel {x : RS N} (h : Rel O E k u0 r s x) (kr : KSt) (tie sd t d2) (w : r.h.kr.w.isSome → kr.w = r.h.kr.w)
    (e : ∀ y, r.h.kr.e = some y → kr.e = some y) (l : ∀ V, r.tie = some V → tie = some V) (a : kr.w.isSome → sd = k.sd)
    (b : kr.e.isSome → kr.w.isSome ∧ t = tOf (E.xa k.rho) k.s)
    (c : ∀ V, tie = some V → kr.tied = true ∧ kr.w.isSome ∧ d2 = (V, d2Of k (kr.w.getD fun _ => 0) V)) :
    Rel O E k u0 { r with h := { r.h with kr := kr }, tie := tie } { s with sd := sd, t := t, d2 := d2 } ((x.1.1, kr, x.1.2.2), x.2) := by
  have e' : r.h.kr.e.isSome → kr.e.isSome := fun q => by obtain ⟨y, q⟩ := Option.isSome_iff_exists.1 q; rw [e y q]; rfl
  have fm : ∀ y, SL.fam { s with sd := sd, t := t, d2 := d2 } y = s.fam y := fun y => by obtain ⟨_ | _, b⟩ := y <;> rfl
  refine ⟨⟨h.sh.pass, h.sh.C, h.sh.len, fun m F q => ?_, fun b => (h.sh.rd b).imp id fun ⟨B, m, d, V, a, c⟩ => ⟨B, m, d, V, a, c.l, c.s, c.bat, c.ok, c.sh⟩,
    h.sh.bats, fun B m => ⟨e' (h.sh.bat B m).1, (h.sh.bat B m).2⟩, a, b, c, tru_grow h.sh.tru h.sh.tru.own (fun y F q => .inl ?_) fun y q => fm y ▸ q⟩,
    h.ps.grow ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, h.ps.msgs, h.ps.bats⟩ (fun _ _ => id) (fun _ _ => id) e,
    fun o m => (h.log o m).mono fun y F q => ⟨⟨F.a, (fm y).trans q⟩, fun _ => id, opened_mono (fun v q => ?_) rfl (fun _ _ => id) (fun _ y q => ⟨y, q, rfl⟩) y⟩⟩
  · have := h.sh.shs m F q
    exact ⟨by show kr.w.isSome = true; rw [w this.1]; exact this.1, this.2⟩
  · rw [fm] at q
    refine ⟨q, ?_⟩
    obtain ⟨_ | _, b⟩ := y
    · obtain ⟨G, a, g, -⟩ := h.sh.fam0 q
      have := w (h.sh.shs b G g).1
      refine ⟨by simp only [SL.hid, hidOf, this], rfl, funext fun j => by simp only [tru0, StS.tru, hidS, this]⟩
    · exact ⟨rfl, rfl, rfl⟩
  · cases v with
    | seed => trivial
    | tz ρ d => exact ⟨q.1, e' q.2⟩
    | tee V => exact l V q
    | _ => exact q.elim
theorem step_kg (q) : StepAt O E k n u0 (.kg q) := fun r s x h f f' hf _ => by
  simp only [funL, funG, shareS, ev_ask2, fun3e, fun3, Prog.map, Prog.bind, via, under_coin, under_ret, ev_ret, h.ps.kr]
  refine E_mono_supp fun y hy => hf _ _ _ _ ?_
  unfold FKey.kr at hy
  cases q with
  | first =>
    dsimp only at hy; split at hy
    · exact absurd hy (by rintro ⟨_, m, _⟩; cases m)
    · next c =>
      obtain ⟨w, -, rfl⟩ := supp_map hy
      exact kg_rel h _ _ _ _ _ (fun q => absurd q c) (fun _ => id) (fun _ => id) (fun _ => rfl) (fun q => absurd (h.sh.t q).1 c)
        fun V q => absurd (h.sh.d2 V q).2.1 c
  | shift e =>
    dsimp only at hy; split at hy
    · next c =>
      rw [supp_pure hy]
      exact kg_rel h _ _ _ _ _ (fun _ => rfl) (fun y q => by rw [q] at c; cases c.2) (fun _ => id) h.sh.sd (fun _ => ⟨c.1, rfl⟩) h.sh.d2
    · exact absurd hy (by rintro ⟨_, m, _⟩; cases m)
  | tie V =>
    dsimp only at hy; split at hy
    · next w e =>
      split at hy
      · exact absurd hy (by rintro ⟨_, m, _⟩; cases m)
      · next c =>
        rw [supp_pure hy]
        refine kg_rel h _ _ _ _ _ (fun _ => rfl) (fun _ => id) (fun V' q => absurd (.inl (h.sh.d2 V' q).1) c) h.sh.sd h.sh.t fun V' q => ?_
        cases q
        dsimp only; rw [e]; exact ⟨rfl, rfl, rfl⟩
    · exact absurd hy (by rintro ⟨_, m, _⟩; cases m)
theorem get_app {α : Type} {l : List α} {i : Nat} {a : α} (h : l[i]? = some a) (t : List α) : (l ++ t)[i]? = some a := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]
theorem Sh.lt (h : Sh E k u0 r s u) {x F} (e : s.fam x = some F) : F.m < r.shs.length := by
  obtain ⟨_ | _, b⟩ := x
  · obtain ⟨G, a, g, rfl⟩ := h.fam0 e
    have := (h.shs b G g).2.2.2.1; have := (List.getElem?_eq_some_iff.1 g).1; dsimp only; omega
  · obtain ⟨B, m, d, V, a, c, rfl⟩ := h.fam1 e
    obtain ⟨G, g, -⟩ := c.sh.2
    exact (List.getElem?_eq_some_iff.1 g).1
theorem step_share (f0 C a) : StepAt O E k n u0 (.share f0 C a) := fun r s x h f f' hf h0 => by
  simp only [funL, funG, shareS, ev_ret]
  split
  · rw [under_fail]; exact h0 _
  next c =>
  have c := Classical.not_not.1 c
  rw [under_ret, h.sh.len.1, h.sh.C]
  have l := h.sh.len
  have up : ∀ m, m < r.shs.length → E2E.upd r.C r.shs.length C m = r.C m := fun m q => if_neg (by omega)
  have fm : ∀ y F, s.fam y = some F → SL.fam { s with shs := s.shs ++ [⟨f0, C, mskS (r.shs.length = 0), a, r.shs.length⟩], C := E2E.upd r.C r.shs.length C } y = some F :=
    fun y F q => by obtain ⟨_ | _, b⟩ := y; exact get_app q _; exact q
  refine hf _ _ _ _ ⟨⟨h.sh.pass, rfl, by simp only [List.length_append, List.length_singleton]; omega, fun m F q => ?_,
    fun b => (h.sh.rd b).imp id fun ⟨B, m, d, V, a, c⟩ => ⟨B, m, d, V, a, c.l, c.s, c.bat, c.ok, let ⟨G, g, e⟩ := c.sh.2
      ⟨by dsimp only; rw [up m (List.getElem?_eq_some_iff.1 g).1]; exact c.sh.1, G, get_app g _, e⟩⟩,
    h.sh.bats, h.sh.bat, h.sh.sd, h.sh.t, h.sh.d2, tru_grow h.sh.tru (fun m F q => ?_) (fun y F q => ?_) fun y q => ?_⟩,
    h.ps.grow ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨h.ps.kr, h.ps.msgs, h.ps.bats⟩ (fun _ _ => id) (fun _ _ => id) fun _ => id,
    fun o m => (h.log o m).mono fun y F q => ⟨⟨F.a, fm y F q⟩, by dsimp only; rw [up _ (h.sh.lt q), h.sh.C]; exact fun _ => id,
      fun φ w => opened_mono (fun v q => by cases v <;> exact q) (by rfl) (by exact (fun _ _ => id)) (by exact (fun _ y q => ⟨y, q, rfl⟩)) y φ w⟩⟩
  · rcases Bk.get_snoc q with g | ⟨rfl, rfl⟩
    · obtain ⟨a1, a2, a3, a4, a5, b, a6⟩ := h.sh.shs m F g
      exact ⟨a1, a2, by dsimp only; rw [up m (List.getElem?_eq_some_iff.1 g).1]; exact a3, a4, a5, b, get_app a6 _⟩
    · exact ⟨c.1, c.2.2.1, by simp [E2E.upd], rfl, rfl, a, by rw [← l.1]; exact List.getElem?_concat_length⟩
  · rcases Bk.get_snoc q with g | ⟨rfl, rfl⟩
    · exact h.sh.tru.own m F g
    · exact l.1.symm
  · obtain ⟨_ | _, b⟩ := y
    · rcases Bk.get_snoc q with g | ⟨rfl, rfl⟩
      · refine .inl ⟨g, rfl, h.sh.C ▸ up _ (h.sh.lt (x := (false, b)) g), funext fun j => ?_⟩
        simp only [tru0, StS.tru, List.getElem?_append_left (l.1 ▸ (List.getElem?_eq_some_iff.1 g).1 : b < r.shs.length)]; rfl
      · refine .inr ⟨List.getElem?_eq_none (Nat.le_refl _), fun j => ?_⟩
        simp only [tru0, StS.tru, l.1, List.getElem?_concat_length, E2E.upd, if_true]; rfl
    · exact .inl ⟨q, rfl, h.sh.C ▸ up _ (h.sh.lt (x := (true, b)) q), rfl⟩
  · cases e : s.fam y with
    | none => rfl
    | some F => rw [fm y F e] at q; cases q
theorem step_sample (f0 H xk) : StepAt O E k n u0 (.sample f0 H xk) := fun r s x h f f' hf h0 => by
  simp only [funL, funG, shareS, ev_ask2]
  split
  · rw [under_fail]; exact E_nonneg _ fun _ => ev_nonneg _ _ h0
  next c =>
  have c := Classical.not_not.1 c
  have z : ltAt (N := N) (fun _ _ => 0) r.h.bats.length = fun _ => 0 := by unfold ltAt ofFin; split <;> rfl
  simp only [fun3e, fun3, h.ps.kr, h.ps.bats, c.1, not_true_eq_false, if_false, Prog.map, Prog.bind, via, under_coin, under_ret, ev_ret, z]
  refine E_mono_supp fun d hd => hf _ _ _ _ ?_
  have l := h.sh.len
  have fm : ∀ y t, SL.fam { s with bats := s.bats ++ t } y = s.fam y := fun y t => by
    obtain ⟨_ | _, b⟩ := y
    · rfl
    · rcases h.sh.rd b with e | ⟨B, m, d, V, a, e⟩
      · simp only [SL.fam, e.2, Option.map_none, Option.bind_fun_none]
      · simp only [SL.fam, get_app (e.sbat h.sh), e.sbat h.sh]
  refine ⟨⟨h.sh.pass, h.sh.C, by simp only [List.length_append, List.length_singleton]; omega, h.sh.shs,
    fun b => (h.sh.rd b).imp id fun ⟨B, m, d, V, a, c⟩ => ⟨B, m, d, V, a, c.l, c.s, get_app c.bat _, c.ok, c.sh⟩,
    by simp only [h.sh.bats, List.map_append, List.map_singleton]; unfold PF2.wsOf PB.wsOf; rfl, fun B m => ?_, h.sh.sd, h.sh.t, h.sh.d2,
    tru_grow h.sh.tru h.sh.tru.own (fun y F q => .inl ?_) fun y q => fm y _ ▸ q⟩,
    h.ps.grow ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨h.ps.kr, h.ps.msgs, rfl⟩ (fun _ _ q => get_app q _) (fun _ _ => id) fun _ => id,
    fun o m => (h.log o m).mono fun y F q => ⟨⟨F.a, (fm y _).trans q⟩, fun _ => id,
      fun φ w => opened_mono (fun v q => by cases v <;> exact q) (by rfl) (by exact (fun _ _ q => get_app q _)) (by exact (fun _ y q => ⟨y, q, rfl⟩)) y φ w⟩⟩
  · rcases List.mem_append.1 m with m | m
    · exact h.sh.bat B m
    · rw [List.mem_singleton.1 m]; exact ⟨c.1.2.2.2.1, rfl, Tr.batch_r hd, rfl⟩
  · rw [fm] at q
    refine ⟨q, ?_⟩
    obtain ⟨_ | _, b⟩ := y
    · exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨B, m, d, V, a, e, -⟩ := h.sh.fam1 q
      exact ⟨by simp only [SL.hid, hidOf, get_app e.bat, e.bat], rfl, funext fun j => by simp only [tru0, get_app e.bat, e.bat]⟩

end E2E.AW.Dl
