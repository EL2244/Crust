import Model.TR.PhL
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} [Tb K] {c : Cx} {s : RWorld K} {x : SB K} {σ : Sh K} {z : RW K} {h : Nat} {P Q : RProc K} {m : Inner} {ρ : Rec K}
  {P' : Proc} {rid nm : Y} {cs : List Common} {k : Key} {cm : Common} {γ δ : Type} {F : γ → SB K → Prop} {S : γ → SB K → δ → RW K → Prop}
attribute [local irreducible] unifT

theorem ph_run_liftB {α : Type} (T : Prog Bytes Y α) (G : α × SB K → Rat) :
    ((liftB T).run (c.st K) x).E G = (T.run (lazy (univ Y)) x.1.τ).E fun r => G (r.1, ({ x.1 with τ := r.2 }, x.2)) := by
  induction T generalizing x with
  | ret a => simp [liftB, Prog.run]
  | ask b k ih =>
    have e : ∀ F : BA K × SB K → Rat, (c.st K x (.hash b)).E F =
        (lazy (univ Y) x.1.τ b).E fun r => F (.y r.1, ({ x.1 with τ := r.2 }, x.2)) := fun F => by
      show (Prog.wrap (boxI c.cd true) _ x (.hash b)).E F = _
      simp only [Prog.wrap, boxI, Prog.run, E_map, E_bind, E_pure]
    simp only [liftB, getY, Prog.bind, Prog.run, E_bind, e]; exact E_congr _ fun r => ih r.1
  | coin d k ih => simp only [liftB, Prog.run, E_bind]; exact E_congr _ fun b => ih b
theorem tri_again {α : Type} {T : Prog Bytes Y α} {a : α} (ag : Again T a x.1.τ) {kk : α → BP K γ} {T' : M K δ}
    (H : Tri c F (kk a) T' x z S) : Tri c F ((liftB T).bind kk) T' x z S := fun f g h1 h2 h3 h4 => by
  rw [Prog.E_run_bind, ph_run_liftB, ag _ fun _ _ e => e, E_pure]
  exact H f g h1 h2 h3 h4
theorem ph_run_loc {α : Type} (T : Prog Bytes Y α) (G : α × RW K → Rat) :
    (runR c (loc c.cd c.nk c.cm σ (liftB T)) z).E G =
      (T.run (lazy (univ Y)) z.w.2.2.1).E fun r => G (r.1, { z with w := (z.w.1, z.w.2.1, r.2, z.w.2.2.2) }) := by
  induction T generalizing z with
  | ret a => exact (Fr.runR_ret a z G).trans (by simp [Prog.run])
  | ask b k ih =>
    have e : loc c.cd c.nk c.cm σ (liftB (K := K) (.ask b k)) = M.bind (fun x => locImpl c.cd c.nk c.cm σ.shown x (.hash b)) fun a =>
        loc c.cd c.nk c.cm σ ((match a with | .y y => Prog.ret y | _ => Prog.fail : BP K Y).bind fun y => liftB (k y)) := rfl
    rw [e]; refine (Fr.runR_bind (β := BA K) (fun x => locImpl c.cd c.nk c.cm σ.shown x (.hash b)) _ z G).trans ((runR_hash _ _ _ _ _ _).trans ?_)
    simp only [Prog.run, E_bind]
    exact E_congr _ fun r => ih r.1
  | coin d k ih =>
    simp only [Prog.run, E_bind, ← ih, Fr.E_runR]
    simp only [loc, liftB, Prog.via, Prog.run, E_bind]
theorem tri_encResp {α : Type} {T : Prog Bytes Y α} {q : Cmd} {A : α → Ans} {W' : World}
    (hq : ∀ d G, ((ctrl (wide c.U c.cap) c.cap c.E false z.w.1 q).run (vst c.E c.cap d) z.w.2).E G =
      (T.run (lazy (univ Y)) z.w.2.2.1).E fun a => G ((A a.1, W'), (z.w.2.1, a.2, z.w.2.2.2)))
    {R : α → SB K → RW K → Prop} (H : Tri c No (liftB T) (loc c.cd c.nk c.cm σ (liftB T)) x z fun a y b z' => b = a ∧ R a y z') :
    Tri c No (liftB T) (idlP [] q) x z fun a y b z'' => ∃ z', R a y z' ∧ b = (A a, []) ∧ z'' = z'.pw W' := fun f g h1 h2 h3 h4 => by
  refine Rat.le_trans (H f (fun r => g ((A r.1, []), r.2.pw W')) (fun r r' q => h1 r _ ⟨r'.2, q.2, by rw [q.1], rfl⟩) h2 (fun _ => h3 _)
    fun b z => h4 (A b, []) (z.pw W')) (le_of_eq' ?_)
  rw [ph_run_loc, Fr.E_runR]
  have e : ∀ (G : Ans × IW → Rat) (ω : Om), (ist c.U c.cap c.E (.pure ω) z.w q).E G =
      (T.run (lazy (univ Y)) z.w.2.2.1).E fun a => G (A a.1, (W', z.w.2.1, a.2, z.w.2.2.2)) := fun G ω => by
    simp only [ist, Prog.wrap, E_map]; rw [hq (.pure ω)]
  simp only [idlP, Prog.via, implG, fresh, List.filter_nil, List.map_nil, List.nodup_nil, List.not_mem_nil, false_implies, implies_true,
    and_self, not_true_eq_false, if_false, asks, Prog.bind, Prog.run, E_bind, E_pure, e, List.zip_nil_left, List.nil_append]
  rw [PF.E_one Fr.mass_om]; rfl

variable {φ : RPhase} {pcs : List Common} {a : Common} {prv : Priv} {v : Vec}
theorem PTook.grow {y z'} (T : PTook c s x σ z P rid cs k φ pcs a prv v) (B : Both x z y z') : PTook c s y σ z' P rid cs k φ pcs a prv v :=
  ⟨T.len, (Mono.box (s := s) (σ := σ) (z := { z with w := z'.w, known := z'.known }) (z' := z') B.grow rfl B.used rfl).phPub T.pub, T.sent,
    T.lau, T.beg, T.acc, T.takes, by rw [B.w]; exact T.tags⟩
theorem PTook.next (T : PTook c s x σ z P rid cs k φ pcs a prv v) {L}
    (h1 : if 2 ≤ φ.r + 1 then Again (picksOf c.E (c.E.xa k.ρ) (c.U.par P.hd) cs (whOf c P.hd (cs.getLastD .nil)) φ.μ
      (valV (c.U.par P.hd).S ((pcs ++ [a]).getD 1 .nil).ents (10, 0)).p φ.I) (some L) x.1.τ else L = []) :
    PhPub c x σ P.hd k cs (rid, P.th, φ.I, φ.M) φ.μ (pcs ++ [a]) L := by
  have l1 : (pcs ++ [a]).length = φ.r + 1 := by simp [T.len.1]
  refine ⟨T.pub.mu, fun t a e => ?_, l1 ▸ h1⟩
  by_cases lt : t < pcs.length
  · rw [List.getElem?_append_left lt] at e; exact T.pub.acc t a e
  · have := (List.getElem?_eq_some_iff.1 e).1
    have et : t = φ.r := by have := T.len.1; omega
    rw [List.getElem?_append_right (by omega)] at e
    cases List.mem_singleton.1 (List.mem_of_getElem? e); exact et ▸ T.acc
theorem PTook.third (T : PTook c s x σ z P rid cs k φ pcs a prv v) (r2 : φ.r = 2) :
    PhPub c x σ P.hd k cs (rid, P.th, φ.I, φ.M) φ.μ (pcs ++ [a]) φ.picks := by
  have l := T.len.1
  have u := T.pub.hpick; rw [if_pos (by omega)] at u
  refine T.next ?_
  rw [if_pos (by omega), List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]; exact u

theorem gate_tri (H : RInv c s x σ z) (hP : s.procs[h]? = some P) (hd : P.dead = false) (hr : P.rid = some rid) (hc : P.cs = some cs)
    (hk : P.hd.kh = some k) (He : Here c s x σ z P rid cs k Q m ρ P' cm) (T : PTook c s x σ z P rid cs k φ pcs a prv v) (r2 : φ.r = 2)
    {kk : List Bytes → BP K γ} {k' : Msg × Sh K → M K δ}
    (hK : ∀ u l y z', RInv c s y { σ with pm := l } z' → PhPub c y { σ with pm := l } P.hd k cs (rid, P.th, φ.I, φ.M) φ.μ (pcs ++ [a]) φ.picks →
      Grow x y → look l ((rid, P.th, φ.I, φ.M), P.i, 2) = some u → u.ent = .nil →
      u.sum = form c.E P.out P.share.sec (.gate φ.I (lag ptP (c.U.par P.hd).S P.i 0) ((c.U.par P.hd).S.idxOf P.i) (c.U.par P.hd).S.length
        ((sides ((c.U.par P.hd).kits cs φ.I)).zip (valV (c.U.par P.hd).S a.ents (φ.picks.length, 0)).p)) →
      Tri c F (kk u.encResps) (k' (u, { σ with pm := l })) y z' S) :
    Tri c F ((liftB (encRespsProg P.out P.share.sec φ.I
        (locked (c.U.par P.hd).f ((c.U.par P.hd).S.idxOf P.i) (c.U.par P.hd).S.length φ.I φ.picks))).bind kk)
      ((phaseMsg σ P.i (rid, P.th, φ.I, φ.M) 2 ⟨a, prv⟩).bind k') x z S := by
  obtain ⟨q1, q2, -, -, q7, q8⟩ := He.eqs
  obtain ⟨φ', a', d, b, h2, pk, no⟩ := T.cases He
  have ok := He.partySlot.ok
  have er := He.hrid
  have l0 : pcs.length = 2 := T.len.1.trans r2
  have h1 : φ'.I = φ.I := b.head.1
  have nx := T.third r2
  rw [r2] at no pk
  unfold phaseMsg
  cases e0 : look σ.pm ((rid, P.th, φ.I, φ.M), P.i, 2) with
  | some u =>
    have lt : 2 < φ'.cs.length := (b.kept _).1 (by rw [q1, e0]; rfl)
    obtain ⟨-, p1, -⟩ := pub_le (q2 ▸ ok) nx (q2 ▸ b.pub) (by simp; omega)
    obtain ⟨v1, v2, v3⟩ := (b.vals _ u (q1 ▸ e0)).2.2 rfl
    have : φ'.cs.getD 2 .nil = a := by
      rw [← ph_snoc l0 a .nil, p1, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos (by simp; omega)]
    rw [q7, q8, q2, q1, h1, ← pk (Nat.le_refl _)] at v2 v3
    rw [this] at v2
    exact tri_again v3 (hK u σ.pm x z H nx (.refl x) e0 v1 v2)
  | none =>
    obtain ⟨o2, o3, tk⟩ := no e0
    have up := He.partySlot.up; rw [← He.hcs] at up
    have eo : z.w.2.1.out (σ.num ρ.rid) P'.i = P.out := by
      rw [He.partySlot.pi, ← q7]; exact He.partySlot.cur.out (by rw [He.partySlot.hcs.1]; nofun)
    have ek : z.w.2.1.key (σ.num ρ.rid) P'.i = P.share := by rw [He.partySlot.pi, ← q8]; exact He.partySlot.cur.key
    have el : φ'.cs.length = 2 := o2 ▸ l0
    have pr := He.partySlot.par.trans (congrArg c.U.par q2)
    have pi := He.partySlot.pi.trans q1
    unfold nmAt lenAt at tk; rw [if_neg (by omega), if_neg (by omega), ← o3] at tk
    generalize ev : form c.E P.out P.share.sec (.gate φ.I (lag ptP (c.U.par P.hd).S P.i 0) ((c.U.par P.hd).S.idxOf P.i) (c.U.par P.hd).S.length
        ((sides ((c.U.par P.hd).kits cs φ.I)).zip (valV (c.U.par P.hd).S a.ents (φ.picks.length, 0)).p)) = g at hK
    have hD := pdoes_r2 (u := z.w.2) up a' b.len.2 b.head.2.2.2 He.partySlot.kind pr el tk (v := g) (by rw [eo, ek, pi, h1, o3, ev])
    rw [eo, ek, pi, h1, o3, q1, er] at hD
    rw [Ph.bind_assoc]; unfold idlMsg; rw [Ph.bind_assoc]
    refine Tri.bind ((tri_encResp (σ := σ) (A := fun lk => .out (.msg { sum := g, encResps := lk }))
      (R := fun lk y z' => Both x z y z' ∧ y.1.priv = x.1.priv ∧ Again (encRespsProg P.out P.share.sec φ.I
        (locked (c.U.par P.hd).f ((c.U.par P.hd).S.idxOf P.i) (c.U.par P.hd).S.length φ.I φ.picks)) lk y.1.τ) hD (((Tri.dry (D := No) ((AllQ.liftB (fun _ => trivial) _)) (AllQ.liftB (fun _ => trivial) _)
      H.inv.same H.inv.sound).post (Post.encResps _ _ _ _)).mono (fun _ _ _ _ q => ⟨q.1.1, q.1.2.1, q.1.2.2.2, q.2⟩) fun _ _ d => d)).mono
      (fun _ _ _ _ q => q) nofun) fun lk y b' z'' q => ?_
    obtain ⟨z', ⟨B, ep, ag⟩, e1, e2⟩ := q
    subst e1 e2
    have H₁ := H.both B (NewP.of_eq ep _)
    obtain ⟨Q₁, m₁, ρ₁, P₁, cm₁, He₁⟩ := here_of H₁ hP hd hr hc hk (.inl ⟨He.batch, by rw [← q2]; simp [He.hcs, He.partySlot.hcs.2]⟩)
    have T₁ := T.grow B
    obtain ⟨r1, r2', -, -, r7, r8⟩ := He₁.eqs
    obtain ⟨φ₁, a₁, d₁, b₁, g2, -, -⟩ := T₁.cases He₁
    have ew : z'.w.1 = z.w.1 := by rw [B.w]
    have eP : P₁ = P' := by
      have u1 := He₁.partySlot.up.here; have u2 := He.partySlot.up.here
      rw [He₁.hrid, r1, ew] at u1; rw [er, q1, u1] at u2; exact Option.some.inj u2
    subst eP
    cases a₁.symm.trans a'
    have R := step_ideal H₁ He₁.partySlot T.lau He₁.hrid.symm (ψ := { φ' with cs := φ'.cs ++ [a], sent := .nil }) a₁ d₁ (r1 ▸ T.beg)
      (u := { sum := g, encResps := lk }) (by rw [r1, el]; exact e0) none
      (fun M => ⟨⟨h1, b₁.head.2.1, b₁.head.2.2.1, M.admits b₁.head.2.2.2⟩, ⟨by simp [el], b₁.len.2⟩,
        M.phPub (by rw [r2', ← He₁.hcs]; show PhPub c y σ _ _ _ _ φ'.μ (φ'.cs ++ [a]) φ'.picks; rw [o2, h2, o3]; exact T₁.third r2), ?_,
        fun t => ?_, fun t u e' => ?_⟩) fun t ht => ?_
    · rw [r1, el, ← He₁.hcs, He₁.hrid, ew, h1, o3] at R
      exact hK _ _ y _ R.1 (R.2.phPub (T₁.third r2)) B.grow (if_pos rfl) rfl rfl
    · unfold PEnt; rw [if_neg (by simp)]
      exact ⟨_, by show look (_ :: _) _ = _; rw [pm_cons, if_pos (by simp)], rfl⟩
    · show (look (_ :: _) _).isSome ↔ t < (φ'.cs ++ [a]).length
      rw [pm_cons, List.length_append]
      have := b₁.kept t
      split
      · simp; omega
      · rw [this]; simp; omega
    · have e' : look (_ :: _) _ = _ := e'
      rw [pm_cons] at e'; split at e'
      · rename_i e2; cases e'; rw [← e2, el]
        refine ⟨nofun, nofun, fun _ => ⟨rfl, ?_, ?_⟩⟩
        · show g = form _ _ _ (.gate φ'.I _ _ _ ((sides (Par.kits _ _ φ'.I)).zip (valV _ ((φ'.cs ++ [a]).getD 2 .nil).ents (φ'.picks.length, 0)).p))
          rw [r7, r8, r2', r1, h1, ← He₁.hcs, ph_snoc el, o3, ev]
        · show Again (encRespsProg _ _ φ'.I (locked _ _ _ φ'.I φ'.picks)) lk _
          rw [r7, r8, r2', r1, h1, o3]; exact ag
      · have lt := (b₁.kept t).1 (by rw [e']; rfl)
        exact ⟨(b₁.vals t u e').1, fun q => by rw [← He₁.hcs]; exact (b₁.vals t u e').2.1 q, fun q => by omega⟩
    · have le : t ≤ φ'.cs.length := el ▸ ht.2
      refine .inl ⟨le, ?_, by show (φ'.I, φ'.M, (φ'.cs ++ [a]).take t) = _; rw [List.take_append_of_le_length le]⟩
      match t with
      | 0 => rfl
      | 1 => rfl
      | _ + 2 => rfl

end E2E.TR
