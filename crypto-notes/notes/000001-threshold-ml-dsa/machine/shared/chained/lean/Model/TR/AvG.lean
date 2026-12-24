import Model.TR.AvF
import Model.TR.FmC
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} [Tb K] {c : Cx} {s : RWorld K} {x : SB K} {σ σ₁ : Sh K} {z z₁ : RW K} {P Q P₀ : RProc K} {m m' : Inner} {hs : List Nat}
  {ρ ρ' : Rec K} {cur : Option (RProc K)} {u : Msg} {P' : Proc}

theorem Agree.stay {i j ω p t ω' p' t'} (A : Agree i ω p t ω' p' t') (e : j ≠ i) : Stay j ω p t ω' p' t' :=
  ⟨A.s, ⟨(A.b j e).1, fun h _ _ => (A.blk j h).2 _⟩, (A.b j e).2⟩
theorem Mid.invI (D : Due c cur s x σ z P m hs ρ) (F : Mid c s x σ z P m ρ σ₁ z₁) :
    InvI c s x (advSh c x σ₁ P m ρ) (advZ z₁ (x.1.name P.sk) m) := by
  have I := D.inv; have B := I.ground; have M := F.mono D
  have op : ∀ {Q m' ρ'}, Open c s x (advSh c x σ₁ P m ρ) Q m' ρ' ↔ Open c s x σ Q m' ρ' ∨ (Q = P ∧ m' = m ∧ ρ' = ρ) := F.opened D
  obtain ⟨ln, h1, r1, b1, e⟩ : ∃ ln h1 r1 b1, σ₁ = { σ with line := ln, hs := h1, rest := r1, blk := b1 } := ⟨_, _, _, _, F.sh⟩
  subst e
  have oP := op.2 (.inr ⟨rfl, rfl, rfl⟩)
  obtain ⟨u, co, _⟩ := D.core
  have sy := I.says co
  have tP : ∀ {Q m' ρ'}, Top c s x σ Q m' ρ' → (ρ.x ≠ none → ¬ (ρ'.rid = ρ.rid ∧ Q.i = P.i)) → Top c s x (advSh c x _ P m ρ) Q m' ρ' :=
    fun t ne => ⟨op.2 (.inl t.1), t.2.1, fun Q₁ m₁ ρ₁ o n a b => (op.1 o).elim (fun o => t.2.2 Q₁ m₁ ρ₁ o n a b) fun ⟨e1, _, e3⟩ =>
      absurd ⟨by rw [← a, e3], by rw [← b, e1]⟩ (ne (e3 ▸ n))⟩
  have tB : ∀ {Q m' ρ'}, Top c s x (advSh c x _ P m ρ) Q m' ρ' → Open c s x σ Q m' ρ' → Top c s x σ Q m' ρ' :=
    fun t o => ⟨o, t.2.1, fun Q₁ m₁ ρ₁ o₁ => t.2.2 Q₁ m₁ ρ₁ (op.2 (.inl o₁))⟩
  have fin : ∀ rid i, (rid, i) ∈ σ.fin → rid ∉ σ.burnt ∧ ∃ P₁ m₁ ρ₁, Top c s x (advSh c x _ P m ρ) P₁ m₁ ρ₁ ∧ ρ₁.rid = rid ∧ P₁.i = i ∧
      P₁.round = lastRound (c.U.par P₁.hd) ∧ (c.U.par P₁.hd).keeps i := fun rid i h =>
    let ⟨n, Q, m', ρ', t, a, b, d⟩ := I.fin rid i h
    ⟨n, Q, m', ρ', tP t fun hx e => D.nofin hx (by rw [← e.1, ← e.2, a, b]; exact h), a, b, d⟩
  have ew : (advZ z₁ (x.1.name P.sk) m).w = z₁.w := rfl
  rcases F.body with ⟨q, _, e1, e2, e3, _, e5⟩ | ⟨hx, nb, P', E⟩
  · dsimp only at e1 e2 e3; subst e1 e2 e3
    rw [e5] at ew
    refine { ridok := I.ridok, iproc := ew ▸ I.iproc, fin := fin, marked := ew ▸ I.marked, runs := ew ▸ I.runs, unused := ew ▸ I.unused
             kgs := ew ▸ I.kgs, bats := ew ▸ I.bats, names := fun a t n h => M.nameAt B (I.names a t n h)
             disk := fun p d h => M.diskOk B (I.disk p d h), idisk := ew ▸ I.idisk, marks := ew ▸ I.marks, quiet := ew ▸ I.quiet
             appr := I.appr, beg := fun κ i h => M.began B (I.beg κ i h), lau := I.lau, ret := I.ret, pm := I.pm, begun := ew ▸ I.begun
             wrote := ew ▸ I.wrote, ptags := ew ▸ I.ptags
             hs := fun rid i h e => let ⟨Q, P₂, a1, a2, a3, a4, a5⟩ := I.hs rid i h e
               ⟨Q, P₂, a1, a2, ew ▸ a3, a4, a5.imp_right fun ⟨T, mT, ρT, o, r⟩ => ⟨T, mT, ρT, op.2 (.inl o), r⟩⟩
             top := fun Q m' ρ' t nb => ?_ }
    rcases op.1 t.1 with o | ⟨rfl, _, rfl⟩
    · obtain ⟨a, P₂, b, C⟩ := I.top Q m' ρ' (tB t o) nb
      obtain ⟨_, cq⟩ := o.core
      exact ⟨a, P₂, ew ▸ b, M.curr B C (I.says cq).rid.2.1 cq.static (by rw [ew]) (fun _ => by rw [ew])
        (fun R ω p t h => ⟨ω, p, t, ew ▸ h, .refl ..⟩) id rfl (fun _ _ _ => rfl) fun _ h => h⟩
    · exact (q.elim t.2.1 nb).elim
  · have w := E.world.1
    obtain ⟨h₀, o1, o2⟩ := E.own
    have o1 : look h1 (ρ.rid, P.i) = some h₀ := o1
    obtain ⟨Q₀, t1, t2, t3, t4, t5, _⟩ := I.two_of co D.reg.anc
    have al : Alike c σ ρ.rid Q₀ P' := by have := E.cur.alike; unfold Alike partyI at *; rw [t3, t4, t5]; exact this
    have pr : ∀ {a h}, look σ.hs a = some h → look h1 a = some h := fun g => E.hsM g
    refine { ridok := I.ridok, fin := fin, marked := by rw [ew, w]; exact I.marked
             runs := ⟨by rw [ew, w]; exact I.runs.1, ?_, by rw [ew, E.world.2.2.2, w]; exact I.runs.2.2.1, I.runs.2.2.2⟩
             unused := fun a g1 g2 => ?_, kgs := ?_, bats := ?_, names := fun a t n h => M.nameAt B (I.names a t n h)
             disk := fun p d h => M.diskOk B (I.disk p d h), idisk := by rw [ew, w]; exact I.idisk, marks := by rw [ew, w]; exact I.marks
             quiet := by rw [ew, w]; exact I.quiet, appr := I.appr, beg := fun κ i h => M.began B (I.beg κ i h), lau := I.lau, ret := I.ret, pm := I.pm
             begun := by rw [ew, w]; exact I.begun, wrote := by rw [ew, w]; exact I.wrote
             hs := fun rid i h e => ?_, iproc := fun h P₂ e => ?_, top := fun Q m' ρ' t nb => ?_
             ptags := fun rid i P₂ e1 e2 t κ φ cs a1 a2 a3 j hj ne r v a4 a5 => ?_ }
    · by_cases k : (rid, i) = (ρ.rid, P.i)
      · cases k; cases o1.symm.trans e
        exact ⟨Q₀, P', t1, t5, o2, al, .inr ⟨P, m, ρ, oP, hx, rfl, rfl⟩⟩
      · have e := (E.hsB e).resolve_right k
        obtain ⟨Q, P₂, a1, a2, a3, a4, a5⟩ := I.hs rid i h e
        exact ⟨Q, P₂, a1, a2, E.other I k e a3, a4, a5.imp_right fun ⟨T, mT, ρT, o, r⟩ => ⟨T, mT, ρT, op.2 (.inl o), r⟩⟩
    · rcases E.back e with g | ⟨g, rfl⟩
      · obtain ⟨rid, a⟩ := I.iproc h P₂ g; exact ⟨rid, pr a⟩
      · exact ⟨ρ.rid, E.cur.alike.2.2.1 ▸ g⟩
    · rcases op.1 t.1 with o | ⟨rfl, _, rfl⟩
      · have ne : (ρ'.rid, Q.i) ≠ (ρ.rid, P.i) := fun e => by
          injection e with e1 e2
          have := t.2.2 P m ρ oP hx e1.symm e2.symm; have := D.below hx o t.2.1 e1 e2; omega
        obtain ⟨a, P₂, b, C⟩ := I.top Q m' ρ' (tB t o) nb
        obtain ⟨_, cq⟩ := o.core
        have hr := (I.says cq).rid.2.1
        have nv : (σ.num ρ'.rid, Q.i) ≠ (σ.num ρ.rid, P.i) := fun e => by
          injection e with e1 e2; exact ne (by rw [av_num_inj I hr sy.rid.2.1 e1, e2])
        obtain ⟨h, eh⟩ := Option.isSome_iff_exists.1 a
        refine ⟨twSome (fun _ => pr) a, P₂, ?_, M.curr B C hr cq.static (E.vault _ _ nv).1 (fun _ => (E.vault _ _ nv).2)
          (fun R ω p t g => (E.engAt g).elim (fun q => ⟨ω, p, t, q.2, .refl ..⟩) fun ⟨q, ω', p', t', g', A⟩ =>
            ⟨ω', p', t', g', A.stay fun e => nv (by rw [q, e])⟩) id rfl (fun _ _ _ => rfl) fun _ h => h⟩
        rw [M.proc a]; simp only [Sh.proc, eh, Option.getD_some] at b ⊢; exact E.other I ne eh b
      · refine ⟨by show (look h1 _).isSome; rw [o1]; rfl, P', by simp only [Sh.proc, advSh, o1, Option.getD_some]; exact o2, ?_⟩
        have C := E.cur
        exact ⟨C.alike, C.key, C.eng, C.out, C.live, fun g => absurd g (D.nofin hx)⟩
    · obtain ⟨_, _, _, _, _, _, _, e, _⟩ := E.eng
      rw [ew, e, List.length_set]; exact I.runs.2.1
    · obtain ⟨_, _, _, _, _, _, _, e, _⟩ := E.eng
      have := av_num_lt I sy.rid.2.1
      rw [ew, e, List.getElem?_set_ne (by omega)]; exact I.unused a g1 g2
    · obtain ⟨a1, a2, a3, a4⟩ := I.kgs
      rw [ew]
      rcases E.kgs with e | ⟨e1, e, e2⟩ <;> rw [e]
      · exact ⟨a1, a2, a3, a4⟩
      · refine ⟨List.nodup_append.2 ⟨a1, by simp, fun a h b hb => by rw [List.mem_singleton.1 hb]; exact fun e => e1 (e ▸ h)⟩, a2, a3,
          fun a h => (List.mem_append.1 h).elim (a4 a) fun h => ⟨ρ.rid, e2, sy.rid.2.1, List.mem_singleton.1 h⟩⟩
    · obtain ⟨a1, a2, a3, a4, kOf, a5, a6, a7, a8⟩ := I.bats
      rw [ew]
      rcases E.bats with e | ⟨e1, e, e2, e3⟩
      · rw [e.1, e.2]; exact ⟨a1, a2, a3, a4, kOf, a5, a6, a7, a8⟩
      · rw [e, e2]
        refine ⟨List.nodup_cons.2 ⟨e1, a1⟩, a2, a3, a4, kOf, a5, ?_, a7, fun a h => (List.mem_cons.1 h).elim (fun q => ⟨ρ.rid, e3, q⟩) (a8 a)⟩
        rw [List.map_cons, List.sum_cons, a7 Q₀ _ t1 e3, t3, a6]; omega
    · obtain ⟨h, eh⟩ := Option.isSome_iff_exists.1 e2
      have eh : look h1 (rid, i) = some h := eh
      simp only [Sh.proc, advSh, eh, Option.getD_some] at e1
      by_cases k : (rid, i) = (ρ.rid, P.i)
      · cases k; cases o1.symm.trans eh; cases o2.symm.trans e1
        rw [(E.cur.live (D.nofin hx)).2.2.2.2.2] at a2; cases a2
      · have eh' := (E.hsB eh).resolve_right k
        obtain ⟨_, P₃, _, _, g, _⟩ := I.hs rid i h eh'
        cases (E.other I k eh' g).symm.trans e1
        exact E.tags _ (I.ptags rid i P₂ (by simp only [Sh.proc, eh', Option.getD_some]; exact g) (by rw [eh']; rfl) t κ φ cs a1 a2 a3 j hj ne r v a4 a5)
theorem Mid.advanced (D : Due c cur s x σ z P m hs ρ) (F : Mid c s x σ z P m ρ σ₁ z₁) :
    Advanced c cur s x σ z P m (m, advSh c x σ₁ P m ρ) (advZ z₁ (x.1.name P.sk) m) :=
  ⟨rfl, ⟨F.invS D, F.invG D, F.invI D⟩, F.mono D, by rw [F.sh]; rfl, by rw [F.sh]; rfl, by rw [F.sh]; rfl, by rw [F.sh]; rfl,
    by rw [F.sh]; rfl, by unfold advZ; rw [F.zx.1]⟩

end E2E.TR
