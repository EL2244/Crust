import Model.AR.PhC
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} {c : Cx} {s s' : RWorld K} {x : SB K} {σ σ' : Sh K} {z : RW K} {W : World}

theorem Inv.pstep (I : Inv c none s x σ z) (T : PStep s s' σ σ' z.w.1 W)
    (hS : Heard c s' x σ' (z.pw W)) :
    Inv c none s' x σ' (z.pw W) := by
  have B := I.toInv0.ground; have M := T.mono (x := x)
  have eo := T.open_eq (c := c) (x := x); have et := T.top_eq (c := c) (x := x); have er := T.runAt_eq (c := c)
  have eg := T.reg_eq (c := c) (x := x); have ea := T.aud_eq (c := c) (x := x); have e2 := T.two_eq; have en := T.num_eq
  have ep := T.party_eq (c := c); have el := T.last_eq (c := c) (x := x); have ek := T.alike_eq (c := c); have eq := T.proc_eq
  have eσ := T.sh; have eW := T.ideal; have e0 := T.real
  have f1 : σ'.recs = σ.recs := by rw [eσ]
  have f2 : σ'.msgs = σ.msgs := by rw [eσ]
  have f3 : σ'.line = σ.line := by rw [eσ]
  have f4 : σ'.fin = σ.fin := by rw [eσ]
  have f5 : σ'.hs = σ.hs := by rw [eσ]
  have f6 : σ'.names = σ.names := by rw [eσ]
  have f7 : σ'.burnt = σ.burnt := by rw [eσ]
  have f8 : σ'.shown = σ.shown := by rw [eσ]
  have f9 : σ'.alts = σ.alts := by rw [eσ]
  have f10 : σ'.rest = σ.rest := by rw [eσ]
  have f11 : σ'.blk = σ.blk := by rw [eσ]
  have f12 : σ'.marked = σ.marked := by rw [eσ]
  have f13 : σ'.frecs = σ.frecs := by rw [eσ]
  have f14 : σ'.two = σ.two := by rw [eσ]
  have g1 : W.runs = z.w.1.runs := by rw [eW]
  have g2 : W.disk = z.w.1.disk := by rw [eW]
  have g3 : W.mark = z.w.1.mark := by rw [eW]
  have h1 : s'.rids = s.rids := by rw [e0]
  have h2 : s'.disk = s.disk := by rw [e0]
  have kn : ∀ P m hs ρ, Known c none s x σ P m hs ρ → Known c none s' x σ' P m hs ρ := fun P m hs ρ h => M.knownS B (.inl rfl) h
  have g4 : (z.pw W).w.1.procs = z.w.1.procs := by show W.procs = _; rw [eW]
  refine ⟨{
    same := { I.same with }
    sound := I.sound
    rids := T.rids.trans (I.rids.trans h1.symm)
    stat := fun Q' hq nf => ?gs
    two := by rw [f14, T.core_eq]; exact I.two
    recs := by rw [f1, eg]; exact I.recs
    vk := f1 ▸ I.vk
    true_msg := by rw [f2, eg]; exact I.true_msg
    pend := by rw [e2, eg]; exact I.pend
    waits := by rw [eg]; exact I.waits
    line := by rw [eo, f3]; exact I.line
    vtag := fun k i j th v e => (I.vtag k i j th v e).imp_right fun ⟨P, m, hs, ρ, a, b⟩ => ⟨P, m, hs, ρ, kn _ _ _ _ a, b⟩
    ftag := fun k i j y v e => (I.ftag k i j y v e).imp_right fun ⟨Q, a1, a2, a3, a4, a5, a6⟩ => ⟨Q, e2 ▸ a1, a2, a3, a4, a5, T.log _ a6⟩
    echo := fun k nm i j th v u e => (I.echo k nm i j th v u e).imp_right
      (Or.imp (fun ⟨P, m, hs, ρ, a, b⟩ => ⟨P, m, hs, ρ, kn _ _ _ _ a, f8 ▸ b⟩) (M.aside B))
    felt := I.felt
    shown := f8 ▸ I.shown
    logged := fun P m ρ o e he => let r := I.logged P m ρ (eo ▸ o) e he
      ⟨f8 ▸ r.1, fun a b => en ▸ M.logged (r.2 a (f7 ▸ b))⟩
    fvk := fun y i ids l h => (I.fvk y i ids l h).imp_right fun ⟨Q, sk, a1, a2, a3, a4, a5, a6, a7⟩ =>
      ⟨Q, sk, e2 ▸ a1, a2, a3, a4, a5, f13 ▸ a6, T.log _ a7⟩
    burnt := fun rid h => let ⟨Q, a, b, d, e⟩ := I.burnt rid (f7 ▸ h)
      ⟨Q, f3 ▸ a, e2 ▸ b, d, fun i hi => ⟨T.log _ (e i hi).1, e2 ▸ (e i hi).2⟩⟩
    link := by rw [e2]; exact I.link
    src := I.src
    ps := PS.keep I.toInv0 M (by rw [eσ]) (fun _ _ _ _ h => h) (fun _ h _ => h) fun _ _ _ _ _ h => h
    expo := by rw [e2, f7, ea]; exact I.expo
    alts := by rw [f9, e2, T.cnt]; exact I.alts
    eng := by rw [e2, er, en, f9, f10]; exact I.eng
    pins := by rw [h1, e2, en, f9, f5]; exact I.pins
    blk := by rw [f11, eo, en, f10]; exact I.blk
    blk_of := by rw [f11, eo, f7]; exact I.blk_of
    wides := by rw [eo, en, f10]; exact I.wides
    used := by rw [e2, f9, f11, eo]; exact I.used
    known := by rw [e2, f7]; exact I.known
    taught := by rw [f7, ea, f11]; exact I.taught
    ridok := by rw [h1, er, en]; exact I.ridok
    hs := by rw [f5, e2, g4, ek, f7, eo]; exact I.hs
    iproc := by rw [f5, g4, show (z.pw W).w.1.runs = _ from g1]; exact I.iproc
    top := fun P m ρ t nb => ?gt
    fin := by rw [f4, et, f7]; exact I.fin
    marked := by rw [f12, f4, e2, ep]; show ∀ rid i, _ → _ ∧ ∀ Q, _ → _ → W.mark _ = true; rw [g3]; exact I.marked
    runs := by rw [h1]; show W.runs.length = _ ∧ _ ∧ _ = W.runs.map _ ∧ _; rw [g1]; exact I.runs
    unused := by rw [h1]; exact I.unused
    kgs := by rw [en]; show W.kgs.Nodup ∧ _ ∧ _ ∧ ∀ n ∈ W.kgs, _; rw [eW, e0]; exact I.kgs
    bats := by
      rw [en, show (z.pw W).w.1.runs = _ from g1]
      show W.bats.Nodup ∧ _ ∧ _ ∧ _ ∧ ∃ kOf : Nat → Nat, _ ∧ W.blocks = (W.bats.map _).sum ∧ _ ∧ ∀ n ∈ W.bats, _
      rw [eW, e0]; exact I.bats
    names := fun y t n h => M.nameAt B (I.names y t n (f6 ▸ h))
    disk := fun p d h => (I.disk p d (h2 ▸ h)).imp (And.imp_right fun a => by
      unfold DiskWas holderOf at a ⊢; rw [f6, show (z.pw W).w.1.disk = _ from g2]; exact a) (M.diskOk B)
    idisk := by rw [e2, f4, ep]; show ∀ p d', W.disk p = _ → _; rw [g2]; exact I.idisk
    marks := by rw [f6, h2]; show ∀ p y, _ → _ ∧ W.mark _ = true; rw [g3, e0]; exact I.marks
    quiet := by show W.okRun = []; rw [eW]; exact I.quiet
    appr := by rw [e0]; exact I.appr
    said := hS
    wrote := fun hd p k e => by
      obtain ⟨n, r, p', a, b, d⟩ := I.wrote hd p k ((T.log_new _ e).resolve_right fun h => h.2 _ _ _ rfl)
      exact ⟨n, r, p', g1 ▸ a, b, M.ilog _ d⟩ }, f2 ▸ I.msgs, f7 ▸ I.burns, I.warm⟩
  case gs =>
    obtain ⟨Q, hQ, n⟩ := T.new Q' hq; rw [n] at nf ⊢
    have := (I.stat Q hQ nf).grow T.ext (.refl x); cases this; constructor <;> assumption
  case gt =>
    rw [et] at t
    obtain ⟨p0, P', p1, cu⟩ := I.top P m ρ t (f7 ▸ nb)
    refine ⟨f5 ▸ p0, P', by rw [g4, eq]; exact p1,
      ⟨ek ▸ cu.alike, en ▸ cu.key, by rw [en, f4]; exact cu.eng, en ▸ cu.out, fun e => cu.live (f4 ▸ e), fun e => ?_⟩⟩
    obtain ⟨cm, a1, a2, a3, a4⟩ := cu.last (f4 ▸ e)
    refine ⟨cm, el ▸ a1, a2, f12 ▸ a3, ?_⟩
    split
    · rename_i k; rwa [if_pos k] at a4
    · rename_i k; rw [if_neg k] at a4
      rw [en]
      exact ⟨a4.1, let ⟨d', u1, u2, u3, u4, u5⟩ := a4.2.1; ⟨d', (M.disk _ _ u1).1, u2, u3, u4, M.ilog _ u5⟩, fun j hj ne => M.ptags _ (a4.2.2 j hj ne)⟩

end E2E.AR
