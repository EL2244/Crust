import Model.TR.PhC
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} [Tb K] {c : Cx} {s s' : RWorld K} {x : SB K} {σ σ' : Sh K} {z : RW K} {W : World}

def Phs (c : Cx) (x : SB K) (σ : Sh K) (z : RW K) (P : RProc K) (rid : Y) (k : Key) (cs : List Common) (P' : Proc) : Prop :=
  (∀ a, a ∈ P'.unused ↔ Had c σ P.hd (csOf P) rid P.i a ∧ ∀ κ ∈ σ.lau, κ.1 = rid → a ∉ κ.2.2.1) ∧
  P'.phases.length = (σ.lau.filter (·.1 = rid)).length ∧
  ∀ (t : Nat) κ φ, (σ.lau.filter (·.1 = rid))[t]? = some κ → P'.phases[t]? = some φ → PhIdeal c x σ z P P' k cs κ φ

theorem Inv.pstep (I : Inv c none s x σ z) (T : PStep s s' σ σ' z.w.1 W) (hPT : PTagsOk c σ' W)
    (hTag : ∀ P m ρ cm (κ : Kap) j, Open c s x σ P m ρ → ρ.rid = κ.1 → P.round = (c.U.par P.hd).k + 10 → P.hd.kind = .batch → Last c s x σ κ.1 P.hd cm →
      j ∈ (c.U.par P.hd).S → j ≠ P.i → (κ, P.i) ∈ σ.beg → κ ∉ σ.lau → κ ∈ σ'.lau →
      (⟨σ.num κ.1, .sign, P.i, j, (csOf P ++ [cm], some (κ.2.2.1, κ.2.2.2, [])), .nil⟩ : PTag) ∈ W.tags)
    (hReady : ∀ P m ρ P' P'' cm k, Top c s x σ P m ρ → z.w.1.procs[σ.proc ρ.rid P.i]? = some P' → W.procs[σ.proc ρ.rid P.i]? = some P'' →
      Cur c s x σ z P ρ.rid P' → (ρ.rid, P.i) ∈ σ.fin → P.hd.kind = .batch → P'.cs = some (csOf P ++ [cm]) → P.hd.kh = some k →
      Phs c x σ z P ρ.rid k (csOf P ++ [cm]) P' → Phs c x σ' (z.pw W) P ρ.rid k (csOf P ++ [cm]) P'')
    (hBeg : ∀ κ i, (κ, i) ∈ σ'.beg → (κ, i) ∈ σ.beg ∨ Began c s' x σ' κ i)
    (hLau : σ'.lau.Nodup ∧ (∀ κ ∈ σ'.lau, ∀ κ' ∈ σ'.lau, κ.1 = κ'.1 → κ ≠ κ' → ∀ a ∈ κ.2.2.1, a ∉ κ'.2.2.1) ∧
      ∀ κ ∈ σ'.lau, κ ∈ σ.lau ∨ ∃ Q, Two σ Q κ.1 ∧ Q.hd.kind = .batch ∧ ∀ j ∈ (c.U.par Q.hd).hon (c.U.par Q.hd).S, (κ, j) ∈ σ'.beg)
    (hPm : ∀ κ i t, (look σ'.pm (κ, i, t)).isSome → (look σ.pm (κ, i, t)).isSome ∨ (κ ∈ σ'.lau ∧ (κ, i) ∈ σ'.beg))
    (hBegun : ∀ n i cs J m, .begun n i cs J m ∈ W.log → .begun n i cs J m ∈ z.w.1.log ∨
      ∃ κ ∈ σ'.lau, n = σ.num κ.1 ∧ J = κ.2.2.1 ∧ m = κ.2.2.2)
    (hRet : ∀ r i a, (r, i, a) ∈ σ'.ret → (r, i, a) ∈ σ.ret ∨ (r, i) ∈ σ.fin := by exact fun _ _ _ a => .inl a) :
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
  have back : ∀ (h : Nat) P'', W.procs[h]? = some P'' → ∃ P' u ph, z.w.1.procs[h]? = some P' ∧ P'' = { P' with unused := u, phases := ph } :=
    fun h P'' a => by
      have hh : h < z.w.1.procs.length := T.len ▸ (List.getElem?_eq_some_iff.1 a).1
      obtain ⟨u, ph, b, -⟩ := T.proc h _ (List.getElem?_eq_getElem hh)
      exact ⟨_, u, ph, List.getElem?_eq_getElem hh, Option.some.inj (a.symm.trans b)⟩
  refine ⟨{
    same := { I.same with }
    sound := I.sound
    rids := T.rids.trans (I.rids.trans h1.symm)
    stat := fun Q' hq => ?gs
    two := by rw [f14, T.core_eq]; exact I.two
    recs := by rw [f1, eg]; exact I.recs
    vk := f1 ▸ I.vk
    true_msg := by rw [f2, eg]; exact I.true_msg
    pend := by rw [e2, eg]; exact I.pend
    waits := by rw [eg]; exact I.waits
    line := by rw [eo, f3]; exact I.line
    vtag := fun k i j th v e => let ⟨P, m, hs, ρ, a, b⟩ := I.vtag k i j th v e; ⟨P, m, hs, ρ, kn _ _ _ _ a, b⟩
    ftag := fun k i j y v e => let ⟨Q, a1, a2, a3, a4, a5, a6⟩ := I.ftag k i j y v e; ⟨Q, e2 ▸ a1, a2, a3, a4, a5, T.log _ a6⟩
    echo := fun k nm i j th v u e => (I.echo k nm i j th v u e).imp (fun ⟨P, m, hs, ρ, a, b⟩ => ⟨P, m, hs, ρ, kn _ _ _ _ a, f8 ▸ b⟩)
      (Or.imp (fun ab => ⟨f8 ▸ ab.1, ?ge⟩) (M.pecho B))
    nonce := fun k e l v h => ?gn
    shown := f8 ▸ I.shown
    logged := fun P m ρ o e he => let r := I.logged P m ρ (eo ▸ o) e he
      ⟨f8 ▸ r.1, fun a b => en ▸ M.logged (r.2 a (f7 ▸ b))⟩
    fvk := fun y i ids l h => let ⟨Q, sk, a1, a2, a3, a4, a5, a6, a7⟩ := I.fvk y i ids l h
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
    wides := by rw [eo]; exact I.wides
    used := by rw [e2, f9, f11, eo]; exact I.used
    known := by rw [e2, f7]; exact I.known
    taught := by rw [f7, ea, f11]; exact I.taught
    ridok := by rw [h1, e2]; exact I.ridok
    hs := fun rid i h e => ?gh
    iproc := fun h P'' a => by obtain ⟨P', u, ph, b, rfl⟩ := back h P'' a; rw [f5]; exact I.iproc h P' b
    top := fun P m ρ t nb => ?gt
    fin := by rw [f4, et, f7]; exact I.fin
    marked := by rw [f12, f4, e2, ep]; show ∀ rid i, _ → _ ∧ ∀ Q, _ → _ → W.mark _ = true; rw [g3]; exact I.marked
    runs := by rw [h1]; show W.runs.length = _ ∧ _ ∧ _ = W.runs.map _ ∧ _; rw [g1]; exact I.runs
    unused := by rw [h1]; exact I.unused
    kgs := by rw [en]; show W.kgs.Nodup ∧ _ ∧ _ ∧ ∀ n ∈ W.kgs, _; rw [eW, e0]; exact I.kgs
    bats := by
      rw [en, e2]; show W.bats.Nodup ∧ _ ∧ _ ∧ _ ∧ ∃ kOf : Nat → Nat, _ ∧ W.blocks = (W.bats.map _).sum ∧ _ ∧ ∀ n ∈ W.bats, _
      rw [eW, e0]; exact I.bats
    names := fun y t n h => M.nameAt B (I.names y t n (f6 ▸ h))
    disk := fun p d h => M.diskOk B (I.disk p d (h2 ▸ h))
    idisk := by rw [e2, f4, ep]; show ∀ p d', W.disk p = _ → _; rw [g2]; exact I.idisk
    marks := by rw [f6, h2]; show ∀ p y, _ → _ ∧ W.mark _ = true; rw [g3, e0]; exact I.marks
    quiet := by show W.okRun = []; rw [eW]; exact I.quiet
    appr := by rw [e0]; exact I.appr
    beg := fun κ i e => (hBeg κ i e).elim (fun e => M.began B (I.beg κ i e)) id
    lau := ⟨hLau.1, hLau.2.1, fun κ e => by
      rw [e2]; exact (hLau.2.2 κ e).elim (fun e => let ⟨Q, a, b, f⟩ := I.lau.2.2 κ e; ⟨Q, a, b, fun j hj => T.beg _ (f j hj)⟩) id⟩
    pm := fun κ i t e => (hPm κ i t e).elim (fun e => let r := I.pm κ i t e; ⟨T.lau.subset r.1, T.beg _ r.2⟩) id
    begun := fun n i cs J m e => by
      rw [en]; exact (hBegun n i cs J m e).elim (fun e => let ⟨κ, a, b⟩ := I.begun n i cs J m e; ⟨κ, T.lau.subset a, b⟩) id
    wrote := fun hd p k e => by
      obtain ⟨n, r, p', a, b, d⟩ := I.wrote hd p k ((T.log_new _ e).resolve_right fun h => h.2 _ _ _ rfl)
      exact ⟨n, r, p', g1 ▸ a, b, T.ilog _ d⟩
    ptags := hPT
    ret := fun r i a h => f4 ▸ (hRet r i a h).elim (I.ret r i a) id }, f2 ▸ I.msgs, f7 ▸ I.burns⟩
  case gs =>
    obtain ⟨Q, hQ, n⟩ := T.new Q' hq; rw [n]
    have := (I.stat Q hQ).grow T.ext (.refl x); cases this; constructor <;> assumption
  case ge =>
    obtain ⟨P, m₀, ρ, cm, κ, pcs, u', a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6, b7⟩ := ab.2
    refine ⟨P, m₀, ρ, cm, κ, pcs, u', eo ▸ a1, a2, a3, a4, a5, el ▸ a6, a7, a8, a9, b1, T.beg _ b2, M.pent b3, b4, b5,
      fun e => T.lau.subset (b6 e), fun l => ?_⟩
    rw [en]
    by_cases o : κ ∈ σ.lau
    · exact T.tags _ (b7 o)
    · have e1 : pcs = [] := Classical.byContradiction fun e1 => o (b6 e1)
      subst e1 a3
      have : u' = .nil := b3
      rw [b4, b5 rfl, this]; exact hTag P m₀ ρ cm κ j a1 a2 a4 a5 a6 a7 a8 b2 o l
  case gn =>
    obtain ⟨Q, hQ, a⟩ := I.nonce k e l v h
    obtain ⟨Q', hq, n⟩ := T.old Q hQ; exact ⟨Q', hq, by rw [n]; exact a⟩
  case gh =>
    obtain ⟨Q, P', a1, a2, a3, a4, a5⟩ := I.hs rid i h (f5 ▸ e)
    obtain ⟨u, ph, b, -⟩ := T.proc _ _ a3
    exact ⟨Q, _, e2 ▸ a1, a2, b, ek ▸ a4, by rw [f7, eo]; exact a5⟩
  case gt =>
    rw [et] at t
    obtain ⟨p0, P', p1, cu⟩ := I.top P m ρ t (f7 ▸ nb)
    obtain ⟨u, ph, p5, p6⟩ := T.proc _ _ p1
    have co := t.1.core
    obtain ⟨_, co⟩ := co
    have kd : P'.hd.kind = P.hd.kind := by rw [cu.alike.2.1]; rfl
    refine ⟨f5 ▸ p0, _, eq ▸ p5, ⟨ek ▸ cu.alike, en ▸ cu.key, by rw [en, f4]; exact cu.eng, en ▸ cu.out, fun e => ?_, fun e => ?_⟩⟩
    · have l := cu.live (f4 ▸ e)
      have := p6 fun ⟨k, cs, a, b⟩ => by
        have kk : kH P'.hd = (c.U.par P.hd).k := by rw [kH_eq c.U (hd := P.hd) (kd ▸ k), cu.alike.2.1]; rfl
        have := ph_len B.toBase co (kd ▸ k); rw [← l.2.1, a] at this; simp only [Option.getD_some] at this; omega
      rw [this.1, this.2]; exact l
    · obtain ⟨cm, a1, a2, a3, a4⟩ := cu.last (f4 ▸ e)
      refine ⟨cm, el ▸ a1, a2, f12 ▸ a3, ?_⟩
      split
      · rename_i k; rw [if_pos k] at a4
        obtain ⟨ky, b1, b2, b3⟩ := a4
        exact ⟨ky, b1, b2, hReady P m ρ P' _ cm ky t p1 p5 cu (f4 ▸ e) k a2 b1 b3⟩
      · rename_i k; rw [if_neg k] at a4
        rw [en]
        exact ⟨a4.1, let ⟨d', u1, u2, u3, u4, u5⟩ := a4.2.1; ⟨d', (M.disk _ _ u1).1, u2, u3, u4, M.ilog _ u5⟩, fun j hj ne => T.tags _ (a4.2.2 j hj ne)⟩

end E2E.TR
