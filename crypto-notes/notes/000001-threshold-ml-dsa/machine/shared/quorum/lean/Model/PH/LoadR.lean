import Model.PH.Load
import Model.PH.ReadyR
import Model.PH.KeysR
set_option exponentiation.threshold 400
/-! The entries of round 19 are forms of the shares in the vault. -/
namespace E2E
open MM Fields
/-- The outputs o below pv and the keys ky of the honest holders lie on families. -/
def Fitted (R : Par) (o ky : Id → Sec) : Prop := ∃ fam a ka, FitS R.f (R.hon R.S) fam a ∧ FitS R.f (R.hon R.S) ky ka ∧
  ∀ i ∈ R.hon R.S, (∀ m, m < pv → (o i).p m = (fam i).p m) ∧ (o i).q = (fam i).q
def PastI (U : Setup) (s : World) (n : Nat) (R : Par) (i : Id) : Prop := ∃ (t : Nat) (P : Proc) (ns : Id → Nat), s.procs[t]? = some P ∧
  P.run = some (n, ns) ∧ U.par P.hd = R ∧ P.hd.kind = .batch ∧ P.i = i ∧ P.cs ≠ none
def FitPast (U : Setup) (s : World) (v : VSt) : Prop := ∀ n R, R.Ok → (∀ i ∈ R.hon R.S, PastI U s n R i) → Fitted R (v.out n) fun i => (v.key n i).sec
end E2E

namespace E2E.PB
open Lean.Grind MM Fields Classical Skel Tr
variable {E : Env} {cap : Caps}
def OffP (j : Nat) (h : VH) (v : VSt) : Prop := ∃ n R, (∃ m, (h.firsts .keygen)[j]? = some m ∧ h.Root n m) ∧ h.pars[n]? = some R ∧ R.kind = .batch ∧
  AllPassed h R n ∧ ¬ Fitted R (v.out n) fun i => (v.key n i).sec
theorem offP_never (j : Nat) (k : FKey) (s : VH × SSt) (s' : VH × G2) (_ : Short k.s) (I : Inv E cap k j s') (l : Ra.Link k s s') :
    ¬ OffP j s.1 s.2.v := by
  obtain ⟨h, s⟩ := s
  obtain ⟨h', g⟩ := s'
  obtain ⟨e, L⟩ := l
  obtain rfl : h = h' := e
  rintro ⟨n, R, b, pr, kb, ap, c⟩
  have hn := (I.1.lin n).2 b
  obtain ⟨ω, t, fx, r⟩ := run_of_par I.1 pr
  have hR := ok_of_run I.1 r
  obtain ⟨i0, hi0⟩ := hon_ne hR
  obtain ⟨cs0, p0⟩ := ap i0 hi0
  obtain ⟨x, rfl⟩ := Option.isSome_iff_exists.1 (((I.1.fix n R ω t fx r).2.1 (by rw [kb]; decide)).2 ⟨i0, cs0, p0⟩)
  obtain ⟨o1, -, a, fa, -⟩ := I.2.kb n hn R ω t x r
  obtain ⟨ka, fk, -⟩ := key_fit I hn pr fun i hi => (I.1.join n R ω t _ r i).1.1 (passed_all I.1 r p0 i (hon_S_places hi)).1
  dsimp only at r hn o1
  refine c ⟨_, _, _, FitS.add fa (fitS_at hR.S_cor _ (g.hid k n)), FitS.congr (FitS.add fk (fitS_at hR.S_cor _ (hk k))) fun i hi => ?_, fun i hi => ?_⟩
  all_goals obtain ⟨cs, p⟩ := ap i hi
  · rw [(Ra.true_link I.1 L pr p kb).2]
    unfold G2.tkey
    simp only [r, hn, if_true]
  · rw [(Ra.true_link I.1 L pr p kb).1]
    unfold G2.tout
    simp only [r, hn, if_true]
    rw [o1 i cs p]
    exact ⟨fun m hm => by simp only [Sec.add, (dpr_low R ω t (g.lt n) i).1 m hm, (priv_low R _ i).1 m hm]; grind,
      funext fun m => by simp only [Sec.add, (dpr_low R ω t (g.lt n) i).2 m, (priv_low R _ i).2 m]; grind⟩
theorem offP_of {U : Setup} {s : World} {h : VH} {w : VSt} (I : PA.Inv U E s h cap) (c : ¬ FitPast U s w) : ∃ j, j < cap.kg ∧ OffP j h w := by
  refine Classical.byContradiction fun no => c fun n R ok al => Classical.byContradiction fun z => ?_
  obtain ⟨i0, hi0⟩ := hon_ne ok
  obtain ⟨t, P, ns, hP, hr, rfl, kb, rfl, -⟩ := al i0 hi0
  obtain ⟨m, k, d, pa, -⟩ := I.1.parent_of hP hr (by rw [kb]; decide) (Tr.mem_hon.1 hi0).1
  obtain ⟨_, p, u, -, st⟩ := id pa
  obtain ⟨_, _, _, -, -, -, -, -, -, -, n0, r, -, h0, rt, hk, i1, c0, ps⟩ := I.1.diskFact st
  obtain ⟨j, lt, e⟩ := I.index h0 hk ps
  refine no ⟨j, lt, n, _, ⟨n0, e, .step pa rt⟩, I.1.par ((I.1.procs t P hP).run n ns hr).1, kb, fun i hi => ?_, z⟩
  obtain ⟨t', Q, ns', hQ, hr', -, -, rfl, nc⟩ := al i hi
  obtain ⟨cs, hc⟩ := Option.ne_none_iff_exists'.1 nc
  obtain ⟨c1, q, -⟩ := (((I.1.procs t' Q hQ).run n ns' hr').2.2.2 cs hc).pass
  exact ⟨c1, q⟩
end E2E.PB

namespace E2E.SR.Ft
open MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} {c : Cx} {s : RWorld K} {x : SB K} {σ : Sh K} {z : RW K} {P : RProc K} {hd : Head} {rid th : Y} {i : Id}

theorem load_sent {u ρ cs} (co : Core c s x P u ρ) (kb : P.hd.kind = .batch) (hc : P.cs = some cs) (ln : cs.length = (c.U.par P.hd).k + 7) :
    P.sent = form c.E P.out P.share.sec (.load (rhoAt P.hd.kh) P.hd.K) := by
  cases co with
  | first _ a _ _ _ _ _ _ _ e => rw [e] at hc; cases a.2.2.2.1.symm.trans hc
  | run _ a _ _ e => rw [e] at hc; cases a.pre.symm.trans hc
  | pass _ _ _ _ a _ e => subst e; split at a; next k => cases k.symm.trans kb
                          exact a.2
  | loaded _ _ _ a _ _ _ _ e => subst e; cases hc; rw [List.length_append, a] at ln; exact absurd ln (Nat.succ_ne_self _)
  | storedR _ _ _ a _ _ _ e => subst e; cases a.symm.trans kb
  | seed _ a _ _ _ _ _ _ _ _ e | tz _ a _ _ _ _ _ _ _ e | tee _ a _ _ _ _ _ _ e | storedK _ a _ _ _ _ _ _ e => subst e; cases a.symm.trans kb
theorem load_before {u ρ} (co : Core c s x P u ρ) (kb : P.hd.kind = .batch) (r : (c.U.par P.hd).k + 9 < P.round) : ∃ Q u ρ' y sum rc th,
    Core c s x Q u ρ' ∧ Got c x Q y sum rc th ∧ ρ'.rid = ρ.rid ∧ Q.i = P.i ∧ Q.round + 1 = P.round ∧ Q.out = P.out ∧ P.cs ≠ none := by
  cases co with
  | first _ _ _ _ _ _ _ _ _ e => rw [e] at r; exact absurd (show _ + 9 < 2 from r) (by omega)
  | run b a _ _ e | pass b a _ _ _ _ e => subst e; have := b.pre_ba kb a.pre; exact absurd (show _ < _ + 1 from r) (Nat.not_lt.2 (Nat.succ_le_succ this))
  | loaded a _ _ _ b _ _ _ e => subst e; exact ⟨_, _, _, _, _, _, _, a, b, rfl, rfl, rfl, rfl, nofun⟩
  | storedR _ _ _ a _ _ _ e => subst e; cases a.symm.trans kb
  | seed _ a _ _ _ _ _ _ _ _ e | tz _ a _ _ _ _ _ _ _ e | tee _ a _ _ _ _ _ _ e | storedK _ a _ _ _ _ _ _ e => subst e; cases a.symm.trans kb
theorem load_core (H : RInv c s x σ z) (m : P ∈ s.procs) (l : Loading c.U hd rid th i P) :
    ∃ u ρ, Core c s x P u ρ ∧ ρ.rid = rid ∧ Sealed c.U x P ∧ P.round = (c.U.par hd).k + 9 := by
  obtain ⟨d, rfl, -, r, -, cs, hc, ln⟩ := l
  have pi := H.procs P m
  obtain ⟨P₀, u, ρ, a1, a3, -, a4, a5⟩ := pi.live rid r d (Bool.eq_false_iff.2 fun e => nomatch (pi.dead_t e).symm.trans hc)
  have rd := (H.inv.toInv0.says a1).round
  rcases a5 with rfl | ⟨⟨-, b, -, -, cm, -, -, e⟩, -⟩
  · simp only [csOf, hc, Option.getD_some] at rd
    obtain ⟨_, _, -, sl, -⟩ := a4.resolve_left (by omega)
    exact ⟨u, ρ, a1, a3, sl, by omega⟩
  · rw [e] at hc ln
    cases hc
    rw [List.length_append] at ln
    exact absurd (show _ + 1 = (c.U.par P₀.hd).k + 7 from ln) (by omega)
theorem load_partySlot (H : RInv c s x σ z) (kb : hd.kind = .batch) (al : ∀ i ∈ (c.U.par hd).hon (c.U.par hd).S, ∃ P ∈ s.procs, Loading c.U hd rid th i P)
    (m : P ∈ s.procs) (l : Loading c.U hd rid th i P) : PastI c.W z.w.1 (σ.num rid) (c.U.par hd) i ∧
      P.sent = form c.E (z.w.2.1.out (σ.num rid) i) (z.w.2.1.key (σ.num rid) i).sec (.load (rhoAt hd.kh) hd.K) := by
  have I := H.inv
  have B := I.toInv0.base
  obtain ⟨u, ρ, co, rfl, sl, rd⟩ := load_core H m l
  obtain ⟨-, rfl, rfl, -, rfl, cs, hc, ln⟩ := l
  have pe : ∀ {a b : Id}, a ∈ peers c.U P.hd b P.round ↔ a ∈ (c.U.par P.hd).S ∧ a ≠ b := by
    intro a b; rw [peers_listed (fun e => nomatch kb.symm.trans e.1), listed, if_pos ⟨kb, by omega⟩]
  have hS := co.holder kb (by rw [hc]; nofun)
  obtain ⟨Q, _, ρ', o, tw, er, ex, -⟩ := la_twin I co sl (SealedAt.opens I.sound sl fun j hj => by
    cases v : isVal (x.1.name (P.pk j)) with
    | true => exact .inl rfl
    | false =>
      have hc : (c.U.par P.hd).C j = false := Bool.eq_false_iff.2 fun e => nomatch v.symm.trans (B.known co.static (peers_others hj) (no_places kb _ _) e)
      obtain ⟨A, mA, lA⟩ := al j (tw_mem_hon.2 ⟨(pe.1 hj).1, hc⟩)
      obtain ⟨_, _, cA, -, sA, rA⟩ := load_core H mA lA
      obtain ⟨-, e1, rfl, -, e2, -⟩ := lA
      have y := sA.sent P.i (by rw [e1, rA, ← rd]; exact pe.2 ⟨hS, (pe.1 hj).2.symm⟩)
      rw [← B.old_pair co.static cA.static e1.symm (co.same_th I.sound cA e2.symm).2.2.1 (peers_others hj) (no_places kb _ _) hc, valAt_sec _ v, e2] at y
      exact .inr y)
  have nx : ρ'.x ≠ none := by
    rw [ex]
    rcases co.shape with q | q | q
    · omega
    · exact q.2.2.1
    · exact absurd kb q.2.2.1
  have e := tw.rest
  obtain ⟨A, _, ρA, top, r1, r2⟩ := o.to_top nx
  obtain ⟨_, cA⟩ := top.1.core
  have ei : A.i = P.i := by rw [r2, e]
  have eh := (cA.same_rid I.sound co (r1.trans er)).1
  have eo : A.out = P.out ∧ A.cs ≠ none := by
    by_cases q : A.round = Q.round
    · rw [((I.toInv0.open_same top.1 o top.2.1 r1 q).2 r2).1]
      exact ⟨by rw [e], by rw [show Q.cs = P.cs by rw [e], hc]; nofun⟩
    have le := top.2.2 _ _ _ o nx r1.symm r2.symm
    have rq : Q.round = P.round := by rw [e]
    obtain ⟨D, _, ρD, _, _, _, _, cD, g, d1, d2, d3, d4, d5⟩ := load_before cA (eh ▸ kb) (by rw [eh]; omega)
    have l2 := ph_len B cA (eh ▸ kb)
    have l3 := (B.says cA).round
    obtain ⟨cs', h'⟩ := Option.ne_none_iff_exists'.1 d5
    simp only [csOf, h', eh, Option.getD_some] at l2 l3
    obtain ⟨s1, s2⟩ := g.opened (by omega)
    obtain ⟨F, _, ρF, oF, tF, f1, -⟩ := la_twin I cD s1 s2
    have f := tF.rest
    cases ((I.toInv0.open_same o oF nx (r1.symm.trans (f1.trans d1).symm) (by rw [show F.round = D.round by rw [f]]; omega)).2
      (by rw [← r2, ← d2, f])).1
    exact ⟨by rw [← d4, f, e], d5⟩
  obtain ⟨-, P', g1, cu⟩ := I.top A _ ρA top fun b => by
    obtain ⟨G, n, t1, -⟩ := I.burnt _ b
    obtain ⟨_, _, _, c₀, -, e0, eq⟩ := I.toInv0.two_core t1
    obtain ⟨F, mF, ρF, _, _, _, oF, nF, f1, -, f2, -⟩ := I.toInv0.prev co (by omega) fun th i ids l _ => (I.msgs th i ids l).2
    rw [show G.hd = P.hd by rw [← eh, (cA.same_rid I.sound c₀ e0.symm).1, eq]; rfl,
      (I.line _ _ _).2 ⟨F, mF, ρF, oF, nF, f1.trans (r1.trans er).symm, by omega, rfl⟩] at n
    cases n
  have o1 := cu.out eo.2
  have o2 := cu.key
  have pr := ph_parI I cA
  rw [← cu.alike.2.1, eh] at pr
  have ru := cu.alike.2.2.2.2.2.1
  rw [r1, er] at o1 o2 ru
  rw [ei] at o1 o2
  rw [o1, o2, eo.1, (B.one_place cA co (r1.trans er) ei).1]
  refine ⟨⟨_, P', _, g1, ru, pr, by rw [cu.alike.2.1]; exact eh ▸ kb, cu.alike.2.2.1.trans ei, ?_⟩, load_sent co kb hc ln⟩
  by_cases f : (ρA.rid, A.i) ∈ σ.fin
  · obtain ⟨_, -, y, -⟩ := cu.last f; rw [y]; nofun
  · rw [(cu.live f).2.1]; exact eo.2
theorem load_fit (H : RInv c s x σ z) (f : FitPast c.W z.w.1 z.w.2.1) : RLoad c.U s := fun hd rid th kb al => by
  refine ⟨_, ?_, fun P m i l => (load_partySlot H kb al m l).2⟩
  by_cases ex : ∃ P ∈ s.procs, P.hd = hd
  case neg =>
    rw [List.eq_nil_iff_forall_not_mem.2 fun i hi => let ⟨P, m, l⟩ := al i hi; ex ⟨P, m, l.2.1⟩]
    exact ⟨fun _ _ _ => ((Fit.const _ _ _ 0).congr nofun).cons, fun _ _ _ => ((Fit.const _ _ _ 0).congr nofun).cons⟩
  obtain ⟨P, m, rfl⟩ := ex
  obtain ⟨fam, a, ka, f1, f2, f3⟩ := f _ _ (H.procs P m).static.ok fun i hi => let ⟨_, m, l⟩ := al i hi; (load_partySlot H kb al m l).1
  have g := PB.form_fit c.E f1 f2 (.load (rhoAt P.hd.kh) P.hd.K) rfl
  have e := fun i hi => PB.form_low c.E (z.w.2.1.key (σ.num rid) i).sec (f3 i hi).1 (f3 i hi).2 (.load (rhoAt P.hd.kh) P.hd.K) rfl trivial
  exact ⟨fun n _ _ => ((g n).1.congr fun i hi => congrArg (·.p.getD n 0) (e i hi)).cons, fun n _ _ => ((g n).2.congr fun i hi => congrArg (·.q.getD n 0) (e i hi)).cons⟩
end E2E.SR.Ft

namespace E2E.RO
open MM Fields Classical Skel E2E E2E.SR E2E.SR.Ft
variable {K : Kem1}

attribute [local irreducible] playV rplay sstep in
theorem load_ref (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (sm : np ≤ 2 ^ 120) {α : Type} (A : RAdv K α) :
    rplay U cap np false (Borne U) A (runload U) (boxESys K cd nk cm) ≤ cap.run * (1 / 2 ^ 384) :=
  Rat.le_trans (rplay_v cd U cap np nk cm sm A (fun _ _ => True) _ (fun s v => ¬ FitPast (wide U cap) s v)
    (fun _ => SK.All.triv _) fun _ _ _ _ _ _ H _ y => decide_eq_false fun n => y fun g => n (load_fit H g))
    (playV_off (wide U cap) cap _ _ (fun _ => PB.OffP) (fun _ => PB.offP_never) fun _ _ _ _ => PB.offP_of)
end E2E.RO
