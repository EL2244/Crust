import Model.PB.RfHid
set_option linter.unusedSectionVars false
namespace E2E.PB.Rf
open Lean.Grind MM Fields Classical Skel Skel.Dist Skel.Prog
attribute [local instance] Semiring.natCast Ring.intCast

variable {E : Env} {cap : Caps} {k : FKey} {j : Nat} {h : VH} {g : G2} {s : SSt} {ps : FS} {τ : Tb}
attribute [local irreducible] pickPts FKey.key FKey.kr Env.chal muProg pickSeed form hidK hidB hk d2Of tab look
  bytesOf FKey.rho liveOf HBat.w HBat.v Par.kits termsOf wsOf St2.at

theorem inX_of {R : Par} {p e : Nat} (hp : p < nPh) (he : e < 10 + 60 * R.S.length) (h8 : e < 8192) :
    R.inX (xb + (8192 * p + e)) = true := by
  refine decide_eq_true ⟨Nat.le_add_right _ _, ?_, ?_⟩
  · rw [Nat.add_sub_cancel_left, show (8192 * p + e) / 8192 = p by omega]; exact hp
  · rw [Nat.add_sub_cancel_left, show (8192 * p + e) % 8192 = e by omega]; exact he
theorem psi_form (o b : Sec) (I M) : form E o b (.psi I M) = ⟨tab 10 fun e => o.p (xb + 8192 * phNo I + e), []⟩ := by unfold form; rfl

theorem psi_eq {n b : Nat} {B : HBat} {I M kn ts sh} (e : ps.bats[b]? = some B) (e' : ps.kr.e = some sh)
    (test : Shape I ∧ phNo I < nPh ∧ (∀ a ∈ nonces I, a < B.K) ∧ ts.length = (nonces I).length ∧ ts.Nodup ∧
      (∀ t ∈ ts, t < nKit B.K) ∧ (∀ φ ∈ ps.phs, φ.b = b → (∀ c ∈ I, c ∉ φ.I) ∧ ∀ t ∈ ts, t ∉ φ.ts) ∧
      ∀ c ∈ I.dropLast, 32 ≤ c → (b, c) ∈ ps.ret) :
    fun2 E k n ps (.psi b I M kn ts) = (muProg (k.key E sh) M).bind fun μ =>
      (pickSeed E (E.xa k.rho) μ (psiOf B I) (((nonces I).map fun a m => B.w E k a m + kn a m).zipIdx)).map fun o =>
        (.p (psiOf B I), { ps with phs := ps.phs ++ [{ b := b, I := I, ts := ts, o := (o.mapM id).map flatP }], msgs := M :: ps.msgs }) := by
  simp only [fun2, e, e']
  rw [if_neg (not_not_intro test)]; rfl
theorem via_askP {α : Type} (n : Nat) (q : Q2) (c : List FP → FP' α) : (askP q c).via (fun2 E k n) ps =
    (fun2 E k n ps q).bind fun r => (match r.1 with | .p v => c v | _ => Prog.fail).via (fun2 E k n) r.2 := rfl

section
variable (hI : Inv E cap k j (h, g)) (L0 : LinkB E cap k j (h, g) (s, ps) τ) {n : Nat} {i : Id} {v : Vec}
include hI L0
variable {R : Par} {x : Fix} (hB : IsBat g n R x)
include hB

theorem hid_load' {ρ K} (hl : Legal E h cap (.form n i (.load ρ K))) :
    Sure ((hidden E s R x.cs n (.load ρ K)).via (fun2 E k cap.blk) ps) τ (Post E cap k j h g n i (.load ρ K) v) := by
  obtain ⟨rfl, rfl⟩ := truth_load hI hB (.inl hl)
  obtain ⟨hn, hk, ω, t, e⟩ := hB
  obtain ⟨_, _, a, _, _, c⟩ := hI.2.kb n hn R ω t x e
  have ws : s.ws n = wsOf E k (g.bat R n) := by rw [← (c hk).2.1, L0.core]; rfl
  refine Sure.ret ⟨?_, LB.of_link hI L0 _, trivial⟩
  rw [hid_bat ⟨hn, hk, ω, t, e⟩]
  exact (ws ▸ (hid_load E k (g.bat R n) _ _)).symm

theorem hid_psi' {I M} (hl : Legal E h cap (.form n i (.psi I M))) :
    Sure ((hidden E s R x.cs n (.psi I M)).via (fun2 E k cap.blk) ps) τ (Post E cap k j h g n i (.psi I M) v) := by
  obtain ⟨sh, hp, hn, hdis, hret⟩ := truth_psi hI hB (.inl hl)
  have hp' : phNo I < nPh := Nat.lt_of_lt_of_le hp (nph_le _ _)
  have hv : form E (g.hid k n) (PB.hk k) (.psi I M) = ⟨psiOf (g.bat R n) I, []⟩ := by
    rw [psi_form, hid_bat hB]
    refine congrArg (Vec.mk · []) (tab_congr fun e c => ?_)
    rw [Nat.add_assoc]; exact hid_ex k (g.bat R n) _ _ (inX_of hp' (by omega) (by omega))
  have L1 := LB.of_link hI L0 (.form n i (.psi I M), .vec v)
  cases c : s.pz (n, I) with
  | some ψ =>
    obtain ⟨φ, u, rfl, _, _, _, a⟩ := L1.phase hB (.inl (by rw [c]; rfl))
    cases Option.some.inj (c.symm.trans a.2.1)
    simp only [hidden, c]
    exact Sure.ret ⟨hv.symm, L1, fun _ => by rw [c]; rfl⟩
  | none =>
    have new : ∀ φ ∈ ps.phs, φ.b = g.s.blk n → φ.I ≠ I := fun φ m e q => by
      have := (L1.phAt hB m e).2.1; rw [q, c] at this; cases this
    have gz : s.gz (n, I) = none := by
      cases q : s.gz (n, I) with
      | none => rfl
      | some _ => obtain ⟨φ, u, a, b, d, _⟩ := L1.phase hB (.inr (by rw [q]; rfl)); exact absurd a (new φ (List.mem_of_getElem? d) b)
    have hb : s.blk n = g.s.blk n := by rw [L0.core]; rfl
    have hkn : knAt E s R x.cs n = knAt E g.s R x.cs n := by rw [L0.core]; rfl
    have test : Shape I ∧ phNo I < nPh ∧ (∀ a ∈ nonces I, a < (g.bat R n).K) ∧
        (R.kits x.cs I).length = (nonces I).length ∧ (R.kits x.cs I).Nodup ∧ (∀ t ∈ R.kits x.cs I, t < nKit (g.bat R n).K) ∧
        (∀ φ ∈ ps.phs, φ.b = g.s.blk n → (∀ c ∈ I, c ∉ φ.I) ∧ ∀ t ∈ R.kits x.cs I, t ∉ φ.ts) ∧
        ∀ c ∈ I.dropLast, 32 ≤ c → (g.s.blk n, c) ∈ ps.ret := by
      refine ⟨sh, hp', hn, kits_len sh hp, kits_nodup _ _ _, fun t m => (mem_valid (mem_kits m)).1, fun φ m e => ?_, fun c m l => ?_⟩
      · obtain ⟨a1, _, ⟨i', M', v', _, _, _, _, f, _⟩, _⟩ := (LB.self L0).phAt hB m e
        have d := (hdis i' _ M' v' f).resolve_left fun z => new φ m e z.1
        exact ⟨d, a1 ▸ kits_apart sh (truth_psi hI hB (.inr ⟨v', f⟩)).1 d⟩
      · obtain ⟨i', I', l', y, f, q⟩ := hret c m l
        exact L1.ret n R x hB i' I' l' y f c q
    obtain ⟨y0, ey, -, ke⟩ : ∃ y, s.te = some y ∧ True ∧ ps.kr.e = some y.1 := by
      obtain ⟨a1, a2, ω, t, e⟩ := hB
      obtain ⟨k', c'⟩ := bat_key hI a1 (Tr.par_of_run hI.1 e) a2
      obtain ⟨y, b1, -, b2⟩ := key_te hI L0 c'
      exact ⟨y, b1, trivial, b2⟩
    simp only [hidden, c]
    rw [via_askP, hb, hkn, psi_eq (L1.bat n R x hB).1 ke test]
    refine Sure.bind (Q := fun r τ' => r.1 = .p (psiOf (g.bat R n) I) ∧ LB E cap k j h ((.form n i (.psi I M), .vec v) :: h) g
      { s with pz := upd s.pz (n, I) (some (psiOf (g.bat R n) I)), msgs := M :: s.msgs } r.2 τ') ?_ fun r τ' ⟨a, b⟩ => ?_
    · refine (sure_mu _ M τ).bind fun μ τ1 ⟨e1, tr, t1, m1⟩ => (sure_seed E _ μ _ _ τ1).map fun o τ2 ⟨e2, s2⟩ => ⟨rfl, ?_⟩
      have L2 := L1.ext (e1.trans e2)
      have old : ∀ φ ∈ ps.phs, ∀ n' R' x', IsBat g n' R' x' → φ.b = g.s.blk n' → (n', φ.I) ≠ (n, I) := fun φ m n' R' x' a b q => by
        cases q; exact new φ m b rfl
      exact { L2 with
        phs := fun φ m => by
          rcases List.mem_append.1 m with m | m
          · obtain ⟨n', R', x', a, b, d1, d2, d3⟩ := L2.phs φ m
            exact ⟨n', R', x', a, b, d1, (upd_ne _ _ (old φ m n' R' x' a b)).trans d2, d3⟩
          · cases List.mem_singleton.1 m
            exact ⟨n, R, x, hB, rfl, rfl, upd_self _ _ _, ⟨i, M, v, μ, o, y0, tr, List.mem_cons_self, ey, e2 _ _ t1, e2 _ _ m1, s2, rfl⟩, gz, fun _ z => nomatch z⟩
        one := fun u u' φ φ' a a' b b' => by
          have key : ∀ (u : Nat) (φ : HPh), (ps.phs ++ [({ b := g.s.blk n, I := I, ts := R.kits x.cs I, o := (o.mapM id).map flatP } : HPh)])[u]? = some φ →
              ps.phs[u]? = some φ ∨ (u = ps.phs.length ∧ φ.b = g.s.blk n ∧ φ.I = I) := fun u φ a => by
            by_cases q : u < ps.phs.length
            · exact .inl (by rwa [List.getElem?_append_left q] at a)
            · rw [List.getElem?_append_right (by omega)] at a
              have := (List.getElem?_eq_some_iff.1 a).1
              simp only [List.length_singleton] at this
              rw [show u - ps.phs.length = 0 by omega] at a
              cases a; exact .inr ⟨by omega, rfl, rfl⟩
          rcases key u φ a with p | p <;> rcases key u' φ' a' with p' | p'
          · exact L2.one u u' φ φ' p p' b b'
          · exact absurd (b'.trans p'.2.2) (new φ (List.mem_of_getElem? p) (b.trans p'.2.1))
          · exact absurd (b'.symm.trans p.2.2) (new φ' (List.mem_of_getElem? p') (b.symm.trans p.2.1))
          · omega
        pz := fun n' I' q => by
          by_cases z : (n', I') = (n, I)
          · cases z; exact ⟨R, x, hB, _, List.mem_append_right _ List.mem_cons_self, rfl, rfl⟩
          · obtain ⟨R', x', a, φ, m, b⟩ := L2.pz n' I' (q.imp_left fun q => by dsimp only at q; rwa [upd_ne _ _ z] at q)
            exact ⟨R', x', a, φ, List.mem_append_left _ m, b⟩
        psi := fun n' R' x' a i' I' M' v' f => by
          by_cases z : (n', I') = (n, I)
          · rw [z]; show (upd s.pz (n, I) _ (n, I)).isSome = true; rw [upd_self]; rfl
          · show (upd s.pz (n, I) _ (n', I')).isSome = true; rw [upd_ne _ _ z]; exact L2.psi n' R' x' a i' I' M' v' f
        msgs := fun M' m => by
          rcases List.mem_cons.1 m with rfl | m
          · exact ⟨n, hB.1, i, I, v, List.mem_cons_self⟩
          · exact L2.msgs M' m
        sg := congrArg (M :: ·) L2.sg }
    · rw [a]
      exact Sure.ret ⟨hv.symm, b, fun _ => by show (upd s.pz (n, I) _ (n, I)).isSome = true; rw [upd_self]; rfl⟩

theorem hid_v' {st I L} (hl : Legal E h cap (.form n i (.v st I L))) :
    Sure ((hidden E s R x.cs n (.v st I L)).via (fun2 E k cap.blk) ps) τ (Post E cap k j h g n i (.v st I L) v) := by
  obtain ⟨hst, φ, u, o, eI, b, c1, c2, c3, eo, er, lo, hL, sh, hp, hn⟩ := picks hI L0 hB (.inl hl)
  have L1 := LB.of_link hI L0 (.form n i (.v st I L), .vec v)
  have hb : s.blk n = g.s.blk n := by rw [L0.core]; rfl
  have hv : form E (g.hid k n) (PB.hk k) (.v st I L) = ⟨φ.rows.map fun y => (g.bat R n).v k y.1 y.2.1 y.2.2, []⟩ := by
    rw [hid_bat hB, hst, hL]
    exact hid_v E k (g.bat R n) _ _ I φ.rows (er ▸ rows_ok (bat_ok hI hB) hB.2.1 sh hp hn lo)
  simp only [hidden, askP, via, hb, fun2, c2, eo, reduceCtorEq, if_false, Prog.bind]
  refine Sure.ret ⟨hv.symm, { L1 with cz := fun n' R' x' a i' st' I' L' v' f => ?_ }, fun _ => upd_self _ _ _⟩
  by_cases z : (n', I') = (n, I)
  · cases z
    obtain ⟨rfl, rfl⟩ := bat_uniq hB a
    obtain ⟨_, φ', u', _, _, _, _, d2, _, _, _, _, hL', _⟩ := picks hI L0 hB (.inr ⟨v', f⟩)
    cases Option.some.inj (c2.symm.trans d2)
    rw [hL', ← hL]; exact upd_self _ _ _
  · exact (upd_ne _ _ z).trans (L1.cz n' R' x' a i' st' I' L' v' f)
end

end E2E.PB.Rf
