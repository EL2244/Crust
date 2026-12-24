import Model.PB.RrAct
namespace E2E.PB.Rr
open Lean.Grind MM Fields Classical Skel Skel.Dist Skel.Prog

variable {E : Env} {cap : Caps} {k : FKey} {j : Nat}

theorem upd_at {α γ : Type} [DecidableEq α] (f : α → γ) (a : α) (b : γ) : E2E.upd f a b a = b := if_pos rfl
theorem upd_off {α γ : Type} [DecidableEq α] (f : α → γ) {a x : α} (b : γ) (h : x ≠ a) : E2E.upd f a b x = f x := if_neg h

theorem link_batch {h : VH} {g g' : G2} {s s' : SSt} {ps : FS} {τ : Tb} {q : VQ} {a : VA}
    (L : LinkB E cap k j (h, g) (s, ps) τ) (hq : Plain q) {n : Nat} {R : Par} {d0 xk0 lt0 yk0}
    (core : g'.s = coreOf s') (c0 : s'.out = s.out) (c1 : s'.d2 = s.d2 ∧ s'.te = s.te) (c2 : s'.pz = s.pz) (c3 : s'.gz = s.gz) (c4 : s'.cz = s.cz)
    (c5 : s'.msgs = s.msgs) (e0 : g'.w = g.w ∧ g'.s.vq = g.s.vq) (e1 : g'.d = E2E.upd g.d n d0) (e2 : g'.xk = E2E.upd g.xk n xk0)
    (e2' : g'.lt = E2E.upd g.lt n lt0)
    (e3 : g'.s.blk = E2E.upd g.s.blk n g.s.nb) (e4 : g'.s.yk = E2E.upd g.s.yk n yk0) (e5 : g'.s.nb = g.s.nb + 1)
    (e6 : g'.s.nk = g.s.nk) (e7 : g'.s.lin = g.s.lin) (e8 : g'.s.sd = g.s.sd)
    (e9 : ∀ m i, m ≠ n → g'.s.v.out m i = g.s.v.out m i) (e10 : g'.s.v.key = g.s.v.key)
    (old : ∀ R' x, ¬ IsBat g n R' x) (new : ∀ R' x, IsBat g' n R' x → R' = R)
    (oth : ∀ m R' x, m ≠ n → (IsBat g' m R' x ↔ IsBat g m R' x))
    (nf : ∀ i w v, ¬ h.Formed n i w v) (hb : h.blocks + R.K / 4 ≤ VH.blocks ((q, a) :: h)) :
    LinkB E cap k j ((q, a) :: h, g') (s', { ps with bats := ps.bats ++ [⟨R.f, R.K, R.hon R.S, xk0, d0, lt0⟩] }) τ := by
  have ne : ∀ {m R' x}, IsBat g m R' x → m ≠ n := fun b e => old _ _ (e ▸ b)
  have sm : ∀ m R', m ≠ n → Same h g g' m R' := fun m R' c =>
    ⟨by unfold G2.bat; rw [e1, e2, e2', upd_off _ _ c, upd_off _ _ c, upd_off _ _ c], by rw [e3, upd_off _ _ c],
     by rw [e4, upd_off _ _ c], e8, fun i _ _ => ⟨e9 m i c, by rw [e10]⟩⟩
  have bn : g'.s.blk n = ps.bats.length := by rw [e3, upd_at]; exact L.blen.symm
  have lt : ∀ m R' x, IsBat g m R' x → g.s.blk m < ps.bats.length := fun m R' x b =>
    (List.getElem?_eq_some_iff.1 (L.bat m R' x b).1).1
  refine move L core (c0.trans L.out) (live_cons L.live hq.fin) (Ext.refl _) (hash_cons hq.hash) (formed_cons hq.form)
    (fun _ => List.mem_cons_of_mem _) c1 c2 c3 c4 c5 rfl rfl rfl ?_ (.inr e0) (fun m c => e7 ▸ c) (fun m c => .inl (e7 ▸ c))
    (fun m R' x b => ⟨(oth m R' x (ne b)).2 b, sm m R' (ne b)⟩) (fun m R' x b => ?_) ?_ ?_ fun m R' x b => ?_
  · show ps.kr = _; rw [e6, e0.1, c1.1, c1.2]; exact L.kr
  · by_cases c : m = n
    · exact .inr (c ▸ nf)
    · exact .inl ((oth m R' x c).1 b)
  · show (ps.bats ++ _).length = _
    rw [List.length_append, e5]; exact congrArg (· + 1) L.blen
  · show ((ps.bats ++ _).map _).sum ≤ _
    have : (ps.bats.map (·.K / 4)).sum ≤ h.blocks := L.bsum
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  · show (ps.bats ++ _)[g'.s.blk m]? = _ ∧ _
    by_cases c : m = n
    · subst c
      cases new _ _ b
      refine ⟨?_, fun n' R' x' b' e => Classical.byContradiction fun c' => ?_⟩
      · rw [bn, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        unfold G2.bat; rw [e1, e2, e2', upd_at, upd_at, upd_at]; rfl
      · have := lt n' R' x' ((oth _ _ _ c').1 b')
        rw [(sm n' R' c').blk, bn] at e; omega
    · have b0 := (oth m R' x c).1 b
      rw [(sm m R' c).blk, (sm m R' c).bat, List.getElem?_append_left (lt m R' x b0)]
      refine ⟨(L.bat m R' x b0).1, fun n' R'' x' b' e => ?_⟩
      by_cases c' : n' = n
      · subst c'; have := lt m R' x b0; rw [bn] at e; omega
      · rw [(sm n' R'' c').blk] at e; exact (L.bat m R' x b0).2 n' R'' x' ((oth _ _ _ c').1 b') e

end E2E.PB.Rr
