import Twins.VisitedLinks
/-! One record a node: two accepted proofs with one step-1 cell have one id, rank, record and list of links. -/
open Classical
namespace LazyTwins.Sys
variable {T : Ty} {S : Sys T} {D : L T}
theorem Settled.record (H : S.Sound) (k : S.Keys D) (h : Free S.Ev D) {u W} (s : S.Settled D u) (t : S.tab D u = some W) :
    S.Hashed (get D) u.id (S.Lam u.id W) u.lam := by
  obtain ⟨o, a, b⟩ := s
  obtain ⟨R, ⟨v, r, g⟩, v0, p, -⟩ := seen_closed _ b
  obtain ⟨W', z, f, e, -⟩ := Sys.step H k h a r g v0 p
  cases f.tab.symm.trans t
  exact ⟨v, e ▸ r, g⟩
theorem one_record (H : S.Sound) (k : S.Keys D) (h : Free S.Ev D) {u u' W W'} (s : S.Settled D u) (s' : S.Settled D u')
    (t : S.tab D u = some W) (t' : S.tab D u' = some W') (e : S.one u = S.one u') :
    u.id = u'.id ∧ u.rk = u'.rk ∧ u.root = u'.root ∧ S.Lam u.id W = S.Lam u'.id W' := by
  have a := s.record H k h t
  have a' := s'.record H k h t'
  obtain ⟨o, ⟨r, -⟩, -⟩ := s
  obtain ⟨o', ⟨r', -⟩, -⟩ := s'
  obtain ⟨x, m, x1, -, m1, m2, -⟩ := ver_parts k r
  obtain ⟨x', m', x1', -, m1', m2', -⟩ := ver_parts k r'
  obtain ⟨z, -, -, -, z1, -⟩ := ver_one k (k.key _) r
  have z2 := e ▸ z1
  simp only [one, m1, m1', Option.bind_some] at z1 z2
  obtain ⟨-, -, -, rfl⟩ := Ent.step.inj (k.inj _ _ _ z1 z2)
  obtain ⟨q, l⟩ := Prod.mk.inj (m2.symm.trans m2')
  obtain ⟨q1, q2, rfl⟩ := Stm.mk.inj q
  refine ⟨q1, q2, ?_, (a.uniq k (freeClash h) (l ▸ a')).2⟩
  unfold stm at x1 x1'
  rw [← q1] at x1'
  split_ifs at x1 x1'
  · exact Sum.inr.inj (Option.some.inj (x1.trans x1'.symm))
  · obtain ⟨v, b, rfl⟩ : ∃ v, _ ∧ _ = x := by simpa only [run_bind_some, run_ret, Option.some.injEq] using x1
    obtain ⟨v', b', g⟩ : ∃ v', _ ∧ S.dg v' = S.dg v := by
      simpa only [run_bind_some, run_ret, Option.some.injEq, Sum.inl.injEq] using x1'
    have c := (ask_has k (e := .hdr ..) b).find (freeClash h)
    have c' := (ask_has k (e := .hdr ..) b').find (freeClash h)
    rw [g] at c'
    exact (Ent.hdr.inj (Prod.mk.inj (Option.some.inj (c.symm.trans c'))).1).2.2.2.1
end LazyTwins.Sys
