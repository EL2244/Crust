import LedgerRules.SessionHeaderChecks
import LedgerRules.ParamSchedule
import LedgerRules.QuadSlotDuties
/-! Led and Fit from the recursive design's witnessed chains (any schedule, mints) and from a run of hQuad. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ReadSession
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam List
theorem pair_eq {α} {R : α → α → Prop} {l : List α} (h : l.Pairwise R) {a b} (x : a ∈ l) (y : b ∈ l) (p : ¬ R a b) (q : ¬ R b a) : a = b := by
  induction h with
  | nil => cases x
  | cons r _ ih =>
    rcases mem_cons.1 x with rfl | u <;> rcases mem_cons.1 y with rfl | v
    · rfl
    · exact (p (r _ v)).elim
    · exact (q (r _ u)).elim
    · exact ih u v
variable {N : Type} [DecidableEq N] {o : Ops W4} {P : Par} {cv : Bool} {d m R : Nat} {k : Keys N} {c : List Bk}
theorem led_of {F : Fam o P (hQuad P false cv d m R)} {Sg D Z M} (cx' : Cx o P D) (H : F.Ok Sg D (c.map (·.lv)) (vsK o P c) Z M)
    (hz : ∀ t (B : Bk), c[t]? = some B → ∀ y ∈ B.txs, ∃ z ∈ Z, z.t = t ∧ z.b = y)
    (hk : ∀ n, k.mine n = true → ∃ (q : PK W4) (x : Note W4), k.cm n = x.cm o ∧ k.mk' n = q.mkk o P x ∧ openC o q x ⊆ D ∧
      ∀ t, t < c.length → (F.N 0).nfC (k.mk' n) (.ofNat (t / P.E)) ⊆ D) : Led o P k c := by
  have key : ∀ {n t y u}, (worldK o P k c).Sp n t y → (worldK o P k c).Lf n u →
      u < t ∧ ∃ z ∈ Z, z.t = t ∧ z.b = y ∧ k.cm n ∈ F.sig.roots z := by
    rintro n t y u ⟨B, hB, my, s⟩ ⟨B', hB', mi, lf⟩
    obtain ⟨q, x, e1, e2, oc, nq⟩ := hk n mi
    replace nq := nq t (List.getElem?_eq_some_iff.1 hB).1
    obtain ⟨z, mz, rfl, rfl⟩ := hz t B hB y my
    obtain ⟨g, mg, s⟩ := any_eq_true.1 s
    have s := PrunedWindows.pick_dated P false (eq_of_beq s)
    obtain ⟨h, an⟩ := H.body z mz
    obtain ⟨a, ma, rfl⟩ := h.pair (cx cx' _) mg
    rw [e2] at s nq; rw [e1] at lf ⊢
    have km : q.mkk o P x = o.H DomainTagNumber.mk [q.nk, q.hd o, x.rcm, x.psi] := by simp [PK.mkk, mkOf, u_on cx'.ok.on]
    have e : nfAt o P (q.mkk o P x) (z.t / P.E) = (hQuad P false cv d m R).Nf (val o) (q.mkk o P x) (.ofNat (z.t / P.E)) := rfl
    rcases h.word (cx cx' _) ma (y := nfAt o P (q.mkk o P x) (z.t / P.E)) (by
      simp only [dated, mem_cons, Prod.mk.injEq, not_mem_nil, or_false] at s; exact s.imp (·.2) (·.2)) with
      ⟨s, _, j', q', e'⟩ | ⟨_, ⟨_, t⟩ | ⟨_, t⟩⟩ | ⟨_, w⟩
    · have sp := (mem_filter.1 s).2
      obtain ⟨_, _, p⟩ := h.ap ma
      have := (cx'.nc.args (oc (by simp [openC])) (p.pos (by simp [Safe.posC, sp]))
        (km.symm.trans ((nf_eq cx' nq q' (e.symm.trans e')).trans (sp_eq cx'.ok.on sp a.rho).2.2.2))).2
      simp only [cons.injEq, and_true] at this
      obtain ⟨i, l, b, mb, cb, _, _, f, _⟩ := H.birth cx' h an s
      obtain ⟨b', mb', cb', v, _⟩ := H.made cx' (i := u) (by simp [hB']) lf ⟨_, oc (.head _), rfl⟩
      cases H.psi cx' mb mb' (by rw [f, (cx'.cm v (oc (.head _)) cb').2.1, this.2.2.2])
      refine ⟨(?_ : i = u) ▸ l, z, mz, rfl, rfl, mem_append_left _ (mem_map.2 ⟨a, s, cb.symm.trans cb'⟩)⟩
      have nd := nodup_append.1 (Nodup.of_map _ (H.psiN cx'))
      rcases mb with ⟨z1, m1, rfl, n1⟩ | m1 <;> rcases mb' with ⟨z2, m2, rfl, n2⟩ | m2
      · rw [pair_eq (pairwise_flatMap.1 nd.1).2 (mem_reverse.2 m1) (mem_reverse.2 m2) (· _ n1 _ n2 rfl) (· _ n2 _ n1 rfl)]
      · exact (nd.2.2 _ (Sig.mem_M.2 ⟨_, mem_reverse.2 m1, n1⟩) _ (mem_map_of_mem m2) rfl).elim
      · exact (nd.2.2 _ (Sig.mem_M.2 ⟨_, mem_reverse.2 m2, n2⟩) _ (mem_map_of_mem m1) rfl).elim
      · exact congrArg Prod.fst (pair_eq (pairwise_map.1 nd.2.1) m1 m2 (· rfl) (· rfl))
    · exact absurd (nf_t cx' nq e t) (by decide)
    · exact absurd (nf_t cx' nq e t) (by decide)
    · exact (nf_v cx' ⟨_, oc (by simp [openC]), km⟩ nq e w).elim
  refine ⟨fun s l => (key s l).1, fun l s s' => ?_⟩
  obtain ⟨_, z, mz, rfl, rfl, r⟩ := key s l
  obtain ⟨_, z', mz', rfl, rfl, r'⟩ := key s' l
  cases pair_eq (H.roots cx') mz mz' (· _ r' r) (· _ r r'); exact ⟨rfl, rfl⟩
/-- A run of hQuad from its start, with every block's pairs within P.room, ends at the quad chain of the chain's files; each file fits the depth bound and P.x c.length is at most 2^24. -/
theorem run_tie (hP : P.Ok) (st : (hQuad P false cv d m R).start = true) {s} (r : Run o P (hQuad P false cv d m R) (vsK o P c) s)
    (h : ∀ v ∈ vsK o P c, v.pairs.length ≤ P.room) : (hQuad P false cv d m R).root o s = chQuad o false (filesK o P c) (P.x c.length) ∧
    (∀ e, (filesK o P c e).length / 3 < 4^(d+1)) ∧ P.x c.length ≤ 2^24 := by
  obtain ⟨hl, _, hw, hr⟩ := hQuad_start st
  obtain ⟨_, r', _, j⟩ := runQuad_hist o hP hl r
  have i := PrunedWindows.run_inv o false hP r'
  rw [show c.length = (vsK o P c).length by simp [vsK]]
  exact ⟨j.cur, file_fits o hP i fun v q => Nat.le_trans (h v q) hr,
    Nat.le_trans (Nat.le_of_lt (PrunedWindows.x_lt hP i.len)) (Nat.pow_le_pow_right (by omega) hw)⟩
end LedgerRules.ReadSession
#print axioms LedgerRules.ReadSession.led_of
#print axioms LedgerRules.ReadSession.run_tie
