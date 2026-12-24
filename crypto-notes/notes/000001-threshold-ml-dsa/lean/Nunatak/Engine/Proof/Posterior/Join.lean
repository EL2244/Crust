import Nunatak.Engine.Proof.Posterior.Steps
/-! # A batch with a corrupt signer joins signing

At a question `join` in order, the law at delivery applies to each table that passes the tests: the opened roundings and masked
high bits are the true ones, and the signing fields have the law of the kernel at the opened values. -/
noncomputable section
namespace Nunatak.Engine.Posterior
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Laws
open scoped ENNReal
variable {F : Field₂} {M : EtaMac} {A : Mat} {keeps : Bool} {u : Book F M × Copies M}
attribute [local instance] sidEq

section
variable {V : View F M} {t : List (Opening .commit)} {held : Sid → Fin cap → Option NoncePiece}

theorem join_cons (hC : HalfReadsBelow F M) (I : Sound A keeps u) (hv : u.1.view V.D.sid = some V) (hp : V.t <+: t) (T) :
    V.Cons A T ↔ (V.D.setting A (nonces T) V.gOld).Cons t V.m.length V.U V.h V.m ((T V.D.sid).toward V.D.i) :=
  cons_prefix hC _ hp (I.views _ V hv).2.2.2.1 ..

/-- The law at delivery, for a table that passes the tests. -/
theorem join_delivery (hZ : Setting.Delivery F M) (hC : HalfReadsBelow F M) (I : Sound A keeps u)
    (hv : u.1.view V.D.sid = some V) (ok : InOrder A u.1 (.join V.D V.gOld V.m t held)) {T} (hT : Passes A u T) :
    let S := V.D.setting A (nonces T) V.gOld
    S.Cons t V.m.length V.U V.h V.m ((T V.D.sid).toward V.D.i) ∧
    (∀ ω, S.Cons t V.m.length V.U V.h V.m ω →
      (∀ k : Fin cap, k.val < V.D.rq.plan.fresh → Nunatak.gOf (fun L => (S.seeds ω L V.D.sid).nonce k) = S.gView V.m t k) ∧
      ∀ a : Fin cap, a.val < V.D.rq.plan.attempts.length →
        S.w1At ω a + (S.seeds ω 0 V.D.sid).eta a + (S.seeds ω 1 V.D.sid).eta a = S.wView V.m t a) ∧
    (given (unif (Hidden M)) (S.Cons t V.m.length V.U V.h V.m)).map Prod.fst = S.kernel (S.gView V.m t) V.U (S.wView V.m t) := by
  obtain ⟨V', hv', -, -, -, hp, hm, ho, hrel, holds⟩ := ok
  obtain rfl := Option.some.inj (hv.symm.trans hv')
  obtain ⟨rank, hr⟩ := I.ranked
  have hne := hr.ne hv
  have h0 := (join_cons hC I hv hp T).1 ((test_view (I.copy_none ho) hv T).1 (hT _))
  intro S
  refine ⟨h0, ?_⟩
  rw [hm] at h0 ⊢
  refine hZ S (setting_ok A V.D _ _ (I.views _ V hv).2.1 hne) t V.U V.h V.m _ h0 ?_ fun j h1 h2 => ?_
  · rw [firstP_eq, secondP_eq, h0.2.1]; exact hrel
  · obtain ⟨x, hx, hj⟩ := oldAt_of_lt h1 h2
    obtain ⟨V', ω, hv', ho', hlt, hpc, -, hg⟩ := holds x hx
    show V.gOld j = _
    rw [hg j hj, ← I.opened T hT x.1 V' hv' (by rw [ho']; simp) x.2 hlt, ← hpc]
    exact congrArg _ (seeds_old A V.D _ _ _ hj hx (hne x hx)).symm

theorem seen_eq (hv : u.1.view V.D.sid = some V) : u.1.seen V.D.sid = (V.U, V.h) := by
  unfold Book.seen; rw [hv]; rfl

/-- In the form that keeps, the old nonces of a batch that joins are those of the copies. -/
theorem setting_copies (I : Sound A true u) (ok : InOrder A u.1 (.join V.D V.gOld V.m t held)) {T}
    (hT : ∀ x ∈ V.D.rq.plan.old, Test A u x.1 T) (g) : V.D.setting A (nonces T) g = V.D.setting A (copyNonces u.2) g := by
  obtain ⟨-, -, -, -, -, -, -, -, -, holds⟩ := ok
  refine setting_congr A V.D g fun x hx => ?_
  obtain ⟨-, ω, -, ho', -⟩ := holds x hx
  have := I.copies x.1
  rw [if_pos rfl, ho'] at this
  obtain ⟨ω', h1, -⟩ := Option.map_eq_some_iff.1 this
  simp only [nonces, copyNonces, h1, (test_some h1 T).1 (hT x hx), Option.map_some, Option.getD_some]
end

theorem step_join (hN : Setting.Next F M) (hZ : Setting.Delivery F M) (hC : HalfReadsBelow F M) (I : Sound A keeps u)
    {D : Known F M} {g m t held} (ok : InOrder A u.1 (.join D g m t held)) : StepAgrees A keeps u (.join D g m t held) := by
  obtain ⟨V, hv, rfl, rfl, rfl, hp, hm, ho, -, holds⟩ := id ok
  obtain ⟨rank, hr⟩ := I.ranked
  obtain ⟨-, hD, hVm, hVt, -⟩ := I.views _ V hv
  have hc := I.copy_none ho
  have hne := hr.ne hv
  let b' (y : Fields M) := u.1.note A (.join V.D V.gOld V.m t held) y
  have hv' (y) : (b' y).view V.D.sid = some { V with t := t } := by
    simp only [b', Book.note]
    rw [update_self, hv]; rfl
  have hvo (y) (s) (hs : s ≠ V.D.sid) : (b' y).view s = u.1.view s := note_view_ne _ (.join V.D V.gOld V.m t held) y hs
  have hoo (y) (s) (hs : s ≠ V.D.sid) : (b' y).out s = u.1.out s := note_out_ne _ (.join V.D V.gOld V.m t held) y hs
  have hviews (y) (s V') (h : (b' y).view s = some V') : V'.D.sid = s ∧ V'.D.rq.plan.Ok ∧
      V'.m.length ≤ V'.D.total ∧ V'.m.length ≤ V'.t.length + 1 ∧ ((b' y).out s ≠ none → V'.m.length = V'.D.total) := by
    by_cases hs : s = V.D.sid
    · subst hs
      obtain rfl := Option.some.inj ((hv' y).symm.trans h)
      exact ⟨rfl, hD, hVm, hVt.trans (Nat.succ_le_succ hp.length_le), fun _ => hm⟩
    · rw [hoo y s hs]; exact I.views s V' ((hvo y s hs).symm.trans h)
  have hrank (y) : Ranked (b' y).view rank := fun s V' h => by
    by_cases hs : s = V.D.sid
    · subst hs
      obtain rfl := Option.some.inj ((hv' y).symm.trans h)
      exact hr _ V hv
    · exact hr s V' ((hvo y s hs).symm.trans h)
  have hopen (y T) (hT : Passes A u T) (s V') (h : (b' y).view s = some V') (h' : (b' y).out s ≠ none) (n : Fin cap)
      (hn : n.val < V'.D.rq.plan.fresh) : Nunatak.gOf (V'.D.pieces s n (nonces T s n)) = V'.opened A n := by
    by_cases hs : s = V.D.sid
    · subst hs
      obtain rfl := Option.some.inj ((hv' y).symm.trans h)
      obtain ⟨h0, h1, -⟩ := join_delivery hZ hC I hv ok hT
      have := (h1 _ h0).1 n hn
      rw [seeds_nonce, gView_eq A V.D _ 0 _ V.gOld] at this
      exact this
    · exact I.opened T hT s V' ((hvo y s hs).symm.trans h) (hoo y s hs ▸ h') n hn
  cases keeps
  · have tests (y T) : Passes A (b' y, u.2) T ↔ Passes A u T := by
      refine (passes_iff (u := u) (u' := (b' y, u.2)) (Q := True) V.D.sid (hvo y) (fun _ _ => rfl) fun _ => ?_).trans (and_iff_left trivial)
      rw [test_view (u := (b' y, u.2)) hc (hv' y), test_view hc hv, join_cons hC I hv hp, and_iff_left trivial]
      rfl
    have law (T) (hT : Passes A u T) : afresh A T V.D held = freshLaw A V.D V.m t held (u.1.seen V.D.sid).1 := by
      obtain ⟨h0, h1, -⟩ := join_delivery hZ hC I hv ok hT
      obtain ⟨h2, h3⟩ := h1 _ h0
      unfold afresh freshLaw
      rw [seen_eq hv, setting_congr A V.D (X := fun s n => (held s n).getD (nonces T s n)) (X' := fun s n => (held s n).getD 0) 0
        fun x hx => by obtain ⟨-, ω, -, -, -, -, hh, -⟩ := holds x hx; simp only [hh, Option.getD_some]]
      simp only [seeds_gOld A V.D _ 0 V.gOld, tags_gOld A V.D _ 0 V.gOld, w1At_gOld A V.D _ 0 V.gOld, h0.1]
      exact kernel_congr _ _ (fun k hk => (h2 k hk).trans (congrFun (gView_eq ..) k))
        fun a ha => (h3 a ha).trans (congrFun (wView_eq ..) a)
    refine ⟨drawn_step I _ _ (fun y => (b' y, u.2)) law tests, fun r hr' => ?_⟩
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr'
    obtain ⟨T₀, hT₀⟩ := I.met
    exact ⟨hviews y, ⟨rank, hrank y⟩, ⟨T₀, (tests y T₀).2 hT₀⟩, fun T hT => hopen y T ((tests y T).1 hT), I.copies⟩
  · let u' (ω : Omega M) : Book F M × Copies M := (b' ω.1, update u.2 V.D.sid (some ω))
    obtain ⟨T₀, hT₀⟩ := I.met
    have hmet : (unif (Omega M)).toOuterMeasure {ω | (V.D.setting A (copyNonces u.2) V.gOld).Cons t V.m.length V.U V.h V.m
        (ω.toward V.D.i)} ≠ 0 := by
      refine event_ne_zero_iff.2 ⟨T₀ V.D.sid, ?_, PMF.mem_support_uniformOfFintype _⟩
      rw [← setting_copies I ok fun x _ => hT₀ x.1]
      exact (join_delivery hZ hC I hv ok hT₀).1
    have tests (y) (hy : y ∈ (keptLaw A V.D u.2 V.gOld V.m t (u.1.seen V.D.sid)).support) (T) :
        Passes A (u' y) T ↔ Passes A u T ∧ T V.D.sid = y := by
      refine passes_iff V.D.sid (hvo y.1) (fun s hs => update_of_ne hs ..) fun ht => ?_
      rw [test_some (u := u' y) (update_self ..), test_view hc hv, join_cons hC I hv hp,
        setting_copies I ok fun x hx => ht x.1 (hne x hx)]
      rw [seen_eq hv] at hy
      exact ⟨fun e => ⟨e ▸ given_passes hmet hy, e⟩, fun e => e.2⟩
    have law : (posterior A u).map (· V.D.sid) = keptLaw A V.D u.2 V.gOld V.m t (u.1.seen V.D.sid) := by
      refine I.law hN hr V.D.sid _ _ (fun j hj _ T ω => update_of_ne hj.symm ..) fun T hT => ?_
      simp only [test_view hc hv, join_cons hC I hv hp, setting_update V.D _ T hne, update_self,
        setting_copies I ok fun x hx => hT x.1 (hr _ V hv x hx)]
      rw [seen_eq hv]
      exact PMF.map_id _
    obtain ⟨a, b⟩ := shown_step I (· V.D.sid) _ Prod.fst u' law tests
    refine ⟨fun Φ => (by simp only [answer, if_true, mean_pure] : _ = _).trans (a Φ), fun r hr' => ?_⟩
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr'
    refine ⟨hviews y.1, ⟨rank, hrank y.1⟩, b y hy, fun T hT => hopen y.1 T ((tests y hy T).1 hT).1, fun s => ?_⟩
    have := I.copies s
    by_cases hs : s = V.D.sid
    · subst hs; simp [Book.note]
    · simpa [Book.note, hs] using this

/-- The signing fields of the copy that the form that keeps draws have the law by which the other form draws them. -/
theorem kept_fields (hZ : Setting.Delivery F M) (hC : HalfReadsBelow F M) (I : Sound A true u)
    {D : Known F M} {g m t held} (ok : InOrder A u.1 (.join D g m t held)) :
    (keptLaw A D u.2 g m t (u.1.seen D.sid)).map (·.1) = freshLaw A D m t held (u.1.seen D.sid).1 := by
  obtain ⟨V, hv, rfl, rfl, rfl, -, -, -, -, holds⟩ := id ok
  obtain ⟨T₀, hT₀⟩ := I.met
  obtain ⟨-, -, h⟩ := join_delivery hZ hC I hv ok hT₀
  rw [setting_copies I ok fun x _ => hT₀ x.1, ← map_toward V.D.i, Tools.givenMap, PMF.map_comp] at h
  unfold keptLaw freshLaw
  rw [seen_eq hv, gView_eq A V.D 0 (copyNonces u.2) 0 V.gOld, wView_eq A V.D 0 (copyNonces u.2) 0 V.gOld,
    setting_congr A V.D (X := fun s n => (held s n).getD 0) (X' := copyNonces u.2) 0 fun x hx => ?_, kernel_gOld A V.D _ 0 V.gOld]
  · exact h
  · obtain ⟨-, ω, -, ho', -, -, hh, -⟩ := holds x hx
    have := I.copies x.1
    rw [if_pos rfl, ho'] at this
    obtain ⟨ω', h1, rfl⟩ := Option.map_eq_some_iff.1 this
    simp only [copyNonces, hh, h1, Option.map_some, Option.getD_some]
end Nunatak.Engine.Posterior
