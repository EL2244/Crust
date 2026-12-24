import Sylvanite.Proof.Math.Cost.LowerBridge
import Sylvanite.Proof.Math.Cost.Goals
/-! A table of shared strings stands for typed tables that failed attempts can leave. -/
open PMF
namespace Sylvanite.Cost
open Suite Seeding Bridge _root_.Sylvanite.Comp
variable {S : Suite} {Z : Seeding S} {α : Type}

/-- One table for all typed queries, sorted by oracle. -/
def splitZ (L : Log Z.Q Z.R) : Z.Logs :=
  ((L.left.left, L.left.right.left, L.left.right.right), L.right)

theorem run_splitZ (c : Z.M α) (L : Log Z.Q Z.R) :
    ((c.run (ro (unif Z.R)) L).map fun o => (o.1, splitZ o.2)) = c.run Z.rom (splitZ L) := by
  refine run_proj splitZ (fun q L => ?_) c L
  have h := run_ro_split (unif Z.R) (ask q) L
  have h3 := fun q => run_ro_split₃ (unif S.R) (ask q) L.left
  simp only [run_ask] at h h3
  have := congrArg (PMF.map fun o : Z.R q × Log S.Q S.R × Log Z.XQ Z.XR =>
    (o.1, ((o.2.1.left, o.2.1.right.left, o.2.1.right.right), o.2.2))) h
  rw [PMF.map_comp] at this
  refine Eq.trans this ?_
  rcases q with q | q
  · have h4 := congrArg (PMF.map fun o : S.R q × S.Logs => (o.1, (o.2, L.right))) (h3 q)
    rw [PMF.map_comp] at h4
    simp only [prodH, PMF.map_comp]
    refine Eq.trans h4 ?_
    rcases q with q | q | q <;> rfl
  · simp only [prodH, PMF.map_comp]; rfl

/-- The law of the output from the tables `s`. -/
noncomputable def outZ (c : Z.M α) (s : Z.Logs) : PMF α := (c.run Z.rom s).map Prod.fst

theorem out_splitZ (c : Z.M α) (L : Log Z.Q Z.R) : out (unif Z.R) c L = outZ c (splitZ L) := by
  rw [outZ, ← run_splitZ, PMF.map_comp]; rfl

theorem splitZ_surj (s : Z.Logs) : ∃ L, splitZ L = s := by
  have h : ∀ {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (a : Log Q R) (b : Log Q' R'),
      ∃ L : Log (Q ⊕ Q') (SumR R R'), L.left = a ∧ L.right = b := by
    intro Q Q' R R' a b
    induction a with
    | nil =>
      induction b with
      | nil => exact ⟨[], rfl, rfl⟩
      | cons e b ih => obtain ⟨L, h1, h2⟩ := ih; exact ⟨⟨.inr e.1, e.2⟩ :: L, h1, congrArg _ h2⟩
    | cons e a ih => obtain ⟨L, h1, h2⟩ := ih; exact ⟨⟨.inl e.1, e.2⟩ :: L, congrArg _ h1, h2⟩
  obtain ⟨⟨a, b, c⟩, d⟩ := s
  obtain ⟨x, rfl, rfl⟩ := h b c
  obtain ⟨y, rfl, rfl⟩ := h a x
  obtain ⟨z, rfl, rfl⟩ := h y d
  exact ⟨z, rfl⟩

theorem IsKey.ne_kid {q : S.Q} (h : IsKey q) (pk π) : q ≠ .inl (.kid pk π) := by
  rintro rfl; exact h

theorem KeyOnly.of_query {q k} (h : KeyOnly (S := S) (α := α) (.query q k)) :
    IsKey q ∧ ∀ r, KeyOnly (k r) := by
  obtain ⟨h1, h2⟩ := Cost.of_query h
  have : IsKey q := by by_contra n; simp [n] at h1
  exact ⟨this, fun r => (h2 r).mono (Nat.zero_sub _).le⟩

theorem KeyOnly.run_lift {p : S.M α} (h : KeyOnly p) (s : Z.Logs) :
    (Z.lift p).run Z.rom s = (p.run S.rom s.1).map fun o => (o.1, o.2, s.2) := by
  induction p generalizing s with
  | pure a => simp [Seeding.lift, PMF.pure_map]
  | query q k ih =>
    simp only [Seeding.lift] at ih
    simp only [Seeding.lift, subst_query, base_of h.of_query.1.ne_kid, run_bind, run_query,
      PMF.map_bind, ih _ (h.of_query.2 _)]
    erw [run_ask, rom_b, PMF.bind_map]; rfl
  | sample p k ih =>
    simp only [Seeding.lift] at ih
    simp only [Seeding.lift, subst_sample, run_sample, PMF.map_bind, ih _ (Cost.of_sample h _)]

theorem splitZ_keys {L : Log Z.Q Z.R} (h : ∀ e ∈ L, ∃ q, e.1 = .inl q ∧ IsKey q) :
    (splitZ L).2 = [] ∧ S.Leftover L.length (splitZ L).1 := by
  induction L with
  | nil => exact ⟨rfl, by simp [splitZ, Log.left], le_rfl, rfl, le_rfl⟩
  | cons e L ih =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := ih fun e he => h e (by simp [he])
    obtain ⟨q, r⟩ := e
    obtain ⟨q, rfl, hq⟩ := h ⟨q, r⟩ (by simp)
    rcases q with q | q | q
    · cases q with
      | expA s =>
        exact ⟨h0, List.forall_mem_cons.2 ⟨⟨s, rfl⟩, h1⟩, Nat.succ_le_succ h2, h3,
          Nat.le_succ_of_le h4⟩
      | _ => exact hq.elim
    · exact hq.elim
    · exact ⟨h0, h1, Nat.le_succ_of_le h2, h3, Nat.succ_le_succ h4⟩

variable {β : Bridge Bytes Block Z.Q Z.R} {Y : Parts S}

theorem lift_shared (hF : Fits β Y) {L : Table} (hL : Shared Y L) {x} (hx : x ∈ (β.lift L).support) :
    (splitZ x.1).2 = [] ∧ S.Leftover L.length (splitZ x.1).1 := by
  obtain ⟨h1, h2⟩ := β.lift_support hx
  have := splitZ_keys (L := x.1) fun e he => by
    obtain ⟨i, hi⟩ := h2 e he
    obtain ⟨e', he', k⟩ := List.mem_map.1 hi
    exact (hF.shared _ i).1 (k ▸ hL e' he')
  exact ⟨this.1, this.2.mono h1⟩

theorem lowerPlain (hF : Fits β Y) : LowerPlain β Y := fun L hL => by
  refine ⟨(β.lift L).map fun x => (splitZ x.1).1, fun T hT => ?_, fun p hp => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := (mem_support_map_iff _ _ _).1 hT
    exact (lift_shared hF hL hx).2
  · rw [strs, ← liftR_lower, β.law_from, PMF.bind_map]
    congr 1; funext x
    rw [β.raise_liftR, Functor.map_map, out_splitZ, outZ, run_map, hp.run_lift]
    simp only [PMF.map_comp, Function.comp_def, outS]

end Sylvanite.Cost
