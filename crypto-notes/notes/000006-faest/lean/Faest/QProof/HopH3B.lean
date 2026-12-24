import Faest.QProof.HopH3A
import Faest.Proof.Encode
import Faest.QProof.Ev
/-! Change of variables and the core of the `H₃` step. -/
namespace Faest.H3
open Ctx
variable {C : Ctx} {d : Nat} {α : Type}

theorem Es_ovr {m : Nat} {ι : Type} [Enum ι] {L : List Query} (idx : Query → Option ι) (pt : ι → Query)
    (hi : ∀ q i, idx q = some i → q = pt i) (hL : ∀ i, pt i ∈ L) (f : Fn m → Rat) (H0) :
    Es L f H0 = avg fun T : ι → BitVec m => Es L (fun G => f (ovr (fun q => (idx q).map T) G)) H0 := by
  classical
  have key : ∀ l : List ι, l.Nodup → Es L f H0 = avg fun T : ι → BitVec m =>
      Es L (fun G => f (ovr (fun q => ((idx q).filter (· ∈ l)).map T) G)) H0 := by
    intro l hl
    induction l with
    | nil =>
      rw [avg_congr (g := fun _ => Es L f H0) fun T => Es_congr fun G => congrArg f (funext fun q => by
        simp only [ovr]; cases idx q <;> simp [Option.filter]), avg_const]
    | cons i l ih =>
      have ⟨hil, hl⟩ := List.nodup_cons.1 hl
      rw [ih hl]
      by_cases c : idx (pt i) = some i
      · rw [avg_upd i (fun T : ι → BitVec m =>
          Es L (fun G => f (ovr (fun q => ((idx q).filter (· ∈ i :: l)).map T) G)) H0)]
        refine avg_congr fun T => ?_
        rw [Es_resample (hL i), Es_avg]
        refine avg_congr fun a => Es_congr fun G => congrArg f (funext fun q => ?_)
        by_cases e : q = pt i
        · subst e; simp [ovr, c, Option.filter, hil]
        · simp only [ovr, upd_ne _ _ e]
          cases hq : idx q with
          | none => simp
          | some j =>
            have : j ≠ i := fun x => e (x ▸ hi q j hq)
            by_cases m : j ∈ l <;> simp [Option.filter, m, this, upd_ne _ _ this]
      · refine avg_congr fun T => Es_congr fun G => congrArg f (funext fun q => ?_)
        simp only [ovr]
        cases hq : idx q with
        | none => simp
        | some j =>
          have : j ≠ i := fun x => c (by subst x; rw [← hi q j hq]; exact hq)
          simp [Option.filter, this]
  rw [key Enum.elems Enum.nodup]
  refine avg_congr fun T => Es_congr fun G => congrArg f (funext fun q => ?_)
  simp only [ovr]; cases idx q <;> simp [Option.filter, Enum.complete]

variable {n : Nat} (x : BitVec C.P.nx) (k : C.Key)
def p3 (μ : C.Mu) (ρ : C.Key) : Query := ⟨.H3, C.zH3 x k μ ρ⟩
def h3 (H : Fn C.P.M) (μ : C.Mu) (ρ : C.Key) : Tv C := (H (p3 x k μ ρ)).setWidth _
def First (R : C.Mu × Fin n → C.Key) (i : C.Mu × Fin n) : Prop := ∀ j : Fin n, j.val < i.2.val → R (i.1, j) ≠ R i
open Classical in
noncomputable def idx (R : C.Mu × Fin n → C.Key) (q : Query) : Option (C.Mu × Fin n) :=
  if h : ∃ i, First R i ∧ q = p3 x k i.1 (R i) then some (Classical.choose h) else none
theorem idx_some {R : C.Mu × Fin n → C.Key} {q i} (h : idx x k R q = some i) : First R i ∧ q = p3 x k i.1 (R i) := by
  unfold idx at h; split at h
  · rename_i e; rw [← Option.some.inj h]; exact Classical.choose_spec e
  · cases h
theorem idx_first {R : C.Mu × Fin n → C.Key} {i} (h : First R i) : idx x k R (p3 x k i.1 (R i)) = some i := by
  cases e : idx x k R (p3 x k i.1 (R i)) with
  | none => unfold idx at e; rw [dite_eq_left ⟨i, h, rfl⟩] at e; cases e
  | some j =>
    obtain ⟨f, e⟩ := idx_some x k e
    obtain ⟨_, e1, e2⟩ := zH3_inj (congrArg Query.inp e)
    obtain ⟨μ, a⟩ := i; obtain ⟨μ', b⟩ := j
    simp only at e1; subst e1
    rcases Nat.lt_trichotomy a.val b.val with l | l | l
    · exact absurd e2 (f a l)
    · rw [Fin.ext l]
    · exact absurd e2.symm (h b l)

def uE : Use C C.Ans := fun a _ h => some (a.setWidth _, h)
def SS (R : C.Mu × Fin n → C.Key) (q : Query) : Prop := ∃ i, q = p3 x k i.1 (R i)

theorem exists_first (R : C.Mu × Fin n → C.Key) (i : C.Mu × Fin n) : ∃ j, First R (i.1, j) ∧ R (i.1, j) = R i := by
  obtain ⟨μ, a⟩ := i
  induction h : a.val using Nat.strongRecOn generalizing a with
  | _ v ih =>
    by_cases f : First R (μ, a)
    · exact ⟨a, f, rfl⟩
    · have : ∃ j : Fin n, j.val < a.val ∧ R (μ, j) = R (μ, a) :=
        Classical.byContradiction fun c => f fun j l e => c ⟨j, l, e⟩
      obtain ⟨j, l, e⟩ := this
      obtain ⟨b, f', e'⟩ := ih j.val (h ▸ l) j rfl
      exact ⟨b, f', e'.trans e⟩

/-- The first index with the same `ρ`. -/
noncomputable def fst (R : C.Mu × Fin n → C.Key) (i : C.Mu × Fin n) : C.Mu × Fin n :=
  (i.1, Classical.choose (exists_first R i))
theorem fst_spec (R : C.Mu × Fin n → C.Key) (i) : First R (fst R i) ∧ R (fst R i) = R i :=
  Classical.choose_spec (exists_first R i)
theorem first_uniq {R : C.Mu × Fin n → C.Key} {μ a b} (h : First R (μ, a)) (h' : First R (μ, b))
    (e : R (μ, a) = R (μ, b)) : a = b := by
  rcases Nat.lt_trichotomy a.val b.val with l | l | l
  · exact absurd e (h' a l)
  · exact Fin.ext l
  · exact absurd e.symm (h b l)
theorem fst_congr {R R' : C.Mu × Fin n → C.Key} (h : ∀ μ a b, R (μ, a) = R (μ, b) ↔ R' (μ, a) = R' (μ, b)) :
    fst R = fst R' := funext fun i => by
  have a := fst_spec R i; have b := fst_spec R' i
  refine Prod.ext rfl (first_uniq (R := R) (μ := i.1) a.1 (fun j l e => b.1 j l ((h _ _ _).1 e)) ?_)
  exact a.2.trans ((h i.1 _ i.2).2 b.2).symm
theorem idx_fst (R : C.Mu × Fin n → C.Key) (i) : idx x k R (p3 x k i.1 (R i)) = some (fst R i) := by
  have := idx_first x k (fst_spec R i).1
  rwa [(fst_spec R i).2] at this

/-- After the change of variables the real signer reads the table. -/
theorem tab_real (B : Base C) {X : Type} (ρf : X → C.Key) (W : C.Mu × Fin n → X) (T : C.Mu × Fin n → C.Ans) (G : Fn C.P.M) :
    stpTab B (uR fun y μ => h3 x k (ovr (fun q => (idx x k (fun i => ρf (W i)) q).map T) G) μ (ρf y)) W =
      stpTab B uE fun i => T (fst (fun i => ρf (W i)) i) := by
  funext msg s
  simp only [stpTab]; split
  · rename_i c
    have := idx_fst x k (fun i => ρf (W i)) (B.mu msg, ⟨_, c.1⟩)
    simp only [stepW, uR, uE, h3, ovr, this, Option.map, Option.getD]
  · rfl

theorem simEM (B : Base C) {X : Type} (ρf : X → C.Key) (W : C.Mu × Fin n → X) (T : C.Mu × Fin n → C.Ans) :
    Sim (fun s s' : St2 C => s.1 = s'.1 ∧
        (∀ i : C.Mu × Fin n, i.2.val < cnt s.1 i.1 → s'.2.lookup (i.1, ρf (W i)) = some ((T (fst (fun i => ρf (W i)) i)).setWidth _)) ∧
        ∀ μ ρ t, s'.2.lookup (μ, ρ) = some t → ∃ j : Fin n, j.val < cnt s.1 μ ∧ ρf (W (μ, j)) = ρ)
      (stpTab B uE fun i => T (fst (fun i => ρf (W i)) i)) (stpTab B (uM ρf) fun i => (W i, T i)) := by
  rintro msg ⟨l, h⟩ ⟨_, h'⟩ r ⟨rfl, i1, i2⟩ e
  simp only [stpTab] at e ⊢
  split at e
  · rename_i c
    rw [dite_eq_left c]
    obtain rfl := Option.some.inj e
    generalize hi : ((B.mu msg, ⟨_, c.1⟩) : C.Mu × Fin n) = i0
    have m0 : i0.1 = B.mu msg := by rw [← hi]
    have v0 : i0.2.val = cnt l (B.mu msg) := by rw [← hi]
    have new : ∀ i : C.Mu × Fin n, ∀ t, i.2.val < cnt (out B msg l t).2 i.1 → i.2.val < cnt l i.1 ∨ i = i0 := by
      intro i t li
      rw [cnt_out] at li
      split at li
      · rename_i e
        by_cases l' : i.2.val < cnt l i.1
        · exact .inl l'
        · exact .inr (Prod.ext (by rw [m0, e]) (Fin.ext (by rw [v0, e]; omega)))
      · exact .inl li
    have old : ∀ μ t (j : Fin n), j.val < cnt l μ → j.val < cnt (out B msg l t).2 μ := fun μ t j lj => by
      rw [cnt_out]; omega
    cases e : h'.lookup (B.mu msg, ρf (W i0)) with
    | some t =>
      obtain ⟨j, lj, ej⟩ := i2 _ _ _ e
      have e1 := i1 (B.mu msg, j) lj
      simp only [ej, e] at e1
      have ef : fst (fun i => ρf (W i)) (B.mu msg, j) = fst (fun i => ρf (W i)) i0 := by
        have a := fst_spec (fun i => ρf (W i)) (B.mu msg, j); have b := fst_spec (fun i => ρf (W i)) i0
        obtain ⟨μ, a0⟩ := i0
        simp only at m0; subst m0
        exact Prod.ext rfl (first_uniq a.1 b.1 (a.2.trans (ej.trans b.2.symm)))
      rw [ef] at e1
      obtain rfl := Option.some.inj e1
      refine ⟨((out B msg l ((T (fst (fun i => ρf (W i)) i0)).setWidth _)).2, h'),
        by simp only [stepW, uM, e, Option.map], rfl, fun i li => ?_, fun μ ρ t lt => ?_⟩
      · rcases new i _ li with l' | rfl
        · exact i1 i l'
        · rw [m0]; exact e
      · obtain ⟨j, a, b⟩ := i2 μ ρ t lt; exact ⟨j, old _ _ _ a, b⟩
    | none =>
      have f : First (fun i => ρf (W i)) i0 := fun j lj ej => by
        have := i1 (i0.1, j) (by rw [m0, ← v0]; exact lj)
        simp only [ej] at this
        rw [m0, e] at this; cases this
      have ef : fst (fun i => ρf (W i)) i0 = i0 :=
        Prod.ext rfl (first_uniq (μ := i0.1) (fst_spec _ i0).1 f (fst_spec (fun i => ρf (W i)) i0).2)
      rw [ef]
      refine ⟨((out B msg l ((T i0).setWidth _)).2, ((B.mu msg, ρf (W i0)), (T i0).setWidth _) :: h'),
        by simp only [stepW, uM, e, Option.map], rfl, fun i li => ?_, fun μ ρ t lt => ?_⟩
      · rcases new i _ li with l' | rfl
        · have := i1 i l'
          rw [lk_ne fun z => by rw [z, e] at this; cases this]; exact this
        · rw [ef, m0]; exact List.lookup_cons_self
      · by_cases z : (μ, ρ) = (B.mu msg, ρf (W i0))
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj z
          exact ⟨i0.2, by rw [cnt_out, v0]; simp, by rw [← m0]⟩
        · rw [lk_ne z] at lt
          obtain ⟨j, a, b⟩ := i2 μ ρ t lt; exact ⟨j, old _ _ _ a, b⟩
  · cases e

/-- The table signer is below the memoizing signer with fresh values. -/
theorem tab_memo (hM : C.P.lam + 128 ≤ C.P.M) (B : Base C) {X : Type} [Enum X] [Nonempty X] (ρf : X → C.Key)
    (G : Fn C.P.M) {K : α → C.Log → QState d → Rat} (hK : KOK K)
    (hs : ∀ a s s' ψ, (∀ e, e ∈ s ↔ e ∈ s') → K a s ψ = K a s' ψ) (p : QProg C.WSig C.P.M d α) (ψ) :
    (avg fun W : C.Mu × Fin n → X => avg fun T : C.Mu × Fin n → C.Ans =>
      V G (dsg (stpTab B uE fun i => T (fst (fun i => ρf (W i)) i))) p ([], []) ψ fun a s => K a s.1) ≤
      V G (sgM ρf (sgT B fun (t : Tv C) _ => t)) p ([], []) ψ fun a s => K a s.1 := by
  refine Rat.le_trans ?_ (memo_avg B hM ρf (n := n) G hK hs p ψ)
  rw [← tab_avg, ← avg_bij (fun y : (C.Mu × Fin n → X) × (C.Mu × Fin n → C.Ans) => fun i => (y.1 i, y.2 i))
    (fun a b e => Prod.ext (funext fun i => congrArg Prod.fst (congrFun e i)) (funext fun i => congrArg Prod.snd (congrFun e i)))
    (fun f => ⟨(fun i => (f i).1, fun i => (f i).2), rfl⟩), avg_prod]
  refine avg_mono fun W => avg_mono fun T => V_sim (simEM B ρf W T) (fun a s => hK a s.1) ?_ p _ _ ψ
    ⟨rfl, fun i l => by simp [cnt] at l, fun _ _ _ h => by simp at h⟩
  rintro a s s' ψ ⟨e, _⟩; rw [e]; exact Rat.le_refl

def Off3 (H G : Fn C.P.M) : Prop := ∀ q : Query, q.tag ≠ .H3 → H q = G q

theorem ovr_off (R : C.Mu × Fin n → C.Key) (T : C.Mu × Fin n → C.Ans) (G : Fn C.P.M) (q) (h : ¬ SS x k R q) :
    ovr (fun q => (idx x k R q).map T) G q = G q := by
  simp only [ovr]
  cases e : idx x k R q with
  | none => rfl
  | some i => exact absurd ⟨i, (idx_some x k e).2⟩ h
theorem SS_hit {R : C.Mu × Fin n → C.Key} {q} (h : SS x k R q) : Hit (C := C) (· == k) q := by
  obtain ⟨i, rfl⟩ := h
  simp [Hit, hitsKey, p3, parse_zH3]

/-- Change of variables in the real game. -/
theorem change {X : Type} (ρf : X → C.Key) (W : C.Mu × Fin n → X) {L : List Query} (hL : ∀ μ ρ, p3 x k μ ρ ∈ L)
    (B : Fn C.P.M → Base C) {K : Fn C.P.M → α → C.Log → QState d → Rat}
    (fr : ∀ H G, Off3 H G → B H = B G ∧ K H = K G) (p : QProg C.WSig C.P.M d α) (ψ) :
    (E0 L fun H => V H (dsg (stpTab (B H) (uR fun y μ => h3 x k H μ (ρf y)) W)) p ([], []) ψ fun a s => K H a s.1) =
      avg fun T : C.Mu × Fin n → C.Ans => E0 L fun G =>
        V (ovr (fun q => (idx x k (fun i => ρf (W i)) q).map T) G)
          (dsg (stpTab (B G) uE fun i => T (fst (fun i => ρf (W i)) i))) p ([], []) ψ fun a s => K G a s.1 := by
  unfold E0
  rw [Es_ovr (idx x k fun i => ρf (W i)) (fun i => p3 x k i.1 (ρf (W i))) (fun q i e => (idx_some x k e).2) fun i => hL _ _]
  refine avg_congr fun T => Es_congr fun G => ?_
  have := fr (ovr (fun q => (idx x k (fun i => ρf (W i)) q).map T) G) G fun q nq =>
    ovr_off x k _ T G q fun s => nq (SS_hit x k s).tag
  rw [this.1, this.2, tab_real]

end Faest.H3
