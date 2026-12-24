import Extraction.Reading
/-! Unclean databases, and how few values of one cell change cleanness. -/
open Finset Classical Matrix LowDegreeOracle
noncomputable section
namespace QueryPcd
variable {F Φ Y Ty Sym Blk Ix St Wit Cl Co Pt W Dig N Cu C : Type} [Field F] [AddCommGroup Φ] [Module F Φ] [AddCommGroup Y]
  [Module F Y] [Fintype Y] [PartialOrder Ty] [Fintype Blk] [DecidableEq Blk] [Fintype C]
namespace Sys
variable (S : Sys F Φ Y Ty Sym Blk Ix St Wit Cl Co Pt W Dig N Cu C)
/-- the gate constraints outside App -/
def tests (c : Wit) : List (W × Finset Y) := (S.Z.O.gates c).filterMap fun g =>
  if h : ∃ w, ¬ S.App w ∧ g.1 = S.Z.Lc.cube w then some (h.choose, univ.filter g.2) else none
def Hit (D : DB S.cl Y) (t : W × Finset Y) : Prop := ∃ y ∈ t.2, S.q D t.1 = some (S.Z.o t.1 + y)
def Jl (D : DB S.cl Y) (w : W) : Finset Pt :=
  if S.Z.M.kind w = .other then S.Z.O.Jt (S.Z.M.ty w) (S.Z.M.read (S.q (S.under D w)) w)
  else (S.tau D w).elim ∅ fun p => S.Z.O.Jc p (S.cv D w)
def Into (D : DB S.cl Y) (ω ω' : W) (t : W × Finset Y) : Prop :=
  ∃ p, S.tau D ω = some p ∧ (S.tests (S.Z.O.Ext p)).find? (fun t => t.1 = ω') = some t
def Edge (lg : Finset W) (D : DB S.cl Y) (ω ω' : W) : Prop :=
  S.q D ω ≠ none ∧ S.Z.hd ω = ω ∧ S.Z.hd ω' = ω' ∧ ω' ∉ lg ∧ ∃ t, S.Into D ω ω' t ∧ S.Hit D t
def Coll (D : DB S.cl Y) : Prop := ∃ w w' y y', w ≠ w' ∧ S.Z.hd w = w ∧ S.Z.hd w' = w' ∧ S.Z.M.ty w = S.Z.M.ty w' ∧
  S.q D w = some y ∧ S.q D w' = some y' ∧ S.Z.M.τ y = S.Z.M.τ y'
def AimAt (D : DB S.cl Y) (w : W) : Prop :=
  ∃ y, S.q D w = some y ∧ ∃ x ∈ S.Z.Lc.R' (S.Jl D w), S.Z.M.slot x (S.Z.M.ty w) = some (S.Z.M.τ y)
def Broken (lg : Finset W) (D : DB S.cl Y) : Prop :=
  ∃ a ∈ lg, S.Z.M.kind a = .abs ∧ ¬ ∃ a0 ∈ lg, ∃ y, S.Z.M.Link (S.q D) a0 y a
def Unc0 (lg : Finset W) (D : DB S.cl Y) : Prop :=
  S.Coll D ∨ (∃ w, S.Z.hd w = w ∧ S.AimAt D w) ∨ ∃ ω, Relation.TransGen (S.Edge lg D) ω ω
def Unc (lg : Finset W) (D : DB S.cl Y) : Prop := S.Unc0 lg D ∨ S.Broken lg D
variable [Fintype W]
/-- the heads of the entries -/
def ents (D : DB S.cl Y) : Finset W := univ.filter fun w => S.Z.hd w = w ∧ S.q D w ≠ none
variable {S} {D : DB S.cl Y} {a : W} {v : Val S.cl Y (some a)} {η : ℝ}
omit [Fintype W] in
lemma live {w} (n : ¬ S.App w) (h : S.Z.hd w = a) : S.Live a := by
  subst h; rw [Live, S.cl_bits (mt (S.app_hd w).1 n), S.Z.hd_hd]
lemma hd_ent {w} (h : S.q D w ≠ none) : S.Z.hd w ∈ S.ents D := by
  obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨n, c⟩ := q_some e
  refine mem_filter.2 ⟨mem_univ _, S.Z.hd_hd _, ?_⟩
  rw [q_of (mt (S.app_hd w).1 n), S.Z.hd_hd]; simpa using c
lemma ents_card (D : DB S.cl Y) (a : W) :
    #(insert a (S.ents (Function.update D (some a) none))) ≤ #(insert (some a) (dom none D)) := by
  refine card_le_card_of_injOn some (fun w hw => ?_) (Option.some_injective _).injOn
  by_cases c : w = a
  · simp [c]
  · obtain ⟨h, e⟩ := (mem_filter.1 ((mem_insert.1 (mem_coe.1 hw)).resolve_left c)).2
    rw [q_put (by rwa [h])] at e
    obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 e
    have := (q_some e).2
    rw [h] at this
    simp [dom, this]
/-- the new value fills a slot of an entry -/
def Fills (D : DB S.cl Y) (a : W) (v : Val S.cl Y (some a)) : Prop :=
  ∃ w ∈ S.ents D, S.Z.M.slot w (S.Z.M.ty a) = some (S.dg a v)
lemma under_keep (e : D (some a) = none) (h : S.Live a → ¬ Fills D a v) {w} (hw : S.q D w ≠ none ∨ S.Z.hd w = a) :
    S.under (Function.update D (some a) (some v)) w = S.under D w := by
  refine under_put e fun l p w' b s => ?_
  rcases walk_entry b with ⟨-, rfl⟩ | ⟨c, -, y, i⟩
  · rw [← S.Z.slot_hd] at s
    rcases hw with hw | hw
    · exact h l ⟨_, hd_ent hw, s⟩
    · rw [hw] at s; exact (S.Z.M.slot_lt _ _ _ s).ne rfl
  · exact h l ⟨w', mem_filter.2 ⟨mem_univ _, c, by simp [i]⟩, s⟩
variable [Fintype Cu] [Fintype (Φ →ₗ[F] Y)]
omit [Fintype W] in
lemma dens {E : Val S.cl Y (some a) → Prop} {e : ℝ} (e0 : 0 ≤ e)
    (h : ∀ (l : S.Live a) v, P (fun y => E (Function.update v ⟨_, l⟩ y)) ≤ e) : P (fun v => S.Live a ∧ E v) ≤ e := by
  by_cases l : S.Live a
  · exact (P_mono fun _ x => x.2).trans (P_coord _ _ (h l))
  · simpa [l, P_false] using e0
omit [Fintype W] [Fintype Cu] [Fintype (Φ →ₗ[F] Y)] in
lemma val_upd (l : S.Live a) (y) : S.val (Function.update v ⟨_, l⟩ y) a = y := by rw [val, dif_pos (show S.cl _ = _ from l)]; simp
lemma dens_set (η0 : 0 ≤ η) {I : Type} (s : Finset I) (A : I → Y → Prop) (h : ∀ i ∈ s, P (A i) ≤ η) :
    P (fun v : Val S.cl Y (some a) => S.Live a ∧ ∃ i ∈ s, A i (S.val v a)) ≤ #s * η :=
  dens (by positivity) fun l v => by
    simp only [val_upd]
    exact (P_exists s A).trans ((sum_le_card_nsmul _ _ _ h).trans_eq (nsmul_eq_mul _ _))
omit [Fintype Cu] in
lemma dig_one (η0 : 0 ≤ η) (hη : S.Z.Eta η) (o : Option Dig) : P (fun y => o = some (S.Z.M.τ (S.Z.o a + y))) ≤ η := by
  cases o with
  | none => simpa [P_false] using η0
  | some d => exact (P_mono fun y e => (Option.some.inj e).symm).trans (S.Z.fib hη a d)
lemma fills_dens (η0 : 0 ≤ η) (hη : S.Z.Eta η) : P (fun v => S.Live a ∧ Fills D a v) ≤ #(S.ents D) * η :=
  dens_set η0 _ (fun w y => S.Z.M.slot w (S.Z.M.ty a) = some (S.Z.M.τ (S.Z.o a + y))) fun _ _ => dig_one η0 hη _
lemma under_thin (η0 : 0 ≤ η) (hη : S.Z.Eta η) (D : DB S.cl Y) (w a : W) :
    Thin (fun o => S.under (Function.update D (some a) o) w) η := by
  obtain ⟨d, hd⟩ := one_sought (Function.update D (some a) none) w (S.Z.M.ty a) (S.Z.M.τ 0)
  refine thin_of (fun v => S.Live a ∧ some d = some (S.dg a v)) (dens η0 fun l v => ?_) fun v h => ?_
  · simp only [dg, val_upd]; exact dig_one η0 hη _
  · rw [← Function.update_idem (β := fun i => Option (Val S.cl Y i)) (a := some a) none (some v)]
    exact under_put (by simp) fun l p w' b s => h ⟨l, by rw [hd _ _ _ b s]⟩
end Sys
end QueryPcd
