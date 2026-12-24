import Glaze.Game.Quantum.Proof.Tosses.Plan
import Common.Hops.Proof.Logged
/-! # The flag for second openings, and late commitments as cells -/
noncomputable section
namespace Glaze.Game.Quantum.Tossing
namespace Second
open Common Common.Hop Classical Function Finset
open MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Tosses
open Sessions.Desks
open Common.Hop.Moment (rest chance_box)
open scoped ENNReal
variable {P : Plan} {Z β : Type} {V : Z → Type} (σ : Source P V)

/-! ## The flag changes no answer -/
theorem unflagged [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (B : Caller (Call.Ans P)) :
    (Hop.box ν (.init P) (veiled σ) fun _ => True).chance B ≤ (Hop.box ν (.init P, False) (flagged σ) fun _ => True).chance B := by
  rw [chance_box, chance_box]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ((averages_won ..).le' (averages_won ..) fun g => ?_)
  refine val_le_rel (fun s (t : State P × Prop) => s = t.1) (fun (a : Bool) s t _ => (le_refl (ind (a = true ∧ True)) :)) ?_ (B ()) (.init P) (.init P, False) rfl
  rintro x _ t F F' rfl h
  have one (b : Prop) : Common.avg (fixed g (veiled σ x t.1)) F ≤ Common.avg (fixed g ((fun y => (y.1, y.2, b)) <$> veiled σ x t.1)) F' := by
    rw [fixed_map, avg_map]; exact avg_le_avg fun y _ => h _ _ _ rfl
  rcases x with x | ⟨s, j⟩ | ⟨s, j, k⟩ | ⟨s, k, r⟩
  iterate 3 exact one _
  rw [flagged, fixed_bind, avg_bind]
  exact le_mean _ fun b _ => one _
theorem split {Q τ : Type} {R : Q → Type} (ν : (z : Z) → PMF (V z)) (s : τ) (h : (x : Q) → τ → Prog Z V (R x × τ)) (E : τ → Prop) (B : Caller R) :
    (Hop.box ν s h fun _ => True).chance B ≤ (Hop.box ν s h (¬ E ·)).chance B + (Hop.box ν s h E).chance B := by
  have e (ok : τ → Prop) : lazy ν (rest h ok (B ()) s) (fun _ => none) true =
      mean (lazy ν ((B ()).serve h s) fun _ => none) fun r => ind (r.1 ∧ ok r.2) := by
    refine Eq.trans ?_ ((map_true _ fun r => r.1 && decide (ok r.2)).trans (congrArg _ (funext fun r => ?_)))
    · rw [← lazy_map]; rfl
    · by_cases u : ok r.2 <;> cases r.1 <;> simp [indB, u]
  simp only [chance_box, e]
  refine toReal_le_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _) ((mean_ind_mono _ fun r _ b => ?_).trans (mean_ind_or_le ..))
  by_cases u : E r.2
  exacts [.inr ⟨b.1, u⟩, .inl ⟨b.1, u⟩]

/-! ## Late commitments as cells -/
abbrev Cells (P : Plan) : Hash P ⊕ P.S × P.Id → Type := Two (Hash.Ans P) fun _ => P.Fp × P.W
def cellLaw (P : Plan) : (z : Hash P ⊕ P.S × P.Id) → PMF (Cells P z) := laws (hashLaw P) fun _ => Common.unif _
instance [Countable P.V] [Countable P.U] (z : Hash P ⊕ P.S × P.Id) : Countable (Cells P z) := by cases z <;> infer_instance
def lift (P : Plan) : (z : Hash P) → Prog _ (Cells P) z.Ans := sent (V' := Cells P) Sum.inl fun _ y => y
def src (P : Plan) : Source P (Cells P) := (direct P).via (lift P)
/-- `flagged`, where a late commitment is read from the cell of its holder and step. -/
def celled : (x : Call P) → State P × Prop → Prog _ (Cells P) (x.Ans × State P × Prop)
  | .commit s j, z => if z.1.vowed (s, j) = none ∧ j ∈ P.late s then
      .ask (.inr (s, j)) fun c => .ret (c, { z.1 with vowed := update z.1.vowed (s, j) (some (c, none)) }, z.2)
    else flagged (src P) (.commit s j) z
  | x, z => flagged (src P) x z
/-- What a step does to the commitments and the flag, on any answers. -/
structure Holds (z z' : State P) : Prop where
  stays : ∀ a c o, z.vowed a = some (c, o) → ∃ o', z'.vowed a = some (c, o')
  late : ∀ a c o, z'.vowed a = some (c, o) → a.2 ∈ P.late a.1 → ∃ o', z.vowed a = some (c, o')
theorem Holds.refl (z : State P) : Holds z z := ⟨fun _ _ o h => ⟨o, h⟩, fun _ _ o h _ => ⟨o, h⟩⟩
theorem kept_veiled (x : Call P) (z : State P) (h : ∀ s j, x = .commit s j → ¬ (z.vowed (s, j) = none ∧ j ∈ P.late s)) :
    Leaves (fun r => Holds z r.2) (veiled σ x z) := by
  rcases x with x | ⟨s, j⟩ | ⟨s, j, k⟩ | ⟨s, k, r⟩
  · exact leaves_map _ fun _ => .refl z
  · simp only [veiled, host]
    rcases e : z.vowed (s, j) with _ | c
    swap; · exact .refl z
    have n : j ∉ P.late s := fun l => h s j rfl ⟨e, l⟩
    dsimp only
    rw [if_pos (.inr n)]
    refine leaves_bind (leaves_true _) fun x _ => leaves_bind (leaves_true _) fun r _ => leaves_bind (leaves_true _) fun y _ =>
      Holds.mk (fun a c o u => ⟨o, ?_⟩) fun a c o u l => ⟨o, ?_⟩
    · exact (update_of_ne (fun e' => by simp [e', e] at u) ..).trans u
    · exact (update_of_ne (fun e' => n (by subst e'; exact l)) ..).symm.trans u
  · simp only [veiled]
    rcases e : z.vowed (s, j) with _ | ⟨c, _ | r⟩
    · exact .refl z
    swap; · exact .refl z
    refine fun r pad => ⟨fun a c' o u => ?_, fun a c' o u _ => ?_⟩
    all_goals
      by_cases e' : a = (s, j)
      · subst e'; simp only [shown, update_self, e, Option.some.injEq, Prod.mk.injEq] at u ⊢; exact ⟨_, by first | exact u.1 | exact u.1.symm, rfl⟩
      · simp only [shown, update_of_ne e'] at u ⊢; exact ⟨o, u⟩
  · exact leaves_map _ fun _ => .refl z
theorem kept_flagged (x : Call P) (z : State P × Prop) (h : ∀ s j, x = .commit s j → ¬ (z.1.vowed (s, j) = none ∧ j ∈ P.late s)) :
    Leaves (fun r => Holds z.1 r.2.1) (flagged σ x z) := by
  have one (b : Prop) : Leaves (fun r => Holds z.1 r.2.1) ((fun y => (y.1, y.2, b)) <$> veiled σ x z.1) :=
    leaves_bind (kept_veiled σ x z.1 h) fun _ k => k
  rcases x with x | ⟨s, j⟩ | ⟨s, j, k⟩ | ⟨s, k, r⟩
  iterate 3 exact one _
  exact leaves_bind (leaves_true _) fun _ _ => one _
theorem leaves_fixed {E : β → Prop} (g : (z : Z) → V z) {p : Prog Z V β} (h : Leaves E p) : ∀ r ∈ (fixed g p).support, E r := by
  induction p with
  | ret a => intro r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact h
  | draw q k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (h b) r hb
  | ask z k ih => exact ih _ (h _)
/-- The cells of late commitments. -/
def own (z : Hash P ⊕ P.S × P.Id) : Prop := z.isRight
theorem half_lift (g : (z : _) → Cells P z) (p : Prog (Hash P) (Hash.Ans P) β) (T) :
    lawWith (half own (cellLaw P) g) (p.via (lift P)) T = (fixed g (p.via (lift P))).map (·, T) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, T) a).symm
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z k ih =>
    show (half own (cellLaw P) g (.inl z) T).bind _ = _
    rw [half_off (by simp [own]), PMF.pure_bind]
    exact ih _
theorem to_cells [Countable P.V] [Countable P.U] (B : Caller (Call.Ans P)) :
    (Hop.box (hashLaw P) (.init P, False) (flagged (direct P)) (·.2)).chance B ≤ (Hop.box (cellLaw P) (.init P, False) celled (·.2)).chance B := by
  rw [chance_box, chance_box]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have u : Embeds (hashLaw P) (cellLaw P) Sum.inl fun _ y => y := ⟨Sum.inl_injective, fun _ => PMF.map_id _⟩
  refine (u.won (flagged (direct P)) (·.2) (B ()) (.init P, False)).ge.trans ?_
  refine (averages_won ..).le' (averages_kept' own celled (·.2) (B ()) (.init P, False)) fun g => ?_
  refine val_le_rel (fun s (t : (State P × Prop) × Tab (Cells P)) => s = t.1 ∧ ∀ a, s.1.vowed a = none → t.2 (.inr a) = none) ?_ ?_ _ _ _ ⟨rfl, fun _ _ => rfl⟩
  · rintro a _ t ⟨rfl, -⟩; exact le_rfl
  rintro x z ⟨z', T⟩ F F' ⟨e₀, i⟩ h
  obtain rfl : z = z' := e₀
  have other (hx : ∀ s j, x = .commit s j → ¬ (z.1.vowed (s, j) = none ∧ j ∈ P.late s)) (e : celled x z = flagged (src P) x z) :
      Common.avg (fixed g ((flagged (direct P) x z).via (lift P))) F ≤ Common.avg (Common.under (half own (cellLaw P) g) celled x (z, T)) F' := by
    rw [Common.under, e, src, ← via_flagged, half_lift, avg_map, avg_map]
    refine avg_le_avg fun r hr => h _ _ _ ⟨rfl, fun a n => i a ?_⟩
    rw [via_flagged] at hr
    have k := leaves_fixed g (kept_flagged _ x z hx) r hr
    rcases e : z.1.vowed a with _ | ⟨c, o⟩
    · rfl
    · obtain ⟨o', e'⟩ := k.stays a c o e; simp [e'] at n
  rcases x with x | ⟨s, j⟩ | ⟨s, j, k⟩ | ⟨s, k, r⟩
  · exact other nofun rfl
  swap; · exact other nofun rfl
  swap; · exact other nofun rfl
  by_cases c : z.1.vowed (s, j) = none ∧ j ∈ P.late s
  swap; · exact other (by rintro _ _ ⟨⟩; exact c) (if_neg c)
  have e₁ : flagged (direct P) (.commit s j) z = .draw (Common.unif (P.Fp × P.W)) fun c =>
      .ret (c, { z.1 with vowed := update z.1.vowed (s, j) (some (c, none)) }, z.2) := by
    simp only [flagged, veiled, host, c.1, c.2, Bool.false_eq_true, not_true, or_false, if_false]; rfl
  have e₂ : celled (.commit s j) z = _ := if_pos c
  rw [e₁, Common.under, e₂, avg_map]
  show mean (PMF.bind _ _) _ ≤ mean (PMF.bind (half own (cellLaw P) g (.inr (s, j)) T) _) _
  rw [half_none (by simp [own]) (i _ c.1), mean_bind, mean_bind, mean_map]
  refine mean_mono _ fun y _ => (mean_pure ..).trans_le (le_of_le_of_eq ?_ (mean_pure ..).symm)
  refine h _ _ _ ⟨rfl, fun a n => ?_⟩
  have ne : a ≠ (s, j) := by rintro rfl; simp at n
  have ne' : (Sum.inr a : Hash P ⊕ P.S × P.Id) ≠ .inr (s, j) := by simpa using ne
  exact (upd_ne ne' _).trans (i a ((update_of_ne ne ..).symm.trans n))
end Second
end Glaze.Game.Quantum.Tossing
