import Pingo.Robust.Witness.Many.Records
/-! # Many records give one record -/
noncomputable section
namespace Pingo.Robust.Witness.OneRecord
open Pair Pair.World Finset Function Classical Common
open Adaptive.Records (Scheme)
variable {N : ℕ} {S : Pair.Setting N} (W : World S) {Γ : Scheme} {G : Type} {RG : G → Type} {α : Type}

/-- An adversary of the game with one record, under the one name. -/
def lift : Prog (G ⊕ W.Act Γ) (Two RG fun _ => World.Answer S Γ) α → Prog (G ⊕ Unit × W.Act Γ) (Two RG fun _ => World.Answer S Γ) α
  | .ret a => .ret a
  | .draw p k => .draw p fun b => lift (k b)
  | .ask (.inl y) k => .ask (.inl y) fun r => lift (k r)
  | .ask (.inr x) k => .ask (.inr ((), x)) fun r => lift (k r)
def up (s : W.State) : (Unit → Option W.Record) × W.State := (fun _ => s.record, { s with record := none })

theorem ends_up (r : W.Record) (x : Step (S := S) Γ) (s : W.State) :
    (fun y => (y.1, (fun _ : Unit => s.record), y.2)) <$> W.ends (RG := RG) r x { s with record := none } = (fun y => (y.1, up W y.2)) <$> W.ends r x s := by
  rcases x with q | ⟨q, e, σ⟩ | ⟨q, e, n, a⟩ | ⟨q, e, k⟩ <;> simp only [ends]
  · split_ifs <;> simp [up, Functor.map_map]
  · simp only [_root_.map_bind]
    refine congrArg _ (funext fun ok => ?_)
    split_ifs <;> simp [up, Functor.map_map]
  · simp [up]
  · split_ifs <;> simp [up, Functor.map_map]

theorem step_up (x : W.Act Γ) (s : W.State) :
    W.lasting (RG := RG) (fun _ => ()) (.inr ((), x)) (up W s) = (fun y => (y.1, up W y.2)) <$> W.parties (.inr x) s := by
  rcases x with _ | i | r | x | ⟨i, x⟩
  · simp [World.lasting, parties, Functor.map_map]
  · simp only [World.lasting, parties]; split_ifs <;> simp [Functor.map_map]
  · simp only [World.lasting, parties, map_pure, up]
    congr 3
    funext u; simp
  · simp only [World.lasting, parties, up]
    cases h : s.record with
    | none => simp [h]
    | some r => simp only [Option.elim_some]; rw [← h]; exact ends_up W r x s
  · simp [World.lasting, parties, Functor.map_map]

theorem serve_up (B : Prog (G ⊕ W.Act Γ) (Two RG fun _ => World.Answer S Γ) α) (s : W.State) :
    (lift W B).serve (W.lasting fun _ => ()) (up W s) = (fun y => (y.1, up W y.2)) <$> B.serve W.parties s := by
  induction B generalizing s with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih =>
    rcases x with y | x
    · simp only [lift, Prog.serve, World.lasting, parties]
      exact congrArg _ (funext fun r => ih r s)
    · simp only [lift, Prog.serve, step_up]
      refine (bind_map_left (m := World.Code Γ N RG) ..).trans (.trans ?_ (_root_.map_bind (m := World.Code Γ N RG) ..).symm)
      exact congrArg _ (funext fun r => ih r.1 r.2)

theorem plays_up (B : Prog (G ⊕ W.Act Γ) (Two RG fun _ => World.Answer S Γ) (Cert S Γ)) :
    W.plays (fun _ => ()) (lift W B) = (fun y => (y.1, up W y.2.1, y.2.2)) <$> W.play B := by
  have := serve_up W B ⟨none, [], []⟩
  simp only [plays, play, _root_.map_bind]
  rw [show ((fun _ => none, ⟨none, [], []⟩) : (Unit → Option W.Record) × W.State) = up W ⟨none, [], []⟩ from rfl, this, bind_map_left]
  simp
/-- The claim on many records gives both claims on one record. -/
theorem gives_both (h : Pair.Lasting) : Pair.Gates ∧ Pair.Certificates := by
  have key : ∀ (N : ℕ) (S : Pair.Setting N) (W : World S) (Γ : Scheme) (G : Type) (RG : G → Type) (E : Env G RG) B, Injective W.code →
      (Γ.beside N False E).Pr ((fun y => (∃ r ∈ y.2.1.record, r.Ok ∧ ∃ x ∈ y.2.1.passed, S.party x.1 (!x.2) ∉ W.corrupt) ∨
        ∃ r ∈ y.2.1.record, y.2.2 ∧ r.Names y.1 ∧ S.party y.1.q y.1.e ∉ W.corrupt) <$> W.play (Γ := Γ) B) ≤ W.bound B E := by
    intro N S W Γ G RG E B inj
    have := h N S W Γ G Unit RG E (fun _ => ()) (lift W B) inj
    simp only [harms, clash, plays_up, Functor.map_map, up] at this
    refine le_trans (le_of_eq (congrArg _ (congrArg (· <$> _) (funext fun y => propext ?_)))) this
    exact or_congr_left ⟨fun ⟨r, hr, ok, x, hx, f⟩ => ⟨x, hx, r, hr, ok, f⟩, fun ⟨x, hx, r, hr, ok, f⟩ => ⟨r, hr, ok, x, hx, f⟩⟩
  have mono : ∀ {Q : Type} {R : Q → Type} {β : Type} (E : Env Q R) (p : Prog Q R β) (a b : β → Prop), (∀ y, a y → b y) → E.Pr (a <$> p) ≤ E.Pr (b <$> p) := by
    intro Q R β E p a b hab
    simp only [Env.Pr, Env.law_map, ← mean_ind_true, mean_map]
    exact ENNReal.toReal_mono (mean_ind_ne_top _ _) (mean_mono _ fun y _ => ind_mono (hab y))
  exact ⟨fun N S W Γ G RG E B inj => (mono _ _ _ _ fun _ => Or.inl).trans (key N S W Γ G RG E B inj),
    fun N S W Γ G RG E B inj => (mono _ _ _ _ fun _ => Or.inr).trans (key N S W Γ G RG E B inj)⟩
end Pingo.Robust.Witness.OneRecord
