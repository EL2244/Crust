import Ml87.Glaze.Centred.Proof.Runs.SignsNamed
import Ml87.Glaze.Centred.Game.Proof.Honest.WholeFlag
-- A copy of `Glaze.Centred.Proof.Runs.SignsFine` at the constants of ML-DSA-87.
/-! # The model with names allows each step of the honest network -/
noncomputable section
namespace Glaze.Game.Generated.Signing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Game.Run
open Named hiding only_map only_bind only_call only_serve only_via leaves_served marked
open Finset hiding image pi
variable {Γ : Setting} {D : Draws Γ.Δ Γ.R} {α : Type} {J : Job Γ} {sn : Sn} {F : Bytes} {Qa Qs Qr : ℕ}

def heardAs : Said₇ Γ → Said₂ Γ | .inner o => o.1 | _ => .inner .refused
/-- The steps below, where requests name the file `F`. -/
def down (F : Bytes) (w : Log (scheme₇ D)) : Log (scheme₂ Γ) := ⟨w.pub, w.events.filterMap fun
  | .step i run (.inl t) o n => some (.step i run (.inl t) (heardAs o) n)
  | .step i run (.inr (.request id S b m)) o n => some (.step i run (.inr (.pool1 id S ⟨b, m.elim 0 (·.1), m.map (·.2), F⟩)) (heardAs o) n)
  | .step i run (.inr (.other y)) o n => some (.step i run (.inr y.1) (heardAs o) n)
  | _ => none⟩
/-- The model that allows just the steps of the job. -/
def strict (J : Job Γ) : Model (scheme₂ Γ) := { Model.static fun c => c.T - 1 with
  allows w _ _ x := AllNamed J w ∧ Run.Named J x ∧ ∀ id S B, x = .inr (.pool1 id S B) → (joined w).length < #J.S }
variable (name : J.B = ⟨J.B.blocks, sn.1, some sn.2, F⟩)
include name
theorem down_add {w : Log (scheme₇ D)} {i x} (h : Run.Named J x) (m o n) :
    down F (w.add (.step i 0 (named sn (x.map id (·, m))) o n)) = (down F w).add (.step i 0 x (heardAs o) n) := by
  rcases x with _ | x
  · rfl
  cases x
  case pool1 => obtain ⟨rfl, rfl, rfl⟩ := h.1 _ _ _ rfl; rw [name]; rfl
  all_goals rfl
theorem allows_named (fit : J.Fits Qa Qs) (cap : #J.S ≤ Qr) {w : Log (scheme₇ D)} {i x} (h : (strict J).allows (down F w) i 0 x) (m) :
    (model₇ D Qa Qs Qr).allows w i 0 (named sn (x.map id (·, m))) := by
  obtain ⟨all, one, few⟩ := h
  rcases x with _ | x
  · trivial
  cases x with
  | pool1 id S B =>
    obtain ⟨rfl, rfl, rfl⟩ := one.1 _ _ _ rfl
    refine ⟨(sum_le_sum_of_subset (t := {(J.id, J.B.blocks, some sn.1, some sn)}) (insert_subset (mem_singleton_self _) fun p hp => ?_)).trans ?_,
      lt_of_le_of_lt ?_ ((few _ _ _ rfl).trans_le cap)⟩
    · obtain ⟨e, he, eq⟩ := List.mem_filterMap.1 (List.mem_toFinset.1 hp)
      split at eq <;> cases eq
      rename_i m _ _
      obtain ⟨rfl, b, rfl⟩ := (all _ _ _ _ _ (List.mem_filterMap.2 ⟨_, he, rfl⟩)).1 _ _ _ rfl
      obtain ⟨b₁, b₂, b₃, -⟩ := Order.mk.inj (b.trans name)
      rcases m with _ | ⟨_, _⟩ <;> cases b₃
      cases b₂
      exact mem_singleton.2 (by rw [b₁]; rfl)
    · rw [sum_singleton]
      exact le_of_eq_of_le (congrArg (fun r => J.B.blocks * (Γ.row r).K) (congrArg (·.row) name).symm) fit.2.2.1
    · simp only [requests, joined, down, List.filterMap_filterMap, List.length_filterMap_eq_countP]
      refine List.countP_mono_left ?_
      rintro (⟨_, _, _ | _ | _ | _, _, _⟩ | _) - <;> simp
  | answer id b r =>
    have mem {id b} (e : id = J.id ∧ b < J.B.blocks) : (id, b) ∈ ({J.id} : Finset B32) ×ˢ range J.B.blocks := mem_product.2 ⟨mem_singleton.2 e.1, mem_range.2 e.2⟩
    refine (card_le_card (insert_subset (mem (one.2 _ _ _ rfl)) fun p hp => ?_)).trans (by simpa using fit.2.2.2.1)
    obtain ⟨e, he, eq⟩ := List.mem_filterMap.1 (List.mem_toFinset.1 hp)
    split at eq <;> cases eq
    exact mem ((all _ _ _ _ _ (List.mem_filterMap.2 ⟨_, he, rfl⟩)).2 _ _ _ rfl)
  | _ => trivial
theorem fine_named (fit : J.Fits Qa Qs) (cap : #J.S ≤ Qr) {p : Prog (Act (scheme₂ Γ)) Act.Ans α} {I} (h : Fine (strict J) J.S p I) (m) :
    Fine (model₇ D Qa Qs Qr) J.S ((p.serve opened m).via (naming sn)) fun w => I (down F w) := by
  induction p generalizing I m with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (h b hb) m
  | ask x k ih =>
    rcases x with (y | y) | y | x
    · exact fun v => ih v (h v) m
    · exact fun v => ih v (h v) m
    · cases y <;> first | exact fun v => ih v (h v) m | exact ih () (h ()) m
    obtain ⟨I', ⟨Inv, first, last, skip, free⟩, h⟩ := h
    refine ⟨fun w => I' (down F w), ⟨fun k w => Inv k (down F w), fun w e => first _ e, fun _ => last _, fun k _ => skip k _,
      fun i hi w e => ⟨⟨allows_named name fit cap (free i hi _ e).1.1 m, fun l t ⟨o, n, s⟩ => (free i hi _ e).1.2 (by cases x <;> exact l) t
        ⟨_, n, List.mem_filterMap.2 ⟨_, s, rfl⟩⟩⟩, fun o n => ?_⟩⟩, fun y => ih _ (h _) _⟩
    exact (congrArg _ (down_add name (free i hi _ e).1.1.2.1 m o n)).mpr ((free i hi _ e).2 _ n)
omit name in
theorem fine_mono {M : Model (scheme₇ D)} (p : Prog (Act (scheme₇ D)) Act.Ans α) {I I'} (h : Fine M J.S p I) (e : ∀ w, I' w → I w) : Fine M J.S p I' := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    cases x with
    | round x => exact let ⟨K, ⟨Inv, first, rest⟩, h⟩ := h; ⟨K, ⟨Inv, fun w m => first w (e w m), rest⟩, h⟩
    | _ => exact fun y => ih y (h y)
omit name in
/-- The log holds installs alone. -/
def Installed (w : Log (scheme₇ D)) : Prop := ∀ i r x o n, .step i r x o n ∈ w.events → ∃ a f p, x = .inr (.install a f p)
/-- **The model allows the run under the name.** -/
theorem fine_naming (fit : J.Fits Qa Qs) (cap : #J.S ≤ Qr) (pub last) : Fine (model₇ D Qa Qs Qr) J.S
    ((Prod.fst <$> (J.lead₂ (step := step₂) pub last).run.serve opened fun _ => none).via (naming sn)) Installed := by
  rw [via_map, fine_map]
  refine fine_mono _ (fine_named name fit cap (fine_lead (step := step₂) (M := strict J) (fun _ _ _ a b c => ⟨a, b, c⟩) pub last) _) fun w h i r x o n m => ?_
  obtain ⟨e, he, eq⟩ := List.mem_filterMap.1 m
  split at eq <;> cases eq <;> (obtain ⟨_, _, _, e⟩ := h _ _ _ _ _ he; cases e)

end Glaze.Game.Generated.Signing
