import Ml87.Glaze.SmallPool.Proof.Session.HonestTail
import Ml87.Glaze.SmallPool.Statement.Secure
-- At the constants of ML-DSA-87.
/-! # Rounds of honest members in the engine's game

The steps of the same file of the joined form that read the layout, for both families. -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Squares
open Common hiding Vec
open Function Classical
open Finset hiding image
open Moulin (Fp)
open Moulin.Engine (Setup Mode World Crs PartyProg Got Sent Task Echo Moves Var)
open Moulin.Engine.Redraw (runAfter tagsAfter after_eq)
open MoulinUnaided.Engine.Witness.Enter (Stop)
variable {G : Setup} {ρ : Moulin.Engine.Rules G} {s : Crs G} {t : Task G} {w w' : World G}

variable [Cap]
variable {Γ : Setting} {φ : ℕ} {T : Finset (Party Γ.ρ)} {B : Order Γ} {r : ℕ} {s : Crs (setup Γ ∅)} {w : World (setup Γ ∅)} {cs : List (Moulin.Engine.Common (setup Γ ∅))} {st st' : Party Γ.ρ → Halted (setup Γ ∅)}
variable (φ T B) in
/-- All members stand at `st`, on the digest `cs`. -/
structure Lock (w : World (setup Γ ∅)) (cs : List (Moulin.Engine.Common (setup Γ ∅))) (st : Party Γ.ρ → Halted (setup Γ ∅)) : Prop where
  (level : Level w) (len : w.runs.length = #T) (seat : ∀ j ∈ T, ∃ a, w.runs[seatOf T j]? = some a ∧ Placed (task φ T B) a j cs (st j)) (mark : ∀ j ∈ T, Marked (task φ T B) w j cs (st j))
theorem tagged {e} (h : ∀ j ∈ T, Marked (task φ T B) w j cs (st j)) (he : ∀ j ∈ T, echoOf (st j) = some e) : w.Tagged e (task φ T B, cs) := fun j hj => by
  have hj := (mem_sdiff.1 hj).1
  have old : j ∈ T := by cases e <;> simp_all [Echo.senders, task, Task.old, Task.new, Task.to]
  exact (World.tag_isSome_old (d := (task φ T B, cs)) old).2 (h j old e (he j old) hj)
variable (φ T B r s cs st') in
/-- Member `j` gets the reply `x`. -/
def Turn (x : Moulin.Engine.Common (setup Γ ∅)) (held : Party Γ.ρ → Fin 192 → Moulin.Engine.Cell → Fp) (j : Party Γ.ρ) (w w' : World (setup Γ ∅)) : Prop :=
  (∃ a, w.runs[seatOf T j]? = some a ∧ a.dg = (task φ T B, cs)) ∧ ∃ y, (y, w') ∈ (replied (Moulin.Engine.real (rules r) s) (seatOf T j) x (held j) w).support ∧ y.map (·.1) = some (bodyOf (st' j))
theorem Lock.round (h : Lock φ T B w cs st) {x held e} (first : cs = [] → ∀ j, x.nonces j = if j ∈ T then .inl (seatOf T j) else .inr 0)
    (hop : ∀ j ∈ T, ∃ m k, st j = .inr (m, k) ∧ Calm m ∧ m.echo = e ∧ Hop₁ (k ⟨x.body, held j, 0, (0, 0, 1, 0), 0, none⟩) (st' j) ∧ Alive (st' j))
    {l : List (Party Γ.ρ)} (nd : l.Nodup) (all : ∀ i, i ∈ l ↔ i ∈ T) : ∃ w', Joined.InTurn (Turn φ T B r s cs st' x held) l w w' ∧ Lock φ T B w' (x :: cs) st' := by
  suffices ∀ (l : List (Party Γ.ρ)) w, l.Nodup → (∀ i ∈ l, i ∈ T) → Level w → w.runs.length = #T → (∀ j ∈ T, Marked (task φ T B) w j cs (st j)) →
      (∀ j ∈ T, ∃ a, w.runs[seatOf T j]? = some a ∧ if j ∈ l then Placed (task φ T B) a j cs (st j) else Placed (task φ T B) a j (x :: cs) (st' j) ∧ Marked (task φ T B) w j (x :: cs) (st' j)) →
      ∃ w', Joined.InTurn (Turn φ T B r s cs st' x held) l w w' ∧ Lock φ T B w' (x :: cs) st' from
    this l w nd (fun i => (all i).1) h.level h.len h.mark fun j hj => by simpa only [if_pos ((all j).2 hj)] using h.seat j hj
  intro l
  induction l with
  | nil => exact fun w _ _ lv len _ p => ⟨w, rfl, lv, len, fun j hj => (p j hj).imp fun _ q => ⟨q.1, q.2.1⟩, fun j hj => let ⟨_, q⟩ := p j hj; q.2.2⟩
  | cons i l ih =>
    intro w nd sub lv len mk p
    have hi := sub i (.head _)
    obtain ⟨a, ha, pa⟩ := p i hi
    rw [if_pos (.head _)] at pa
    obtain ⟨m, k, e₁, cm, em, hp, al⟩ := hop i hi
    obtain ⟨u, hu, body, lv', ⟨b, runs, pb⟩, mb, tags⟩ := step_reply (ρ := rules r) (s := s) lv ha (e₁ ▸ pa) cm hi
      (fun n => ⟨by rw [first n, if_pos hi], fun j c q => by
        rw [first n] at q; split at q <;> cases q; exact len ▸ seatOf_lt ‹_›⟩)
      (fun e' he => tagged mk fun j hj => by obtain ⟨_, _, q, -, q', -⟩ := hop j hj; rw [q]; exact q'.trans (em.symm.trans he)) hp al
    have more {j cs y} (q : Marked (task φ T B) w j cs y) : Marked (task φ T B) u.2 j cs y := fun e he hj => let ⟨τ, h, q⟩ := q e he hj; ⟨τ, tags h, q⟩
    obtain ⟨w', f, lk⟩ := ih u.2 (List.nodup_cons.1 nd).2 (fun j hj => sub j (.tail _ hj)) lv' (by rw [runs, List.length_set, len]) (fun j hj => more (mk j hj)) fun j hj => by
      by_cases n : j = i
      · subst n; exact ⟨b, by rw [runs, List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1], by rw [if_neg (List.nodup_cons.1 nd).1]; exact ⟨pb, mb⟩⟩
      · obtain ⟨a', ha', q⟩ := p j hj
        refine ⟨a', by rw [runs, List.getElem?_set_ne fun e => n (seatOf_inj hi e).symm, ha'], ?_⟩
        simp only [List.mem_cons, n, false_or] at q
        split <;> simp only [*, if_true, if_false] at q
        exacts [q, ⟨q.1, more q.2⟩]
    exact ⟨w', ⟨u.2, ⟨⟨a, ha, pa.dg⟩, u.1, hu, body⟩, f⟩, lk⟩
theorem turns_flow {x held l w w'} (h : Joined.InTurn (Turn φ T B r s cs st' x held) l w w') : Flow (rules r) s w w' := by
  induction l generalizing w with
  | nil => cases h; exact .refl
  | cons i l ih => obtain ⟨_, ⟨-, _, hy, -⟩, h⟩ := h; exact .head ⟨_, (moves_replied hy).1, nofun⟩ (ih h)

end Glaze.Game.Joined.OnEngine.Squares
