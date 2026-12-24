import Ml87.Glaze.Centred.Game.Proof.Pool.SimScoreHosts
import Ml87.Glaze.Centred.Game.Proof.Pool.SimFrameOwn
import Ml87.Glaze.Centred.Game.Proof.Pool.SimAnswerSums
-- A copy of `Glaze.Centred.Game.Proof.Pool.SimScoreKeep` at the constants of ML-DSA-87.
/-! # The step Score: new cells keep the relation -/
noncomputable section
namespace Glaze.Game.Hybrid.Scoring
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {k : Public} {s : Left Γ} {t : Right Γ} {B : Order Γ} {id : B32} {b : ℕ}

/-- The cells grow, and new shares belong to the block. -/
def Later (B : Order Γ) (id : B32) (b : ℕ) (a a' : Cells Γ) : Prop :=
  Grows a.1 a'.1 ∧ Grows (V := fun _ => Party Γ.ρ → Score) a.2 a'.2 ∧ ∀ x, (∀ n : Fin B.K, x ≠ (id, B.number b n)) → a'.2 x = a.2 x
theorem Later.refl (a : Cells Γ) : Later B id b a a := ⟨.refl _, .refl _, fun _ _ => rfl⟩
theorem Later.trans (a a' a'' : Cells Γ) (h : Later B id b a a') (h' : Later B id b a' a'') : Later B id b a a'' :=
  ⟨grows_trans h.1 h'.1, grows_trans h.2.1 h'.2.1, fun x e => (h'.2.2 x e).trans (h.2.2 x e)⟩
theorem cached (h : Rel C k s t) (sc) : Rel C k s ((t.log, t.st, { t.stand with scores := sc }), t.2) :=
  { h with tables := { h.tables with }, parties := { h.parties with }, pools := { h.pools with } }
theorem fill_self (h : Rel C k s t) : fill s.2 (t.table, s.coin.real) = s.2 := fill_congr h.tables.hash h.tables.ora
theorem place_self (h : Rel C k s t) {q} (hq : t.cfg.shared id = some q) :
    place t.cfg.shared id q (moved C s.up id q.set) (t.table, s.coin.real) = (t.cfg.shared, t.table) := by
  obtain ⟨c, -, set, -, -, -, -, -, sh, -⟩ := h.pools.present id q hq
  simp only [place, set, ← sh]
  rw [← set, ← hq, update_eq_self]
/-- The right state with the cells `a`. -/
abbrev placed (C : Finset (Party Γ.ρ)) (s : Left Γ) (t : Right Γ) (id : B32) (q : Pool Γ) (a : Cells Γ) : Right Γ :=
  (t.1, { t.cfg with shared := (place t.cfg.shared id q (moved C s.up id q.set) a).1 }, a.1)
theorem cells (h : Rel C k s t) {q} (hq : t.cfg.shared id = some q) (list : s.up.lists id ≠ none)
    (size : ∀ n : Fin B.K, B.number b n < s.toss.size id) {a : Cells Γ} (le : Later B id b (t.table, s.coin.real) a) :
    Rel C k (s.1, fill s.2 a) (placed C s t id q a) := by
  obtain ⟨c, hc, a1, a2, a3, a4, a5, a6, a7, a8⟩ := h.pools.present id q hq
  have sh (id' m x) (e : t.Shift C id' m x) : (placed C s t id q a).Shift C id' m x :=
    e.mono rfl rfl rfl rfl fun q' hq' => by
      by_cases e : id' = id
      · subst e; obtain rfl := Option.mem_unique hq' hq
        refine ⟨_, update_self .., rfl, fun u hu => ?_⟩
        rw [Option.mem_def, a7, Option.map_eq_some_iff] at hu
        obtain ⟨w, hw, rfl⟩ := hu
        simp only [Option.mem_def, le.2.1 _ _ hw, Option.map_some, a1]
      · exact ⟨q', (update_of_ne e ..).trans hq', rfl, fun _ h => h⟩
  exact { h with
    tables := { h.tables with
      hash _ := rfl
      ora _ := rfl
      pool := h.tables.pool.trans (funext fun y => by cases y <;> rfl)
      tr x hx := let ⟨o, ho, e⟩ := h.tables.tr x hx; ⟨o, le.1 (.inl _) o ((h.tables.hash _).trans ho), e⟩ }
    seats := { h.seats with
      drawn id' m e := by
        by_cases e' : ∃ n : Fin B.K, (id', m) = (id, B.number b n)
        · obtain ⟨n, e'⟩ := e'; cases e'; exact ⟨list, size n⟩
        · exact h.seats.drawn id' m (e.imp_left fun e => (le.2.2 _ (not_exists.1 e')).symm.trans_ne e) }
    parties := { h.parties with pools i hi id' := h.parties.pools_mono hi (sh id') }
    pools := {
      absent id' := by
        show _ ↔ ∀ i, s.up.seats i id' = none
        by_cases e : id' = id
        · subst e; simpa [hq, place] using h.pools.absent id'
        · simpa [e, place] using h.pools.absent id'
      present id' q' hq' := by
        by_cases e : id' = id
        · subst e
          obtain rfl := Option.mem_unique hq' (update_self ..)
          refine ⟨c, hc, a1, a2, a3, a4, a5, a6, fun m => a1 ▸ rfl, fun l hl p hp one z hz => ?_⟩
          obtain ⟨b1, b2, x, hx, b3⟩ := a8 l hl p hp one z hz
          exact ⟨b1, b2, x, sh _ _ _ hx, b3⟩
        · obtain ⟨c, hc, a1, a2, a3, a4, a5, a6, a7, a8⟩ := h.pools.present id' q' ((update_of_ne e ..).symm.trans hq')
          refine ⟨c, hc, a1, a2, a3, a4, a5, a6, fun m => (a7 m).trans (congrArg _ (le.2.2 _ fun n e' => e (Prod.mk.inj e').1).symm),
            fun l hl p hp one z hz => ?_⟩
          obtain ⟨b1, b2, x, hx, b3⟩ := a8 l hl p hp one z hz
          exact ⟨b1, b2, x, sh _ _ _ hx, b3⟩ } }
/-- The share in the check, less the shift, is the share in the last hybrid. -/
theorem share_eq (h : Rel C k s t) {i p c L} (hp : s.up.seats i id = some p) (r : Ready C s id p c L) {n} (hn : n < p.size)
    (u : Party Γ.ρ → Score) : u i + moved C s.up id p.set n i =
      u i - (if (p.set \ C).min = i then (c.named n c.last).1 + ∑ l ∈ p.set ∩ C, ((c.named n l).1 - u l) else 0) + (p.known n).1 +
        shiftOf C id p.set n t.stand (fun l => if l ∈ p.set ∩ C then (u + moved C s.up id p.set n) l else 0) i := by
  obtain ⟨iC, iS, -⟩ := h.seats.honest i id p hp
  have e : ∑ m ∈ p.set ∩ C, (if m ∈ p.set ∩ C then (u + moved C s.up id p.set n) m else 0) = ∑ m ∈ p.set ∩ C, u m :=
    sum_congr rfl fun m hm => by simp [hm, moved, (mem_inter.1 hm).2]
  have known : ∑ l ∈ p.set \ C, ((s.up.seats l id).elim 0 (·.known n) : Coin).1 =
      ∑ l ∈ p.set \ C, (s.up.seats l id).elim 0 fun p => (p.known n).1 := sum_congr rfl fun l _ => by cases s.up.seats l id <;> rfl
  simp only [shiftOf, if_neg iC, h.due_eq hp r hn, e, Up.due, Prod.fst_sub, Prod.fst_add, Prod.fst_sum, known, sum_sub_distrib]
  simp only [moved, if_pos (mem_sdiff.2 ⟨iS, iC⟩), hp, Option.elim_some]
  split_ifs <;> ring

end Glaze.Game.Hybrid.Scoring
