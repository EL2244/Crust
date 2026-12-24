import Ml87.Glaze.Groups.Proof.Draws.Units
-- A copy of `Ml87.Glaze.Joined.Proof.Draws.Ops` for keys on small groups.
/-! # Each operation runs over units as with the draws -/
noncomputable section
namespace Glaze.Game.Joined.Redraw
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest
open Finset hiding image
open Argument.Host (Tied Only Wp)
open Glaze.Game.Fixed.Factor (drawing wp_only wp_call wp_map wp_via)
variable {Γ : Setting} {D : Draws Γ.R} {M : Type} {h : (x : (Bytes ⊕ Ora Γ) ⊕ Ask Γ) → M → PMF (Two (Hashes Γ) Ask.Ans x × M)} {i : Party Γ.ρ}
  {U : Finset Sid} {N : ℕ} {k : Public} {c₀ : Cells D} {G : Claims Γ × Orders Γ} {v : Vault Γ} {t : D.Store} {id : Sid} {S : Finset (Party Γ.ρ)}

variable (h i U N k c₀ G v t) in
/-- The claim on one operation. -/
def Runs (x : Op Γ) : Prop :=
  Fixed.Factor.Sim h (units D k.1.2) (fun _ => Inv U N i v.key c₀ G t) (D.operate k i x (v, t)) (operating i k x (v, see t)) fun r r' _ u =>
    r' = (r.1, r.2.1, see r.2.2) ∧ r.2.1.key = v.key ∧ Inv U N i v.key c₀ (after x r.1 G) r.2.2 u
theorem keep {P : Units D → Prop} (u x) (m : M) (s : P u) : ∀ r ∈ (h x m).support, P u := fun _ _ => s

theorem runs_join (hU : ∀ id, id ∈ U) (keyed : Keyed i v.key) {B} (ready : Ready U N i (.join id S B) G) : Runs h i U N k c₀ G v t (.join id S B) := by
  obtain ⟨new, room, ls, size, small, mem⟩ := ready
  refine .step keep _ fun ok => ?_
  cases ok
  · exact .pure fun m u s => ⟨rfl, rfl, s.fresh, s.left, fun id' n S' w q => by
      simp only [after] at q; split at q; exacts [(nomatch q.1), s.holds _ _ _ _ q], s.others⟩
  rw [if_pos rfl, if_pos rfl]
  let I (j : ℕ) (_ : M) (u : Units D) := N ≤ u.1 + j + used U G.2
  refine .fix (·.2) (X := fun c => Fresh i G.2 c ∧ Holds i v.key G.1 t c ∧ ∀ y : Slot Γ, y.1 ≠ i → c y = c₀ y) (I := fun _ => I 0)
    (fun m u s => ⟨⟨s.fresh, s.holds, s.others⟩, s.left⟩) fun c ⟨fresh, holds, others⟩ => ?_
  have inj : Injective fun n : Fin B.size => slot i id n := fun a b e => Fin.ext (slot_inj (a.2.trans small) (b.2.trans small) e).2
  refine Fixed.Factor.Sim.bind (.draws (.each inj (I := I) (Pre := fun _ s => s = .fresh)
      (Post := fun _ (a : Entry × D.Fixed) (b : Option Entry) s => b = some a.1 ∧ ∃ κ, s = .listed (B.row, Γ.Δ.rest v.key S i) κ a)
      (fun j c pre => ?_) c fun j => fresh _ rfl new)) fun d d' => ?_
  · have := j.2
    refine .unit fun m u ⟨e, a⟩ => ?_
    rw [units_list (x := (B.row, Γ.Δ.rest v.key S i)) (by simp only [I] at a; omega) (e ▸ pre) ⟨⟨S, size, ls⟩, keyed S _ size ls mem⟩, ← PMF.map_id (p := D.listed ..), PMF.map_comp]
    exact Tied.maps _ fun p _ => ⟨by simp only [I, Function.comp] at a ⊢; omega, ⟨rfl, _, update_self ..⟩, fun y hy => e ▸ update_of_ne hy ..⟩
  refine .know (X := d' = fun j => some (d j).1) (fun m u s => funext fun j => (s.2.1 j).1) fun q => ?_
  subst q
  have q (n) : padWith none (fun j => some (d j).1) n = (padWith none (fun n => some (d n)) n).map (·.1) := by simp only [padWith]; split <;> rfl
  have q' : (fun n => (padWith none (fun j => some (d j).1) n).map fun e => (⟨e, 0, 0⟩ : Leaf)) = fun n => (padWith none (fun n => some (d n)) n).map fun e => ⟨e.1, 0, 0⟩ :=
    funext fun n => by rw [q, Option.map_map]; rfl
  dsimp only
  rw [q']
  refine .pre (fun m u s => ⟨s.1, fun j => (s.2.1 j).2, s.2.2⟩) (.step (P := fun _ u => N ≤ u.1 + B.size + used U G.2 ∧ (∀ j : Fin B.size, ∃ κ, u.2 (slot i id j) = .listed (B.row, Γ.Δ.rest v.key S i) κ (d j)) ∧
    ∀ y, (∀ j : Fin B.size, y ≠ slot i id j) → u.2 y = c y) keep _ (fun _ => .pure fun m u ⟨left, post, same⟩ => ⟨?_, rfl, ?_, ?_, fun id' n S' w e => ?_, fun y hy => ?_⟩))
  · simp only [see, Prod.mk.injEq, Seen.mk.injEq, true_and, and_true]
    funext x; split; exacts [q _, rfl]
  · intro y m n
    have ne : y.2.1 ≠ id := fun e => by simp only [after, if_true, e, update_self] at n; cases n
    simp only [after, if_true, update_of_ne ne] at n
    exact (same y fun j e => ne (by subst e; rfl)).trans (fresh y m n)
  · simp only [after, if_true, used_update hU new]; omega
  · simp only [after] at e
    split at e
    · obtain ⟨-, lt, rfl, rfl⟩ := e; subst id'
      refine ⟨lt.trans small, fun p hp => ⟨fun _ => ?_, nofun⟩⟩
      obtain rfl := Option.some_inj.1 ((dif_pos lt).symm.trans ((if_pos rfl).symm.trans hp))
      exact post ⟨n, lt⟩
    · exact (holds _ _ _ _ e).congr (if_neg ‹_›) rfl (same _ fun j e => ‹¬ _› (congrArg (·.2.1) e))
  · exact (same y fun j e => hy (by subst e; rfl)).trans (others y hy)

theorem runs_commit {B b} (ready : Ready U N i (.commit id S B b) G) : Runs h i U N k c₀ G v t (.commit id S B b) := by
  refine .step keep (sample _) fun sd => .step keep _ fun cm => .step keep _ fun w => ?_
  refine .fix (·.2) (X := fun c => Holds i v.key G.1 t c ∧ ∀ y : Slot Γ, y.1 ≠ i → c y = c₀ y) (I := fun _ _ u => Fresh i G.2 u.2 ∧ N ≤ u.1 + used U G.2)
    (fun m u s => ⟨⟨s.holds, s.others⟩, s.fresh, s.left⟩) fun c ⟨holds, others⟩ => ?_
  have small (n) := (holds _ _ _ _ (ready n)).1
  have inj : Injective fun n : Fin B.K => slot i id (B.number b n) := fun n n' e =>
    Fin.ext (Nat.add_left_cancel (slot_inj (small n) (small n') e).2)
  refine Fixed.Factor.Sim.bind (.each inj (I := fun _ _ (u : Units D) => Fresh i G.2 u.2 ∧ N ≤ u.1 + used U G.2)
    (Pre := fun n s => ∀ p, t.listed (id, B.number b n) = some p → ∃ κ, s = .listed (B.row, Γ.Δ.rest v.key S i) κ p)
    (Post := fun n (a : Option ((ℤ × D.Latent) × Pair) × Pad 11) (a' : Option (ℤ × Pair) × Pad 11) s =>
      a' = (a.1.map fun d => (d.1.1, d.2), a.2) ∧ ∀ p, t.listed (id, B.number b n) = some p → ∀ d, a.1 = some d →
        s = .drawn (B.row, Γ.Δ.rest v.key S i) p.1.κ d.1.2)
    (fun n c pre => ?_) c fun n p hp => ((holds _ _ _ _ (ready n)).2 p hp).1 rfl) fun r r' => ?_
  · rw [show (see t).listed (id, B.number b n) = (t.listed (id, B.number b n)).map (·.1) from rfl]
    rcases w with _ | w
    · exact .pure fun m u s => ⟨s.2, ⟨rfl, fun _ _ => nofun⟩, fun y _ => by rw [s.1]⟩
    rcases e : t.listed (id, B.number b n) with _ | p
    · exact .pure fun m u s => ⟨s.2, ⟨rfl, nofun⟩, fun y _ => by rw [s.1]⟩
    obtain ⟨κ, pre⟩ := pre p e
    refine Fixed.Factor.Sim.bind (E := fun d (d' : Option (ℤ × Pair)) m u => d' = some (d.1.1, d.2) ∧ (Fresh i G.2 u.2 ∧ N ≤ u.1 + used U G.2) ∧
      u.2 = update c (slot i id (B.number b n)) (.drawn (B.row, Γ.Δ.rest v.key S i) p.1.κ d.1.2)) (.unit fun m u s => ?_) fun d d' => .fact fun q => ?_
    · rw [units_commit (s.1 ▸ pre), ← PMF.map_id (p := D.committed ..), PMF.map_comp]
      exact Tied.maps _ fun d _ => ⟨rfl, ⟨s.2.1.put (by rw [s.1, pre]; nofun), s.2.2⟩, s.1 ▸ rfl⟩
    subst q
    refine .step keep _ fun _ => .pure fun m u s => ⟨s.1, ⟨rfl, fun p' e' d' q => ?_⟩, fun y hy => by rw [s.2, update_of_ne hy]⟩
    cases e'; cases q; rw [s.2, update_self]
  refine .pure fun m u ⟨base, post, same⟩ => ⟨?_, rfl, base.1, base.2, fun id' n S' w q => ?_, fun y hy => (same y fun j e => hy (by subst e; rfl)).trans (others y hy)⟩
  · obtain rfl : r' = fun j => ((r j).1.map fun d => (d.1.1, d.2), (r j).2) := funext fun j => (post j).1
    simp only [see, Prod.mk.injEq, Seen.mk.injEq, true_and]
    funext x; split <;> rfl
  simp only [after] at q
  split at q
  · rename_i at'
    obtain ⟨rfl, rfl⟩ := q; obtain ⟨rfl, j, rfl⟩ := at'
    refine ⟨small j, fun p hp => ⟨nofun, fun _ d hd => (post j).2 p hp d ?_⟩⟩
    have ex : ∃ n : Fin B.K, (id', B.number b j) = (id', B.number b n) := ⟨j, rfl⟩
    rw [show j = ex.choose from Fin.ext (Nat.add_left_cancel (congrArg (·.2) ex.choose_spec))]
    exact (dif_pos ex).symm.trans hd
  · rename_i ne
    have old := holds _ _ _ _ q
    refine old.congr rfl (dif_neg fun ⟨j, e⟩ => ne ⟨congrArg (·.1) e, j, congrArg (·.2) e⟩) (same _ fun j e => ne ?_)
    exact (slot_inj old.1 (small j) e).imp_right fun e => ⟨j, e⟩

theorem runs_score {B n c} (ready : Ready U N i (.score id S B n c) G) : Runs h i U N k c₀ G v t (.score id S B n c) := by
  have less {u} (s : Inv U N i v.key c₀ G t u) (x) : Inv U N i v.key c₀ (after (.score id S B n c) x G) t u :=
    ⟨s.fresh, s.left, fun _ _ _ _ q => s.holds _ _ _ _ q.2, s.others⟩
  refine .step keep _ fun E => ?_
  rw [show (see t).listed (id, n) = (t.listed (id, n)).map (·.1) from rfl,
    show (see t).drawn (id, n) = (t.drawn (id, n)).map fun d => (d.1.1, d.2) from rfl]
  rcases E with _ | E
  · exact .pure fun m u h => ⟨rfl, rfl, less h _⟩
  rcases e : t.listed (id, n) with _ | p
  · exact .pure fun m u h => ⟨rfl, rfl, less h _⟩
  rcases e' : t.drawn (id, n) with _ | d
  · exact .pure fun m u h => ⟨rfl, rfl, less h _⟩
  refine .map (.unit fun m u h => ?_)
  have cell := h.holds _ _ _ _ ready.1; have now := (cell.2 p e).2 rfl d e'
  rw [units_score now ready.2, ← PMF.map_id (p := D.scored ..), PMF.map_comp]
  refine Tied.maps _ fun x _ => ⟨rfl, rfl, h.fresh.put (by rw [now]; nofun), h.left, fun id' n' S' w q => ?_, fun y hy => ?_⟩
  · have old := h.holds _ _ _ _ q.2
    exact old.congr rfl rfl (update_of_ne (fun e => q.1 (slot_inj old.1 cell.1 e)) ..)
  · exact (update_of_ne (fun e => hy (by subst e; rfl)) ..).trans (h.others y hy)

theorem runs (hU : ∀ id, id ∈ U) (keyed : Keyed i v.key) (x : Op Γ) (ready : Ready U N i x G) : Runs h i U N k c₀ G v t x := by
  have still {α : Type} (p : Calls Γ α) : Fixed.Factor.Sim h (units D k.1.2) (fun _ => Inv U N i v.key c₀ G t) p (onOracles p) fun a b _ u =>
      a = b ∧ a ∈ {a | ∃ m, ∃ r ∈ (lawWith h p m).support, r.1 = a} ∧ Inv U N i v.key c₀ G t u := .same p fun m u s r hr => ⟨rfl, ⟨m, r, hr, rfl⟩, s⟩
  cases x with
  | join id S B => exact runs_join hU keyed ready
  | commit id S B b => exact runs_commit ready
  | score id S B n c => exact runs_score ready
  | prove id n ct c o =>
    have : ((see t).drawn (id, n)).elim 0 (·.1) = (t.drawn (id, n)).elim 0 (·.1.1) := by simp only [see]; cases t.drawn (id, n) <;> rfl
    rw [Runs, Draws.operate, operating, this, onOracles, via_bind]
    refine .step keep _ fun _ => ?_
    rw [via_map]
    exact .map ((still _).mono (fun _ _ => _root_.id) fun _ _ _ _ s => ⟨s.1 ▸ rfl, rfl, s.2.2⟩)
  | respond id S n ct label c =>
    have : ((see t).drawn (id, n)).elim 0 (·.2.1) = (t.drawn (id, n)).elim 0 (·.2.1) := by simp only [see]; cases t.drawn (id, n) <;> rfl
    rw [Runs, Draws.operate, operating, this]
    exact .step keep _ fun _ => .pure fun _ _ h => ⟨rfl, rfl, h⟩
  | «open» id b w => exact .pure fun _ _ h => ⟨rfl, rfl, h⟩
  | _ =>
    refine .map ((still _).mono (fun _ _ => _root_.id) fun _ _ _ _ ⟨e, ⟨_, r, hr, e'⟩, s⟩ => ?_)
    obtain ⟨r, -, rfl⟩ := mem_lawWith_map.1 hr
    subst e e'; exact ⟨rfl, rfl, s⟩

end Glaze.Game.Joined.Redraw
