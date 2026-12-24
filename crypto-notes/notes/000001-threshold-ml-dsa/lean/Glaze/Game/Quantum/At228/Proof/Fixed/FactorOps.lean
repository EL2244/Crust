import Glaze.Game.Proof.Fixed.FactorUnits
import Glaze.Game.Quantum.At228.Proof.Fixed.FactorCoins
/-! # Each operation runs over units as with the draws -/
namespace Glaze.Game.At228.Argument.Host
export Glaze.Game.Argument.Host (Draws Only Tied Took Wp holds)
end Glaze.Game.At228.Argument.Host
namespace Glaze.Game.At228.Argument.Host.Tied
export Glaze.Game.Argument.Host.Tied (maps)
end Glaze.Game.At228.Argument.Host.Tied
namespace Glaze.Game.At228.Fixed
export Glaze.Game.Fixed (Slot)
end Glaze.Game.At228.Fixed
namespace Glaze.Game.At228.Fixed.Factor
export Glaze.Game.Fixed.Factor (Base Cells Claims Holds Inv Keyed Ready Seen Sim Sized Took Units after operating see slot slot_inj units units_commit units_list units_score used used_le used_take)
end Glaze.Game.At228.Fixed.Factor
namespace Glaze.Game.At228.Fixed.Factor.Seen
export Glaze.Game.Fixed.Factor.Seen (mk)
end Glaze.Game.At228.Fixed.Factor.Seen
namespace Glaze.Game.At228.Fixed.Factor.Seen.mk
export Glaze.Game.Fixed.Factor.Seen.mk (injEq)
end Glaze.Game.At228.Fixed.Factor.Seen.mk
namespace Glaze.Game.At228.Fixed.Factor.Sim
export Glaze.Game.Fixed.Factor.Sim (bind same)
end Glaze.Game.At228.Fixed.Factor.Sim
noncomputable section
namespace Glaze.Game.At228.Fixed.Factor
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest
open Finset hiding image
open Argument.Host (Tied Only Wp)
variable {Γ : Setting} {D : Draws Γ.ρ Γ.R} {bad : Party Γ.ρ → Prop} {i : Party Γ.ρ} {os : Party Γ.ρ → Option Opening}
  {pair : Party Γ.ρ → B32} {sent : Party Γ.ρ → Option Four} {C : Finset (Party Γ.ρ)} {J : Finset (B32 × ℕ)} {Qa : ℕ} {k : Public}
  {c₀ : Cells D} {G : Claims Γ} {v : Vault Γ} {t : D.Store} {id : B32} {S : Finset (Party Γ.ρ)}

variable (bad i os pair sent C J Qa k c₀ G v t) in
/-- The claim on one operation. -/
def Runs (x : Op Γ) : Prop :=
  Sim (mid bad i os pair sent) (units D k.1.2) (fun m => Inv C J Qa i v.key c₀ G t m.2.2.1) (D.operate k i x (v, t))
    (operating i k x (v, see t)) fun r r' m u => r' = (r.1, r.2.1, see r.2.2) ∧ r.2.1.key = v.key ∧
      Inv C J Qa i v.key c₀ (after x r.1 G) r.2.2 m.2.2.1 u
theorem keep {key} (u x) (m : Mid Γ) (h : Inv C J Qa i key c₀ G t m.2.2.1 u) :
    ∀ r ∈ (mid bad i os pair sent x m).support, Inv C J Qa i key c₀ G t r.2.2.2.1 u := fun r hr => h.grows (mid_grows x m r hr)

theorem runs_join (hi : i ∉ C) (keyed : Keyed i v.key) {B} (ready : Ready J Qa (.join id S B) G) :
    Runs bad i os pair sent C J Qa k c₀ G v t (.join id S B) := by
  have no {z u} (h : Inv C J Qa i v.key c₀ G t z u) : Inv C J Qa i v.key c₀ (after (.join id S B) false G) t z u :=
    ⟨h.base, fun id' n S' w m => by simp only [after] at m; split at m; exacts [(nomatch m.1), h.holds _ _ _ _ m], h.others⟩
  set N := B * Γ.ρ.K
  refine (Sim.same (E := fun a b m u => a = b ∧ Inv C J Qa i v.key c₀ G t m.2.2.1 u ∧ (a = true → (#S = Γ.ρ.T ∧ N < 2 ^ 16 ∧ i ∈ S) ∧
    (∀ n, u.2 (slot i id n) = .fresh) ∧ Took m.2.2.1 (id, B) i ∧ Qa * honest C + N ≤ u.1 + 0 + used C J m.2.2.1 ∧ N ≤ u.1 + 0))
    _ fun m u h r hr => ?_).bind fun ok _ => .fact fun e => ?_
  · rw [ask, lawWith_call] at hr
    have g := mid_grows (.inr (.join id S B)) m r hr
    refine ⟨rfl, h.grows g, fun ok => ?_⟩
    have tk := mid_join hr ok
    have a := used_take g tk hi ready.1; have b := used_le (C := C) (g.sized h.base.sized) ready.2.1; have c := h.base.left
    exact ⟨⟨(tk.fits h.base.sized).1, (tk.fits h.base.sized).2, tk.member⟩, fun n => h.base.fresh _ tk.new, tk.took, by omega, by omega⟩
  subst e
  cases ok
  · exact .pure fun m u h => ⟨rfl, rfl, no h.1⟩
  rw [if_pos rfl, if_pos rfl]
  let I (c : Cells D) (j : ℕ) (m : Mid Γ) (u : Units D) := (Sized m.2.2.1 ∧ ∀ y : Slot Γ, (∀ B, ¬ Took m.2.2.1 (y.2.1, B) y.1) → c y = .fresh) ∧
    Took m.2.2.1 (id, B) i ∧ Qa * honest C + N ≤ u.1 + j + used C J m.2.2.1 ∧ N ≤ u.1 + j
  refine .fix (·.2) (X := fun c => ((#S = Γ.ρ.T ∧ N < 2 ^ 16 ∧ i ∈ S) ∧ ∀ n, c (slot i id n) = .fresh) ∧ Holds i v.key G t c ∧
    ∀ y : Slot Γ, y.1 ≠ i → c y = c₀ y) (I := (I · 0)) (fun m u ⟨h, f⟩ => ⟨⟨⟨(f rfl).1, (f rfl).2.1⟩, h.holds, h.others⟩,
      ⟨h.base.sized, h.base.fresh⟩, (f rfl).2.2⟩) fun c ⟨⟨⟨size, small, mem⟩, fresh⟩, holds, others⟩ => ?_
  have inj : Injective fun n : Fin N => slot i id n := fun a b e => Fin.ext (slot_inj (a.2.trans small) (b.2.trans small) e).2
  refine Sim.bind (.draws (.each inj (I := I c) (Pre := fun _ s => s = .fresh)
      (Post := fun _ (a : Entry × D.Fixed) (b : Option Entry) s => b = some a.1 ∧ ∃ κ, s = .listed (Γ.Δ.rest v.key S i) κ a)
      (fun j c pre => ?_) c fun j => fresh j)) fun d d' => ?_
  · have := j.2
    refine .unit fun m u ⟨e, s, tk, a, b⟩ => ?_
    rw [units_list (by omega) (e ▸ pre) (keyed S size ready.2.2 mem), ← PMF.map_id (p := D.listed _), PMF.map_comp]
    exact Tied.maps _ fun p _ => ⟨⟨s, tk, by dsimp only [Function.comp]; omega, by dsimp only [Function.comp]; omega⟩,
      ⟨rfl, _, update_self ..⟩, fun y hy => e ▸ update_of_ne hy ..⟩
  let e (n : ℕ) := if h : n < N then some (d ⟨n, h⟩) else none
  have fin (ok : Bool) (t' : D.Store) (l : ∀ id' ≠ id, ∀ n, t'.listed (id', n) = t.listed (id', n)) (dr : t'.drawn = t.drawn)
      (new : ok = true → ∀ n, t'.listed (id, n) = e n) (m : Mid Γ) (u : Units D) (s : I c N m u)
      (post : ∀ j : Fin N, ∃ κ, u.2 (slot i id j) = .listed (Γ.Δ.rest v.key S i) κ (d j)) (same : ∀ y, (∀ j : Fin N, y ≠ slot i id j) → u.2 y = c y) :
      Inv C J Qa i v.key c₀ (after (.join id S B) ok G) t' m.2.2.1 u := by
    refine ⟨⟨s.1.1, fun y n => (same y fun j e => n B (by subst e; exact s.2.1)).trans (s.1.2 y n), by have := s.2.2.1; omega⟩,
      fun id' n S' w q => ?_, fun y hy => (same y fun j e => hy (by subst e; rfl)).trans (others y hy)⟩
    simp only [after] at q
    split at q
    · obtain ⟨ok, lt, rfl, rfl⟩ := q; subst id'
      refine ⟨lt.trans small, fun p hp => ⟨fun _ => ?_, nofun⟩⟩
      obtain rfl := Option.some_inj.1 ((dif_pos lt).symm.trans ((new ok n).symm.trans hp))
      exact post ⟨n, lt⟩
    · exact (holds _ _ _ _ q).congr (l _ ‹_› _) (by rw [dr]) (same _ fun j e => ‹¬ _› (congrArg (·.2.1) e))
  refine .know (X := d' = fun j => some (d j).1) (fun m u s => funext fun j => (s.2.1 j).1) fun q => ?_
  subst q
  have q (n) : (if h : n < N then some (d ⟨n, h⟩).1 else none) = (e n).map (·.1) := by simp only [e]; split <;> rfl
  dsimp only
  by_cases f : ∀ n, ∀ p ∈ e n, p.1.Fits
  · rw [if_pos f, if_pos fun n p hp => by obtain ⟨p, h', rfl⟩ := Option.map_eq_some_iff.1 ((q n).symm.trans hp); exact f n p h', funext q]
    refine .pre (fun m u s => fin true { t with listed := fun x => if x.1 = id then e x.2 else t.listed x } (fun _ n _ => if_neg n) rfl
      (fun _ _ => if_pos rfl) m u s.1 (fun j => (s.2.1 j).2) s.2.2) (.step keep _ fun _ => .pure fun m u h => ⟨?_, rfl, h⟩)
    simp only [see, Prod.mk.injEq, Seen.mk.injEq, true_and, and_true]
    funext x; split; exacts [q _, rfl]
  · rw [if_neg f, if_neg fun g => f fun n p hp => g n p.1 ((q n).trans (by rw [Option.mem_def.1 hp]; rfl))]
    exact .pure fun m u s => ⟨rfl, rfl, fin false t (fun _ _ _ => rfl) rfl nofun m u s.1 (fun j => (s.2.1 j).2) s.2.2⟩

theorem runs_commit {b} (ready : Ready J Qa (.commit id S b) G) : Runs bad i os pair sent C J Qa k c₀ G v t (.commit id S b) := by
  refine .step keep (sample _) fun sd => .step keep _ fun cm => ?_
  refine .fix (·.2) (X := fun c => Holds i v.key G t c ∧ ∀ y : Slot Γ, y.1 ≠ i → c y = c₀ y) (I := fun _ m => Base C J Qa m.2.2.1)
    (fun m u h => ⟨⟨h.holds, h.others⟩, h.base⟩) fun c ⟨holds, others⟩ => ?_
  have small (n) := (holds _ _ _ _ (ready n)).1
  have inj : Injective fun n : Fin Γ.ρ.K => slot i id (number b n) := fun n n' e =>
    Fin.ext (Nat.add_left_cancel (slot_inj (small n) (small n') e).2)
  refine Sim.bind (.each inj (I := fun _ (m : Mid Γ) => Base C J Qa m.2.2.1)
    (Pre := fun n s => ∀ p, t.listed (id, number b n) = some p → ∃ κ, s = .listed (Γ.Δ.rest v.key S i) κ p)
    (Post := fun n (a : Option ((ℤ × D.Latent) × Pair) × Pad 10) (a' : Option (ℤ × Pair) × Pad 10) s =>
      a' = (a.1.map fun d => (d.1.1, d.2), a.2) ∧ ∀ p, t.listed (id, number b n) = some p → ∀ d, a.1 = some d →
        s = .drawn (Γ.Δ.rest v.key S i) p.1.κ d.1.2)
    (fun n c pre => ?_) c fun n p hp => ((holds _ _ _ _ (ready n)).2 p hp).1 rfl) fun r r' => ?_
  · refine .step (fun u x m s r hr => ⟨s.1, s.2.grows (mid_grows x m r hr) Subset.rfl⟩) _ fun w => ?_
    rw [show (see t).listed (id, number b n) = (t.listed (id, number b n)).map (·.1) from rfl]
    rcases w with _ | w
    · exact .pure fun m u s => ⟨s.2, ⟨rfl, fun _ _ => nofun⟩, fun y _ => by rw [s.1]⟩
    rcases e : t.listed (id, number b n) with _ | p
    · exact .pure fun m u s => ⟨s.2, ⟨rfl, nofun⟩, fun y _ => by rw [s.1]⟩
    obtain ⟨κ, pre⟩ := pre p e
    refine Sim.bind (E := fun d (d' : Option (ℤ × Pair)) m u => d' = some (d.1.1, d.2) ∧ Base C J Qa m.2.2.1 u ∧
      u.2 = update c (slot i id (number b n)) (.drawn (Γ.Δ.rest v.key S i) p.1.κ d.1.2)) (.unit fun m u s => ?_) fun d d' => .fact fun q => ?_
    · rw [units_commit (s.1 ▸ pre), ← PMF.map_id (p := D.committed ..), PMF.map_comp]
      exact Tied.maps _ fun d _ => ⟨rfl, s.2.put (by rw [s.1, pre]; nofun), s.1 ▸ rfl⟩
    subst q
    refine .step (fun u x m s r hr => ⟨s.1.grows (mid_grows x m r hr) Subset.rfl, s.2⟩) _ fun _ => .pure fun m u s =>
      ⟨s.1, ⟨rfl, fun p' e' d' q => ?_⟩, fun y hy => by rw [s.2, update_of_ne hy]⟩
    cases e'; cases q; rw [s.2, update_self]
  refine .pure fun m u ⟨base, post, same⟩ => ⟨?_, rfl, base, fun id' n S' w q => ?_, fun y hy => (same y fun j e => hy (by subst e; rfl)).trans (others y hy)⟩
  · obtain rfl : r' = fun j => ((r j).1.map fun d => (d.1.1, d.2), (r j).2) := funext fun j => (post j).1
    simp only [see, Prod.mk.injEq, Seen.mk.injEq, true_and]
    funext x; split <;> rfl
  simp only [after] at q
  split at q
  · rename_i at'
    obtain ⟨rfl, rfl⟩ := q; obtain ⟨rfl, j, rfl⟩ := at'
    refine ⟨small j, fun p hp => ⟨nofun, fun _ d hd => (post j).2 p hp d ?_⟩⟩
    have ex : ∃ n : Fin Γ.ρ.K, (id', number b j) = (id', number b n) := ⟨j, rfl⟩
    rw [show j = ex.choose from Fin.ext (Nat.add_left_cancel (congrArg (·.2) ex.choose_spec))]
    exact (dif_pos ex).symm.trans hd
  · rename_i ne
    have old := holds _ _ _ _ q
    refine old.congr rfl (dif_neg fun ⟨j, e⟩ => ne ⟨congrArg (·.1) e, j, congrArg (·.2) e⟩) (same _ fun j e => ne ?_)
    exact (slot_inj old.1 (small j) e).imp_right fun e => ⟨j, e⟩

theorem runs_score {n c} (ready : Ready J Qa (.score id S n c) G) : Runs bad i os pair sent C J Qa k c₀ G v t (.score id S n c) := by
  have less {z u} (h : Inv C J Qa i v.key c₀ G t z u) (x) : Inv C J Qa i v.key c₀ (after (.score id S n c) x G) t z u :=
    ⟨h.base, fun _ _ _ _ q => h.holds _ _ _ _ q.2, h.others⟩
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
  refine Tied.maps _ fun x _ => ⟨rfl, rfl, h.base.put (by rw [now]; nofun), fun id' n' S' w q => ?_, fun y hy => ?_⟩
  · have old := h.holds _ _ _ _ q.2
    exact old.congr rfl rfl (update_of_ne (fun e => q.1 (slot_inj old.1 cell.1 e)) ..)
  · exact (update_of_ne (fun e => hy (by subst e; rfl)) ..).trans (h.others y hy)

theorem runs (hi : i ∉ C) (keyed : Keyed i v.key) (x : Op Γ) (ready : Ready J Qa x G) : Runs bad i os pair sent C J Qa k c₀ G v t x := by
  have still {α : Type} (p : Calls Γ α) : Sim (mid bad i os pair sent) (units D k.1.2) (fun m => Inv C J Qa i v.key c₀ G t m.2.2.1) p
      (onOracles p) fun a b m u => a = b ∧ a ∈ {a | ∃ m, ∃ r ∈ (lawWith (mid bad i os pair sent) p m).support, r.1 = a} ∧
        Inv C J Qa i v.key c₀ G t m.2.2.1 u :=
    .same p fun m u s r hr => ⟨rfl, ⟨m, r, hr, rfl⟩, lawWith_inv (Inv := fun m : Mid Γ => Inv C J Qa i v.key c₀ G t m.2.2.1 u) (keep u) p s r hr⟩
  cases x with
  | join id S B => exact runs_join hi keyed ready
  | commit id S b => exact runs_commit ready
  | score id S n c => exact runs_score ready
  | prove id n ct c o =>
    have : ((see t).drawn (id, n)).elim 0 (·.1) = (t.drawn (id, n)).elim 0 (·.1.1) := by simp only [see]; cases t.drawn (id, n) <;> rfl
    rw [Runs, Draws.operate, operating, this]
    exact .map ((still _).mono (fun _ _ => _root_.id) fun _ _ _ _ s => ⟨s.1 ▸ rfl, rfl, s.2.2⟩)
  | respond id S n ct c os =>
    have : ((see t).drawn (id, n)).elim 0 (·.2.1) = (t.drawn (id, n)).elim 0 (·.2.1) := by simp only [see]; cases t.drawn (id, n) <;> rfl
    rw [Runs, Draws.operate, operating, this]
    exact .step keep _ fun _ => .pure fun _ _ h => ⟨rfl, rfl, h⟩
  | «open» id b w => exact .pure fun _ _ h => ⟨rfl, rfl, h⟩
  | _ =>
    refine .map ((still _).mono (fun _ _ => _root_.id) fun _ _ _ _ ⟨e, ⟨_, r, hr, e'⟩, s⟩ => ?_)
    obtain ⟨r, -, rfl⟩ := mem_lawWith_map.1 hr
    subst e e'; exact ⟨rfl, rfl, s⟩

end Glaze.Game.At228.Fixed.Factor
