import Ogive.Witness.Runs.ThreeRows
/-! # The steps of two pairs with slots on row 15 -/
noncomputable section
namespace Ogive.Witness.Runs.Slots
open Classical Common Function Pairs
open Rime.Live.Sign (ev ev_bind ev_each ev_map ev_pure ev_ite)
open Finset hiding image
attribute [local irreducible] picks pick₀ mu₀ digest Ogive.commit Ogive.open takeBlock Rime.accept total sent
set_option maxRecDepth 100000

def row15 : Row := ⟨.uniform, 222800000, 21109, 22, 11728001769879543431, 0, 0, 0, 0, 0, 6652000000, 18950000, 32, -32711544669, 5⟩
abbrev π : Plan := ⟨row15, fun _ => -23809, 5, 4, {0, 1}, 4, toyAt _, 32⟩
abbrev f : Form := .pairs true
def S : Pairs.Seats true π.Γ := ![0, 1, 2, 3]
theorem seated : Seated f S := by unfold Seated; decide
theorem inj : Injective S := by decide
theorem value15 (A : Mat) : row15.value (image A (0, fun _ => -23809)) = fun _ => -1 := by
  rw [image_second]; funext p; simp only [Row.value, modq]; decide +kernel
theorem ok : π.Fine f := by
  have h (u) : half 768 u (fun _ => -1 : row15.Value) = fun _ => -1 := rfl
  have b : row15.bracket (fun _ => -1) = fun _ => -1 := by funext p; simp only [Row.bracket]; decide +kernel
  have e : f.add (π.part f) = (fun _ => -1 + -1, fun _ => -1 + -1) := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [Form.add, Plan.part, Row.part, Form.part, Form.Holds, value15, h, b, show 2 % f.places / 2 = 1 from rfl]
  refine fine_of 8332800 1676 ?_ (by decide) (by decide +kernel) (by decide)
  rw [Plan.w, e, opened_const]; funext _; decide +kernel
def pool (p : Fin 4) (next : ℕ) (x : Option Key) : Pairs.Pool true π.Γ := ⟨S, p, 0, 3, next, ⟨x⟩⟩
def r : Ask f π.Γ := request 0 S 2 3
def l : Listed After := ⟨0, mu₀, atts f π 0, 2, none⟩
def places : List (ℕ × Attempt × Pick) := [(0, att f π 0 0, pick₀), (1, att f π 0 1, pick₀), (2, att f π 0 2, pick₀)]
/-- The flags as sent. The first pair has used both slots at the third place, and sends nothing there. -/
def out (p : Fin 4) : Bodies := (fun e => if e.val = 1 ∨ e.val = (if p.val < 2 then 0 else 2) then 1 else 0, 0)
def K₀ (p : Fin 4) : Pairs.Keeper true π.Γ := Keeper.empty.keep 0 (pool p 0 none)
def K₁ (p : Fin 4) : Pairs.Keeper true π.Γ := ((K₀ p).setPool 0 (pool p 3 none)).setBlock (0, 0) (some (.committed 3))
def K₂ (p : Fin 4) : Pairs.Keeper true π.Γ := ((K₁ p).setBlock (0, 0) (some (.opened 3 0 (total (f := f) (π := π)) 0))).setPool 0 (pool p 3 (some 0))
def K₃ (p : Fin 4) : Pairs.Keeper true π.Γ := ((K₂ p).setBlock (0, 0) none).release (atts f π 0)
def K₄ (p : Fin 4) : Pairs.Keeper true π.Γ := { (K₃ p).setList 0 (some l) with free := fun x => if x ∈ r.places then none else (K₃ p).free x }
def K₅ (p : Fin 4) : Pairs.Keeper true π.Γ := (ev (zeros (π := π)) (flags 0 0 0 (K₄ p) 0 0 3 (some 0))).2
theorem ev_commit' (p) : ev (zeros (π := π)) (Pairs.commit 0 0 (S p) (K₀ p) 0 3) = (some (0, sent (f := f) (π := π) p, 0), K₁ p) := by
  simp only [Pairs.commit, ev_bind, ev_commit (S p) (K₀ p) 0 (P := pool p 0 none) (by simp [K₀, Keeper.keep, Keeper.empty]) (by simp [pool]),
    Keeper.setBlock, Keeper.setPool, update_self]
  simp [pool, link, stream, low, keyed, K₁, Keeper.setBlock, Keeper.setPool]
theorem ev_open' (p) : ev (zeros (π := π)) (Pairs.open 0 (S p) (K₁ p) 0 3 0 (total (f := f) (π := π)) 0) = (some 0, K₂ p) := by
  have h : (K₁ p).pools 0 = some (pool p 3 none) := by simp [K₁, Keeper.setPool, Keeper.setBlock]
  simp only [Pairs.open, h, Option.filter, pool]
  rw [if_pos (by simp), Option.elim_some, ev_map, ev_open _ _ _ h (by simp [K₁, Keeper.setPool, Keeper.setBlock])]; rfl
theorem ev_take' (p) : ev (zeros (π := π)) (takeBlock (K₂ p) 0 0 3 0) = (some (), K₃ p) :=
  ev_take _ _ (P := pool p 3 (some 0)) (by simp [K₂, Keeper.setPool]) rfl (by simp [K₂, Keeper.setPool, Keeper.setBlock])
theorem pools₃ (p) : (K₃ p).pools 0 = some (pool p 3 (some 0)) := by simp [K₃, K₂, Keeper.release, Keeper.setBlock, Keeper.setPool]
theorem ev_list (p pk) : ev (zeros (π := π)) (Pairs.list (K₃ p) pk r).run = some (0, 0, K₄ p) := by
  have c : #(univ.image S) = 4 := by rw [card_image_of_injective _ inj]; rfl
  have fr : r.places.mapM (K₃ p).free = some (atts f π 0) := by simp [r, request, K₃, Keeper.release, atts, att, List.range_succ]
  have new : (K₃ p).lists 0 = none := by simp [K₃, K₂, K₁, K₀, Keeper.release, Keeper.setBlock, Keeper.setPool, Keeper.keep, Keeper.empty]
  have pl : r.places.Nodup ∧ ∀ x ∈ r.places, ∃ P' ∈ (K₃ p).pools x.1, P'.S = S := by simp [r, request, List.range_succ, pools₃, pool]
  simp only [Pairs.list, Ogive.list, ev_oBind, ev_need, show r.pid = 0 from rfl, pools₃, Option.bind_some, ev_test, fr, ev_up, ev_digest, ev_H, low,
    new, if_true, ev_oPure, pool]
  rw [if_pos ⟨by decide, by decide, rfl, subset_rfl, c, ⟨by decide, by decide⟩, rfl⟩, Option.bind_some, if_pos pl]
  simp [halfOf, stream, taken, low, K₄, l, show r.w = 2 from rfl]
theorem ev_tested (g j) : ev (zeros (π := π)) (tested S 0 0 g (att f π 0 j) pick₀.c) = (decide (g = 0 ∨ j ≠ 0), 0) := by
  have a (j) : row15.accept 0 pick₀.c (0, π.y) (coins j) = decide (j ≠ 0) := by
    unfold Row.accept Rime.accept
    simp only [Rime.Live.Sign.scaled_zero, Rime.cross, Rime.energy, Rime.dot, Prod.fst_zero, Prod.snd_zero, scale_zero, Pi.zero_apply, mul_zero, sum_const_zero,
      add_zero, zero_pow two_ne_zero, zero_add]
    by_cases h : j = 0
    · subst h; decide +kernel
    · rw [show coins j = fun _ _ => 0 from funext fun _ => funext fun _ => if_neg h, decide_eq_true h]; decide +kernel
  have t : S.group g = π.team ↔ g = 0 := by
    have m (i) : i ∈ S.group g ↔ ∃ p : Fin 4, p.val / 2 = g.val ∧ S p = i := by
      simp only [Seats.group, mem_image, mem_filter, mem_univ, true_and]; rfl
    simp only [Finset.ext_iff, m]; clear m; revert g; decide
  rw [tested, ev_bind, show ev (zeros (π := π)) (nonce 0 (att f π 0 j).pid S (att f π 0 j).toss (att f π 0 j).j g : Pairs.Code true π.Γ _) = some (0, π.y) from rfl,
    ev_bind, ev_pure]
  refine Prod.ext ((a _).trans ?_) (by simp [scale_zero])
  simp only [t]; by_cases c : g = 0 <;> simp [c, att]
theorem ev_bodies (p) (how : _ → Pairs.Code true π.Γ (Bool × Vec 5 ℤ)) (y l m used out c) (flag : Bool)
    (h : ev (zeros (π := π)) (how y) = (flag, 0)) : ∃ c', ev (zeros (π := π)) (bodies 0 S p 0 2 how (y :: l) m used (out, 0) c) =
    ev (zeros (π := π)) (bodies 0 S p 0 2 how l (m + 1) (if used < 2 ∧ flag then used + 1 else used)
      (fun e => if used < 2 ∧ e.val = m then (if flag then 1 else 0) else out e, 0) c') := by
  have z : pack20 (partOf p 0) = 0 := by funext e; simp [pack20, partOf, half]
  refine ⟨{ c with ch := 0, kept := update c.kept y.1 (some ⟨0, flag, decide (used < 2), y.2.1, y.2.2⟩) }, ?_⟩
  rw [bodies, ev_bind, h]
  cases flag <;> simp [low, z] <;> rfl
theorem ev_picks' (κ) {Y : Type} (y : Y) : ev (low κ) (picks (f := f) (Γ := π.Γ) 0 0 0 ⟨0, mu₀, atts f π 0, y⟩ 0 0 3) = places :=
  ev_picks ok _ _ _ _ 0 3 (att f π 0) (fun m hm => by have := List.mem_range'_1.1 hm; obtain ⟨_, _⟩ := this; interval_cases m <;> rfl) fun _ => rfl
theorem ev_flags (p) : ev (zeros (π := π)) (flags 0 0 0 (K₄ p) 0 0 3 (some 0)) = (some (some 0, out p), K₅ p) := by
  refine Prod.ext ?_ rfl
  have hl : (K₄ p).lists 0 = some l := by simp [K₄, Keeper.setList]
  have hp : (K₄ p).pools 0 = some (pool p 3 (some 0)) := by simp [K₄, Keeper.setList, pools₃]
  have h0 (g) : ev (zeros (π := π)) (coinOf 0 S 0 g) = 0 := by
    have z (q : Fin 4) : ev (zeros (π := π)) (if f.Holds q g then halfOf 0 S 0 g q else pure 0) = 0 := by split <;> rfl
    simp only [coinOf, halves, both, ev_bind, ev_map, ev_each, z, sum_const_zero, ev_pure, ev_H, low, add_zero]
  have he : ev (zeros (π := π)) (enter 0 S p 0 0 none (some 0)).run = some (some 0, ⟨0, 0, 0, 0, fun _ => none⟩) := by
    simp only [enter, ev_oBind, ev_up, ev_test, Option.bind_some, h0, Pi.zero_apply, if_true]; rfl
  have hf : ev (zeros (π := π)) (filled 0 S p 0 0 3 2) = (0, 0) := by
    rw [filled, if_neg (by decide), ev_map]; exact Prod.ext (below_zero _) (Prod.ext (below_zero _) (below_zero _))
  simp only [flags, ev_orElse, ev_oBind, ev_need, hl, Option.bind_some, show l.pid = 0 from rfl, hp, ev_test, show l.more.chain = none from rfl,
    show l.more.w = 2 from rfl, pool, Option.getD_some, he, ev_up]
  rw [if_pos (by simp [l, atts]), Option.bind_some]
  simp only [ev_bind, ev_pure, Option.elim_some]
  erw [ev_picks', hf, places]
  obtain ⟨_, e⟩ := ev_bodies p (fun y => tested S 0 0 (groupOf p) y.2.1 y.2.2.c) (0, att f π 0 0, pick₀) _ 0 0 0 _ _ (ev_tested _ 0); rw [e]
  obtain ⟨_, e⟩ := ev_bodies p (fun y => tested S 0 0 (groupOf p) y.2.1 y.2.2.c) (1, att f π 0 1, pick₀) _ _ _ _ _ _ (ev_tested _ 1); rw [e]
  obtain ⟨_, e⟩ := ev_bodies p (fun y => tested S 0 0 (groupOf p) y.2.1 y.2.2.c) (2, att f π 0 2, pick₀) _ _ _ _ _ _ (ev_tested _ 2); rw [e, bodies, ev_pure]
  refine congrArg (fun x => some (some 0, x, 0)) ?_
  clear * -; revert p; decide +kernel
end Ogive.Witness.Runs.Slots
