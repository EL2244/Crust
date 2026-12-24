import Refine.GlazeNamed.Proof.Carried.StartArg
import Refine.GlazeNamed.Proof.Carried.Plain
/-! # Pool1 in the game, on a table -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
variable {Y : Setup} (g : Y.Tables) (i : Party Y.ρ) (u : Streams.Supply (Γ := Y.G) Y.N) (os : Party Y.ρ → Option Opening)

attribute [local irreducible] Sealed.commit grown Sealed.keyed
theorem control_join (k run id S B) (l : Ledger Y.G) : control k i run (.inr (.join id S B)) l =
    if l.pools id = none ∧ i ∈ S ∧ Y.Δ.listed S B.row then op (.join id S B) >>= fun b =>
      if b = true then pure (.done, { l with pools := update l.pools id (some { set := S, order := B }) }) else pure (.refused, l)
    else pure (.refused, l) := rfl
theorem ev₂_take (id S B) (k : Glaze.Game.Kept × Option Opening) (z) : ev₂ g i u os (ask₂ (.take id S B)) k z =
    (ideal₂ (Γ := Y.G) (· ∈ Y.C) (some i) (.take id S (Named.bare B)) z).map fun r =>
      ((r.1, (if r.1 = none then k.1.1 else update k.1.1 id B.shape, k.1.2), k.2), r.2) := rfl
variable (s : Y.Inner) (id : B32) (S : Finset (Party Y.ρ)) (B : Order Y.G)
/-- The round after the coins w came. -/
def round₁ (w : ℕ → Glaze.Game.Coin) : Round Y.G :=
  { set := S, order := B, coins := fun n => if n < B.size then w n + signed (Γ := Y.G) S i fun l =>
      g (.inl (.inl (.inr (.inl (.inr (.pads (s.1.1.1.2.2.pair l) id (min i l) (max i l) n)))))) else 0 }
/-- The entry of attempt n and its direction. -/
def entryAt (n : ℕ) : Entry × (Fin 257 → ℤ) :=
  let f := (routine Y.Δ Y.shape).fix B.row (u.fixing n).1
  (⟨Y.Δ.shape B.row (Y.Δ.rest s.1.1.1.2.2.key S i), fun t => round (2 ^ 12 * (routine Y.Δ Y.shape).direction B.row f t), (u.fixing n).2.1,
    (u.fixing n).2.2⟩, f)
def leafAt (w : ℕ → Glaze.Game.Coin) (n : ℕ) : Leaf :=
  if n < B.size then ((entryAt i u s S B n).1, ((round₁ g i s id S B w).coins n).1, ((round₁ g i s id S B w).coins n).2.1) else (⟨0, 0, 0, 0⟩, 0)
def blockAt (b : ℕ) : Sealed := sealedAt g (id, i, b) (u.seeds b) (Y.Δ.shape B.row (Y.Δ.rest s.1.1.1.2.2.key S i))
/-- The round after Pool1, for the kept values m. -/
def round₂ (w : ℕ → Glaze.Game.Coin) (m : Glaze.Game.Made) : Round Y.G :=
  { round₁ g i s id S B w with
    step := 1, secret := u.secrets 0, checkSecret := u.secrets 1
    own := (m.tree.top, g (.inl (.inl (.inr (.inl (.inr (.tossCommit id i (u.secrets 0))))))),
      g (.inl (.inl (.inr (.inl (.inr (.checkCommit id i (u.secrets 1)))))))) }
/-- The state after Pool1. -/
def joined (w : ℕ → Glaze.Game.Coin) (m : Glaze.Game.Made) : Y.Inner :=
  ((((s.1.1.1.1, { s.1.1.1.2.1 with pools := update s.1.1.1.2.1.pools id (some { set := S, order := B }) }, s.1.1.1.2.2),
    update s.1.1.2 id (some (round₂ g i u s id S B w m))), update s.1.2.1 id B.shape, update s.1.2.2 id (some m)),
    { s.2 with listed := fun x => if x.1 = id then (if x.2 < B.size then some (entryAt i u s S B x.2) else none) else s.2.listed x })
/-- The state after the coins came and an entry did not fit. -/
def unfitAt (w : ℕ → Glaze.Game.Coin) : Y.Inner :=
  (((s.1.1.1, update s.1.1.2 id (some (round₁ g i s id S B w))), update s.1.2.1 id B.shape, s.1.2.2), s.2)
abbrev outcome (y : Said₂ Y.G) (s' : Y.Inner) (z : Ideal Y.G) := ((((y, s'.1.1), s'.2), s'.1.2, (none : Option Opening)), z)

theorem ev₁_join (p k z) : ev₁ g i u os s.1.1.1.2.2.pair (fun _ => none) (ask (.join id S B)) p k z =
    (ideal₂ (Γ := Y.G) (· ∈ Y.C) (some i) (.take id S (Named.bare B)) z).map fun r => match r.1 with
      | none => (((false, p), k), r.2)
      | some w => (((true, update p id (some (round₁ g i s id S B w))), (update k.1.1 id B.shape, k.1.2), k.2), r.2) := by
  rw [ev₁_ask, adapt, feed_still, ev₂_bind, ev₂_take, PMF.bind_map]
  · refine congrArg _ (funext fun ⟨r, z'⟩ => ?_)
    cases r with
    | none => rfl
    | some w =>
      show ev₂ g i u os (_ >>= _) _ _ = _
      rw [ev₂_bind, ev₂_each g i u os _ _ _ _ _ fun n => ev₂_members g i u os (S.erase i) 0 _ _ _ _ fun l _ =>
        ev₂_ora₂ g i u os (.pads (s.1.1.1.2.2.pair l) id (min i l) (max i l) n) _ _, PMF.pure_bind]
      refine congrArg (fun c => PMF.pure (((true, update p id (some { set := S, order := B, coins := c })), _), z')) (funext fun n => ?_)
      split
      · exact congrArg _ (Finset.sum_congr rfl fun l hl => by simp only [if_pos hl])
      · rfl
  · intro r
    cases r with
    | none => trivial
    | some w =>
      refine noDraw_bind (p := Common.each _ _) (noDraw_each _ _ fun _ => noDraw_each _ _ fun l => ?_) fun _ => trivial
      split
      · exact fun _ => trivial
      · trivial

theorem pure_inj {α : Type} {a b : α} (h : PMF.pure a = PMF.pure b) : a = b := by
  by_contra n
  have := congrArg (· a) h
  simp [PMF.pure_apply, n] at this
variable {f : ℕ → Front} (hf : ∀ b, fixed (argued g) ((blockAt g i u s id S B b).commit (Γ := Y.G) (id, i, b)) = .pure (f b))
include hf
theorem ev₁_enter (pos : 0 < B.size) (w z) : let m := madeOf g id i B.shape (leafAt g i u s id S B w) (blockAt g i u s id S B) f u.salts
    ev₁ g i u os s.1.1.1.2.2.pair (fun _ => none)
      (ask (.enter id fun n => Option.map (·.1) (if h : n < B.size then some (entryAt i u s S B (⟨n, h⟩ : Fin _)) else none)))
      (update s.1.1.2 id (some (round₁ g i s id S B w))) ((update s.1.2.1 id B.shape, s.1.2.2), none) z =
    .pure ((((), update s.1.1.2 id (some (round₂ g i u s id S B w m))), (update s.1.2.1 id B.shape, update s.1.2.2 id (some m)), none), z) := by
  intro m
  rw [ev₁_ask]
  simp only [adapt, Ask.pool, update_self]
  rw [feed_after _ _ (show Common.NoDraw (ask₂ (Γ := Y.G) (.commit id _)) from fun _ => trivial), ev₂_bind]
  obtain ⟨f', hf', e⟩ := ev₂_commit g i u os id (fun n => Option.map (fun x => (x, ((round₁ g i s id S B w).coins n).1, ((round₁ g i s id S B w).coins n).2.1))
    (Option.map (·.1) (if h : n < B.size then some (entryAt i u s S B (⟨n, h⟩ : Fin _)) else none))) ((update s.1.2.1 id B.shape, s.1.2.2), none) z
  simp only [dif_pos pos, Option.map_some, Option.elim_some, update_self] at hf' e
  obtain rfl : f' = f := funext fun b => pure_inj ((hf' b).symm.trans (hf b))
  rw [e, PMF.pure_bind, feed_draw, feed_draw, feed_still]
  swap; · exact fun _ _ => trivial
  rw [ev₂_bind, ev₂_ora₂, PMF.pure_bind, ev₂_bind, ev₂_ora₂, PMF.pure_bind, ev₂_pure, update_idem]
  have : (fun n => (Option.map (fun x => (x, ((round₁ g i s id S B w).coins n).1, ((round₁ g i s id S B w).coins n).2.1))
      (Option.map (·.1) (if h : n < B.size then some (entryAt i u s S B (⟨n, h⟩ : Fin _)) else none))).getD (⟨0, 0, 0, 0⟩, 0)) =
      leafAt g i u s id S B w := funext fun n => by unfold leafAt; split <;> rfl
  rw [this]; rfl
theorem ev₁_joins (pos : 0 < B.size) (z) :
    ev₁ g i u os s.1.1.1.2.2.pair (fun _ => none) (Streams.operate u s.1.1.1.1 i (.join id S B) ((s.1.1.1.2.2, s.2), 0)) s.1.1.2 (s.1.2, none) z =
    (ideal₂ (Γ := Y.G) (· ∈ Y.C) (some i) (.take id S (Named.bare B)) z).map fun r => match r.1 with
      | none => ((((false, (s.1.1.1.2.2, s.2), 0), s.1.1.2), s.1.2, none), r.2)
      | some w => let m := madeOf g id i B.shape (leafAt g i u s id S B w) (blockAt g i u s id S B) f u.salts
        if ∀ n < B.size, (entryAt i u s S B n).1.Fits then let s' := joined g i u s id S B w m
          ((((true, (s.1.1.1.2.2, s'.2), 0), s'.1.1.2), s'.1.2, none), r.2)
        else let s' := unfitAt g i s id S B w; ((((false, (s.1.1.1.2.2, s.2), 0), s'.1.1.2), s'.1.2, none), r.2) := by
  rw [Streams.operate, Draws.operate, ev₁_map, feed_after _ _ (show Common.NoDraw (ask (Γ := Y.G) (.join id S B)) from fun _ => trivial),
    ev₁_bind, ev₁_join, PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun ⟨r, z'⟩ => ?_)
  cases r with
  | none => exact PMF.pure_map _ _
  | some w =>
    dsimp only [Function.comp_apply]
    rw [if_pos rfl, feed_draw]
    by_cases c : ∀ n < B.size, (entryAt i u s S B n).1.Fits
    · rw [if_pos c, if_pos, feed_still, ev₁_bind]
      · erw [ev₁_enter g i u os s id S B hf pos w z']
        rw [PMF.pure_bind, ev₁_pure, PMF.pure_map]
        simp only [joined, dite_eq_ite, entryAt]
        rfl
      · exact fun _ => trivial
      · intro n e he
        split at he
        · cases he; exact c n ‹_›
        · cases he
    · rw [if_neg c, if_neg fun h => c fun n hn => h n _ (by rw [dif_pos hn]; rfl)]
      exact PMF.pure_map _ _
theorem game_pool1 (z : Ideal Y.G) (hi : i ∈ S ∧ Y.Δ.listed S B.row) (new : s.1.1.1.2.1.pools id = none) (pos : 0 < B.size) :
    ev₂ g i u os (Streams.step₂ u i 0 (.inr (.pool1 id S B)) s.1.1 s.2) (s.1.2, none) z =
      (ideal₂ (Γ := Y.G) (· ∈ Y.C) (some i) (.take id S (Named.bare B)) z).map fun r => match r.1 with
        | none => outcome (.inner .refused) s r.2
        | some w => let m := madeOf g id i B.shape (leafAt g i u s id S B w) (blockAt g i u s id S B) f u.salts
          if ∀ n < B.size, (entryAt i u s S B n).1.Fits then outcome (.line (round₂ g i u s id S B w m).own) (joined g i u s id S B w m) r.2
          else outcome (.inner .refused) (unfitAt g i s id S B w) r.2 := by
  rw [step₂_pool1, ev₂_map, ev₂_inner, control_join, if_pos ⟨new, hi⟩, ev₀_bind, ev₀_op, ev₁_joins g i u os s id S B hf pos, PMF.bind_map,
    PMF.map_bind, PMF.map_bind]
  refine congrArg _ (funext fun ⟨r, z'⟩ => ?_)
  cases r with
  | none =>
    simp only [Function.comp_apply, Bool.false_eq_true, if_false, ev₀_pure, PMF.pure_map, reduceCtorEq]
  | some w =>
    by_cases c : ∀ n < B.size, (entryAt i u s S B n).1.Fits
    · simp only [Function.comp_apply, if_pos c, if_true, ev₀_pure, PMF.pure_map, joined, update_self, Option.elim_some]
    · simp only [Function.comp_apply, if_neg c, Bool.false_eq_true, if_false, ev₀_pure, PMF.pure_map, reduceCtorEq, unfitAt]
omit hf
theorem game_old (z : Ideal Y.G) (old : s.1.1.1.2.1.pools id ≠ none) :
    ev₂ g i u os (Streams.step₂ u i 0 (.inr (.pool1 id S B)) s.1.1 s.2) (s.1.2, none) z = .pure (outcome (.inner .refused) s z) := by
  rw [step₂_pool1, ev₂_map, ev₂_inner, control_join, if_neg fun h => old h.1, ev₀_pure, PMF.pure_map, PMF.pure_map]
  simp only [reduceCtorEq, if_false]

end Refine.Glaze.Play
