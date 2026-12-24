import Graupel.Adaptive.Quantum.Proof.Strong.Plan
/-! # The record of the ideal signer, read from the requests for sums and the signer's states -/
noncomputable section
namespace Graupel.Falls.Sums.Marked
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
open Graupel.Adaptive.Strong (next)
open Graupel.Proof.Up (hashOf val_call)
open Graupel.Proof.Hops.Core (muOf)
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Whole (costs_le costs_map costs_add costs_then costs_call costs_drawn costs_each costs_elim)
open Graupel.Release.Marks (Points pickAt)
open scoped ENNReal
attribute [local irreducible] each
set_option exponentiation.threshold 500
variable {σ σ' α : Type} (g : (z : Top) → z.Ans engine)

theorem avg_on {p : PMF α} {F F' : α → ℝ≥0∞} (h : ∀ a ∈ p.support, F a = F' a) : avg p F = avg p F' :=
  le_antisymm (avg_le_avg fun a m => (h a m).le) (avg_le_avg fun a m => (h a m).ge)
/-- The state of the ideal signer. -/
abbrev Inside := Signer.State (Sign.Holder × GeneratorSeed) engine.Block Unit
/-- The point that a sum for w picks under the key pk. -/
def spot (pk : PK) (y : Moment) (w : Vec 6 Fq) : Option Bytes :=
  Release.Marks.spotOf g pk.A (muOf (hashOf g) pk y.m) (roundTo 14 (w + y.uo) + y.sh)
/-- The record after a request for sums with its reply, which leads the signer from s to s'. -/
def tracked : (x : Call) → x.Reply → Inside → Inside → Points → Points
  | .moment y, some w, s, s', p => if s.2.1.1.used.length < s'.2.1.1.used.length then
      { p with point := update p.point y.τ (spot g s.1.1.pk y w) } else p
  | .lock τ _ l' _, _, s, s', p => if ¬ s.2.2.locked τ ∧ s'.2.2.locked τ then match s.2.1.1.stage τ with
      | .ready c a z => if Signer.Opens (c, a, z) l' then { p with freed := τ :: p.freed } else p
      | _ => p else p
  | _, _, _, _, p => p
theorem marked_host (x) (s : Inside) (p : Points) : (Strong.sign.fix g).host x (s, p) =
    (signer g true x s).map fun r => (r.1, r.2, next p s.1.1.pk.A s.2.1.1 (r.2 : Inside).2.1.1 x r.1) :=
  (congrArg _ (raise_map ..)).trans (fixed_map ..)
/-- The replies to the calls of the layer toSign. -/
abbrev Lower := Two (Signer.Reply caps engine) Place.Ans
/-- Two hosts for these calls, on the signer with no record and with its record, which treat coins alike. -/
structure Sides (σ σ' : Type) where
  (K : (x : Signer.Call Top Batch ⊕ Place) → σ → PMF (Lower x × σ)) (K' : (x : Signer.Call Top Batch ⊕ Place) → σ' → PMF (Lower x × σ'))
  (e : σ → Points → σ') (view : σ → Inside) (put : σ → Inside → σ)
  view_put : ∀ s w, view (put s w) = w
  put_view : ∀ s, put s (view s) = s
  onto : ∀ s', ∃ s p, s' = e s p
  coins : ∀ z s p F, avg (K' (.inr z) (e s p)) F = avg (K (.inr z) s) fun r => F (r.1, e r.2 p)
  plain : ∀ x s F, avg (K (.inl x) s) F = avg (signer g true x (view s)) fun r => F (r.1, put s r.2)
  marked : ∀ x s p F, avg (K' (.inl x) (e s p)) F = avg (signer g true x (view s)) fun r =>
    F (r.1, e (put s r.2) (next p (view s).1.1.pk.A (view s).2.1.1 (r.2 : Inside).2.1.1 x r.1))
/-- Coins in a table that fills as it is read, and coins at fixed values. -/
def lazily : Sides g (Tab Place.Ans × Inside) (Tab Place.Ans × Inside × Points) where
  K := withCoins (signer g true)
  K' := withCoins (Strong.sign.fix g).host
  e s p := (s.1, s.2, p)
  view s := s.2
  put s w := (s.1, w)
  view_put _ _ := rfl
  put_view _ := rfl
  onto s := ⟨(s.1, s.2.1), s.2.2, rfl⟩
  coins z s p F := by
    exact ((val_call (withCoins (Strong.sign.fix g).host) (.inr z) (fun r u => F (r, u)) _).symm.trans (val_right _ z _ s.1 (s.2, p))).trans
      ((val_call (withCoins (signer g true)) (.inr z) (fun r (u : _ × Inside) => F (r, u.1, u.2, p)) _).symm.trans (val_right _ z _ s.1 s.2)).symm
  plain x s F := (val_call (withCoins (signer g true)) (.inl x) (fun r u => F (r, u)) _).symm.trans (val_left _ x _ s.1 s.2)
  marked x s p F := ((val_call (withCoins (Strong.sign.fix g).host) (.inl x) (fun r u => F (r, u)) _).symm.trans
    (val_left _ x _ s.1 (s.2, p))).trans ((congrArg (avg · _) (marked_host g x s.2 p)).trans (avg_map ..))
def fixedly (g₀ : (z : Place) → z.Ans) : Sides g Inside (Inside × Points) where
  K := Up.beside g₀ (signer g true)
  K' := Up.beside g₀ (Strong.sign.fix g).host
  e s p := (s, p)
  view s := s
  put _ w := w
  view_put _ _ := rfl
  put_view _ := rfl
  onto s := ⟨s.1, s.2, rfl⟩
  coins _ _ _ _ := (avg_pure ..).trans (Eq.symm (avg_pure ..))
  plain _ _ _ := rfl
  marked x s p _ := (congrArg (avg · _) (marked_host g x s p)).trans (avg_map ..)
variable {g} (X : Sides g σ σ')
theorem signer_ora (z) (s : Inside) : signer g true (.ora z) s = .pure (g z, s) := Up.host_on ..
theorem Sides.reads : Up.Reads g X.K (fun z => below (.ora z)) ∧ Up.Reads g X.K' fun z => below (.ora z) :=
  ⟨fun z s => (lawWith_call ..).trans (Sign.Once.pmf_ext fun F => by rw [X.plain, signer_ora, avg_pure, avg_pure, X.put_view]),
    fun z s => (lawWith_call ..).trans (Sign.Once.pmf_ext fun F => by
      obtain ⟨s, p, rfl⟩ := X.onto s
      rw [X.marked, signer_ora, avg_pure, avg_pure, X.put_view]; rfl)⟩
/-- Weighs the two calls that change the record. -/
def loud : Signer.Call Top Batch → ℕ | .moment _ | .round (.lock ..) => 1 | _ => 0
/-- A program with no such call keeps the record. -/
theorem Sides.quiet {q : Below α} (h : Whole.Costs (Whole.sided loud 0) q 0) (F) : ∀ s p,
    val X.K' F q (X.e s p) = val X.K (fun r w => F r (X.e w p)) q s := by
  induction q with
  | ret a => exact fun s p => (val_ret ..).trans (Eq.symm (val_ret ..))
  | draw d k ih => exact fun s p => (val_draw ..).trans ((avg_on fun b m => ih b (h b m) s p).trans (val_draw ..).symm)
  | ask x k ih =>
    intro s p
    have rest (r) := ih r ((h.2 r).mono (Nat.sub_le ..))
    rw [val_ask, val_ask]
    rcases x with x | z
    · rw [X.marked, X.plain]
      refine congrArg _ (funext fun r => (congrArg (val _ _ _ <| X.e _ ·) ?_).trans (rest ..))
      rcases x with _ | _ | _ | _ | _ | _ <;> first | rfl | exact absurd h.1 (Nat.not_succ_le_zero 0)
    · rw [X.coins]; exact congrArg _ (funext fun r => rest ..)
theorem signer_opens {x : Moment} (own : Vec 6 Fq) {d w v} (s : Inside) (p : Points) (F : _ → Inside → Points → ℝ≥0∞) :
    let o : Sign.Open := ⟨x.τ, x.no, Attempt.position x.τ.2, some x.m, d, w, v, x.uo + own, x.sh, ⟨0, by decide⟩⟩
    (avg (signer g true (.moment o) s) fun r => F r.1 r.2 (next p s.1.1.pk.A s.2.1.1 (r.2 : Inside).2.1.1 (.moment o) r.1)) =
      avg (signer g true (.moment o) s) fun r => F r.1 r.2 (tracked g (.moment x) (some ((r.1.getD (0, none)).1 + own)) s r.2 p) := by
  obtain ⟨k, ⟨u, ⟨⟩⟩, n⟩ := s
  intro o
  have law (G) : avg (signer g true (.moment o) (k, (u, ()), n)) G = _ :=
    (val_left (signer g true) (.moment o) (fun r w => G (r, w.2)) (fun _ => none) _).symm
  rw [law, law]
  by_cases a : ∃ b, Sign.Ready caps o u b
  · obtain ⟨b, a⟩ := a
    erw [signer_moment g true _ a, signer_moment g true _ a]
    refine congrArg _ (funext fun y => congrArg (F _ _) ?_)
    refine Eq.trans ?_ (if_pos (Nat.lt_succ_self _)).symm
    refine congrArg (fun c => { p with point := update p.point x.τ c }) ?_
    simp only [spot, Release.Marks.spotOf, o, Up.Sums.opened, Up.Sums.heldOf, update_self, Option.bind_some, Option.elim, List.headD_cons, Sign.keepOf,
      Sign.armOf, Sign.Open.rounded, Sign.Open.cells, Option.getD_some, add_assoc, add_comm own]
    generalize firstGood _ = j
    cases j <;> rfl
  · have e (G) : val (withCoins (signer g true)) G (below (.moment o)) (fun _ => none, k, (u, ()), n) = G none (fun _ => none, k, (u, ()),
        { n with record := n.record.next (Z := Top) (γ := Batch) u u (.use (.moment o)) }) := by
      refine (val_below ..).trans ((val_map ..).trans ?_)
      rw [Sign.serve_refused _ _ _ _ (not_exists.1 a), val_pure]
    erw [e, e]
    exact congrArg (F _ _) (if_neg (lt_irrefl _)).symm
theorem signer_locks (τ j l' x S H y) (s : Inside) (p : Points) (F : _ → Inside → Points → ℝ≥0∞) :
    (avg (signer g true (.round (.lock τ l' S H)) s) fun r =>
      F r.1 r.2 (next p s.1.1.pk.A s.2.1.1 (r.2 : Inside).2.1.1 (.round (.lock τ l' S H)) r.1)) =
      avg (signer g true (.round (.lock τ l' S H)) s) fun r => F r.1 r.2 (tracked g (.lock τ j l' x) y s r.2 p) := by
  refine avg_on fun r m => congrArg (F _ _) ?_
  have all : Leaves (fun r : Option (Signer.Centres caps) × Inside => (r.1 = none ∧ r.2 = s) ∨ r.1.isSome ∧ ¬ s.2.2.locked τ ∧ r.2.2.2.locked τ)
      (Signer.hosting caps (Sign.signing caps engine) (fun k => Signer.real caps engine (fun z => call (Sum.inl (Sum.inl z))) k.1.D) (·.1.pk)
        (.round (.lock τ l' S H)) s) := by
    simp only [Signer.hosting, Signer.serve, Signer.Last.serve]
    split
    · rename_i H' _ _ _
      by_cases c : ¬ s.2.2.locked τ ∧ H ⊆ H'
      · simp only [if_pos c, Functor.map_map]
        exact leaves_bind (leaves_true _) fun _ _ => Or.inr (And.intro rfl (And.intro c.1 (update_self ..)))
      · rw [if_neg c]; exact Or.inl (And.intro rfl rfl)
    · exact Or.inl (And.intro rfl rfl)
  obtain ⟨r, w⟩ := r
  rw [show signer g true (.round (.lock τ l' S H)) s = fixed g _ from Up.host_on ..] at m
  rcases Wide.Wait.fixed_leaves g all (r, w) m with ⟨rfl, rfl⟩ | ⟨e, c⟩
  · exact (if_neg fun c => c.1 c.2).symm
  · obtain ⟨_, rfl⟩ := Option.isSome_iff_exists.1 e
    exact (if_pos c).symm
variable (E : Evaluator) (T : Table) (n : ℕ)
theorem quiet_serve (x : Call) (h1 : ∀ y, x ≠ .moment y) (h2 : ∀ τ j l y, x ≠ .lock τ j l y) (s) :
    Whole.Costs (Whole.sided loud 0) ((calling E T).serve E T n x s) 0 := by
  obtain ⟨t, h⟩ := s
  have up (z) : Whole.Costs (Whole.sided loud 0) ((calling E T).up z) 0 := costs_call _ le_rfl
  rcases x with z | ⟨pre, nb⟩ | x | ⟨τ, j, x⟩ | ⟨τ, x, keys⟩ | ⟨τ, j, l', x⟩ | i | z <;> simp only [Code.serve]
  · exact costs_map (up _)
  · split_ifs
    swap; · trivial
    exact costs_add (n := 0) (m := 0) (costs_map (costs_call _ le_rfl)) fun _ => costs_add (n := 0) (m := 0) (up _) fun _ =>
      costs_map (Whole.Costs.mono (n := (nb + 1) * (0 + 0)) (costs_each fun _ => costs_add (up _) fun _ => up _) le_rfl)
  · exact absurd rfl (h1 x)
  · repeat' split
    any_goals trivial
    exact costs_map (costs_drawn fun _ => costs_drawn fun _ => trivial)
  · repeat' split
    any_goals trivial
    exact costs_map (costs_drawn fun _ => costs_drawn fun _ => costs_map (costs_call _ le_rfl))
  · exact absurd rfl (h2 _ _ _ _)
  · split_ifs
    exacts [costs_map (costs_drawn fun _ => costs_drawn fun _ => trivial), trivial]
  · split_ifs
    swap; · trivial
    refine costs_map (costs_elim ?_ fun _ => trivial)
    obtain ⟨j, w, _ | _ | _ | _ | _ | _ | _ | _, x⟩ := z <;> cases h.string _ <;> exact ⟨le_rfl, fun _ => trivial⟩
/-- One request for sums, in the layer over the signer with its record. -/
theorem Sides.track (x : Call) {t : Tries Own} (named : ∀ τ h, t.kept τ = some h → h.x.τ = τ) (h : Held) (s p F) :
    val X.K' F ((calling E T).serve E T n x (t, h)) (X.e s p) =
      val X.K (fun r w => F r (X.e w (tracked g x r.1 (X.view s) (X.view w) p))) ((calling E T).serve E T n x (t, h)) s := by
  have one (y G) (tr : _ → Inside → Points) (e : ∀ F : _ → Inside → Points → ℝ≥0∞, (avg (signer g true y (X.view s)) fun r =>
      F r.1 r.2 (next p (X.view s).1.1.pk.A (X.view s).2.1.1 (r.2 : Inside).2.1.1 y r.1)) =
      avg (signer g true y (X.view s)) fun r => F r.1 r.2 (tr r.1 r.2)) :
      val X.K' G (below y) (X.e s p) = val X.K (fun r w => G r (X.e w (tr r (X.view w)))) (below y) s := by
    refine ((val_call ..).trans (X.marked ..)).trans ((e fun r w q => G r (X.e (X.put s w) q)).trans
      (Eq.trans ?_ ((val_call ..).trans (X.plain ..)).symm))
    exact congrArg _ (funext fun r => congrArg (fun v => G r.1 (X.e (X.put s r.2) (tr r.1 v))) (X.view_put s r.2).symm)
  by_cases c : ∃ y, x = .moment y
  · obtain ⟨x, rfl⟩ := c
    by_cases a : ∃ α, Ready E T n x t α
    swap; · rw [no_moment _ (not_exists.1 a), val_pure, val_pure]; rfl
    obtain ⟨α, a⟩ := a
    rw [val_moment (c := calling E T) X.reads.1 _ _ a, val_moment (c := calling E T) X.reads.2 _ _ a]
    simp only [calling, val_bind, val_sample, val_pure]
    refine congrArg _ (funext fun e => congrArg _ (funext fun e' => congrArg _ (funext fun y => congrArg _ (funext fun y' => ?_))))
    refine one (.moment _) _ (fun r w => tracked g (.moment x) (some ((r.getD (0, none)).1 + Common.image T.A (y.1, y'.1))) (X.view s) w p) ?_
    exact signer_opens _ (X.view s) p
  by_cases c' : ∃ τ j l y, x = .lock τ j l y
  · obtain ⟨τ, j, l', x, rfl⟩ := c'
    by_cases a : ∃ h keys, Locks E T t τ j l' x h keys
    swap; · rw [no_lock _ (by simpa using a), val_pure, val_pure]; exact congrArg (F _ <| X.e s ·) (if_neg fun c => c.1 c.2).symm
    obtain ⟨k, keys, a⟩ := a
    obtain rfl := named τ k a.1
    rw [val_lock (c := calling E T) X.reads.1 _ _ a, val_lock (c := calling E T) X.reads.2 _ _ a]
    simp only [calling, val_bind, val_sample, val_pure]
    refine congrArg _ (funext fun e => one (.round (.lock ..)) _ (fun _ w => tracked g (.lock k.x.τ j l' x) none (X.view s) w p) ?_)
    exact signer_locks _ j l' x _ _ none (X.view s) p
  refine (X.quiet (quiet_serve E T n x (fun y e => c ⟨y, e⟩) (fun _ _ _ _ e => c' ⟨_, _, _, _, e⟩) _) F s p).trans ?_
  cases x <;> first | rfl | exact (c ⟨_, rfl⟩).elim | exact (c' ⟨_, _, _, _, rfl⟩).elim
end Graupel.Falls.Sums.Marked
