import Refine.GlazeNamed.Proof.Carried.Base
import Common.OracleGames.Proof.WholeTop
/-! # Steps of the game on a table -/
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
open Named (Sn Shelf rowOf)
variable {Y : Setup} {α β : Type}

theorem fix_bind {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (p : Prog Z V α) (f : α → Prog Z V β) :
    fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (f a)).symm
  | draw p k ih => exact (congrArg p.bind (funext ih)).trans (PMF.bind_bind _ _ _).symm
  | ask x k ih => exact ih _
theorem fix_map {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (p : Prog Z V α) (f : α → β) : fixed g (f <$> p) = (fixed g p).map f :=
  fix_bind g p _
theorem feed_still {Q γ : Type} {A : Q → Type} (v : ℕ → γ) (p : Prog Q A α) (h : Common.NoDraw p) (n : ℕ) : feed v p n = p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact h.elim
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun r => ih r (h r))
theorem feed_after {Q γ : Type} {A : Q → Type} (v : ℕ → γ) (p : Prog Q A α) (h : Common.NoDraw p) (f : α → Prog Q A β) (n : ℕ) :
    feed v (p >>= f) n = p >>= fun a => feed v (f a) n := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact h.elim
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun r => ih r (h r))
theorem feed_draw {Q γ : Type} {A : Q → Type} (v : ℕ → γ) (p : PMF γ) (f : γ → Prog Q A β) (n : ℕ) :
    feed v (sample p >>= f) n = feed v (f (v n)) (n + 1) := by
  show feed v (.draw p fun b => f b) n = _
  rw [feed, dif_pos rfl]
theorem feed_map {Q γ : Type} {A : Q → Type} (v : ℕ → γ) (p : Prog Q A α) (f : α → β) (n : ℕ) : feed v (f <$> p) n = f <$> feed v p n := by
  induction p generalizing n with
  | ret a => rfl
  | draw p k ih =>
    show feed v (.draw p fun b => f <$> k b) n = f <$> feed v (.draw p k) n
    rw [feed, feed]; split
    · exact ih _ _
    · exact congrArg (Prog.draw p) (funext fun b => ih b n)
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun r => ih r n)
theorem noDraw_bind {Q : Type} {A : Q → Type} {p : Prog Q A α} {f : α → Prog Q A β} (h : Common.NoDraw p) (hf : ∀ a, Common.NoDraw (f a)) :
    Common.NoDraw (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw p k ih => exact h.elim
  | ask x k ih => exact fun r => ih r (h r)
theorem noDraw_each {Q : Type} {A : Q → Type} : ∀ (n : ℕ) (f : Fin n → Prog Q A α), (∀ j, Common.NoDraw (f j)) → Common.NoDraw (Common.each n f)
  | 0, _, _ => trivial
  | n + 1, f, h => noDraw_bind (h 0) fun _ => noDraw_bind (noDraw_each n _ fun j => h j.succ) fun _ => trivial

theorem via_seq {Q Q' : Type} {A : Q → Type} {A' : Q' → Type} (p : Prog Q A α) (f : α → Prog Q A β) (h : (x : Q) → Prog Q' A' (A x)) :
    (p >>= f).via h = p.via h >>= fun a => (f a).via h := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x k ih => exact (congrArg (h x >>= ·) (funext ih)).trans (bind_assoc ..).symm

/-! ## A move of the front -/
section
variable (g : Y.Tables)
@[simp] theorem below_pure (a : α) (c : Config Y.S) : below g (pure a) c = .pure (a, c) := rfl
theorem below_bind (p : Below Y α) (f : α → Below Y β) (c : Config Y.S) :
    below g (p >>= f) c = (below g p c).bind fun r => below g (f r.1) r.2 := by
  rw [below, Common.serve_seq, fix_bind]; rfl
theorem below_map (p : Below Y α) (f : α → β) (c : Config Y.S) : below g (f <$> p) c = (below g p c).map fun r => (f r.1, r.2) :=
  below_bind g p _ c
theorem ev_bind (i : Party Y.ρ) (p : Streams.Calls₅ (Γ := Y.G) Y.N α) (f : α → Streams.Calls₅ (Γ := Y.G) Y.N β) (z) :
    ev g i (p >>= f) z = (ev g i p z).bind fun r => ev g i (f r.1) r.2 := by
  rw [ev, via_seq, Common.serve_seq, fix_bind]; rfl
theorem ev_map (i : Party Y.ρ) (p : Streams.Calls₅ (Γ := Y.G) Y.N α) (f : α → β) (z) :
    ev g i (f <$> p) z = (ev g i p z).map fun r => (f r.1, r.2) := ev_bind g i p _ z

/-- What a step reads at its seed. -/
def supplied (i : Party Y.ρ) (seed : B32) (K : B32 → ℕ) : Command (types Y.G) ⊕ In₂ Y.G → Streams.Supply (Γ := Y.G) Y.N
  | .inr (.pool1 id _ B) => let x := g (.inl (.inr (.pool seed id i B.blocks B.K)))
    { fixing := Streams.along x.1, seeds := Streams.along x.2.1, salts := Streams.along x.2.2.1, secrets := Streams.along x.2.2.2 }
  | .inr (.pool5 id _) => { secrets _ := g (.inl (.inr (.salt seed id i))) }
  | .inr (.commit id b) => { tape := some (g (.inl (.inr (.commit seed (id, i, b))))) }
  | .inr (.score id b _) => { dithers := Streams.along (g (.inl (.inr (.score seed (id, i, b) (K id))))) }
  | .inr (.prove id b k _) => { start := g (.inl (.inr (.start seed (id, i, b) k))) }
  | _ => {}
theorem ev_supply (i : Party Y.ρ) (seed : B32) (K x) (z) : ev g i (Streams.supply Y.N i seed K x) z = .pure (supplied g i seed K x, z) := by
  rcases x with _ | x
  · rfl
  · cases x <;> rfl
/-- The law of a program over the board, where party i answers with the argument. -/
def ev₂ (i : Party Y.ρ) (u : Streams.Supply (Γ := Y.G) Y.N) (os : Party Y.ρ → Option Opening) (p : Calls₂ Y.G α)
    (k : Glaze.Game.Kept × Option Opening) (z : Ideal Y.G) : PMF ((α × Glaze.Game.Kept × Option Opening) × Ideal Y.G) :=
  ev g i (p.serve (Streams.argue u i os) k) z
/-- The attempts in a block of each pool that the party holds. -/
def widths (s : Y.Inner) (id : B32) : ℕ := (s.1.1.1.2.1.pools id).elim 0 (·.order.K)
/-- The step below the shelf on an input, from the state s. -/
def innerStep (i : Party Y.ρ) (run : ℕ) (x : Command (types Y.G) ⊕ Y.Input) (seed : B32) (s : Y.Inner) (z : Ideal Y.G) :=
  let u := supplied g i seed (widths s) (x.map id (·.1))
  ev₂ g i u (x.elim (fun _ _ => none) (·.2)) (Streams.step₂ u i run (x.map id (·.1)) s.1.1 s.2) (s.1.2, none) z
theorem ev_step (i : Party Y.ρ) (run : ℕ) (x) (seed : B32) (s : Y.Inner) (z) (full : ¬ Empty₃ x) :
    ev g i ((Streams.scheme Y.N).step i run x seed s) z = (innerStep g i run x seed s z).map fun r =>
      ((((r.1.1.1.1, r.1.2.2), []), (r.1.1.1.2, r.1.2.1), r.1.1.2), r.2) := by
  show ev g i (if Empty₃ x then _ else _) z = _
  rw [if_neg full, ev_bind, ev_supply, PMF.pure_bind, ev_map]; rfl
theorem ev_empty (i : Party Y.ρ) (run : ℕ) (x) (seed : B32) (s : Y.Inner) (z) (none' : Empty₃ x) :
    ev g i ((Streams.scheme Y.N).step i run x seed s) z = .pure ((((.inner .refused, none), []), s), z) := by
  show ev g i (if Empty₃ x then _ else _) z = _
  rw [if_pos none']; rfl
/-- The law of a step with its shelf. -/
def wrappedStep (i : Party Y.ρ) (run : ℕ) (x : Command (types Y.G) ⊕ Y.S.In) (seed : B32) (s : Y.S.State) (z : Ideal Y.G) :=
  fixed g ((Y.S.step i run x seed s).serve (Y.S.link (· ∈ Y.C) i) z)
theorem below_wrapped (c : Config Y.S) (hc : ∀ i, c.log.Corrupt i ↔ i ∈ Y.C) (i : Party Y.ρ) (hi : i ∉ Y.C) (run : ℕ) (x)
    (ok : Y.model.allows c.log i run x) (new : x.isLeft → ∀ t, ¬ c.log.Started i run t) :
    below g (stepAt i run x) c = (Common.unif B32).bind fun seed => (wrappedStep g i run x seed (c.state i) c.shared).map fun r =>
      (some r.1.1.1, (⟨c.log.add (.step i run x r.1.1.1 r.1.1.2), @update _ _ (fun _ _ => propDecidable _) c.state i r.1.2, r.2⟩ : Config Y.S)) := by
  have bad : c.log.Corrupt = (· ∈ Y.C) := funext fun j => propext (hc j)
  rw [stepAt, below_map, below, Common.serve_call, Common.Threshold.Model.answer, if_pos ⟨fun h => hi ((hc i).1 h), ok, new⟩, fix_bind,
    PMF.map_bind]
  refine (congrArg (PMF.bind · _) (PMF.bind_pure _)).trans (congrArg _ (funext fun seed => ?_))
  rw [fix_bind, bad, PMF.map_bind]
  refine congrArg _ (funext fun r => ?_)
  show PMF.map _ (PMF.pure _) = PMF.pure _
  rw [PMF.pure_map]; rfl
abbrev Setup.Above (Y : Setup) := Prog (Y.Point ⊕ Ask₃ Y.G) (Two (Streams.Hashes₈ Y.N) fun x : Ask₃ Y.G => x.1.Ans)
/-- A public program, and a step below the shelf, as the step with the shelf runs them. -/
def publicOf {β : Type} (p : Named.Public₇ β) : Y.Above β := p.via fun
  | .inl y => call (R := Two (Streams.Hashes₈ Y.N) fun x : Ask₃ Y.G => x.1.Ans) (.inl (.inl (.inl (.inl y))))
  | .inr z => call (R := Two (Streams.Hashes₈ Y.N) fun x : Ask₃ Y.G => x.1.Ans) (.inl (.inr z))
def innerOf (i : Party Y.ρ) (run : ℕ) (seed : B32) (s : Y.Inner) (y : Command (types Y.G) ⊕ Y.Input) : Y.Above ((Said₂ Y.G × Option Opening) × Y.Inner) :=
  (fun r => (r.1.1, r.2)) <$> ((Streams.scheme Y.N).step i run y seed s).via bared
theorem step_eq (i run x seed) (s : Y.S.State) : Y.S.step i run x seed s =
    (fun r => ((r.1, []), r.2)) <$> Named.wrapped s.1.1.1.1.1.1 publicOf (innerOf i run seed s.1) s.1 s.2 x := by
  refine congrArg (fun f => (fun r => ((r.1, []), r.2)) <$> Named.wrapped s.1.1.1.1.1.1 publicOf f s.1 s.2 x) (funext fun y => ?_)
  refine congrArg (fun h => (fun r => (r.1.1, r.2)) <$> Prog.via h ((Streams.scheme Y.N).step i run y seed s.1)) (funext fun z => ?_)
  rcases z with _ | ⟨z, _⟩
  · rfl
  · cases z <;> rfl
def atop (i : Party Y.ρ) (p : Y.Above α) (z : Ideal Y.G) : PMF (α × Ideal Y.G) := fixed g (p.serve (Y.S.link (· ∈ Y.C) i) z)
theorem atop_pure (i) (a : α) (z) : atop g i (pure a) z = .pure (a, z) := rfl
theorem atop_bind (i) (p : Y.Above α) (f : α → Y.Above β) (z) : atop g i (p >>= f) z = (atop g i p z).bind fun r => atop g i (f r.1) r.2 := by
  rw [atop, Common.serve_seq, fix_bind]; rfl
theorem atop_map (i) (p : Y.Above α) (f : α → β) (z) : atop g i (f <$> p) z = (atop g i p z).map fun r => (f r.1, r.2) := atop_bind g i p _ z
theorem atop_inner (i run seed s y z) : atop g i (innerOf i run seed s y) z =
    (ev g i ((Streams.scheme Y.N).step i run y seed s) z).map fun r => ((r.1.1.1, r.1.2), r.2) := atop_map ..
/-- A public program asks nothing of the coins. -/
theorem atop_public (i : Party Y.ρ) (p : Named.Public₇ α) (z : Ideal Y.G) : atop g i (publicOf p) z = (fixed (publicly g) p).map (·, z) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, z) a).symm
  | draw p k ih => exact (congrArg p.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask x k ih => cases x <;> exact ih _
theorem wrapped_eq (i run x seed) (s : Y.S.State) (z) : wrappedStep g i run x seed s z =
    (atop g i (Named.wrapped s.1.1.1.1.1.1 publicOf (innerOf i run seed s.1) s.1 s.2 x) z).map fun r => (((r.1.1, []), r.1.2), r.2) := by
  rw [wrappedStep, step_eq]; exact atop_map ..
theorem wrapped_sign (i run t seed) (s : Y.S.State) (z) : wrappedStep g i run (.inl t) seed s z =
    (innerStep g i run (.inl t) seed s.1 z).map fun r => (((.inner (r.1.1.1.1, r.1.2.2), []), ((r.1.1.1.2, r.1.2.1), r.1.1.2), s.2), r.2) := by
  rw [wrapped_eq, Named.wrapped, atop_map, atop_inner, ev_step g i run (.inl t) seed s.1 z nofun, PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl
theorem wrapped_other {x : Y.S.In} (hx : ¬ (x matches .install ..)) (a) (f : Command (types Y.G) ⊕ Y.Input → Y.Above ((Said₂ Y.G × Option Opening) × Y.Inner))
    (s : Y.Inner) (sh : Shelf) : Named.wrapped a publicOf f s sh (.inr x) =
      (sh.inward x).elim (pure (Named.Said₇.inner (.inner .refused, none), s, sh)) fun y =>
        f (.inr y) >>= fun r => (fun z => (Named.Said₇.inner z.1, r.2, z.2)) <$> publicOf (sh.outward x r.1) := by
  cases x <;> first | exact (hx rfl).elim | rfl
theorem wrapped_refused (i run seed) {x : Y.S.In} (s : Y.S.State) (z) (hx : ¬ (x matches .install ..)) (h : s.2.inward x = none) :
    wrappedStep g i run (.inr x) seed s z = .pure (((.inner (.inner .refused, none), []), s), z) := by
  rw [wrapped_eq, wrapped_other hx, h, Option.elim_none, atop_pure, PMF.pure_map]
theorem wrapped_inner (i run seed) {x : Y.S.In} {y} (s : Y.S.State) (z) (h : s.2.inward x = some y) :
    wrappedStep g i run (.inr x) seed s z = (ev g i ((Streams.scheme Y.N).step i run (.inr y) seed s.1) z).bind fun r =>
      (fixed (publicly g) (s.2.outward x r.1.1.1)).map fun w => (((.inner w.1, []), r.1.2, w.2), r.2) := by
  rw [wrapped_eq, wrapped_other (by rintro e; cases x <;> first | cases h | cases e), h, Option.elim_some, atop_bind, atop_inner, PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun r => ?_)
  show PMF.map _ (atop g i (_ <$> _) _) = _
  rw [atop_map, atop_public, PMF.map_comp, PMF.map_comp]; rfl
/-- A step that passes the caps and reaches the layer below the shelf: its reply and the next configuration. -/
theorem below_step (c : Config Y.S) (hc : ∀ i, c.log.Corrupt i ↔ i ∈ Y.C) (i : Party Y.ρ) (hi : i ∉ Y.C) (run : ℕ) {x : Y.S.In} {y}
    (ok : Y.model.allows c.log i run (.inr x)) (h : (c.state i).2.inward x = some y) (full : ¬ Empty₃ (Γ := Y.G) (.inr y)) :
    below g (stepAt i run (.inr x)) c = (Common.unif B32).bind fun seed => (innerStep g i run (.inr y) seed (c.state i).1 c.shared).bind fun r =>
      (fixed (publicly g) ((c.state i).2.outward x (r.1.1.1.1, r.1.2.2))).map fun w =>
        (some (.inner w.1), stepped c i run (.inr x) (.inner w.1) (((r.1.1.1.2, r.1.2.1), r.1.1.2), w.2) r.2) := by
  rw [below_wrapped g c hc i hi run _ ok nofun]
  refine congrArg _ (funext fun seed => ?_)
  rw [wrapped_inner g i run seed _ _ h, ev_step g i run _ seed _ _ full, PMF.bind_map, PMF.map_bind]
  exact congrArg _ (funext fun r => PMF.map_comp ..)
theorem below_sign (c : Config Y.S) (hc : ∀ i, c.log.Corrupt i ↔ i ∈ Y.C) (i : Party Y.ρ) (hi : i ∉ Y.C) (run : ℕ) (x)
    (new : ∀ t, ¬ c.log.Started i run t) :
    below g (stepAt i run (.inl x)) c = (Common.unif B32).bind fun seed => (innerStep g i run (.inl x) seed (c.state i).1 c.shared).map fun r =>
      (some (.inner (r.1.1.1.1, r.1.2.2)),
        stepped c i run (.inl x) (.inner (r.1.1.1.1, r.1.2.2)) (((r.1.1.1.2, r.1.2.1), r.1.1.2), (c.state i).2) r.2) := by
  rw [below_wrapped g c hc i hi run (.inl x) trivial fun _ => new]
  exact congrArg _ (funext fun seed => by rw [wrapped_sign, PMF.map_comp]; rfl)
/-- A request that the shelf refuses, or that names no block. -/
theorem below_refused (c : Config Y.S) (hc : ∀ i, c.log.Corrupt i ↔ i ∈ Y.C) (i : Party Y.ρ) (hi : i ∉ Y.C) (run : ℕ) {id S b sn}
    (ok : Y.model.allows c.log i run (.inr (.request id S b sn))) (h : (c.state i).2.order S b sn = none ∨ b = 0) :
    below g (stepAt i run (.inr (.request id S b sn))) c = .pure (some (.inner (.inner .refused, none)),
      stepped c i run (.inr (.request id S b sn)) (.inner (.inner .refused, none)) (c.state i) c.shared) := by
  rw [below_wrapped g c hc i hi run _ ok nofun]
  refine (congrArg _ (funext fun seed => ?_)).trans (PMF.bind_const _ _)
  rcases e : (c.state i).2.order S b sn with _ | B
  · rw [wrapped_refused g i run seed (x := .request id S b sn) (c.state i) _ Bool.false_ne_true (by simp only [Shelf.inward, e]; rfl), PMF.pure_map]; rfl
  · obtain rfl := h.resolve_left (by rw [e]; nofun)
    have hb : B.blocks = 0 := by
      simp only [Shelf.order, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
      obtain ⟨_, -, _, -, rfl⟩ := e; rfl
    rw [wrapped_inner g i run seed (x := .request id S 0 sn) (y := (.pool1 id S B, fun _ => none)) (c.state i) _ (by simp only [Shelf.inward, e]; rfl),
      ev_empty g i run (.inr (.pool1 id S B, fun _ => none)) seed _ _ (by obtain ⟨_, _, _, _⟩ := B; cases hb; rfl),
      PMF.pure_bind, PMF.map_comp]
    cases sn <;> exact PMF.pure_map _ _
theorem below_away (c : Config Y.S) (i : Party Y.ρ) (run : ℕ) (x) (no : ¬ Y.model.allows c.log i run x) :
    below g (stepAt i run x) c = .pure (none, c) := by
  rw [stepAt, below_map, below, Common.serve_call, Common.Threshold.Model.answer, if_neg fun h => no h.2.1]
  exact PMF.pure_map _ _
theorem allows_request (w : Log Y.S) (i run id S b sn) : Y.model.allows w i run (.inr (.request id S b sn)) ↔
    ∑ p ∈ insert (id, b, rowOf (Γ := Y.G) S sn, sn) (joinsOf w).toFinset, p.2.1 * p.2.2.1.elim 0 (fun r => (Y.Δ.row r).K) ≤ Y.n.Qa ∧
      (joinsOf w).length < Y.Qr := by
  simp only [Setup.model, Streams.model₈, Named.model₇, Named.requests, Streams.relog, List.filterMap_map]
  rw [joinsOf, List.filterMap_congr]
  rintro (⟨_, _, _ | x, _, _⟩ | _) _
  · rfl
  · cases x <;> rfl
  · rfl
theorem allows_answer (w : Log Y.S) (i run id b r os) : Y.model.allows w i run (.inr (.other (.answer id b r, os))) ↔
    (insert (id, b) (answersOf w).toFinset).card ≤ Y.n.Qs := by
  simp only [Setup.model, Streams.model₈, Named.model₇, Named.answers, Streams.relog, List.filterMap_map]
  rw [answersOf, List.filterMap_congr]
  rintro (⟨_, _, _ | _ | _ | ⟨x, _⟩, y, _⟩ | _) - <;> try rfl
  cases x <;> try rfl
  rcases y with _ | ⟨y, _⟩ <;> try rfl
  cases y <;> try rfl
  rename_i y; cases y <;> rfl
theorem allows_other (w : Log Y.S) (i run) (x : Y.Input) (h : ¬ (x.1 matches .answer ..)) : Y.model.allows w i run (.inr (.other x)) := by
  obtain ⟨x, _⟩ := x
  cases x <;> first | trivial | exact (h rfl).elim

/-! ## Programs over the board -/
variable (i : Party Y.ρ) (u : Streams.Supply (Γ := Y.G) Y.N) (os : Party Y.ρ → Option Opening)
@[simp] theorem ev₂_pure (a : α) (k z) : ev₂ g i u os (pure a) k z = .pure ((a, k), z) := rfl
theorem ev₂_bind (p : Calls₂ Y.G α) (f : α → Calls₂ Y.G β) (k z) :
    ev₂ g i u os (p >>= f) k z = (ev₂ g i u os p k z).bind fun r => ev₂ g i u os (f r.1.1) r.1.2 r.2 := by
  rw [ev₂, Common.serve_seq, ev_bind]; rfl
theorem ev₂_map (p : Calls₂ Y.G α) (f : α → β) (k z) :
    ev₂ g i u os (f <$> p) k z = (ev₂ g i u os p k z).map fun r => ((f r.1.1, r.1.2), r.2) := ev₂_bind g i u os p _ k z
theorem ev₂_sample (p : PMF α) (k z) : ev₂ g i u os (sample p) k z = p.map fun a => ((a, k), z) := rfl
theorem ev₂_hash (x : Bytes) (k z) : ev₂ g i u os (call (R := Two (Hashes₂ Y.G) Ask₂.Ans) (.inl (.inl x))) k z =
    .pure ((g (.inl (.inl (.inl x))), k), z) := rfl
theorem ev₂_ora (x : Ora Y.G) (k z) : ev₂ g i u os (call (R := Two (Hashes₂ Y.G) Ask₂.Ans) (.inl (.inr (.inl x)))) k z =
    .pure ((g (.inl (.inl (.inr (.inl (.inl x))))), k), z) := rfl
theorem ev₂_ora₂ (x : Ora₂ Y.G) (k z) : ev₂ g i u os (ora₂ x) k z = .pure ((g (.inl (.inl (.inr (.inl (.inr x))))), k), z) := rfl
theorem ev₂_accept (r : Root Y.G) (k z) : ev₂ g i u os (ask₂ (.accept r)) k z = .pure (((), k), z) := rfl
theorem ev₂_each (k z) : ∀ (n : ℕ) (p : Fin n → Calls₂ Y.G α) (v : Fin n → α), (∀ j, ev₂ g i u os (p j) k z = .pure ((v j, k), z)) →
    ev₂ g i u os (Common.each n p) k z = .pure ((v, k), z)
  | 0, _, _, _ => congrArg (fun u => PMF.pure ((u, k), z)) (Subsingleton.elim _ _)
  | n + 1, p, v, h => by
    rw [Common.each_succ, ev₂_bind, h 0, PMF.pure_bind, ev₂_bind, ev₂_each k z n _ (fun j => v j.succ) fun j => h j.succ, PMF.pure_bind]
    exact congrArg (fun u => PMF.pure ((u, k), z)) (Fin.cons_self_tail v)
theorem ev₂_members (S : Finset (Party Y.ρ)) (d : α) (p : Party Y.ρ → Calls₂ Y.G α) (v : Party Y.ρ → α) (k z)
    (h : ∀ j ∈ S, ev₂ g i u os (p j) k z = .pure ((v j, k), z)) :
    ev₂ g i u os (forMembers (Γ := Y.G) S d p) k z = .pure ((fun j => if j ∈ S then v j else d, k), z) :=
  ev₂_each g i u os k z _ _ _ fun j => by
    by_cases c : j ∈ S
    · simp only [if_pos c]; exact h j c
    · simp only [if_neg c]; rfl

/-! ## Steps over the check -/
/-- A step of control, with its operations on the supply u and its calls of the check answered by the pool's round. -/
def inner₅ (run : ℕ) (sent : Party Y.ρ → Option Glaze.Game.Four) (y : Command (types Y.G) ⊕ In Y.G) (s : State₂ Y.G)
    (t : Y.Store) :
    Calls₂ Y.G ((Said Y.G × State₂ Y.G) × Y.Store) :=
  (fun r => ((r.1.1.1, (s.1.1, r.1.1.2, r.1.2.1.1), r.2), r.1.2.1.2)) <$>
    ((control s.1.1 i run y s.1.2.1).serve (Streams.operate u s.1.1 i) ((s.1.2.2, t), 0)).serve
      (fun z p => feed u.secrets (adapt i s.1.2.2.pair sent z p) 0) s.2
/-- The law of a program over the check, at the rounds p. -/
def ev₁ (pair : Party Y.ρ → B32) (sent : Party Y.ρ → Option Glaze.Game.Four) (x : Glaze.Game.Calls Y.G α)
    (p : Glaze.Game.Rounds Y.G) (k : Glaze.Game.Kept × Option Opening) (z : Ideal Y.G) :=
  ev₂ g i u os (x.serve (fun z p => feed u.secrets (adapt i pair sent z p) 0) p) k z
section
variable (pair : Party Y.ρ → B32) (sent : Party Y.ρ → Option Glaze.Game.Four) (p : Glaze.Game.Rounds Y.G)
  (k : Glaze.Game.Kept × Option Opening) (z : Ideal Y.G)
@[simp] theorem ev₁_pure (a : α) : ev₁ g i u os pair sent (pure a) p k z = .pure (((a, p), k), z) := rfl
theorem ev₁_bind (x : Glaze.Game.Calls Y.G α) (f : α → Glaze.Game.Calls Y.G β) : ev₁ g i u os pair sent (x >>= f) p k z =
    (ev₁ g i u os pair sent x p k z).bind fun r => ev₁ g i u os pair sent (f r.1.1.1) r.1.1.2 r.1.2 r.2 := by
  rw [ev₁, Common.serve_seq, ev₂_bind]; rfl
theorem ev₁_map (x : Glaze.Game.Calls Y.G α) (f : α → β) : ev₁ g i u os pair sent (f <$> x) p k z =
    (ev₁ g i u os pair sent x p k z).map fun r => (((f r.1.1.1, r.1.1.2), r.1.2), r.2) := ev₁_bind g i u os pair sent p k z x _
theorem ev₁_sample (x : PMF α) : ev₁ g i u os pair sent (sample x) p k z = x.map fun a => (((a, p), k), z) := rfl
theorem ev₁_hash (x : Bytes) : ev₁ g i u os pair sent (call (R := Two (Hashes Y.G) Glaze.Game.Ask.Ans) (.inl (.inl x))) p k z =
    .pure (((g (.inl (.inl (.inl x))), p), k), z) := rfl
theorem ev₁_ora (x : Ora Y.G) : ev₁ g i u os pair sent (ora x) p k z = .pure (((g (.inl (.inl (.inr (.inl (.inl x))))), p), k), z) := rfl
theorem ev₁_ask (x : Glaze.Game.Ask Y.G) : ev₁ g i u os pair sent (ask x) p k z =
    ev₂ g i u os (feed u.secrets (adapt i pair sent (.inr x) p) 0) k z := by rw [ev₁, ask, Common.serve_call]
theorem ev₁_each : ∀ (n : ℕ) (x : Fin n → Glaze.Game.Calls Y.G α) (v : Fin n → α),
    (∀ j, ev₁ g i u os pair sent (x j) p k z = .pure (((v j, p), k), z)) → ev₁ g i u os pair sent (Common.each n x) p k z = .pure (((v, p), k), z)
  | 0, _, _, _ => congrArg (fun u => PMF.pure (((u, p), k), z)) (Subsingleton.elim _ _)
  | n + 1, x, v, h => by
    rw [Common.each_succ, ev₁_bind, h 0, PMF.pure_bind, ev₁_bind, ev₁_each n _ (fun j => v j.succ) fun j => h j.succ, PMF.pure_bind]
    exact congrArg (fun u => PMF.pure (((u, p), k), z)) (Fin.cons_self_tail v)
/-- The law of a program of operations, at the secrets w. -/
def ev₀ (pk : Public) (x : Code Y.G α) (w : (Vault Y.G × Y.Store) × ℕ)
    (p : Glaze.Game.Rounds Y.G) (k : Glaze.Game.Kept × Option Opening) (z : Ideal Y.G) :=
  ev₁ g i u os pair sent (x.serve (Streams.operate u pk i) w) p k z
variable (pk : Public) (w : (Vault Y.G × Y.Store) × ℕ)
@[simp] theorem ev₀_pure (a : α) : ev₀ g i u os pair sent pk (pure a) w p k z = .pure ((((a, w), p), k), z) := rfl
theorem ev₀_bind (x : Code Y.G α) (f : α → Code Y.G β) : ev₀ g i u os pair sent pk (x >>= f) w p k z =
    (ev₀ g i u os pair sent pk x w p k z).bind fun r => ev₀ g i u os pair sent pk (f r.1.1.1.1) r.1.1.1.2 r.1.1.2 r.1.2 r.2 := by
  rw [ev₀, Common.serve_seq, ev₁_bind]; rfl
theorem ev₀_map (x : Code Y.G α) (f : α → β) : ev₀ g i u os pair sent pk (f <$> x) w p k z =
    (ev₀ g i u os pair sent pk x w p k z).map fun r => ((((f r.1.1.1.1, r.1.1.1.2), r.1.1.2), r.1.2), r.2) :=
  ev₀_bind g i u os pair sent p k z pk w x _
theorem ev₀_op (x : Op Y.G) : ev₀ g i u os pair sent pk (op x) w p k z = ev₁ g i u os pair sent (Streams.operate u pk i x w) p k z := by
  rw [ev₀, op, Common.serve_call]
theorem ev₀_hash (x : Bytes) : ev₀ g i u os pair sent pk (op (.hash x)) w p k z = .pure ((((g (.inl (.inl (.inl x))), w), p), k), z) := rfl
theorem ev₀_ora (x : Ora Y.G) : ev₀ g i u os pair sent pk (op (.ora x)) w p k z =
    .pure ((((g (.inl (.inl (.inr (.inl (.inl x))))), w), p), k), z) := rfl
theorem ev₀_each : ∀ (n : ℕ) (x : Fin n → Code Y.G α) (v : Fin n → α),
    (∀ j, ev₀ g i u os pair sent pk (x j) w p k z = .pure ((((v j, w), p), k), z)) →
    ev₀ g i u os pair sent pk (Common.each n x) w p k z = .pure ((((v, w), p), k), z)
  | 0, _, _, _ => congrArg (fun u => PMF.pure ((((u, w), p), k), z)) (Subsingleton.elim _ _)
  | n + 1, x, v, h => by
    rw [Common.each_succ, ev₀_bind, h 0, PMF.pure_bind, ev₀_bind, ev₀_each n _ (fun j => v j.succ) fun j => h j.succ, PMF.pure_bind]
    exact congrArg (fun u => PMF.pure ((((u, w), p), k), z)) (Fin.cons_self_tail v)
theorem ev₂_inner (run : ℕ) (y) (s : State₂ Y.G) (t) : ev₂ g i u os (inner₅ i u run sent y s t) k z =
    (ev₀ g i u os s.1.2.2.pair sent s.1.1 (control s.1.1 i run y s.1.2.1) ((s.1.2.2, t), 0) s.2 k z).map fun r =>
      ((((r.1.1.1.1.1, (s.1.1, r.1.1.1.1.2, r.1.1.1.2.1.1), r.1.1.2), r.1.1.1.2.1.2), r.1.2), r.2) := ev₂_map ..
end
variable (run : ℕ) (s : State₂ Y.G) (t : Y.Store)
theorem step₂_plain (x : Command (types Y.G) ⊕ In₂ Y.G) (y) (h : outer i x s = (fun r => (Said₂.inner r.1, r.2)) <$>
      call (R := Steps.Ans Y.G) (.inr (fun _ => none, y, s))) :
    Streams.step₂ u i run x s t = (fun r => ((.inner r.1.1, r.1.2), r.2)) <$> inner₅ i u run (fun _ => none) y s t := by
  rw [Streams.step₂, h]; rfl
theorem step₂_sign (x) : Streams.step₂ u i run (.inl x) s t = (fun r => ((.inner r.1.1, r.1.2), r.2)) <$> inner₅ i u run (fun _ => none) (.inl x) s t :=
  step₂_plain i u run s t _ _ rfl
theorem step₂_commit (id b) : Streams.step₂ u i run (.inr (.commit id b)) s t =
    (fun r => ((.inner r.1.1, r.1.2), r.2)) <$> inner₅ i u run (fun _ => none) (.inr (.commit id b)) s t := step₂_plain i u run s t _ _ rfl
theorem step₂_reveal (id b x y) : Streams.step₂ u i run (.inr (.reveal id b x y)) s t =
    (fun r => ((.inner r.1.1, r.1.2), r.2)) <$> inner₅ i u run (fun _ => none) (.inr (.reveal id b x y)) s t := step₂_plain i u run s t _ _ rfl
theorem step₂_score (id b x) : Streams.step₂ u i run (.inr (.score id b x)) s t =
    (fun r => ((.inner r.1.1, r.1.2), r.2)) <$> inner₅ i u run (fun _ => none) (.inr (.score id b x)) s t := step₂_plain i u run s t _ _ rfl
theorem step₂_pool1 (id S B) : Streams.step₂ u i run (.inr (.pool1 id S B)) s t =
    (fun r => ((if r.1.1 = .done then .line ((r.1.2.2 id).elim 0 (·.own)) else .inner .refused, r.1.2), r.2)) <$>
      inner₅ i u run (fun _ => none) (.inr (.join id S B)) s t := rfl
theorem step₂_prove (id b k x) : Streams.step₂ u i run (.inr (.prove id b k x)) s t =
    (fun r => ((if r.1.1 = .refused then .inner .refused else
      .proved r.1.1 ((s.2 id).elim 0 fun p => (p.coins (p.order.number b k)).link p.lam), r.1.2), r.2)) <$>
      inner₅ i u run (fun _ => none) (.inr (.prove id b k x)) s t := rfl
theorem step₂_answer (id b x) : Streams.step₂ u i run (.inr (.answer id b x)) s t =
    (fun r => ((.inner r.1.1, r.1.2), r.2)) <$> inner₅ i u run (received i s id b x) (.inr (.answer id b)) s t := rfl
end

end Refine.Glaze.Play
