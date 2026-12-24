import Graupel.Adaptive.Keygen.Proof.Made.CouplesTools
/-! # Keys from the KEM: the real game, with a class for each half that makes a new key -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Made.Coupling
open Classical Finset Function Common Common.Threshold Common.Channels
open Moulin.Engine (Crs)
open Net (Seat Base)
open Rounds (Joint Move)
open RoundsKeyed (joint Naming Book under inner)
open Graupel.Keygen.Links (Mix)
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {T N : ℕ} {J : Joint N} (loads : Table → Prop) {E : Evaluator} {F : Primitives E} (c : Count) {n : ℕ}
  {K₀ : Type} [Fintype K₀] [Inhabited K₀] {κ : Capsule K₀}

variable (n κ N) in
abbrev Read := Keygen.Links.Plant.Call (fun _ : K₀ × Label κ N => Key) fun _ : (Party × Party) × Fin (2 * n + 1) => Key
variable (n κ N) in
abbrev Mid := Prog (RoundsKeyed.Cell N ⊕ Read N n κ) (Two RoundsKeyed.Cell.Ans fun _ => Key)
variable (n κ N) in
abbrev Numbers := Label κ N → Option (Fin (2 * n + 1))
def lift {α : Type} (p : Prog (RoundsKeyed.Cell N) RoundsKeyed.Cell.Ans α) : Mid N n κ α :=
  p.via fun z => call (R := Two RoundsKeyed.Cell.Ans fun _ : Read N n κ => Key) (.inl z)
def readAt (z : Read N n κ) : Mid N n κ Key := call (R := Two RoundsKeyed.Cell.Ans fun _ : Read N n κ => Key) (.inr z)
def number (j : Seat N) (i : Fin n) (p : Seat N) : Fin (2 * n + 1) := ⟨2 * i + if j < p then 1 else 2, by split_ifs <;> omega⟩
def pairing (l : Label κ N) : Party × Party := (min l.1.party l.2.1.party, max l.1.party l.2.1.party)
def flip (l : Label κ N) : Label κ N := (l.2.1, l.1, l.2.2.2, l.2.2.1)
def sorted (l : Label κ N) : Label κ N := if l.1 < l.2.1 then l else flip l
variable (d : Drawn n κ N) (K : RoundsKeyed.Keys (2 * n)) (s : Crs (Base N))
/-- The name for peer p, and the numbers after it. -/
def peer (C : Finset Party) (j : Seat N) (i : Fin n) (p : Seat N) (y : κ.CT) (b : Numbers N n κ) : Mid N n κ (Naming (2 * n) × Numbers N n κ) := do
  let x := d.2 (j, i, p); let l : Label κ N := (j, p, x.1, y); let new := p.party ∉ C ∧ b (sorted l) = none
  let a ← readAt ⟨(κ.decaps (d.1 j).2 y, flip l), none⟩
  let a' ← readAt ⟨(x.2, l), if new then some ⟨(pairing l, number j i p), .subRight a⟩ else none⟩
  pure (.inr (a + a'), if new then update b (sorted l) (some (number j i p)) else b)
def low : (x : Move T (joint J (2 * n)) F ⊕ Side κ N) → RoundsKeyed.Stage T J (2 * n) F →
    Mid N n κ (Two (Move.Ans T _ F) (Side.Ans κ) x × RoundsKeyed.Stage T J (2 * n) F)
  | .inl x, u => lift ((inner T J _ loads F n s x u).via fun z => under J _ K (.inl z))
  | .inr (.inl z), u => (·, u) <$> lift (call (Sum.inr (Sum.inr z)))
  | .inr (.inr z), u => (·, u) <$> readAt ⟨z, none⟩
variable (T J F n κ) in
abbrev Middle := ((Book (N := N) (2 * n) × Holding n N) × Numbers N n κ) × RoundsKeyed.Stage T J (2 * n) F
def handing (C : Finset Party) (j : Seat N) (i : Fin n) (y : Seat N → κ.CT) (l : List (Seat N)) (u : (Seat N → Naming (2 * n)) × Numbers N n κ) :=
  l.foldlM (fun u p => if p = j then pure u else (fun r => (update u.1 p r.1, r.2)) <$> peer d C j i p (y p) u.2) u
def middle : (x : Call T J F n κ) → Middle T J F n κ → Mid N n κ (x.Ans × Middle T J F n κ)
  | .hand j i y, (((b, w), k), u) => if j.party ∈ b.fallen ∨ (w j i).isSome then pure ((), ((b, w), k), u) else
      (fun r => ((), ((b, update w j (update (w j) i (some (spread r.1)))), r.2), u)) <$> handing d b.fallen j i y (List.finRange N) (default, k)
  | x, u => (fun r => (r.1.1, (r.1.2, u.1.2), r.2)) <$> (answer T J F n κ d K.2 x u.1.1).serve (low loads K s) u.2
def midRun (A : Adversary T J F n κ) : Mid N n κ Prop := do
  let r ← (A (s, fun j => (d.1 j).1, fun x => (d.2 x).1)).serve (middle loads d K s) (((.start _, fun _ _ => none), fun _ => none), .start T J _ F)
  lift (closing T J F c K r.1 r.2.2)

/-! ## The real game is this game -/
variable (κ N) in
abbrev Joined := Prog (RoundsKeyed.Cell N ⊕ K₀ × Label κ N) (Two RoundsKeyed.Cell.Ans fun _ => Key)
def forget : (z : RoundsKeyed.Cell N ⊕ Read N n κ) → Joined N κ (Two RoundsKeyed.Cell.Ans (fun _ => Key) z)
  | .inl z => call (Sum.inl z) | .inr z => call (Sum.inr z.x)
def ground : (z : RoundsKeyed.Inner J (2 * n) ⊕ Side κ N) → Joined N κ (Two (RoundsKeyed.Inner.Ans J _) (Side.Ans κ) z)
  | .inl z => (under J _ K (.inl z)).via fun y => call (Sum.inl y)
  | .inr (.inl z) => call (Sum.inl (Sum.inr (Sum.inr z))) | .inr (.inr z) => call (Sum.inr z)
def beside : (x : Move T (joint J (2 * n)) F ⊕ Side κ N) → RoundsKeyed.Stage T J (2 * n) F →
    Prog (RoundsKeyed.Inner J (2 * n) ⊕ Side κ N) (Two (RoundsKeyed.Inner.Ans J _) (Side.Ans κ))
      (Two (Move.Ans T _ F) (Side.Ans κ) x × RoundsKeyed.Stage T J (2 * n) F)
  | .inl x, u => RoundsKeyed.up J _ (inner T J _ loads F n s x u) | .inr z, u => (·, u) <$> call (Sum.inr z)
theorem low_forget (x) (u : RoundsKeyed.Stage T J (2 * n) F) :
    (low (κ := κ) loads K s x u).via forget = (beside loads s x u).via (ground K) := by
  rcases x with x | z | z
  · simp only [low, beside, lift, RoundsKeyed.up, via_via, via_call]; rfl
  · rfl
  · rfl
theorem handing_forget (C j i y) (l : List (Seat N)) (u) (few : l.Nodup) (fresh : ∀ p ∈ l, u.1 p = default) :
    Prod.fst <$> (handing d C j i y l u).via forget = l.foldlM (fun g p => (update g p ·) <$> (if p = j then pure default else do
      let a : Key ← call (R := Two RoundsKeyed.Cell.Ans fun _ => Key) (.inr (κ.decaps (d.1 j).2 (y p), p, j, y p, (d.2 (j, i, p)).1))
      let a' : Key ← call (R := Two RoundsKeyed.Cell.Ans fun _ => Key) (.inr ((d.2 (j, i, p)).2, j, p, (d.2 (j, i, p)).1, y p))
      pure (.inr (a + a')) : Joined N κ (Naming (2 * n)))) u.1 := by
  induction l generalizing u with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨out, few⟩ := List.nodup_cons.1 few
    have next (v : (Seat N → Naming (2 * n)) × Numbers N n κ) (a) (e : v.1 = update u.1 p a) : ∀ q ∈ l, v.1 q = default := fun q m => by
      rw [e, update_of_ne (fun e : q = p => out (e ▸ m))]; exact fresh q (List.mem_cons_of_mem _ m)
    rw [handing, List.foldlM_cons, List.foldlM_cons, via_bind, _root_.map_bind]
    by_cases e : p = j
    · rw [if_pos e, if_pos e, map_pure, pure_bind, show update u.1 p default = u.1 from fresh p List.mem_cons_self ▸ update_eq_self ..]
      exact ih u few fun q m => fresh q (List.mem_cons_of_mem _ m)
    · rw [if_neg e, if_neg e]
      simp only [peer, _root_.map_bind, via_bind, map_pure, via_pure, LawfulMonad.bind_assoc, pure_bind]
      exact bind_congr fun a => bind_congr fun a' => ih (update u.1 p (.inr (a + a')), _) few (next _ _ rfl)
theorem middle_forget (x) (u : Middle T J F n κ) : (fun r => (r.1, r.2.1.1, r.2.2)) <$> (middle loads d K s x u).via forget =
    ((fun r => (r.1.1, r.1.2, r.2)) <$> (answer T J F n κ d K.2 x u.1.1).serve (beside loads s) u.2).via (ground K) := by
  have plain : (fun r => (r.1, r.2.1.1, r.2.2)) <$> ((fun r => (r.1.1, (r.1.2, u.1.2), r.2)) <$>
      (answer T J F n κ d K.2 x u.1.1).serve (low loads K s) u.2 : Mid N n κ (x.Ans × Middle T J F n κ)).via forget =
      ((fun r => (r.1.1, r.1.2, r.2)) <$> (answer T J F n κ d K.2 x u.1.1).serve (beside loads s) u.2).via (ground K) := by
    simp only [via_map, via_serve, low_forget, Functor.map_map]
  obtain ⟨⟨⟨b, w⟩, k⟩, u⟩ := u
  cases x with
  | hand j i y =>
    simp only [middle, answer]
    split_ifs
    · rfl
    have := handing_forget d b.fallen j i y _ (default, k) (List.nodup_finRange N) fun _ _ => rfl
    rw [← each_fold] at this
    rw [bind_pure_comp, serve_map, serve_still (g := fun p : Seat N => if p = j then pure (default : Naming (2 * n)) else do
      let a : Key ← call (R := Two (RoundsKeyed.Inner.Ans J _) (Side.Ans κ)) (.inr (.inr (κ.decaps (d.1 j).2 (y p), p, j, y p, (d.2 (j, i, p)).1)))
      let a' : Key ← call (R := Two (RoundsKeyed.Inner.Ans J _) (Side.Ans κ)) (.inr (.inr ((d.2 (j, i, p)).2, j, p, (d.2 (j, i, p)).1, y p)))
      pure (.inr (a + a'))) fun p => by split_ifs <;> rfl]
    simp only [via_map, Functor.map_map, via_family, via_ite]
    erw [← this, Functor.map_map]
  | _ => exact plain
variable (N) in
abbrev cells := ro (RoundsKeyed.Cell.law (N := N))
variable (N κ) in
abbrev joined := ro (laws (RoundsKeyed.Cell.law (N := N)) fun _ : K₀ × Label κ N => unif Key)
theorem forget_law {α : Type} (p : Mid N n κ α) (t) : (lawWith (joined N κ) (p.via forget) t).map (fun r => (r.1, (Keyed.halves r.2).swap)) =
    lawWith (Keygen.Links.both (cells N) Keygen.Links.Plant.real) p (Keyed.halves t).swap := by
  rw [lawWith_via]
  refine lawWith_abs (fun t => (Keyed.halves t).swap) ?_ p t
  rintro (z | z) t
  · have := congrArg (PMF.map fun r => (r.1, r.2.swap)) (Keyed.ro_left (ν := RoundsKeyed.Cell.law) (ν' := fun _ : K₀ × Label κ N => unif Key) z t)
    simp only [PMF.map_comp] at this
    exact (congrArg (PMF.map _) (lawWith_call ..)).trans this
  · have := congrArg (PMF.map fun r => (r.1, r.2.swap)) (Keyed.ro_right (ν := RoundsKeyed.Cell.law) (ν' := fun _ : K₀ × Label κ N => unif Key) z.x t)
    simp only [PMF.map_comp] at this
    exact (congrArg (PMF.map _) (lawWith_call ..)).trans this
theorem serve_onto {Q Q' α σ τ : Type} {R : Q → Type} {R' : Q' → Type} (f : σ → τ) {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    {h' : (x : Q) → τ → Prog Q' R' (R x × τ)} (e : ∀ x s, (fun r => (r.1, f r.2)) <$> h x s = h' x (f s)) (p : Prog Q R α) (s : σ) :
    (fun r => (r.1, f r.2)) <$> p.serve h s = p.serve h' (f s) := by
  induction p using Prog.induction_do generalizing s with
  | hp a => rfl
  | hs γ l g ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc x g ih => simp only [serve_seq, serve_call, _root_.map_bind, ih, ← e, bind_map_left]
theorem plant_mix {X I Y : Type} [Fintype I] [Fintype Y] [Nonempty Y] {_ : Fintype (I → Y)} {_ : Nonempty (I → Y)} :
    Mix (Keygen.Links.Plant.real (V := fun _ : X => Y) (W := fun _ : I => Y)) (fun _ => none) (unif (I → Y)) Keygen.Links.Plant.planted
      (fun _ => none, fun _ => False) := fun A => by convert Keygen.Links.Plant.run A _ _
theorem planting (p : Mid N n κ Prop) : (mean (lawWith (joined N κ) (p.via forget) fun _ => none) fun r => ind r.1) =
    mean (unif ((Party × Party) × Fin (2 * n + 1) → Key)) fun v =>
      win (Keygen.Links.both (cells N) (Keygen.Links.Plant.planted v)) p (fun _ => none, fun _ => none, fun _ => False) := by
  refine Eq.trans ?_ (Mix.right (cells N) (fun _ => none) plant_mix p)
  have := congrArg (mean · fun r => ind r.1) (forget_law p fun _ => none)
  simp only [mean_map] at this
  exact this
theorem draws_via {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} (g : (x : Q) → Prog Q' R' (R x)) (p : Moulin.Engine.M α) :
    (Moulin.Engine.draws p).via g = Moulin.Engine.draws p := by
  rw [Moulin.Engine.draws, Moulin.Engine.draws, via_via]
  exact congrArg (Prog.via · _) (funext fun z => by cases z <;> rfl)
attribute [local irreducible] Moulin.Engine.crs Moulin.Engine.draws in
theorem forge_eq (A : Adversary T J F n κ) : .ofReal (forge T J loads F c n κ A) = mean (drawn n κ) fun d => mean (unif _) fun K =>
    mean (Moulin.Engine.distM 0 (Moulin.Engine.crs (G := Base N))) fun s => mean (unif ((Party × Party) × Fin (2 * n + 1) → Key)) fun v =>
      win (Keygen.Links.both (cells N) (Keygen.Links.Plant.planted v)) (midRun loads c d K s A) (fun _ => none, fun _ => none, fun _ => False) := by
  rw [forge, Env.ofReal_pr, Env.law_true]
  refine (mean_pure ..).trans ((mean_lawWith_sample_seq ..).trans (mean_congr _ fun d _ => (mean_lawWith_sample_seq ..).trans (mean_congr _ fun K _ => ?_)))
  have body : (RoundsKeyed.played T J (2 * n) loads F c n fun s => Prod.fst <$>
      (A (s, fun j => (d.1 j).1, fun x => (d.2 x).1)).serve (answer T J F n κ d K.2) (.start _, fun _ _ => none)).via (ground K) =
      Moulin.Engine.draws Moulin.Engine.crs >>= fun s => (midRun loads c d K s A).via forget := by
    rw [RoundsKeyed.played, via_bind, draws_via]
    refine bind_congr fun s => Eq.trans (congrArg (fun h => (Prog.serve h _ _ >>= _).via (ground K))
      (show _ = beside loads s from funext₂ fun x u => by cases x <;> rfl)) ?_
    have e := serve_onto (fun u : Middle T J F n κ => (u.1.1, u.2)) (h := fun x u => (middle loads d K s x u).via forget)
      (h' := fun x u => ((fun r => (r.1.1, r.1.2, r.2)) <$> (answer T J F n κ d K.2 x u.1).serve (beside loads s) u.2).via (ground K))
      (middle_forget loads d K s)
      (A (s, fun j => (d.1 j).1, fun x => (d.2 x).1)) (((.start _, fun _ _ => none), fun _ => none), .start T J _ F)
    rw [midRun, via_bind, via_bind, serve_map]
    erw [serve_serve_pair]
    rw [via_map, via_map, via_serve, via_serve]
    erw [← e]
    rw [Functor.map_map, Functor.map_map, bind_map_left]
    refine bind_congr fun r => ?_
    simp only [lift, closing, RoundsKeyed.up, via_via, via_call]
    rfl
  refine Eq.trans ?_ ((congrArg (fun p => mean (lawWith (joined N κ) p fun _ => none) fun r => ind r.1) body).trans
    ((Net.mean_draws ..).trans (mean_congr _ fun s _ => ?_)))
  · exact congrArg (fun g => mean (lawWith (joined N κ) (Prog.via g _) fun _ => none) fun r => ind r.1)
      (funext fun z => by rcases z with z | z | z <;> rfl)
  exact planting _
end Graupel.Adaptive.Keygen.Made.Coupling
