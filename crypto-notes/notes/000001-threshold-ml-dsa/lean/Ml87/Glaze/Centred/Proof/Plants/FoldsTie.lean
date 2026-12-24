import Ml87.Glaze.Centred.Proof.Plants.FoldsSafe
-- A copy of `Glaze.Centred.Proof.Plants.FoldsTie` at the constants of ML-DSA-87.
/-! # What ties the last level to the simulator -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Folding
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α β : Type} {test : ℕ → Pair → Prop} {C : Finset (Party Γ.ρ)} {U : PieceSet Γ.ρ} {n : Numbers} {Qr : ℕ}
  {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32} {X : Fin R → Full Γ} {m : Mach π D R} {b b' : Safe π Γ R₀} {g : Lab Γ π R} {i : Party Γ.ρ} {run : ℕ} {s : Kept π Γ.ρ}

/-! ## The calls below the machine -/
variable (test C n Qr X) in
/-- The game with `R` deals as a host. -/
def game (x : Offer D R) (o : Outer D R) : PMF (x.Reply × Outer D R) := outside test C n Qr X (.inl x) o
variable (D test C n Qr z u X) in
abbrev Below (p : Code π D R α) (b : Safe π Γ R₀) (p' : OnOffer D R β) := Le (game test C n Qr X) (under test C n Qr 0 z u X) Prod.mk p b p'
theorem safe_le {y : Chan π Γ} {p' : OnOffer D R β} {L} (l : b.1.Open C R₀ y → Le (game test C n Qr X) lowHost Prod.mk (code C 0 z u y b.1) b.2 p' fun r T' c => L r.1 (r.2, T') c)
    (e : step C 0 z u y b = (lawWith (ro Low.law) (code C 0 z u y b.1) b.2).map fun r => (r.1.1, r.1.2, r.2)) : Below D test C n Qr z u X (safe y) b p' L := fun o G G' le => by
  rw [safe, val_call]
  simp only [world]
  split
  · next op =>
    rw [e, mean_map, mean_map]
    exact (val_low _ early₁ (fun r => G (r.1.1, (r.1.2, r.2.1), r.2.2)) _ o).ge.trans (l op o _ G' fun a T' c o' x => le _ _ _ _ x)
  · simp [early₁, ind]
theorem peek_le : Below D test C n Qr z u X (safe .peek) b (pure ()) fun a b' _ => a = shown b.2 ∧ b = b' := fun o G G' le => by
  rw [safe, val_call, mean_lawWith_pure]
  simp only [world, Notes.Open, if_true, step, PMF.pure_map, mean_pure]
  exact le _ _ _ _ ⟨rfl, rfl⟩
theorem put_le {k w} : Below D test C n Qr z u X (safe (.put k w)) b (pure ()) fun _ b' _ => b' = (b.1, written w b.2) := fun o G G' le => by
  rw [safe, val_call, mean_lawWith_pure]
  simp only [world]
  split
  · simp only [step, PMF.pure_map, mean_pure]; exact le _ _ _ _ rfl
  · simp [early₁, ind]
theorem stop_le {p' : OnOffer D R β} {L} : Below D test C n Qr z u X (stop false : Code π D R α) b p' L := .zero fun o G => by
  rw [stop, val_map, val_call]; simp [world, early₁, ind]
theorem stopIf_le {P : Prop} : Below D test C n Qr z u X (stopIf P false) b (pure ()) fun _ b' _ => ¬ P ∧ b = b' := by
  unfold stopIf; split
  exacts [stop_le, .pure ⟨‹_›, rfl⟩]
theorem offer_le (x : Offer D R) : Below D test C n Qr z u X (offer x) b (call x) fun a b' c => a = c ∧ b = b' := fun o G G' le => by
  rw [offer, val_call, lawWith_call]
  simp only [world, mean_map]
  exact mean_mono _ fun r _ => le _ _ _ _ ⟨rfl, rfl⟩
theorem pub_le {g₀ T₀} (y : Ora₅ π Γ.ρ) (a : Alike g₀ T₀ b.2 g) : Below D test C n Qr z u X (pub y) b (g.read y)
    fun v b' r => v = r.1 ∧ (b'.1 = b.1 ∧ Alike g₀ T₀ b'.2 r.2) ∧ b'.2 (.pub y) = some v := by
  refine safe_le (y := .pub y) (fun _ => ?_) rfl
  exact .mapL ((read_le y a).mono fun _ _ _ x => ⟨x.1, ⟨rfl, x.2.1⟩, x.2.2⟩)
theorem repub {y : Ora₅ π Γ.ρ} {v} (t : b.2 (.pub y) = some v) : Below D test C n Qr z u X (pub y) b (pure ()) fun a b' _ => a = v ∧ b = b' := by
  refine safe_le (y := .pub y) (fun _ => ?_) rfl
  exact .mapL ((reread t).mono fun _ _ _ x => ⟨x.1, by rw [x.2]⟩)
theorem root_le {g₀ T₀ cm sid seeds roots} (G) (h : Rooted b.1 b.2 i cm sid seeds roots) (a : Alike g₀ T₀ b.2 g) :
    Below D test C n Qr z u X (safe (.root i cm G)) b (g.read (.root sid G (among seeds G))) fun v b' r => v = r.1 ∧ b'.1 = b.1 ∧ Alike g₀ T₀ b'.2 r.2 := by
  refine safe_le (fun _ => ?_) rfl
  · simp only [code]
    rw [h.1, Option.getD_some, h.2.1]
    exact .mapL ((read_le' _ a).mono fun _ _ _ x => ⟨x.1, rfl, x.2⟩)
theorem reroot {cm sid seeds roots} (h : Rooted b.1 b.2 i cm sid seeds roots) (j) {G} (e : G = {i, j}) :
    Below D test C n Qr z u X (safe (.root i cm G)) b (pure ()) fun a b' _ => a = roots j ∧ b = b' := by
  refine safe_le (fun _ => ?_) rfl
  · simp only [code]
    rw [h.1, Option.getD_some, h.2.1, e]
    exact .mapL ((reread (h.2.2 j)).mono fun _ _ _ x => ⟨x.1, by rw [x.2]⟩)

/-! ## The relation -/
def Lasts : Ora₅ π Γ.ρ → Prop | .root .. | .id _ => True | _ => False
/-- Roots and names of records stay. -/
def Keeps (T T' : Table π Γ R₀) : Prop := ∀ y v, Lasts y → T (.pub y) = some v → T' (.pub y) = some v
def Still (b b' : Safe π Γ R₀) : Prop := b'.1 = b.1 ∧ Keeps b.2 b'.2
def Moves (y : Party Γ.ρ × Dig) (b b' : Safe π Γ R₀) : Prop := Only y b.1 b'.1 ∧ Keeps b.2 b'.2
theorem Grows.keeps {T T' : Table π Γ R₀} (h : Grows T T') : Keeps T T' := fun _ _ _ => h _ _
theorem Still.refl : Still b b := ⟨rfl, fun _ _ _ h => h⟩
theorem Still.trans {b''} (h : Still b b') (h' : Still b' b'') : Still b b'' := ⟨h'.1.trans h.1, fun y v c x => h'.2 y v c (h.2 y v c x)⟩
theorem Still.moves (h : Still b b') (y) : Moves y b b' := ⟨fun _ _ => by rw [h.1], h.2⟩
theorem Moves.trans {b'' y} (h : Moves y b b') (h' : Moves y b' b'') : Moves y b b'' :=
  ⟨fun y' ne => (h'.1 y' ne).trans (h.1 y' ne), fun y v c x => h'.2 y v c (h.2 y v c x)⟩
theorem keeps_written {w} (h : ∀ y, Lasts y → w y = none) (T : Table π Γ R₀) : Keeps T (written w T) := fun y v c x => by
  simp only [written, h y c, Option.none_or, x]
theorem Rooted.still {cm sid seeds roots} (h : Rooted b.1 b.2 i cm sid seeds roots) (k : Still b b') : Rooted b'.1 b'.2 i cm sid seeds roots :=
  ⟨k.1 ▸ h.1, k.1 ▸ h.2.1, fun j => k.2 _ _ trivial (h.2.2 j)⟩
theorem Rooted.moves {cm sid seeds roots y} (h : Rooted b.1 b.2 i cm sid seeds roots) (k : Moves y b b') (ne : (i, cm) ≠ y) : Rooted b'.1 b'.2 i cm sid seeds roots :=
  ⟨k.1 _ ne ▸ h.1, k.1 _ ne ▸ h.2.1, fun j => k.2 _ _ trivial (h.2.2 j)⟩
structure Tie (m : Mach π D R) (b : Safe π Γ R₀) (g : Lab Γ π R) : Prop where
  table : ∀ y, b.2 (.pub y) = g.table y
  register : g.register = m.register
  signed : g.signed = m.signed
  opened : ∀ sid i, m.opened sid i = (g.opened sid i).map fun y => (y.1, blank y.2)
  count : g.count = m.count
  number : g.number = m.number
  parts : g.parts = m.parts
  agreed : g.agreed = m.agreed
  keyed : g.keyed = m.keyed
  roots : ∀ sid i y, g.opened sid i = some y → Rooted b.1 b.2 i y.2.cm sid y.2.seeds y.2.roots
  record : ∀ kid x, m.record kid = some x → b.2 (.pub (.id x)) = some kid
theorem Tie.alike (t : Tie m b g) : Alike g b.2 b.2 g := ⟨t.table, rfl, fun _ _ h => h⟩
/-- A change of the tables alone. -/
theorem Tie.retable (t : Tie m b g) (k : Still b b') {T} (e : ∀ y, b'.2 (.pub y) = T y) : Tie m b' { g with table := T } :=
  ⟨e, t.register, t.signed, t.opened, t.count, t.number, t.parts, t.agreed, t.keyed, fun _ _ _ h => (t.roots _ _ _ h).still k,
    fun _ _ h => k.2 _ _ trivial (t.record _ _ h)⟩
theorem Tie.read {g'} (t : Tie m b g) (e : b'.1 = b.1) (a : Alike g b.2 b'.2 g') : Tie m b' g' ∧ Still b b' :=
  ⟨a.2.1 ▸ t.retable ⟨e, a.2.2.keeps⟩ a.1, e, a.2.2.keeps⟩
/-- A change of a run that has no name yet. -/
theorem Tie.early {g' y} (t : Tie m b g) (o : Only y b.1 b'.1) (a : Alike g b.2 b'.2 g') (free : (b.1.sec y).sid = none) : Tie m b' g' :=
  a.2.1 ▸ ⟨a.1, t.register, t.signed, t.opened, t.count, t.number, t.parts, t.agreed, t.keyed,
    fun _ _ _ h => (t.roots _ _ _ h).moves ⟨o, a.2.2.keeps⟩ fun e => by simpa [e, free] using (t.roots _ _ _ h).1, fun _ _ h => a.2.2 _ _ (t.record _ _ h)⟩
theorem Tie.after (t : Tie m b g) (y : Inner π Γ) (a : y.Ans) (e : ∀ i run r lst kid v x, y = .act i run (.store r lst kid v x) →
    b.2 (.pub (.id ⟨r.sid, lst, r.salt, r.a.1, v, x⟩)) = some kid) : Tie (m.after C y a) b g := by
  have note (y) : Tie (m.note y) b g := by cases y <;> exact ⟨t.1, t.2, t.3, t.4, t.5, t.6, t.7, t.8, t.9, t.10, t.11⟩
  rcases y with y | y | ⟨c, x⟩ | ⟨i, run, x⟩ | _ | _
  · exact t
  · exact note y
  · cases x <;> exact ⟨t.1, t.2, t.3, t.4, t.5, t.6, t.7, t.8, t.9, t.10, t.11⟩
  · cases x with
    | ora y => exact note y
    | meet r same => simp only [Mach.after]; split <;> exact ⟨t.1, t.2, t.3, t.4, t.5, t.6, t.7, t.8, t.9, t.10, t.11⟩
    | store r lst kid v x =>
      refine ⟨t.1, t.2, t.3, t.4, t.5, t.6, t.7, t.8, t.9, t.10, fun kid' x' h => ?_⟩
      by_cases c : kid' = kid
      · subst c; simp only [Mach.after, update_self, Option.some.injEq] at h; exact h ▸ e _ _ _ _ _ _ _ rfl
      · exact t.record _ _ (by simpa only [Mach.after, update_of_ne c] using h)
    | _ => exact ⟨t.1, t.2, t.3, t.4, t.5, t.6, t.7, t.8, t.9, t.10, t.11⟩
  all_goals exact t

/-! ## One call of the machine -/
abbrev Both (π : Primitives) (D : Draws Γ.Δ Γ.R) (R R₀ : ℕ) := Mach π D R × Safe π Γ R₀
abbrev whole (x : Both π D R R₀) (o : Outer D R) : State π D R R₀ := (x.1, x.2, o)
variable (C) in
def Ok (x : Both π D R R₀) (g : Lab Γ π R) : Prop := Tie x.1 x.2 g ∧ Tidy C x.1 x.2.1 ∧ x.2.1.Fine C 0
theorem call_le {y : Inner π Γ} {p' : OnOffer D R β} {f : β → Lab Γ π R} {L : y.Ans → Both π D R R₀ → β → Prop} (ok : Ok C (m, b) g)
    (l : m.Allows C n Qr y → Below D test C n Qr z u X (answer test C U 7 z X y m) b p' fun r b' c =>
      Tie (r.2.after C y r.1) b' (f c) ∧ L r.1 (r.2.after C y r.1, b') c) :
    Le (game test C n Qr X) (joint test C U n Qr 7 0 z u X) whole (call y) (m, b) p' fun a x c => Ok C x (f c) ∧ L a x c := fun o G G' le => by
  rw [val_call]
  refine (mean_mono (g' := Sum.elim early₁ fun r => if Neat C 0 r.2 then G r else 0) _ fun r hr => ?_).trans ?_
  · rcases r with v | r
    · exact le_rfl
    · exact (if_pos (Neat.step (by norm_num) (s := whole (m, b) o) ok.2 y r hr)).ge
  rw [joint, mean_atop]
  change val _ _ (machine test C U n Qr 7 z X y m) _ (b, o) ≤ _
  rw [machine]
  by_cases al : m.Allows C n Qr y
  swap
  · rw [if_pos (show 1 ≤ 7 ∧ _ from ⟨by norm_num, al⟩)]; exact stop_le (L := fun _ _ _ => False) o _ _ fun _ _ _ _ => False.elim
  · rw [if_neg fun c : 1 ≤ 7 ∧ ¬ m.Allows C n Qr y => c.2 al, val_map]
    refine l al o _ _ fun r b' c o' x => ?_
    dsimp only; split
    · next neat => exact le r.1 (_, b') c o' ⟨⟨x.1, neat⟩, x.2⟩
    · exact zero_le
variable (test C U n Qr z u X i run) in
/-- The machine for the operations of one step. -/
def acts : Host (Act.Ans (π := π) (Γ := Γ)) (State π D R R₀) := fun x => joint test C U n Qr 7 0 z u X (.act i run x)
variable (C U z u X i run) in
/-- The simulator for these operations. -/
def plays (x : Act π Γ) (y : Kept π Γ.ρ × Lab Γ π R) : OnOffer D R (x.Ans × Kept π Γ.ρ × Lab Γ π R) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (coded i x y.1).serve (sim C U z u (shows C U X) i run) y.2
variable (test C U n Qr z u X i run) in
/-- Equal results of code of a party on both sides, with `L` for the safe and the kept values. -/
def Does (p : Lead π Γ α) (x : Both π D R R₀) (s : Kept π Γ.ρ) (g : Lab Γ π R) (L : α → Safe π Γ R₀ → Kept π Γ.ρ → Prop) : Prop :=
  Le (game test C n Qr X) (acts test C U n Qr z u X i run) whole p x (p.serve (plays C U z u X i run) (s, g)) fun a x' r => Ok C x' r.2.2 ∧ a = r.1 ∧ L a x'.2 r.2.1
theorem does {x : Act π Γ} {L} (ok : Ok C (m, b) g) (l : m.Allows C n Qr (.act i run x) → Below D test C n Qr z u X (acting test C U 7 z X i run x m) b
    ((coded i x s).serve (sim C U z u (shows C U X) i run) g) fun r b' c => Tie (r.2.after C (.act i run x) r.1) b' c.2 ∧ r.1 = c.1.1 ∧ L r.1 b' c.1.2) :
    Does test C U n Qr z u X i run (act x) (m, b) s g L := fun o G G' le => by
  rw [act, serve_call, val_call]
  exact (val_call (h := joint test C U n Qr 7 0 z u X) (.act i run x)).ge.trans
    (call_le (f := fun c => c.2.2) (L := fun a x' c => a = c.1 ∧ L a x'.2 c.2.1) ok (fun al => .mapR (l al)) o G G' le)
/-- The operation keeps the runs. -/
abbrev Quiet (b : Safe π Γ R₀) (s : Kept π Γ.ρ) : α → Safe π Γ R₀ → Kept π Γ.ρ → Prop := fun _ b' s' => s' = s ∧ Still b b'
theorem quiet {x : Act π Γ} {y : Op₅ π Γ} {f : y.Ans → x.Ans} (ok : Ok C (m, b) g) (e : coded i x s = (fun a => (f a, s)) <$> op₅ y) (l : m.Allows C n Qr (.act i run x) →
    Below D test C n Qr z u X (acting test C U 7 z X i run x m) b (sim C U z u (shows C U X) i run y g)
      fun r b' c => Tie (r.2.after C (.act i run x) r.1) b' c.2 ∧ r.1 = f c.1 ∧ Still b b') : Does test C U n Qr z u X i run (act x) (m, b) s g (Quiet b s) :=
  does ok fun al => by rw [e, serve_map, op₅, serve_call]; exact .mapR ((l al).mono fun _ _ _ x => ⟨x.1, x.2.1, rfl, x.2.2⟩)

end Glaze.Game.Generated.Plants.Folding
