import Ml87.Glaze.Centred.Proof.Plants.OrderedEffects
-- A copy of `Glaze.Centred.Proof.Plants.OrderedGood` at the constants of ML-DSA-87.
/-! # Calls in order: the invariant -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Order
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α β : Type} {test : ℕ → Pair → Prop} {C : Finset (Party Γ.ρ)} {U : PieceSet Γ.ρ}
  {n : Numbers} {Qr : ℕ} {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32} {X : Fin R → Full Γ}

variable (C) in
/-- What ties the notes to the table. -/
structure Base (m : Mach π D R) (T : Table π Γ R₀) : Prop where
  coin : ∀ i cm, (i, cm) ∈ m.tossed → T (.pub (.coin i (m.secrets (i, cm)).coin)) = some cm
  opened : ∀ sid l y, m.opened sid l = some y → T (.pub (.coin l y.1)) = some y.2.cm ∧ T (.pub (.view y.2.cms)) = some sid
  greeted : ∀ sid l, m.owner (sid, l) ≠ none → m.opened sid l ≠ none
  coins : ∀ sid, m.number sid ≠ none → ∀ l ∉ C, ∀ y ∈ m.opened sid l, m.coins sid l = y.1
  full : ∀ sid, (∀ l ∉ C, m.opened sid l ≠ none) → m.number sid ≠ none
  seed : ∀ sid s, m.seed sid = some s → T (.pub (.toss sid (m.coins sid))) = some (s.2.1, s.1) ∧ T (.pub (.matrix s.2.1)) = some s.2.2
  made : ∀ sid l com cm, m.made (sid, l) = some com → m.owner (sid, l) = some cm → T (.pub (.commit sid l (m.secrets (l, cm)).op)) = some com
  parts : ∀ sid p l com, m.parts sid = some p → l ∉ C → m.made (sid, l) = some com → ∃ s, T (.pub (.commit sid l ((p l).1, (p l).2, s))) = some com
  record : ∀ kid x, m.record kid = some x → T (.pub (.id x)) = some kid
/-- The list that a party took on a name. -/
abbrev Lists (Γ : Setting) := Dig × Party Γ.ρ → Party Γ.ρ → Dig
/-- What the notes hold of a run between two rounds. -/
structure Held (L : Lists Γ) (m : Mach π D R) (i : Party Γ.ρ) (r : Run π Γ.ρ) : Prop where
  tossed : (i, r.cm) ∈ m.tossed
  two : r.round = 2 → ∀ sid, m.owner (sid, i) ≠ some r.cm
  three : r.round = 3 → m.owner (r.sid, i) = some r.cm ∧ (∃ y ∈ m.opened r.sid i, y.2.cms = r.cms) ∧ (r.sid, i) ∉ m.drawn
  four : r.round = 4 → m.Mine i r ∧ m.made (r.sid, i) = some r.com ∧ (r.sid, i) ∉ m.checked ∧ (r.sid, i) ∉ m.showed
  five : r.round = 5 → m.Mine i r ∧ m.made (r.sid, i) = some (r.coms i) ∧ (r.sid, i) ∈ m.showed ∧ (r.sid, i) ∉ m.filed ∧ L (r.sid, i) = r.coms
variable (C) in
/-- The party stored a record under the name of the key. -/
def Signed (L : Lists Γ) (m : Mach π D R) (T : Table π Γ R₀) (l : Party Γ.ρ) (kid : Dig) : Prop := ∃ x ∈ m.record kid, let v := L (x.sid, l)
  T (.pub (.list x.sid v)) = some x.lst ∧ m.made (x.sid, l) = some (v l) ∧ (x.sid, l) ∈ m.filed ∧
    (((∃ e ∈ m.echo x.sid, e.1 = v) ∧ ∀ l ∉ C, m.made (x.sid, l) = some (v l)) → (l, kid) ∈ m.kept)
variable (C) in
/-- The runs that `P` names, the signatures and the first lists. -/
structure Rest (L : Lists Γ) (P : Party Γ.ρ → Run π Γ.ρ → Prop) (m : Mach π D R) (T : Table π Γ R₀) : Prop where
  live : ∀ l r, P l r → Held L m l r
  signed : ∀ l kid, (l, text kid l) ∈ m.signed → Signed C L m T l kid
  echo : ∀ sid e, m.echo sid = some e → ∃ l, (sid, l) ∈ m.showed ∧ L (sid, l) = e.1
/-- Loads and steps under keys, in the notes and at the caller. -/
structure Tie (g : Top π D test) (m : Mach π D R) : Prop where
  loaded : ∀ l kid, kid ∈ (g.2 l).2.loaded ↔ (l, kid) ∈ m.loaded
  logs : ∀ kid, requests (Generated.under kid g.1) = requests (m.log kid) ∧ Named.answers (Generated.under kid g.1) = Named.answers (m.log kid) ∧
    ∀ l run t, (m.log kid).Started l run t → ∃ y, g.1.Started l run (.sign y) ∧ t = .sign (plainRequest y)
variable (C) in
structure Mid (L : Lists Γ) (g : Top π D test) (P : Party Γ.ρ → Run π Γ.ρ → Prop) (s : State π D R R₀) : Prop where
  neat : Neat C 5 s
  sound : Sound C s
  base : Base C s.1 s.2.1.2
  rest : Rest C L P s.1 s.2.1.2
  tie : Tie g s.1
/-- A call changes the notes on runs at `o` alone. -/
structure Frame (o : Option (Dig × Party Γ.ρ)) (m m' : Mach π D R) : Prop where
  tossed : m.tossed ⊆ m'.tossed
  owner : ∀ y, some y ≠ o → m'.owner y = m.owner y
  opened : ∀ s l, some (s, l) ≠ o → m'.opened s l = m.opened s l
  drawn : ∀ y, some y ≠ o → y ∈ m'.drawn → y ∈ m.drawn
  made : ∀ y c, m.made y = some c → m'.made y = some c
  checked : ∀ y, some y ≠ o → y ∈ m'.checked → y ∈ m.checked
  showed : m.showed ⊆ m'.showed ∧ ∀ y, some y ≠ o → y ∈ m'.showed → y ∈ m.showed
  filed : m.filed ⊆ m'.filed ∧ ∀ y, some y ≠ o → y ∈ m'.filed → y ∈ m.filed
  seed : ∀ s x, m.seed s = some x → m'.seed s = some x
  echo : ∀ s e, m.echo s = some e → m'.echo s = some e
  record : ∀ k x, m.record k = some x → m'.record k = some x
  kept : m.kept ⊆ m'.kept
variable {L L' : Lists Γ} {g : Top π D test} {P : Party Γ.ρ → Run π Γ.ρ → Prop} {m m' : Mach π D R} {T T' : Table π Γ R₀} {b : Notes π Γ.ρ} {i l : Party Γ.ρ}
  {r : Run π Γ.ρ} {cm kid : Dig} {o : Option (Dig × Party Γ.ρ)}
theorem Held.frame (h : Held L m l r) (f : Frame o m m') (side : ∀ y ∈ o, y.2 = l → m.owner y ≠ some r.cm ∧ m'.owner y ≠ some r.cm)
    (lists : ∀ y ∈ m.showed, L' y = L y) : Held L' m' l r := by
  have off (e : m.owner (r.sid, l) = some r.cm) : some (r.sid, l) ≠ o := fun c => (side _ c.symm rfl).1 e
  have mine (e : m.Mine l r) : m'.Mine l r := ⟨(f.owner _ (off e.1)).trans e.1, f.seed _ _ e.2⟩
  refine ⟨f.tossed h.tossed, fun e sid => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · by_cases c : some (sid, l) = o
    exacts [(side _ c.symm rfl).2, f.owner _ c ▸ h.two e sid]
  · obtain ⟨a, b, c⟩ := h.three e
    exact ⟨(f.owner _ (off a)).trans a, f.opened _ _ (off a) ▸ b, fun d => c (f.drawn _ (off a) d)⟩
  · obtain ⟨a, b, c, d⟩ := h.four e
    exact ⟨mine a, f.made _ _ b, fun x => c (f.checked _ (off a.1) x), fun x => d (f.showed.2 _ (off a.1) x)⟩
  · obtain ⟨a, b, c, d, x⟩ := h.five e
    exact ⟨mine a, f.made _ _ b, f.showed.1 c, fun x => d (f.filed.2 _ (off a.1) x), (lists _ c).trans x⟩
theorem Signed.frame (h : Signed C L m T l kid) (t : Tidy C m b) (f : Frame o m m') (gr : Grows T T') (lists : ∀ y ∈ m.showed, L' y = L y) : Signed C L' m' T' l kid := by
  obtain ⟨x, hx, a, c, d, e⟩ := h
  refine ⟨x, f.record _ _ hx, ?_⟩
  dsimp only; rw [lists _ (t.filed d)]
  refine ⟨gr _ _ a, f.made _ _ c, f.filed.1 d, fun ⟨⟨y, hy, ey⟩, k⟩ => f.kept (e ⟨?_, fun l hl => ?_⟩)⟩
  · obtain ⟨y', hy'⟩ := Option.ne_none_iff_exists'.1 (t.showed _ (t.filed d)).1
    exact ⟨y', hy', by rw [← ey, Option.some.inj ((f.echo _ _ hy').symm.trans hy)]⟩
  · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (((t.echo _).2 (t.showed _ (t.filed d)).1).2 l hl)
    rw [hv, ← k l hl, f.made _ _ hv]
theorem Rest.frame (h : Rest C L P m T) (t : Tidy C m b) (f : Frame o m m') (gr : Grows T T')
    (side : ∀ y ∈ o, ∀ r, P y.2 r → m.owner y ≠ some r.cm ∧ m'.owner y ≠ some r.cm) (lists : ∀ y ∈ m.showed, L' y = L y)
    (signed : ∀ l kid, (l, text kid l) ∈ m'.signed → (l, text kid l) ∈ m.signed ∨ Signed C L' m' T' l kid)
    (echo : ∀ s e, m'.echo s = some e → m.echo s = some e ∨ ∃ l, (s, l) ∈ m'.showed ∧ L' (s, l) = e.1) : Rest C L' P m' T' := by
  refine ⟨fun l r p => (h.live l r p).frame f (fun y hy e => side y hy r (e ▸ p)) lists, fun l kid a => (signed l kid a).elim (fun a => (h.signed l kid a).frame t f gr lists) id,
    fun s e a => (echo s e a).elim (fun a => ?_) id⟩
  obtain ⟨l, x, y⟩ := h.echo s e a; exact ⟨l, f.showed.1 x, (lists _ x).trans y⟩
theorem Tie.same (h : Tie g m) (loaded : m'.loaded = m.loaded) (logs : m'.logs = m.logs) : Tie g m' := ⟨loaded ▸ h.loaded, by simpa only [Mach.log, logs] using h.logs⟩
/-- The notes that the invariant reads stay. -/
structure Calm (m m' : Mach π D R) : Prop where
  (tossed : m'.tossed = m.tossed) (secrets : m'.secrets = m.secrets) (owner : m'.owner = m.owner) (opened : m'.opened = m.opened) (number : m'.number = m.number)
  (coins : m'.coins = m.coins) (seed : m'.seed = m.seed) (drawn : m'.drawn = m.drawn) (made : m'.made = m.made) (checked : m'.checked = m.checked)
  (echo : m'.echo = m.echo) (parts : m'.parts = m.parts) (showed : m'.showed = m.showed) (filed : m'.filed = m.filed) (record : m'.record = m.record) (kept : m'.kept = m.kept)
theorem Calm.frame (c : Calm m m') : Frame none m m' := by
  constructor <;> simp [c.tossed, c.owner, c.opened, c.drawn, c.made, c.checked, c.showed, c.filed, c.seed, c.echo, c.record, c.kept]
theorem Calm.trans {m'' : Mach π D R} (a : Calm m m') (c : Calm m' m'') : Calm m m'' :=
  ⟨c.tossed.trans a.tossed, c.secrets.trans a.secrets, c.owner.trans a.owner, c.opened.trans a.opened, c.number.trans a.number, c.coins.trans a.coins, c.seed.trans a.seed,
    c.drawn.trans a.drawn, c.made.trans a.made, c.checked.trans a.checked, c.echo.trans a.echo, c.parts.trans a.parts, c.showed.trans a.showed, c.filed.trans a.filed,
    c.record.trans a.record, c.kept.trans a.kept⟩
theorem Base.grows (h : Base C m T) (gr : Grows T T') : Base C m T' :=
  ⟨fun _ _ a => gr _ _ (h.coin _ _ a), fun _ _ _ a => ⟨gr _ _ (h.opened _ _ _ a).1, gr _ _ (h.opened _ _ _ a).2⟩, h.greeted, h.coins, h.full,
    fun _ _ a => ⟨gr _ _ (h.seed _ _ a).1, gr _ _ (h.seed _ _ a).2⟩, fun _ _ _ _ a b => gr _ _ (h.made _ _ _ _ a b),
    fun _ _ _ _ a b c => (h.parts _ _ _ _ a b c).imp fun _ => gr _ _, fun _ _ a => gr _ _ (h.record _ _ a)⟩
theorem Base.calm (h : Base C m T) (c : Calm m m') : Base C m' T := by
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉⟩ := h
  rw [← c.tossed, ← c.secrets] at a₁; rw [← c.opened] at a₂ a₃ a₄ a₅; rw [← c.owner] at a₃ a₇; rw [← c.number] at a₄ a₅; rw [← c.coins] at a₄ a₆
  rw [← c.seed] at a₆; rw [← c.made] at a₇ a₈; rw [← c.secrets] at a₇; rw [← c.parts] at a₈; rw [← c.record] at a₉
  exact ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉⟩
theorem Held.calm (h : Held L m l r) (c : Calm m m') : Held L m' l r := h.frame c.frame (by simp) fun _ _ => rfl
theorem Rest.calm (h : Rest C L P m T) (t : Tidy C m b) (c : Calm m m') (gr : Grows T T') (signed : m'.signed = m.signed) : Rest C L P m' T' :=
  h.frame t c.frame gr (by simp) (fun _ _ => rfl) (fun _ _ a => .inl (signed ▸ a)) fun _ _ a => .inl (c.echo ▸ a)
/-- All notes that the proof reads stay. -/
structure Idle (m m' : Mach π D R) : Prop extends Calm m m' where
  (met : m.met ⊆ m'.met) (passed : m'.passed = m.passed) (told : m'.told = m.told) (signed : m'.signed = m.signed) (loaded : m'.loaded = m.loaded) (logs : m'.logs = m.logs)
theorem Idle.refl (m : Mach π D R) : Idle m m := by constructor <;> first | rfl | (constructor <;> rfl)
theorem Idle.trans {m'' : Mach π D R} (a : Idle m m') (c : Idle m' m'') : Idle m m'' :=
  ⟨a.toCalm.trans c.toCalm, a.met.trans c.met, c.passed.trans a.passed, c.told.trans a.told, c.signed.trans a.signed, c.loaded.trans a.loaded,
    c.logs.trans a.logs⟩
theorem Still.idle (h : Still m m') : Idle m m' := by rw [h]; constructor <;> first | rfl | (constructor <;> rfl)
theorem idle_note (y : Ora₅ π Γ.ρ) : Idle m (m.note y) := by cases y <;> constructor <;> first | rfl | (constructor <;> rfl)
variable {s : State π D R R₀} {w : Safe π Γ R₀ × Outer D R}
/-- Notes and entries stay. -/
def Stays (s s' : State π D R R₀) : Prop := Idle s.1 s'.1 ∧ Grows s.2.1.2 s'.2.1.2
theorem Stays.refl (s : State π D R R₀) : Stays s s := ⟨.refl _, .refl _⟩
theorem Stays.trans {s' s'' : State π D R R₀} (a : Stays s s') (c : Stays s' s'') : Stays s s'' := ⟨a.1.trans c.1, a.2.trans c.2⟩
theorem Mid.stays {s' : State π D R R₀} (h : Mid C L g P s) (c : Stays s s') (nt : Neat C 5 s') (so : Sound C s') : Mid C L g P s' :=
  ⟨nt, so, (h.base.grows c.2).calm c.1.toCalm, h.rest.calm h.neat.1 c.1.toCalm c.2 c.1.signed, h.tie.same c.1.loaded c.1.logs⟩
theorem text_inj {kid kid' : Dig} (h : text kid l = text kid' l) : kid = kid' := List.ofFn_injective (List.append_cancel_right h)

/-! ## What a certificate gives -/
theorem kept_of (h : Mid C L g P s) (all : ∀ l ∉ C, (l, text kid l) ∈ s.1.signed) (hl : l ∉ C) : (l, kid) ∈ s.1.kept := by
  obtain ⟨x, hx, a, -, d, e⟩ := h.rest.signed l kid (all l hl)
  have same (j) (hj : j ∉ C) : L (x.sid, j) = L (x.sid, l) ∧ s.1.made (x.sid, j) = some (L (x.sid, j) j) := by
    obtain ⟨y, hy, a', c', -⟩ := h.rest.signed j kid (all j hj)
    cases hx.symm.trans hy
    have := h.sound.apart (.list _ _) (.list _ _) _ a' a
    exact ⟨by injection this, c'⟩
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (h.neat.1.showed _ (h.neat.1.filed d)).1
  obtain ⟨j, hj, ej⟩ := h.rest.echo _ _ hy
  exact e ⟨⟨y, hy, ej.symm.trans (same j (h.neat.1.showed _ hj).2).1⟩, fun j hj => (same j hj).1 ▸ (same j hj).2⟩

end Glaze.Game.Generated.Plants.Order
