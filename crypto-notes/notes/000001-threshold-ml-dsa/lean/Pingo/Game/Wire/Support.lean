import Pingo.Game.Wire.Steps
import Pingo.Game.Wire.Fresh
import Pingo.Game.Inner.Ledger.Lookup

/-! # Pingo: the results that a piece of the mirror can have on a table -/
noncomputable section
namespace Pingo.Game.M
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family} {α β : Type} {g : Table Γ} {s : Mir Γ} {L : Rec Γ}

theorem fixed_seq {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (c : Common.Prog Z V α) (f : α → Common.Prog Z V β) :
    fixed g (c >>= f) = (fixed g c).bind fun a => fixed g (f a) := by
  induction c with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (f a)).symm
  | draw p k ih => exact (congrArg p.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask x k ih => exact ih _
theorem seq_eq (x : M Γ α) (f : α → M Γ β) :
    run g (x >>= f) s L = (run g x s L).bind fun r => run g (f r.1.1) r.1.2 r.2 := by
  show fixed g ((x s >>= fun r => f r.1 r.2).serve logged L) = _
  rw [serve_seq, fixed_seq]; rfl
theorem mem_pure {a : α} {r} : r ∈ (run g (pure a) s L).support ↔ r = ((a, s), L) := PMF.mem_support_pure_iff _ _
theorem mem_bind {x : M Γ α} {f : α → M Γ β} {r} : r ∈ (run g (x >>= f) s L).support ↔
    ∃ a s' L', ((a, s'), L') ∈ (run g x s L).support ∧ r ∈ (run g (f a) s' L').support := by
  rw [seq_eq, PMF.mem_support_bind_iff]
  exact ⟨fun ⟨u, h⟩ => ⟨_, _, _, h⟩, fun ⟨_, _, _, h⟩ => ⟨_, h⟩⟩
theorem mem_map {x : M Γ α} {f : α → β} {r} : r ∈ (run g (f <$> x) s L).support ↔
    ∃ a s' L', ((a, s'), L') ∈ (run g x s L).support ∧ r = ((f a, s'), L') := by
  rw [← bind_pure_comp, mem_bind]; simp only [mem_pure]
theorem mem_get {r} : r ∈ (run g get s L).support ↔ r = ((s, s), L) := PMF.mem_support_pure_iff _ _
theorem mem_book {r} : r ∈ (run g book s L).support ↔ r = ((s.book, s), L) := PMF.mem_support_pure_iff _ _
theorem mem_modify {f r} : r ∈ (run g (modify f : M Γ Unit) s L).support ↔ r = (((), f s), L) := PMF.mem_support_pure_iff _ _
theorem mem_change {f r} : r ∈ (run g (change f) s L).support ↔ r = (((), { s with book := f s.book }), L) :=
  PMF.mem_support_pure_iff _ _
theorem mem_alter {f r} : r ∈ (run g (alter f) s L).support ↔ r = (((), { s with truth := f s.truth }), L) :=
  PMF.mem_support_pure_iff _ _
theorem mem_program {z a r} : r ∈ (run g (program z a) s L).support ↔
    r = (((), { s with book := { s.book with table := update s.book.table (.other z) (some a) } }), L) := mem_change
theorem mem_draw {p : PMF α} {r} : r ∈ (run g (draw p) s L).support ↔ ∃ a ∈ p.support, r = ((a, s), L) := by
  show r ∈ (p.bind fun a => PMF.pure ((a, s), L)).support ↔ _
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
theorem mem_fips {y r} : r ∈ (run g (cal (.fips y)) s L).support ↔ r = ((hashOn g y, s), ⟨.fips y, hashOn g y⟩ :: L) :=
  PMF.mem_support_pure_iff _ _
theorem mem_note {d r} : r ∈ (run g (cal (.note d)) s L).support ↔ r = (((), s), ⟨.note d, ()⟩ :: L) := PMF.mem_support_pure_iff _ _
theorem mem_bytes {r} : r ∈ (run g (cal .bytes) s L).support ↔ ∃ a : Salt, r = ((a, s), ⟨.bytes, a⟩ :: L) := by
  show r ∈ ((Common.unif Salt).bind fun a => PMF.pure ((a, s), (⟨.bytes, a⟩ :: L : Rec Γ))).support ↔ _
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, PMF.mem_support_uniformOfFintype, true_and]
theorem get_seq (f : Mir Γ → M Γ β) : run g (get >>= f) s L = run g (f s) s L := rfl
theorem book_seq (f : Book Γ → M Γ β) : run g (book >>= f) s L = run g (f s.book) s L := rfl
theorem change_seq (k) (f : Unit → M Γ β) : run g (change k >>= f) s L = run g (f ()) { s with book := k s.book } L := rfl
theorem alter_seq (k) (f : Unit → M Γ β) : run g (alter k >>= f) s L = run g (f ()) { s with truth := k s.truth } L := rfl
/-- With no right guess, a value is minted from the table. -/
theorem mint_eq (h : ¬ s.truth.bad) (z : Ora Γ) : run g (mint z) s L = .pure ((g z, s), ⟨.mint z, g z⟩ :: L) := by
  rw [mint, get_seq, if_neg h]; rfl
theorem mem_mint {z r} (h : ¬ s.truth.bad) : r ∈ (run g (mint z) s L).support ↔ r = ((g z, s), ⟨.mint z, g z⟩ :: L) := by
  rw [mint_eq h, PMF.mem_support_pure_iff]
/-- After a right guess, it is drawn. -/
theorem mem_mint_bad {z r} (h : s.truth.bad) (hr : r ∈ (run g (mint z) s L).support) : r.1.2 = s ∧ r.2 = L := by
  rw [mint, get_seq, if_pos h, mem_draw] at hr
  obtain ⟨_, _, rfl⟩ := hr; exact ⟨rfl, rfl⟩
theorem mem_inner {C key part} {x : Inner Γ} {r} (h : s.ledger.Allows C s.truth.tapes s.truth.pick x) :
    r ∈ (run g (inner C key part x) s L).support ↔ ∃ a s' L', ((a, s'), L') ∈ (run g (truth C key part s.ledger x) s L).support ∧
      r = ((a, { s' with ledger := ⟨x, a⟩ :: s'.ledger }), L') := by
  rw [inner, get_seq, if_pos h, mem_bind]
  simp only [mem_bind, mem_modify, mem_pure, Prod.mk.injEq]
  exact ⟨fun ⟨a, s', L', h, _, _, _, ⟨⟨_, e⟩, e'⟩, e''⟩ => ⟨a, s', L', h, e ▸ e' ▸ e''⟩, fun ⟨a, s', L', h, e⟩ =>
    ⟨a, s', L', h, (), _, _, ⟨⟨trivial, rfl⟩, rfl⟩, e⟩⟩
/-- A loop over a list keeps an invariant that may read the items so far. -/
theorem forM_inv {ι : Type} {f : ι → M Γ Unit} (I : List ι → Mir Γ → Rec Γ → Prop) (l : List ι)
    (step : ∀ l₁ i l₂ s L, l = l₁ ++ i :: l₂ → I l₁ s L → ∀ r ∈ (run g (f i) s L).support, I (l₁ ++ [i]) r.1.2 r.2) (h : I [] s L) :
    ∀ r ∈ (run g (l.forM f) s L).support, I l r.1.2 r.2 := by
  suffices ∀ l₂ l₁ s L, l = l₁ ++ l₂ → I l₁ s L → ∀ r ∈ (run g (l₂.forM f) s L).support, I l r.1.2 r.2 from this l [] s L rfl h
  intro l₂
  induction l₂ with
  | nil => intro l₁ s L e h r hr; obtain rfl := mem_pure.1 hr; simpa [e] using h
  | cons i l₂ ih =>
    intro l₁ s L e h r hr
    obtain ⟨a, s', L', m, hr⟩ := (mem_bind (x := f i) (f := fun _ => l₂.forM f)).1 hr
    exact ih (l₁ ++ [i]) s' L' (by simp [e]) (step l₁ i l₂ s L e h _ m) r hr
end Pingo.Game.M
