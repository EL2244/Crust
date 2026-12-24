import Common.Threshold.Proof.Rounds.Keys.Session
import Common.Threshold.Proof.Rounds.Keys.Obedient
/-! # The toy of keys beside obedient cheaters: from the facts on one session to a whole life -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Common.Threshold.Rounds.Keys
open Classical Finset Function Common Common.Threshold.Witness
variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {N : ℕ} {Φ : Setting F G N} {s : ℕ} {C : Finset (Fin N)}
  {rule : History F G N → Task (types F G N)} {n : ℕ}

/-! ## Histories -/
/-- The committee reaches its threshold and bears its members of `C`. -/
def Bears (C : Finset (Fin N)) (c : Committee (types F G N)) : Prop := c.T ≤ #c.parties ∧ #(c.parties ∩ C) < c.T
theorem InOrder.new {l t} (h : InOrder s C l t) : ∀ x ∈ t.new, Bears (F := F) (G := G) C x.1 := fun x hx => by
  obtain ⟨a, b, c⟩ := h.1 x hx
  rw [a] at b c; exact ⟨b, c⟩
/-- A listed holding has a committee that bears `C` and holds its holders, and its key came from a key generation. -/
theorem listed_told (o : Orderly s C rule n) {l} (t : Told rule l) {h x D} (e : listed s l h = some (x, D)) :
    Bears C h.com ∧ D ⊆ h.com.parties ∧ ∃ q ∈ l, ∃ c Q, q.1 = .keygen c Q ∧ q.2.key = some (h.key, Q) ∧
      Bears C c ∧ Q ⊆ c.parties := by
  induction t generalizing h x D with
  | nil => cases e
  | @cons l v t k ih =>
    have io := (o l t).1
    have up : ∀ {h : Holding (types F G N)} {x D}, listed s l h = some (x, D) → Bears C h.com ∧ D ⊆ h.com.parties ∧
        ∃ q ∈ (rule l, v) :: l, ∃ c Q, q.1 = .keygen c Q ∧ q.2.key = some (h.key, Q) ∧ Bears C c ∧ Q ⊆ c.parties := fun e =>
      (ih e).imp_right (And.imp_right fun ⟨q, a, b⟩ => ⟨q, List.mem_cons_of_mem _ a, b⟩)
    cases r : rule l with
    | keygen c Q =>
      rw [r] at k io e
      obtain ⟨X, k⟩ := k
      simp only [listed, k, Task.new, Task.old, Option.mem_def, Option.some.injEq, exists_eq_left', reduceCtorEq, false_and,
        exists_false, if_false] at e
      split_ifs at e with q
      · cases e; subst q
        exact ⟨io.new _ rfl, (io.1 _ rfl).1.le, _, List.mem_cons_self, c, _, rfl, k, io.new _ rfl, (io.1 _ rfl).1.le⟩
      · exact r ▸ up e
    | reshare h' P c Q =>
      rw [r] at k io e
      simp only [listed, k, Task.new, Task.old, Option.mem_def, Option.some.injEq, exists_eq_left'] at e
      split_ifs at e with q
      · cases e; subst q
        obtain ⟨⟨x', D'⟩, e', -⟩ := io.2 _ rfl
        exact ⟨io.new _ rfl, (io.1 _ rfl).1.le, r ▸ (up e').2.2⟩
      · exact r ▸ up e
    | adopt h' P y =>
      rw [r] at k io e
      simp only [listed, k] at e
      split_ifs at e with q
      · cases e; subst q
        obtain ⟨⟨x', D'⟩, e', sub, -⟩ := io.2 _ rfl
        exact ⟨(up e').1, sub.trans (up e').2.1, r ▸ (up e').2.2⟩
      · exact r ▸ up e
    | prepare h' P => rw [r] at k e; simp only [listed, k] at e; exact r ▸ up e
    | sign h' P m => rw [r] at k e; simp only [listed, k] at e; exact r ▸ up e
/-- All committees of the task bear `C`. -/
def Borne (C : Finset (Fin N)) (t : Task (types F G N)) : Prop := (∀ x ∈ t.new, Bears C x.1) ∧ ∀ x ∈ t.old, Bears C x.1.com
theorem borne_next (o : Orderly s C rule n) {l} (t : Told rule l) : Borne C (rule l) :=
  ⟨(o l t).1.new, fun x hx => by obtain ⟨⟨_, _⟩, e, -⟩ := (o l t).1.2 x hx; exact (listed_told o t e).1⟩
theorem borne_told (o : Orderly s C rule n) {l} (t : Told rule l) : ∀ q ∈ l, Borne C q.1 := by
  induction t with
  | nil => nofun
  | cons t _ ih =>
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    exacts [borne_next o t, ih q hq]

/-! ## Logs -/
variable {w : Log (scheme Φ .none)} {mobile : Prop}
theorem tolerates_sub {c : Committee (types F G N)} (h : Bears C c) {B : Finset (Fin N)} (sub : B ⊆ c.parties ∩ C) :
    (model Φ .none mobile).tolerates c B := by
  have := card_le_card sub
  have := h.2
  exact ⟨by omega, show #B ≤ c.T - 1 by omega⟩
theorem fitting (bad : ∀ i, w.Corrupt i → i ∈ C) {c} (h : Bears C c) : (model Φ .none mobile).Fitting w c :=
  tolerates_sub h fun x hx => by
    simp only [mem_filter, clean_iff, not_not] at hx; exact mem_inter.2 ⟨hx.1, bad x hx.2⟩
theorem fit (bad : ∀ i, w.Corrupt i → i ∈ C) {h : Holding (types F G N)} (b : Bears C h.com) : (model Φ .none mobile).Fit w h :=
  tolerates_sub b fun x hx => by
    simp only [mem_filter] at hx
    exact mem_inter.2 ⟨hx.1, bad x (by_contra fun q => hx.2 ⟨⟨x, rfl, trivial⟩, fun ⟨i, e, r, _⟩ => q (e ▸ r)⟩)⟩
theorem made_unique {r : Rec Φ} {h h' D D'} (a : r.Made w h D) (b : r.Made w h' D') : h = h' ∧ D = D' := by
  obtain ⟨⟨P, a₁, -⟩, a₂, -⟩ := a
  obtain ⟨⟨P', b₁, -⟩, b₂, -⟩ := b
  obtain ⟨k, e⟩ := Prod.ext_iff.1 (Option.some.inj (a₂.symm.trans b₂))
  refine ⟨?_, e⟩
  rcases a₁ with a₁ | ⟨x, a₁⟩ <;> rcases b₁ with b₁ | ⟨x', b₁⟩
  · obtain ⟨k₁, c₁⟩ := h
    obtain ⟨k₂, c₂⟩ := h'
    obtain ⟨q, -⟩ := Prod.ext_iff.1 (Option.some.inj (a₁.symm.trans b₁))
    dsimp only at k q; rw [k, q]
  · rw [b₁] at a₁; cases a₁
  · rw [a₁] at b₁; cases b₁
  · rw [a₁] at b₁; cases b₁; rfl
/-- A listed holder is on record. -/
theorem holds_listed {l : List (Rec Φ)} (made : ∀ r ∈ l, ∀ X D, r.verdict.key = some (X, D) → ∃ h, h.key = X ∧ r.Made w h D)
    {h x D c} (e : listed s (history l) h = some (x, D)) (hc : c ∈ D) : Holds w l h c := by
  induction l with
  | nil => cases e
  | cons r l ih =>
    have ih := ih fun q hq => made q (List.mem_cons_of_mem _ hq)
    cases k : r.verdict.key with
    | none =>
      simp only [history, List.map_cons, listed, k] at e
      exact .inr ⟨fun h' D' ⟨_, q, _⟩ => absurd (k.symm.trans q) nofun, ih e⟩
    | some y =>
      obtain ⟨X, D'⟩ := y
      obtain ⟨h₁, rfl, m⟩ := made r List.mem_cons_self X D' k
      have other : h₁ ≠ h → (∀ x ∈ r.task.old, x.1 ≠ h) → listed s (history l) h = some (x, D) → Holds w (r :: l) h c :=
        fun a b e => .inr ⟨fun h' D'' m' => ⟨(made_unique m m').1 ▸ a, b⟩, ih e⟩
      obtain ⟨⟨P, sh, -⟩, -⟩ := id m
      rcases sh with sh | ⟨y, sh⟩
      · have e' : (if ∃ x ∈ r.task.new, h = ⟨h₁.key, x.1⟩ then some (Nat.pair s (history l).length, D')
            else if ∃ x ∈ r.task.old, x.1 = h then none else listed s (history l) h) = some (x, D) := by
          rw [← e]
          cases t : r.task <;> rw [t] at sh <;> simp only [history, List.map_cons, listed, k, t]
          all_goals cases sh
        split_ifs at e' with q q'
        · cases e'
          obtain ⟨x', hx', rfl⟩ := q
          obtain rfl := Option.some.inj (sh.symm.trans hx')
          exact .inl ⟨_, m, hc⟩
        · exact other (fun a => q ⟨_, sh, a ▸ rfl⟩) (fun x' hx' a => q' ⟨x', hx', a⟩) e'
      · simp only [history, List.map_cons, listed, k, sh] at e
        split_ifs at e with q
        · cases e; subst q; exact .inl ⟨_, m, hc⟩
        · exact other q (fun x' hx' => by rw [sh] at hx'; cases hx'; exact q) e
/-- A task is safe if its committees and those of all moves bear the corrupt parties, and its key came from a key generation. -/
theorem safe_of (bad : ∀ i, w.Corrupt i → i ∈ C) {t : Task (types F G N)} (b : Borne C t)
    (moves : ∀ i run h c a, w.Started i run (.reshare h c a) → Bears C h.com ∧ Bears C c)
    (born : ∀ x ∈ t.old, ∃ (r : Rec Φ) (h : Holding (types F G N)) (Q D : Finset (Fin N)), r.task = .keygen h.com Q ∧
      h.key = x.1.key ∧ Bears C h.com ∧ Q ⊆ h.com.parties ∧ r.Made w h D) : t.Safe (model Φ .none mobile) w := by
  refine ⟨fun _ _ => id, fun x hx => fitting bad (b.1 x hx), fun x hx => ⟨fitting bad (b.2 x hx), ?_,
    fun i run h c a st _ => fit bad (moves i run h c a st).1⟩⟩
  obtain ⟨r, h, Q, D, t, k, br, inQ, ⟨P, sh, sub⟩, -, -, -, many⟩ := born x hx
  refine ⟨h, k, .inr ?_, fun h' re => ?_⟩
  · obtain rfl : Q = P := by
      rw [t] at sh
      rcases sh with sh | ⟨_, sh⟩ <;> cases sh
      rfl
    obtain ⟨c, hc, took, out⟩ : ∃ c ∈ D, (w.Clean c → r.Took w h c) ∧ c ∉ C := by
      by_contra q
      push Not at q
      have : #{c ∈ D | w.Clean c → r.Took w h c} ≤ #(h.com.parties ∩ C) := card_le_card fun c hc => by
        rw [mem_filter] at hc; exact mem_inter.2 ⟨inQ (sub hc.1), q c hc.1 hc.2⟩
      have := br.2
      omega
    have := took ((clean_iff w c).2 fun q => out (bad c q))
    simp only [Record.Took, t] at this
    obtain ⟨i, e, run, y, ⟨a, sh⟩, st, nt, cov, -⟩ := this
    rcases sh with rfl | ⟨c', rfl⟩
    · exact ⟨c, inQ (sub hc), i, e, run, a, st, nt⟩
    · exact cov.elim
  · cases re with
    | first => exact fit bad br
    | next _ ag =>
      obtain ⟨a, c, -, i, -, run, st⟩ := ag
      exact fit bad (moves _ _ _ _ _ st).2
end Common.Threshold.Rounds.Keys
