import Glaze.Finer.Game.Proof.Generated.WireSealsBase
-- A copy of `Glaze.Game.Proof.Generated.WireSealsChannelsTie` for cells of 11 bits and more signers.
/-! # Two runs side by side, and the relation between their tables -/
noncomputable section
namespace Glaze.Game.Generated.Seal.Join
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open Plant.Order WireService
open scoped ENNReal

/-! ## One distribution below another along a relation -/
section
variable {α β γ δ : Type}
def Le (P : α → β → Prop) (p : PMF α) (q : PMF β) : Prop := ∀ φ ψ, (∀ a b, P a b → φ a ≤ ψ b) → mean p φ ≤ mean q ψ
variable {P : α → β → Prop} {p : PMF α} {q : PMF β}
theorem Le.of_support (h : ∀ a ∈ p.support, ∀ b ∈ q.support, P a b) : Le P p q := fun φ ψ e =>
  mean_le _ fun a ha => by rw [← mean_const q (φ a)]; exact mean_mono _ fun b hb => e a b (h a ha b hb)
theorem Le.mono {P' : α → β → Prop} (h : Le P p q) (i : ∀ a ∈ p.support, ∀ b, P a b → P' a b) : Le P' p q := fun φ ψ e =>
  (mean_mono _ fun a ha => (if_pos ha).ge).trans (h (fun a => if a ∈ p.support then φ a else 0) ψ fun a b r => by
    split_ifs with s; exacts [e a b (i a s b r), zero_le])
theorem Le.maps {f : γ → α} {g : γ → β} (l : PMF γ) (h : ∀ c, P (f c) (g c)) : Le P (l.map f) (l.map g) := fun φ ψ e => by
  rw [mean_map, mean_map]; exact mean_mono _ fun c _ => e _ _ (h c)
theorem Le.pures {a b} (h : P a b) : Le P (pure a) (pure b) := fun φ ψ e => by
  show mean (PMF.pure a) φ ≤ mean (PMF.pure b) ψ; rw [mean_pure, mean_pure]; exact e a b h
end

section
variable {Q σ α β γ δ : Type} {R : Q → Type} (H : (x : Q) → σ → PMF (R x × σ))
/-- Two programs under one host, from two states. -/
def Sim (p : Prog Q R α) (q : Prog Q R β) (s s' : σ) (P : α × σ → β × σ → Prop) : Prop := Le P (lawWith H p s) (lawWith H q s')
variable {H} {p : Prog Q R α} {q : Prog Q R β} {s s' : σ} {P : α × σ → β × σ → Prop}
namespace Sim
theorem bind {f : α → Prog Q R γ} {g : β → Prog Q R δ} {S : γ × σ → δ × σ → Prop} (h : Sim H p q s s' P)
    (k : ∀ r r', P r r' → Sim H (f r.1) (g r'.1) r.2 r'.2 S) : Sim H (p >>= f) (q >>= g) s s' S := fun φ ψ e => by
  rw [mean_lawWith_seq, mean_lawWith_seq]; exact h _ _ fun r r' x => k r r' x φ ψ e
theorem pure {a b} (h : P (a, s) (b, s')) : Sim H (Pure.pure a) (Pure.pure b) s s' P := Le.pures h
theorem map {f : α → γ} {g : β → δ} {S : γ × σ → δ × σ → Prop} (h : Sim H p q s s' P) (k : ∀ r r', P r r' → S (f r.1, r.2) (g r'.1, r'.2)) :
    Sim H (f <$> p) (g <$> q) s s' S := h.bind (f := fun a => Pure.pure (f a)) (g := fun a => Pure.pure (g a)) fun r r' x => pure (k r r' x)
theorem mono {S : α × σ → β × σ → Prop} (h : Sim H p q s s' P) (k : ∀ r r', P r r' → S r r') : Sim H p q s s' S := Le.mono h fun r _ r' => k r r'
theorem left {B : α → Prop} (l : Leaves B p) (h : Sim H p q s s' P) : Sim H p q s s' fun r r' => B r.1 ∧ P r r' :=
  Le.mono h fun r a _ x => ⟨lawWith_leaves l s r a, x⟩
theorem lost {B : α → Prop} (l : Leaves B p) (k : ∀ r r', B r.1 → P r r') : Sim H p q s s' P :=
  Le.of_support fun r a r' _ => k r r' (lawWith_leaves l s r a)
theorem call {x y : Q} {P : R x × σ → R y × σ → Prop} (h : Le P (H x s) (H y s')) : Sim H (Common.call x) (Common.call y) s s' P := by
  rw [Sim, lawWith_call, lawWith_call]; exact h
/-- A program with no calls. -/
theorem quiet (h : Only (fun _ => False) p) : Sim H p p s s' fun r r' => r.1 = r'.1 ∧ r.2 = s ∧ r'.2 = s' := by
  induction p with
  | ret a => exact pure ⟨rfl, rfl, rfl⟩
  | draw l k ih => exact fun φ ψ e => by simp only [lawWith, mean_bind]; exact mean_mono _ fun b _ => ih b (h b) φ ψ e
  | ask x k ih => exact h.1.elim
theorem each {I : σ → σ → Prop} {n : ℕ} {f g : Fin n → Prog Q R α} (h : ∀ k s s', I s s' → Sim H (f k) (g k) s s' fun r r' => r.1 = r'.1 ∧ I r.2 r'.2)
    (i : I s s') : Sim H (Common.each n f) (Common.each n g) s s' fun r r' => r.1 = r'.1 ∧ I r.2 r'.2 := by
  induction n generalizing s s' with
  | zero => exact pure ⟨rfl, i⟩
  | succ n ih => exact (h 0 s s' i).bind fun r r' x => (ih (fun k => h k.succ) x.2).bind fun u u' y => pure ⟨by rw [x.1, y.1], y.2⟩
/-- A program under two hosts that answer alike until the first state is lost. -/
theorem serve {Q' τ τ' : Type} {R' : Q' → Type} {h : (x : Q') → τ → Prog Q R (R' x × τ)} {h' : (x : Q') → τ' → Prog Q R (R' x × τ')} {B : τ → Prop}
    {I : τ → σ → τ' → σ → Prop} (keep : ∀ x d, B d → Leaves (fun r => B r.2) (h x d))
    (step : ∀ x d s d' s', I d s d' s' → Sim H (h x d) (h' x d') s s' fun r r' => B r.1.2 ∨ r.1.1 = r'.1.1 ∧ I r.1.2 r.2 r'.1.2 r'.2)
    (c : Prog Q' R' α) {d d'} (i : I d s d' s') :
    Sim H (c.serve h d) (c.serve h' d') s s' fun r r' => B r.1.2 ∨ r.1.1 = r'.1.1 ∧ I r.1.2 r.2 r'.1.2 r'.2 := by
  induction c generalizing d d' s s' with
  | ret a => exact pure (.inr ⟨rfl, i⟩)
  | draw l k ih => exact fun φ ψ e => by simp only [Prog.serve, lawWith, mean_bind]; exact mean_mono _ fun b _ => ih b i φ ψ e
  | ask x k ih =>
    refine (step x d s d' s' i).bind fun r r' y => ?_
    rcases y with b | ⟨e, y⟩
    · exact lost (lv_keeps keep _ b) fun _ _ => .inl
    · rw [← e]; exact ih _ y
end Sim
theorem only_closed {α : Type} (p : Prog Empty Nil α) : Only (fun _ => False) (closed p : Prog Q R α) := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact x.elim
end

/-! ## Pairs -/
variable {Γ : Setting} {π : Suite Γ.ρ} {R₀ : ℕ} {C : Finset (Party Γ.ρ)} {test : Pair → Prop}
theorem named_comm (v : Entries Γ.ρ) (i l) : named v i l = named v l i := by simp [named, min_comm, max_comm]
theorem pair_inj {i l l' : Party Γ.ρ} (a : min i l = min i l') (b : max i l = max i l') : l = l' := by
  simp only [min_def, max_def] at a b; split_ifs at a b <;> first | exact b | exact a | exact b.trans a | exact a.trans b
theorem mixed_inj {i l i' l' : Party Γ.ρ} (h : i ∉ C) (h' : i' ∉ C) (c : l ∈ C) (c' : l' ∈ C) (a : min i l = min i' l') (b : max i l = max i' l') :
    i = i' ∧ l = l' := by
  simp only [min_def, max_def] at a b; split_ifs at a b <;> subst_vars <;> first | exact ⟨rfl, rfl⟩ | contradiction
theorem mixed_mem {i l : Party Γ.ρ} (c : l ∈ C) : min i l ∈ C ∨ max i l ∈ C := by
  simp only [min_def, max_def]; split_ifs; exacts [.inr c, .inl c]
theorem honest_min {i l : Party Γ.ρ} (h : i ∉ C) (h' : l ∉ C) : min i l ∉ C ∧ max i l ∉ C := by
  simp only [min_def, max_def]; split_ifs; exacts [⟨h, h'⟩, ⟨h', h⟩]
theorem deals_inj {i l : Party Γ.ρ} {U} (h : Deals i U) (h' : Deals l U) : i = l := WithTop.coe_injective (h.symm.trans h')
theorem dealer {l : Party Γ.ρ} {U} (h : anyOf (Deals · U) = some l) : Deals l U := by
  unfold anyOf at h; split_ifs at h with e; exact Option.some.inj h ▸ e.choose_spec

/-! ## The relation -/
variable (C) (z : Stock π R₀)
/-- The run of `i` that sent its message in `v`. -/
def owner (d : Desk π test) (v : Entries Γ.ρ) (i : Party Γ.ρ) := anyOf fun y : Body Γ.ρ × (Party Γ.ρ → Shared32) => y.1 = v i ∧ ∃ run, d.first (i, run) = some y
def keyOf (T : Tab (Ora₆.Ans (ρ := Γ.ρ))) (x : Name Γ) (s : Shared32) : Option B32 := T (point C z x s)
/-- The table holds the key of the honest party `i` and the corrupt party `l`. -/
def Keyed (d : Desk π test) (T : Tab (Ora₆.Ans (ρ := Γ.ρ))) (v : Entries Γ.ρ) (i l : Party Γ.ρ) (κ : B32) : Prop :=
  i ∉ C ∧ l ∈ C ∧ ∃ y, owner d v i = some y ∧ keyOf C z T (named v i l) (y.2 l) = some κ
/-- The tables `t` of the first run, against the masks `M` of the board and the tables `t'` of the second. -/
structure Tie (d : Desk π test) (t : Tabs Γ) (M : Name Γ → Option Part) (t' : Tabs Γ) : Prop where
  five : t'.five = t.five
  six : ∀ y, (∀ κ v i l, Keyed C z d t.six v i l κ → y ≠ .mask κ v (min i l) (max i l)) → t'.six y = t.six y
  bound : ∀ κ v i l, Keyed C z d t.six v i l κ → t.six (.mask κ v (min i l) (max i l)) = M (named v i l)
  unread : ∀ v, ∀ i ∉ C, ∀ l ∈ C, (∀ κ, ¬ Keyed C z d t.six v i l κ) → M (named v i l) = none ∧
    ∀ κ, t.six (.mask κ v (min i l) (max i l)) ≠ none → owner d v i = none ∧ (i, (v i).digest) ∈ d.seen
  masks : ∀ x : Name Γ, x.2.1 ∉ C → x.2.2 ∉ C → t.apart (x, none) = M x
  pads : ∀ v U j l, Deals j U → t.apart (named v j l, some U) ≠ none → d.dealt (v, U, l) ≠ none
  dealt : ∀ v U l σ, d.dealt (v, U, l) = some σ → ∃ j ∉ C, Deals j U ∧ ∃ s, d.board.mail (v, U, l) = some s ∧ t.apart (named v j l, some U) = some (σ - s)
  seen : ∀ i run y, d.first (i, run) = some y → (i, y.1.digest) ∈ d.seen
variable {C z} {d d' : Desk π test} {t t' : Tabs Γ} {M : Name Γ → Option Part}
theorem Keyed.inj {T v i l κ κ'} (h : Keyed C z d T v i l κ) (h' : Keyed C z d T v i l κ') : κ = κ' := by
  obtain ⟨-, -, y, a, b⟩ := h; obtain ⟨-, -, y', a', b'⟩ := h'
  cases a.symm.trans a'; exact Option.some.inj (b.symm.trans b')
theorem Tie.congr (h : Tie C z d t M t') (f : d'.first = d.first) (s : d.seen ⊆ d'.seen) (e : d'.dealt = d.dealt)
    (m : ∀ y, d.dealt y ≠ none → d'.board.mail y = d.board.mail y) : Tie C z d' t M t' := by
  have o : owner d' = owner d := by funext v i; simp only [owner, f]
  have k : Keyed C z d' = Keyed C z d := by funext T v i l κ; simp only [Keyed, o]
  refine ⟨h.five, k ▸ h.six, k ▸ h.bound, fun v i a l b c => ?_, h.masks, e ▸ h.pads, fun v U l σ a => ?_, fun i run y a => s (h.seen i run y (f ▸ a))⟩
  · rw [k] at c; rw [o]; exact ⟨(h.unread v i a l b c).1, fun κ x => ((h.unread v i a l b c).2 κ x).imp_right fun y => s y⟩
  · rw [e] at a; rw [m _ (by simp [a])]; exact h.dealt v U l σ a
theorem Tie.tables {u : Tabs Γ} (h : Tie C z d t M t') (a : u.five = t.five) (b : u.six = t.six) (c : u.apart = t.apart) : Tie C z d u M t' :=
  ⟨a ▸ h.five, b ▸ h.six, b ▸ h.bound, b ▸ h.unread, c ▸ h.masks, c ▸ h.pads, c ▸ h.dealt, h.seen⟩
/-- A first message that was not named before. -/
theorem Tie.sent (h : Tie C z d t M t') {i run b s} (n : d.first (i, run) = none) (c : (i, b.digest) ∉ d.seen)
    (f : d'.first = update d.first (i, run) (some (b, s))) (e₁ : d'.seen = insert (i, b.digest) d.seen) (e : d'.dealt = d.dealt)
    (m : d'.board.mail = d.board.mail) : Tie C z d' t M t' := by
  have old {v j} (a : (j, v j) ≠ (i, b)) : owner d' v j = owner d v j := by
    unfold owner; congr; funext y; refine propext (and_congr_right fun x => exists_congr fun r => ?_)
    rw [f]; by_cases q : (j, r) = (i, run)
    · cases q; rw [update_self, n]; simp only [Option.some.injEq, reduceCtorEq, iff_false]; rintro rfl; exact a (by rw [← x])
    · rw [update_of_ne q]
  have new {v j} (a : (j, v j) = (i, b)) : owner d v j = none := dif_neg fun ⟨y, x, r, w⟩ => c (by
    have := h.seen _ _ _ w; rw [x] at this; cases a; exact this)
  have none {v j l} (a : (j, v j) = (i, b)) (p : j ∉ C) (q : l ∈ C) : M (named v j l) = none ∧ ∀ κ, t.six (.mask κ v (min j l) (max j l)) = none := by
    have := h.unread v j p l q fun κ ⟨_, _, y, x, _⟩ => by rw [new a] at x; cases x
    exact ⟨this.1, fun κ => by_contra fun x => c (by have := (this.2 κ x).2; cases a; exact this)⟩
  have up {v j l κ} (a : Keyed C z d t.six v j l κ) : Keyed C z d' t.six v j l κ := by
    obtain ⟨p, q, y, x, w⟩ := a
    exact ⟨p, q, y, (old fun a => by rw [new a] at x; cases x).trans x, w⟩
  refine ⟨h.five, fun y a => h.six y fun κ v j l k => a κ v j l (up k), fun κ v j l k => ?_, fun v j p l q k => ?_, h.masks, e ▸ h.pads,
    by rw [e, m]; exact h.dealt, fun j r y a => ?_⟩
  · by_cases a : (j, v j) = (i, b)
    · rw [(none a k.1 k.2.1).1, (none a k.1 k.2.1).2]
    · exact h.bound κ v j l (by obtain ⟨p, q, y, x, w⟩ := k; exact ⟨p, q, y, old a ▸ x, w⟩)
  · have := h.unread v j p l q fun κ x => k κ (up x)
    refine ⟨this.1, fun κ x => ?_⟩
    by_cases a : (j, v j) = (i, b)
    · exact absurd ((none a p q).2 κ) x
    · rw [old a, e₁]; exact (this.2 κ x).imp_right mem_insert_of_mem
  · rw [e₁]; rw [f] at a; by_cases q : (j, r) = (i, run)
    · cases q; rw [update_self] at a; cases a; exact mem_insert_self ..
    · rw [update_of_ne q] at a; exact mem_insert_of_mem (h.seen _ _ _ a)

end Glaze.Game.Generated.Seal.Join
