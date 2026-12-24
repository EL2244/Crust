import Seed.Proof.LockManyBound
import Seed.Witness.Controls
import Seed.Witness.MoreTimelock
/-! # The game with many messages can be played, and a named row must stay closed

The runs are on the setup of the specification (N = 25, f = 8, T = 17). -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Witness.Many
open Classical Finset Common Setup Seed.Keys Seed.Timelock

section General
variable {S U V P K Y Lb C : Type} {p : Setup Keys.Zp S U V P} {k : Timelock.Kem C} {keyed : V → Prop} {Q : ℕ}
/-- The session s has its dealing, nothing is shown or tested but tails, and every row is safe. -/
def Clean (s : S) (γ : p.State K) : Prop :=
  γ.deal s ≠ none ∧ γ.tails = ∅ ∧ γ.seedTests = ∅ ∧ ∀ z : S × V, Safe γ z.1 z.2 true
/-- The state with one more tested tail. -/
def tested (s : S) (v : V) (γ : p.State K) : p.State K := { γ with tailTests := insert (s, v) γ.tailTests }
theorem mem_tested (s : S) (v : V) (γ : p.State K) : (s, v) ∈ (tested s v γ).tailTests := mem_insert_self _ _
theorem mem_tested_of {s : S} {v : V} {γ : p.State K} {z : S × V} (h : z ∈ γ.tailTests) :
    z ∈ (tested s v γ).tailTests := mem_insert_of_mem h
theorem name_clean {s : S} {v : V} {σ : p.ManyState K Lb C} (h : Clean s σ.game) (hk : keyed v) :
    nameRow keyed s v σ = (true, { σ with game := tested s v σ.game }) := by
  have hm : move σ.game (.testTail s v) = tested s v σ.game := by
    simp only [move]; exact if_pos ⟨h.1, by simp [h.2.1]⟩
  have := Late.step_take σ.game (.testTail s v) (by rw [hm]; exact h.2.2.1) (by rw [hm]; exact fun z _ => h.2.2.2 z)
  simp only [nameRow, hk, if_true, this, hm, mem_tested, decide_true]
theorem challenge_taken {side : Fin Q → Bool} {d : p.ManyDraws K Y Lb C Q} {s : S} {v : V} {l : Lb} {M₀ M₁ : Word}
    {σ : p.ManyState K Lb C} {y : Ek × Keys.Vec} (h1 : σ.sent.length < Q) (h2 : (s, v) ∈ σ.game.tailTests)
    (hy : d.key k s v = some y) : ∃ b, manyHost k keyed side d (.challenge s v l M₀ M₁) σ =
      (some b, { σ with sent := σ.sent ++ [((s, v), l, b)] }) ∧
      b = sealMsg (d.tables s v) (k.encaps y.1 (d.coins ⟨_, h1⟩)) l (if side ⟨_, h1⟩ then M₁ else M₀) :=
  ⟨_, by simp only [manyHost, dif_pos (And.intro h1 h2), hy], rfl⟩
/-- A challenge on a row that is not named is refused. -/
theorem unnamed_refused (side : Fin Q → Bool) (d : p.ManyDraws K Y Lb C Q) {s : S} {v : V} (l : Lb) (M₀ M₁ : Word)
    {σ : p.ManyState K Lb C} (h : (s, v) ∉ σ.game.tailTests) :
    manyHost k keyed side d (.challenge s v l M₀ M₁) σ = (none, σ) := dif_neg fun e => h e.2
/-- A row whose tail was shown cannot be named. -/
theorem shown_refused {s : S} {v : V} {σ : p.ManyState K Lb C} (h : (s, v) ∈ σ.game.tails)
    (h' : (s, v) ∉ σ.game.tailTests) : (nameRow keyed s v σ).1 = false := by
  have hm : move σ.game (.testTail s v) = σ.game := by simp only [move]; exact if_neg fun e => e.2 h
  have : step σ.game Safe (.testTail s v) = σ.game := by unfold step; rw [hm, ite_self]
  unfold nameRow
  split_ifs
  · simp only [this, h', decide_false]
  · rfl
end General

variable {U V Lb C : Type} {row : U → V} {keyed : V → Prop} (k : Timelock.Kem C)
abbrev Adv (row : U → V) (keyed : V → Prop) (Lb C α : Type) :=
  Prog ((text row keyed).ManyCall Key Lb C) (ManyCall.Reply Key) α
/-- The state after the dealing. -/
def dealtGame : (text row keyed).State Key := { deal := fun _ => some deal }
theorem deal_step : step ({} : (text row keyed).State Key) Safe (.deal () deal) = dealtGame := by
  have m : move ({} : (text row keyed).State Key) (.deal () deal) = dealtGame := by
    simp only [move, deal_ok, and_self, if_true, dealtGame]
    congr 1
    funext u
    simp only [Function.update_self]
  rw [step_free (by rw [m]; rfl) (by rw [m]; rfl), m]
theorem dealt_clean : Clean () (dealtGame (row := row) (keyed := keyed)) :=
  ⟨by simp [dealtGame], rfl, rfl, fun z => ⟨by simp [dealtGame], by simp [dealtGame, text]⟩⟩
theorem deal_host {Q : ℕ} (side : Fin Q → Bool) (d : (text row keyed).ManyDraws Key Key Lb C Q) : ∃ a,
    manyHost k keyed side d (.game (.deal () deal)) {} = (a, ⟨dealtGame, []⟩) :=
  ⟨_, by simp only [manyHost, deal_step]; rfl⟩

/-- Sees two rows' keys, names both, and asks for three challenges, two of them on one row. -/
def three (v w : V) (l : Lb) : Adv row keyed Lb C Bool :=
  .ask (.game (.deal () deal)) fun _ => .ask (.keys () v) fun _ => .ask (.keys () w) fun _ =>
    .ask (.name () v) fun _ => .ask (.name () w) fun _ => .ask (.challenge () v l 0 1) fun a =>
      .ask (.challenge () w l 0 1) fun b => .ask (.challenge () v l 0 1) fun c => .ret (a.isSome && b.isSome && c.isSome)

/-- Where the tail of a named row is shown on request, against the rule. -/
def leakyHost {Q : ℕ} (side : Fin Q → Bool) (d : (text row keyed).ManyDraws Key Key Lb C Q) :
    (x : (text row keyed).ManyCall Key Lb C) → (text row keyed).ManyState Key Lb C →
      x.Reply Key × (text row keyed).ManyState Key Lb C
  | .game (.tail s v), σ => ((σ.game.deal s).map fun D => (point d.game s D v 0).2, σ)
  | x, σ => manyHost k keyed side d x σ
/-- Names a row, asks for a challenge and the tail, and removes the mask with the secret that offset and tail give. -/
def reader (v : V) (l : Lb) : Adv row keyed Lb C Bool :=
  .ask (.game (.deal () deal)) fun _ => .ask (.name () v) fun _ => .ask (.keys () v) fun r =>
    .ask (.challenge () v l 0 1) fun b => .ask (.game (.tail () v)) fun t =>
      match r.bind (·.2), b, t with
      | some y, some b, some t =>
        .ask (.mask (k.decaps ((rho y.1, y.2.1), unpack (y.2.2 + tail205 _ t)) 0 b.1, b.2.1)) fun μ =>
          .ret (decide (b.2.2 - μ = 1))
      | _, _, _ => .ret false

variable [Fintype U] [Fintype V] [Fintype C] [Fintype Lb]
/-- All three challenges are answered whenever both rows have keys. -/
theorem three_answered {v w : V} (hv : keyed v) (hw : keyed w) (l : Lb) :
    share (fun z : (text row keyed).ManyDraws Key Key Lb C 3 × Bool => (z.1.key k () v).isSome ∧ (z.1.key k () w).isSome) ≤
      chance (fun z : (text row keyed).ManyDraws Key Key Lb C 3 × Bool => manyHost k keyed (fun _ => z.2) z.1) {}
        (three v w l) fun b _ σ => b = true ∧ σ.sent.length = 3 := by
  refine le_chance_of_runs fun z hz => ?_
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hz.1
  obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.1 hz.2
  obtain ⟨a, e₀⟩ := deal_host k (fun _ => z.2) z.1
  let γ : (text row keyed).State Key := tested () w (tested () v dealtGame)
  have m : ((), v) ∈ γ.tailTests := mem_tested_of (mem_tested ..)
  obtain ⟨b₁, e₁, -⟩ := challenge_taken (keyed := keyed) (side := fun _ => z.2) (l := l) (M₀ := 0) (M₁ := 1)
    (σ := ⟨γ, []⟩) (by simp) m hy
  obtain ⟨b₂, e₂, -⟩ := challenge_taken (keyed := keyed) (side := fun _ => z.2) (l := l) (M₀ := 0) (M₁ := 1)
    (σ := ⟨γ, [] ++ [(((), v), l, b₁)]⟩) (by simp) (mem_tested ..) hy'
  obtain ⟨b₃, e₃, -⟩ := challenge_taken (keyed := keyed) (side := fun _ => z.2) (l := l) (M₀ := 0) (M₁ := 1)
    (σ := ⟨γ, [] ++ [(((), v), l, b₁)] ++ [(((), w), l, b₂)]⟩) (by simp) m hy
  exact ⟨_, .step e₀ (.step rfl (.step rfl (.step (name_clean dealt_clean hv) (.step (name_clean dealt_clean hw)
    (.step e₁ (.step e₂ (.step e₃ (.ret ..)))))))), rfl, rfl⟩

/-- Secrecy fails if the tail of a named row is shown: the bit is read whenever the row has a key and the challenge
decrypts. -/
theorem needs_closed {v : V} (hv : keyed v) (l : Lb) :
    share (fun z : (text row keyed).ManyDraws Key Key Lb C 1 × Bool => ∃ y ∈ z.1.key k () v,
      k.dec y.2 (k.encaps y.1 (z.1.coins 0)).2 = z.1.coins 0) ≤
      chance (fun z : (text row keyed).ManyDraws Key Key Lb C 1 × Bool => leakyHost k (fun _ => z.2) z.1) {}
        (reader k v l) fun b z _ => b = z.2 := by
  refine le_chance_of_runs fun z ⟨y, hy, hdec⟩ => ?_
  obtain ⟨a, e₀⟩ := deal_host k (fun _ => z.2) z.1
  let γ : (text row keyed).State Key := tested () v dealtGame
  obtain ⟨b, e₁, eb⟩ := challenge_taken (keyed := keyed) (side := fun _ => z.2) (l := l) (M₀ := 0) (M₁ := 1)
    (σ := ⟨γ, []⟩) (by simp) (mem_tested ..) hy
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hy
  have hd : γ.deal () = some deal := rfl
  replace hy : z.1.key k () v = some (k.keyOf (rho (z.1.rows () v).2) x) := hy
  have e₂ : leakyHost k (fun _ => z.2) z.1 (.keys () v) ⟨γ, []⟩ = (some (fun i => (z.1.rows () v).1 i * (z.1.rows () v).1 i,
      some ((z.1.rows () v).2, (k.keyOf (rho (z.1.rows () v).2) x).1.2,
        pack (x 0) - tail205 _ (point z.1.game () deal v 0).2)), ⟨γ, []⟩) := by
    simp only [leakyHost, manyHost, hv, if_true, hd, hy, Option.map_some, Timelock.Kem.keyOf]
  have e₃ : leakyHost k (fun _ => z.2) z.1 (.game (.tail () v)) ⟨γ, [] ++ [(((), v), l, b)]⟩ =
      (some (point z.1.game () deal v 0).2, ⟨γ, [] ++ [(((), v), l, b)]⟩) := by
    simp only [leakyHost, hd, Option.map_some]
  refine ⟨_, .step e₀ (.step (name_clean dealt_clean hv) (.step e₂ (.step e₁ (.step e₃ (.step rfl (.ret ..)))))), ?_⟩
  have hκ : k.decaps (k.keyOf (rho (z.1.rows () v).2) x) 0 b.1 =
      (k.encaps (k.keyOf (rho (z.1.rows () v).2) x).1 (z.1.coins 0)).1 := by
    rw [eb]
    simp only [sealMsg, Timelock.Kem.decaps]
    erw [hdec]
    exact if_pos rfl
  simp only [sub_add_cancel, unpack_pack (secret_range _ x hx 0)]
  erw [hκ]
  rw [eb]
  have h01 : (0 : Word) ≠ 1 := zero_ne_one
  cases z.2 <;> simp [sealMsg, ManyDraws.tables, h01]
end Seed.Witness.Many
