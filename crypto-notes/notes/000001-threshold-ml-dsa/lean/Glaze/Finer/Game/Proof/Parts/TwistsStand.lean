import Glaze.Finer.Game.Statement.Twists
import Glaze.Finer.Game.Proof.Parts.TwistsTools
-- A copy of `Glaze.Game.Proof.Parts.TwistsStand` for cells of 11 bits and more signers.
/-! # The simulator of the pools on a table with further twists that it does not read -/
noncomputable section
namespace Glaze.Game.OnParts
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical
open Finset hiding image
variable {Γ : Setting}

abbrev Point (Γ : Setting) := Dig × Party Γ.ρ × ℕ
variable (W : Point Γ → Option (Twist Γ.R)) (F : Point Γ → Prop)
def extra : (z : Ora₂ Γ) → Option z.Ans | .tossOut s l n => W (s, l, n) | _ => none
/-- The table with the twists of `W` where it holds none. -/
def patch (g : Stand Γ) : Stand Γ := { g with table := fun z => (extra W z).elim (g.table z) fun v => (g.table z).or (some v) }
theorem patch_table (g : Stand Γ) (z) : (patch W g).table z = (g.table z).or (extra W z) := by
  simp only [patch]; cases extra W z <;> simp
theorem patch_write (g : Stand Γ) {i : DecidableEq (Ora₂ Γ)} (z v) :
    (patch W { g with table := @update _ _ i g.table z (some v) }).table = @update _ _ i (patch W g).table z (some v) := by
  funext y
  by_cases e : y = z
  · subst e; simp [patch_table]
  · simp [patch_table, e]
/-- The second state is the first with the further twists, and none of them is new at a point of `F`. -/
def Tied (g g₀ : Stand Γ) : Prop := g₀ = patch W g ∧ ∀ y, F y → g.table (.tossOut y.1 y.2.1 y.2.2) ≠ none ∨ W y = none
def Fits : (Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ → Prop | .inl (.inr (.inr (.tossOut s l n))) => F (s, l, n) | _ => True
variable {W F} {g g₀ : Stand Γ}
theorem Tied.write (h : Tied W F g g₀) {i : DecidableEq (Ora₂ Γ)} (z v) :
    Tied W F { g with table := @update _ _ i g.table z (some v) } { g₀ with table := @update _ _ i g₀.table z (some v) } := by
  obtain ⟨rfl, k⟩ := h
  refine ⟨by rw [← patch_write]; rfl, fun y hy => (k y hy).imp_left fun a => ?_⟩
  by_cases e : Ora₂.tossOut y.1 y.2.1 y.2.2 = z
  · subst e; simp
  · simpa [e] using a
theorem twin_read (h : Tied W F g g₀) (z : Ora₂ Γ) (f : Fits F (.inl (.inr (.inr z)))) :
    Twin (fun a b => a.1 = b.1 ∧ Tied W F a.2 b.2) (g.read z) (g₀.read z) := by
  have e : g₀.table z = g.table z := by
    rw [h.1, patch_table]
    cases z
    case tossOut s l n =>
      rcases h.2 _ f with a | a
      · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 a
        exact hv ▸ rfl
      · exact (congrArg _ a).trans (Option.or_none)
    all_goals exact Option.or_none
  unfold Stand.read
  rw [e]
  cases g.table z
  exacts [.both _ fun v => ⟨rfl, h.write z v⟩, .pure ⟨rfl, h⟩]
theorem twin_hidden (h : Tied W F g g₀) (z : Ora₂ Γ) : Twin (fun a b => a.1 = b.1 ∧ Tied W F a.2 b.2) (g.readHidden z) (g₀.readHidden z) := by
  obtain ⟨rfl, k⟩ := h
  unfold Stand.readHidden
  show Twin _ _ (Option.elim (g.hidden z) _ _)
  cases g.hidden z
  exacts [.both _ fun v => ⟨rfl, rfl, k⟩, .pure ⟨rfl, rfl, k⟩]
variable (C : Finset (Party Γ.ρ))
theorem twin_below (c) (y) (g g₀ : Stand Γ) (f : Fits F y) (h : Tied W F g g₀) :
    Twin (fun a b => a.1 = b.1 ∧ Tied W F a.2 b.2) (below C c y g) (below C c y g₀) := by
  rcases y with (y | y | z) | y
  · exact .both _ fun _ => ⟨rfl, h⟩
  · exact .both _ fun _ => ⟨rfl, h⟩
  · cases z
    case tossOut s l n =>
      have e : g₀.tossed = g.tossed := h.1 ▸ rfl
      simp only [below, e]
      refine .after _ fun w => ?_
      cases w
      exacts [twin_read h _ f, .pure ⟨rfl, h⟩]
    case pads key id a b n => simp only [below]; split; exacts [twin_hidden h (.pads 0 id a b n), twin_read h _ f]
    case checkPad key id v a b => simp only [below]; split; exacts [twin_hidden h (.checkPad 0 id v a b), twin_read h _ f]
    all_goals exact twin_read h _ f
  · obtain ⟨rfl, k⟩ := h
    exact .both _ fun _ => ⟨rfl, rfl, k⟩
theorem twin_complete (k st id p) (h : Tied W F g g₀) : Twin (Tied W F) (complete C k st id p g) (complete C k st id p g₀) := by
  have h' := h
  obtain ⟨rfl, j⟩ := h
  unfold complete
  split
  · next c =>
    rw [dif_pos (by exact c)]
    refine .after _ fun _ => .after _ fun _ => .after _ fun _ => .after _ fun _ => .pure ?_
    refine ⟨?_, (h'.write _ _).2⟩
    show Stand.mk .. = Stand.mk ..
    congr 1
    exact (patch_write W g _ _).symm
  · next c => rw [dif_neg (by exact c)]; exact .pure h'
theorem twin_ahead (i run x) (h : Tied W F g g₀) : Twin (Tied W F) (ahead i run x g) (ahead i run x g₀) := by
  obtain ⟨rfl, j⟩ := h
  rcases x with t | x
  · exact .both _ fun _ => ⟨rfl, j⟩
  cases x
  case score => exact .both _ fun y => by cases y <;> exact ⟨rfl, j⟩
  all_goals exact .pure ⟨rfl, j⟩

/-- The twists of block `b` of the pool `id` lie in `F`. -/
def Covers (F : Point Γ → Prop) (s : Rounds Γ) (id : B32) (b : ℕ) : Prop := ∀ p ∈ s id, ∀ l (k : Fin Γ.ρ.K), F (p.seed, l, number b k)
/-- The operations of Prove and Answer on this block. -/
def Near (id : B32) (b : ℕ) : Op Γ → Prop
  | .prove id' n .. | .respond id' _ n .. | .check id' (n, _) => id' = id ∧ ∃ k : Fin Γ.ρ.K, n = number b k
  | _ => False
theorem within_members {Q α : Type} {R : Q → Type} {G : Q → Prop} {S : Finset (Party Γ.ρ)} {d : α} {f : Party Γ.ρ → Prog Q R α}
    (h : ∀ l, Within G (f l)) : Within G (forMembers S d f) := .each fun l => .ite (h l) .done
theorem near_prove (k i run id b n os l) : Within (Near id b) (control (Γ := Γ) k i run (.inr (.prove id b n os)) l) := by
  simp only [control]
  split
  · split
    · split
      · exact .ite (.bind (.call ⟨rfl, n, rfl⟩) fun _ => .ite .done .done) .done
      · exact .done
    · exact .done
  · exact .done
theorem near_answer (k i run id b l) : Within (Near id b) (control (Γ := Γ) k i run (.inr (.answer id b)) l) := by
  simp only [control]
  split
  · split
    · next n _ _ _ =>
      refine .bind (within_members fun _ => ?_) fun _ => .ite (.bind ?_ fun _ => .done) .done <;> exact .ask ⟨rfl, n, rfl⟩ fun _ => .ret
    · exact .done
  · exact .done
variable (i : Party Γ.ρ) (run : ℕ) (pair : Party Γ.ρ → B32)
theorem fits_adapt (sent) (y : Ask Γ) (s : Rounds Γ) (h : ∀ id n l ct c o, y = .check id (n, l, ct, c, o) → sent l ≠ none → ∀ p ∈ s id, F (p.seed, l, n))
    (h₁ : ¬ y matches .twist ..) (h₂ : ¬ y matches .prove ..) : Within (Fits F) (adapt i pair sent (.inr y) s) := by
  cases y
  case join id S B =>
    refine .ask trivial fun u => ?_
    cases u
    · exact .ret
    refine Within.bind (.each fun _ => within_members fun _ => ?_) fun _ => .done
    exact .ask trivial fun _ => .ret
  case twist => exact absurd rfl h₁
  case prove => exact absurd rfl h₂
  case check id x =>
    obtain ⟨n, l, ct, c, o⟩ := x
    simp only [adapt, Ask.pool]
    rcases e : s id with _ | p
    · exact .done
    rcases e' : sent l with _ | ℓ
    · simp only [e']; exact .done
    · simp only [e']
      exact .ask (h _ _ _ _ _ _ rfl (by simp [e']) p e) fun _ => .ask trivial fun _ => .ret
  case enter id e =>
    simp only [adapt, Ask.pool]
    cases s id
    exacts [.done, .ask trivial fun _ => .draw fun _ => .draw fun _ => .ask trivial fun _ => .ask trivial fun _ => .ret]
  case tag id => simp only [adapt, Ask.pool]; cases s id <;> exact .done
  case share id _ => simp only [adapt, Ask.pool]; cases s id <;> exact .done
  case toss => simp only [adapt, Ask.pool]; exact .done
/-- Rounds alike, and tied tables. -/
def Tied₂ (W : Point Γ → Option (Twist Γ.R)) (F : Point Γ → Prop) (s s₀ : Rounds Γ × Stand Γ) : Prop := s.1 = s₀.1 ∧ Tied W F s.2 s₀.2
theorem twin_own (sent) (y : Ask Γ) {s s₀ : Rounds Γ × Stand Γ} (h : Tied₂ W F s s₀) (f : Within (Fits F) (adapt i pair sent (.inr y) s.1)) :
    Twin (fun a b => a.1 = b.1 ∧ Tied₂ W F a.2 b.2)
      ((fun r => (r.1.1, r.1.2, r.2)) <$> (adapt i pair sent (.inr y) s.1).serve (below C (some i)) s.2)
      ((fun r => (r.1.1, r.1.2, r.2)) <$> (adapt i pair sent (.inr y) s₀.1).serve (below C (some i)) s₀.2) :=
  h.1 ▸ (Twin.serve (twin_below C _) f h.2).map fun _ _ e => ⟨congrArg (·.1) e.1, congrArg (·.2) e.1, e.2⟩
theorem twin_relay (sent x) (y : Op Γ) (s s₀ : Rounds Γ × Stand Γ) (h : Tied₂ W F s s₀)
    (hc : ∀ id n l ct c o, y = .check id (n, l, ct, c, o) → sent l ≠ none → ∀ p ∈ s.1 id, F (p.seed, l, n))
    (hp : ∀ id n ct c o, y = .prove id n ct c o → (∃ id b k os, x = .inr (.prove id b k os)) → ∀ p ∈ s.1 id, F (p.seed, i, n))
    (hr : ∀ id S n ct c os, y = .respond id S n ct c os → (∃ id b, x = .inr (.answer id b)) → ∀ p ∈ s.1 id, ∀ l, F (p.seed, l, n)) :
    Twin (fun a b => a.1 = b.1 ∧ Tied₂ W F a.2 b.2) (relay C i run pair sent x y s) (relay C i run pair sent x y s₀) := by
  obtain ⟨s, g⟩ := s
  obtain ⟨_, _⟩ := s₀
  obtain ⟨rfl, rfl, j⟩ := h
  have h : Tied₂ W F (s, g) (s, patch W g) := ⟨rfl, rfl, j⟩
  cases y
  case join id S B =>
    refine (twin_own C i pair sent (.join id S B) h (fits_adapt i pair sent _ _ nofun nofun nofun)).bind
      fun ⟨ok, s, g⟩ ⟨_, _, _⟩ ⟨e, e', e'', j⟩ => ?_
    cases e; cases e'; cases e''
    cases ok
    · simp only [Bool.false_eq_true, if_false, pure_bind, reduceCtorEq]
      exact .pure ⟨rfl, rfl, rfl, j⟩
    simp only [if_true]
    refine .after _ fun y => ?_
    split
    · refine Twin.map (twin_own (W := W) (F := F) C i pair sent (.enter id fun _ => none) (s := (s, _)) (s₀ := (s, _)) ?_ (fits_adapt i pair sent _ _ nofun nofun nofun)) fun _ _ e => ?_
      exacts [⟨rfl, rfl, j⟩, ⟨rfl, e.2⟩]
    · exact .pure ⟨rfl, rfl, rfl, j⟩
  case tag id =>
    refine (twin_own C i pair sent (.tag id) h (fits_adapt i pair sent _ _ nofun nofun nofun)).bind fun ⟨t, _⟩ ⟨_, _⟩ ⟨e, j⟩ => ?_
    cases e
    dsimp only
    split
    exacts [.after _ fun _ => .pure ⟨rfl, j⟩, .pure ⟨rfl, j⟩]
  case check id y =>
    exact twin_own C i pair sent (.check id y) h (fits_adapt i pair sent _ _ (fun _ _ _ ct c o e => hc _ _ _ ct c o (by cases e; rfl)) nofun nofun)
  case score id S n c =>
    simp only [relay]
    split
    exacts [.after _ fun _ => .pure ⟨rfl, h⟩, .pure ⟨rfl, h⟩]
  case prove id n ct c o =>
    simp only [relay]
    split
    · next p e =>
      refine .after _ fun _ => .after _ fun _ => ?_
      split
      · exact .pure ⟨rfl, h⟩
      refine (twin_below C none (.inl (.inr (.inr (.tossOut p.seed i n)))) _ _ (hp _ _ _ _ _ rfl ⟨_, _, _, _, rfl⟩ p e) h.2).bind
        fun ⟨_, _⟩ ⟨_, _⟩ ⟨e, e', j⟩ => ?_
      cases e; cases e'
      exact .pure ⟨rfl, rfl, rfl, j⟩
    · exact .pure ⟨rfl, h⟩
  case respond id S n ct c os =>
    simp only [relay]
    split
    · next p e =>
      refine .after _ fun t => ?_
      refine Twin.bind (r := Eq) (Twin.of_eq (congrArg (forMembers (M := OnCheck Γ) (S ∩ C) none) (funext fun l => ?_))) fun _ _ _ =>
        .both _ fun y => by split <;> exact ⟨rfl, h⟩
      refine Twin.same (Twin.bind (twin_below C none (.inl (.inr (.inr (.tossOut p.seed l n)))) _ _ (hr _ _ _ _ _ _ rfl ⟨_, _, rfl⟩ p e l) h.2)
        fun ⟨_, _⟩ ⟨_, _⟩ ⟨e, _⟩ => ?_)
      cases e; exact .refl _
    · exact .pure ⟨rfl, h⟩
  all_goals exact .both _ fun y => by first | exact ⟨rfl, h⟩ | (split <;> exact ⟨rfl, h⟩)

end Glaze.Game.OnParts
