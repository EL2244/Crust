import Pingo.Game.Wire.Step.Mild
import Pingo.Game.Wire.Tables.Clash

/-! # Pingo: the toss of one attempt in the mirror -/
noncomputable section
namespace Pingo.Game.Toss
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family} {g : Table Γ} {C : Finset (Party Γ)} {key : KeyOnly.Public} {part : Party Γ → Finset (Party Γ) → Part}
  {s : Mir Γ} {L : Rec Γ}

theorem has_cons {z y : Ora Γ} {a : z.Ans} {v : y.Ans} (h : Rec.Has (⟨.mint z, a⟩ :: L) y v) : y = z ∨ L.Has y v :=
  (List.mem_cons.1 h).imp (fun e => Cal.mint.inj (congrArg Sigma.fst e)) id

theorem mem_pos {α : Type} {c : Prop} [Decidable c] {x y : M Γ α} {r} (h : c) (hr : r ∈ (M.run g (if c then x else y) s L).support) :
    r ∈ (M.run g x s L).support := by rwa [if_pos h] at hr
theorem mem_neg {α : Type} {c : Prop} [Decidable c] {x y : M Γ α} {r} (h : ¬ c) (hr : r ∈ (M.run g (if c then x else y) s L).support) :
    r ∈ (M.run g y s L).support := by rwa [if_neg h] at hr
theorem twist_inj {tr b k} {i i' : Party Γ} (h : (.other (.twist tr b k i) : Ora Γ) = .other (.twist tr b k i')) : i = i' := by
  cases h; rfl

/-- The strings under twist for the parties that `c` marks are minted, and the others are drawn. -/
theorem mints_run (fine : ¬ s.truth.bad) (tr : Dig) (b k : Serial) (c : Party Γ → Prop) {d : ∀ i, Decidable (c i)} : ∀ (l : List (Party Γ)) (L : Rec Γ), l.Nodup →
    ∀ r ∈ (M.run g (l.mapM fun i => @ite (M Γ Γ.tw.W) (c i) (d i) (M.mint (.other (.twist tr b k i))) (M.draw (unif Γ.tw.W))) s L).support,
    r.1.2 = s ∧ List.Forall₂ (fun i v => c i → v = g (.other (.twist tr b k i))) l r.1.1 ∧ L <:+ r.2 ∧
    (∀ i ∈ l, c i → r.2.Has (.other (.twist tr b k i)) (g _)) ∧
    (∀ e ∈ r.2, e ∈ L ∨ ∃ i ∈ l, c i ∧ e = ⟨.mint (.other (.twist tr b k i)), g _⟩) ∧
    (L.Once → (∀ i ∈ l, ∀ a, ¬ L.Has (.other (.twist tr b k i)) a) → r.2.Once)
  | [], L, _, r, hr => by
    obtain rfl := M.mem_pure.1 hr
    exact ⟨rfl, .nil, List.suffix_rfl, by simp, fun _ => .inl, fun h _ => h⟩
  | i :: l, L, nd, r, hr => by
    rw [List.mapM_cons] at hr
    simp only [M.mem_bind, M.mem_pure] at hr
    obtain ⟨a, s₁, L₁, h₁, v, s₂, L₂, h₂, rfl⟩ := hr
    rw [List.nodup_cons] at nd
    by_cases ci : c i
    · cases (M.mem_mint fine).1 (mem_pos ci h₁)
      obtain ⟨e, f, suf, has, new, once⟩ := mints_run fine tr b k c l _ nd.2 _ h₂
      refine ⟨e, .cons (fun _ => rfl) f, (List.suffix_cons _ _).trans suf, ?_, fun e he => ?_, fun o n => once ?_ ?_⟩
      · intro i' hi' c'
        rcases List.mem_cons.1 hi' with rfl | hi'
        exacts [suf.subset List.mem_cons_self, has i' hi' c']
      · rcases new e he with h | ⟨i', hi', h⟩
        · exact (List.mem_cons.1 h).symm.imp id fun h => ⟨i, List.mem_cons_self, ci, h⟩
        · exact .inr ⟨i', List.mem_cons_of_mem _ hi', h⟩
      · exact Rec.once_mint.2 ⟨n i List.mem_cons_self, o⟩
      · intro i' hi' a h
        rcases has_cons h with h | h
        · cases h; exact nd.1 hi'
        · exact n i' (List.mem_cons_of_mem _ hi') a h
    · obtain ⟨_, -, h₁⟩ := M.mem_draw.1 (mem_neg ci h₁)
      cases h₁
      obtain ⟨e, f, suf, has, new, once⟩ := mints_run fine tr b k c l _ nd.2 _ h₂
      refine ⟨e, .cons (fun h => (ci h).elim) f, suf, ?_, fun e he => ?_, fun o n => once o fun i' hi' => n i' (List.mem_cons_of_mem _ hi')⟩
      · intro i' hi' c'
        rcases List.mem_cons.1 hi' with rfl | hi'
        exacts [(ci c').elim, has i' hi' c']
      · exact (new e he).imp id fun ⟨i', hi', h⟩ => ⟨i', List.mem_cons_of_mem _ hi', h⟩

/-- The strings of the cheaters are set in the table. -/
theorem programs_run (Y : Layout Γ) (tr : Dig) (b k : Serial) (ω : Party Γ → Γ.tw.W)
    (hω : ∀ p, Y.S p ∈ C → ω (Y.S p) = g (.other (.twist tr b k (Y.S p)))) (l : List (Place Γ)) :
    ∀ r ∈ (M.run g (l.forM fun p => if Y.S p ∈ C then M.program (.twist tr b k (Y.S p)) (ω (Y.S p)) else pure ()) s L).support,
    r.2 = L ∧ ∃ t, r.1.2 = { s with book := { s.book with table := t } } ∧
      (∀ z, t z = s.book.table z ∨ ∃ p, Y.S p ∈ C ∧ z = .other (.twist tr b k (Y.S p)) ∧ t z = some (g z)) ∧
      ∀ p ∈ l, Y.S p ∈ C → t (.other (.twist tr b k (Y.S p))) = some (g _) := by
  refine M.forM_inv (fun l s' L' => L' = L ∧ ∃ t, s' = { s with book := { s.book with table := t } } ∧
      (∀ z, t z = s.book.table z ∨ ∃ p, Y.S p ∈ C ∧ z = .other (.twist tr b k (Y.S p)) ∧ t z = some (g z)) ∧
      ∀ p ∈ l, Y.S p ∈ C → t (.other (.twist tr b k (Y.S p))) = some (g _)) l ?_ ⟨rfl, _, rfl, fun _ => .inl rfl, by simp⟩
  rintro l₁ p l₂ _ _ - ⟨rfl, t, rfl, h₁, h₂⟩ r hr
  by_cases c : Y.S p ∈ C
  · rw [if_pos c, M.mem_program] at hr
    subst hr
    refine ⟨rfl, _, rfl, fun z => ?_, fun q hq cq => ?_⟩
    · by_cases e : z = .other (.twist tr b k (Y.S p))
      · subst e; exact .inr ⟨p, c, rfl, by rw [update_self, hω p c]⟩
      · rw [update_of_ne e]; exact h₁ z
    · by_cases e : q = p
      · subst e; rw [update_self, hω q c]
      · rw [update_of_ne fun h => e (Y.S.injective (twist_inj h))]
        exact h₂ q (by simpa [e] using hq) cq
  · rw [if_neg c, M.mem_pure] at hr
    subst hr
    refine ⟨rfl, t, rfl, h₁, fun q hq cq => h₂ q ?_ cq⟩
    rcases List.mem_append.1 hq with h | h
    exacts [h, absurd (List.mem_singleton.1 h ▸ cq) c]

/-- The toss of attempt `k` of block `b` on what the cheaters fixed. -/
theorem toss_run (fine : ¬ s.truth.bad) (T : Tabs g C key s L) {pid tr : Dig} {Y : Layout Γ} {b k : Serial} (x : Place Γ → Fixed)
    (hY : s.ledger.layout pid = some Y) (live : s.book.live pid = some tr)
    (ok : s.ledger.Allows C s.truth.tapes s.truth.pick (.toss pid b k x)) (new : ∀ i a, ¬ L.Has (.other (.twist tr b k i)) a) :
    ∀ r ∈ (M.run g (do
      let ω ← M.inner C key part (.toss pid b k x)
      (List.finRange _).forM fun p => if Y.S p ∈ C then M.program (.twist tr b k (Y.S p)) (ω (Y.S p)) else pure ()) s L).support,
    ∃ t ω, r.1.2 = { s with book := { s.book with table := t }, ledger := ⟨.toss pid b k x, ω⟩ :: s.ledger } ∧
      (∀ z a, s.book.table z = some a → t z = some a) ∧ L <:+ r.2 ∧ Tabs g C key r.1.2 r.2 ∧
      (∀ p, Y.S p ∈ C → r.2.Has (.other (.twist tr b k (Y.S p))) (ω (Y.S p))) ∧
      ∀ z a, r.2.Has z a → L.Has z a ∨ ∃ i, z = .other (.twist tr b k i) := by
  intro r hr
  obtain ⟨ω, s₁, L₁, h₁, hr'⟩ := M.mem_bind.1 hr
  clear hr
  obtain ⟨ω', s₂, L₂, h₂, e⟩ := (M.mem_inner ok).1 h₁
  cases e
  rw [M.truth, M.book_seq, live, Option.getD_some] at h₂
  obtain ⟨v, s₃, L₃, h₃, h₂⟩ := M.mem_bind.1 h₂
  cases M.mem_pure.1 h₂
  obtain ⟨e, f, suf, has, fresh, once⟩ := mints_run fine tr b k (fun i => i ∈ C ∧ ∃ L ∈ s.ledger.layout pid, ∃ p, L.S p = i) _ L (List.nodup_finRange _) _ h₃
  dsimp only at e f suf has fresh once
  subst e
  have hc : ∀ p, Y.S p ∈ C → Y.S p ∈ C ∧ ∃ L ∈ s₂.ledger.layout pid, ∃ q, L.S q = Y.S p := fun p c => ⟨c, Y, hY, p, rfl⟩
  have hω : ∀ p, Y.S p ∈ C → v.getD (Y.S p) (Classical.arbitrary _) = g (.other (.twist tr b k (Y.S p))) := fun p c => by
    have len := f.length_eq
    have := List.forall₂_iff_get.1 f |>.2 (Y.S p) (by simp) (by simp [← len])
    rw [List.get_finRange] at this
    rw [List.getD_eq_getElem _ _ (by simp [← len])]
    exact this (hc p c)
  obtain ⟨e', t, e, h₄, h₅⟩ := programs_run (C := C) Y tr b k (fun i => v.getD i (Classical.arbitrary _)) hω _ r hr'
  subst e'
  have keep : ∀ z a, s₂.book.table z = some a → t z = some a := fun z a h =>
    (h₄ z).elim (·.trans h) fun ⟨_, _, _, h'⟩ => h'.trans (congrArg some (T.mints _ _ (T.table _ _ h)).symm)
  have fresh' : ∀ z a, r.2.Has z a → L.Has z a ∨ ∃ p, Y.S p ∈ C ∧ z = .other (.twist tr b k (Y.S p)) ∧ a = g z := fun z a h => by
    rcases fresh _ h with h | ⟨i, -, ⟨c, Y', hY', p, rfl⟩, h⟩
    · exact .inl h
    · cases hY.symm.trans hY'; cases h; exact .inr ⟨p, c, rfl, rfl⟩
  have mild : Mild s₂ r.1.2 := by
    rw [e]; exact ⟨keep, rfl, .cons (x := .toss pid b k x) _ trivial _, rfl, rfl⟩
  refine ⟨t, _, e, keep, suf, mild.tabs T suf ?_ ?_ (once T.once fun i _ => new i) ?_ ?_ ?_ ?_, fun p c => ?_, fun z a h => ?_⟩
  · exact fun z a h => (fresh' z a h).elim (T.mints z a) fun ⟨_, _, _, h⟩ => h
  · intro y a h
    rcases fresh _ h with h | ⟨_, _, _, h⟩
    exacts [T.hashes y a h, nomatch h]
  · rw [e]; intro z a h
    rcases h₄ z with h' | ⟨p, c, rfl, h'⟩
    · exact suf.subset (T.table z a (h'.symm.trans h))
    · cases h'.symm.trans h; exact has _ (List.mem_finRange _) (hc p c)
  · rw [e]; intro z a h
    refine (fresh' z a h).imp id ?_
    rintro ⟨p, c, rfl, rfl⟩; exact h₅ p (List.mem_finRange _) c
  · intro y h
    have h' : s₂.Hit C y := by
      by_cases ty : turns y
      · rw [e] at h
        rcases y with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ <;> first | exact ty.elim | skip
        simpa [Mir.Hit, Ledger.Tossed] using h
      · exact (mild.hit ty).1 h
    rw [e]
    rcases h₄ (.other y) with h₆ | ⟨p, c, h₆, -⟩
    · exact h₆.trans (T.missed y h')
    · cases h₆; exact h'.elim
  · rw [e]; intro y h
    rcases h₄ (.other y) with h₆ | ⟨p, c, h₆, -⟩
    · refine (T.calls y (h₆ ▸ h)).imp id fun m => ?_
      rcases y with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ <;> first | exact m | simpa [Mir.Made] using m
    · cases h₆; exact .inr trivial
  · rw [hω p c]; exact has _ (List.mem_finRange _) (hc p c)
  · exact (fresh' z a h).imp id fun ⟨p, _, h, _⟩ => ⟨_, h⟩
end Pingo.Game.Toss
