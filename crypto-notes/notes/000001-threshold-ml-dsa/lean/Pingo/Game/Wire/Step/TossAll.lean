import Pingo.Game.Wire.Step.TossOne
import Pingo.Game.Wire.Step.Descend
import Pingo.Game.Wire.Frame.Order

/-! # Pingo: the tosses of all attempts at a first opening -/
noncomputable section
namespace Pingo.Game.Toss
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family} {g : Table Γ} {C : Finset (Party Γ)} {key : KeyOnly.Public} {part : Party Γ → Finset (Party Γ) → Part}
  {s s₀ : Mir Γ} {L L₀ : Rec Γ} {Y : Layout Γ} {pid tr : Dig} {m : Place Γ → Roots Γ} {D : Serial → Serial → Prop}

/-- The nodes and leaves of a corrupt party are never hidden. -/
theorem shows (T : Tabs g C key s L) (w : Ledger.Legal C s.ledger) {i : Party Γ} (c : i ∈ C) : Shows s.book L i := by
  refine ⟨fun p d => T.table _ _, fun pid b n x y d h => ?_, fun pid b k salt v d h => ?_⟩
  · rcases T.covered _ _ h with h | ⟨y, e, h | h⟩
    · exact h
    all_goals cases e; exact h.elim
  · rcases T.covered _ _ h with h | ⟨y, e, h | h⟩
    · exact h
    · cases e
      obtain ⟨Y, hY, j, rfl, ⟨a, ha, -⟩, -⟩ := h
      obtain ⟨Y', hY', n, -⟩ := w.backed ((T.att pid b k j).1 (by simp [Option.mem_def.1 ha]))
      cases hY.symm.trans hY'; exact (n c).elim
    · cases e; exact h.elim

variable (g C key s₀ L₀ Y pid tr m D s L) in
/-- The attempts that `D` marks were tossed since the state `s₀`. -/
structure Tossing : Prop where
  state : ∃ t l, s = { s₀ with book := { s₀.book with table := t }, ledger := l ++ s₀.ledger } ∧ ∀ e ∈ l, ∃ b k x, e.1 = .toss pid b k x
  keep : ∀ z a, s₀.book.table z = some a → s.book.table z = some a
  record : L₀ <:+ L
  tabs : Tabs g C key s L
  lawful : Lawful C s.truth.tapes s.ledger
  done : ∀ b k, s.ledger.tossed pid b k ≠ none ↔ D b k ∧ b < Y.blocks ∧ k < Y.size
  fresh : ∀ b k i a, L.Has (.other (.twist tr b k i)) a → D b k
  told : ∀ b k y, s.ledger.tossed pid b k = some y → ∀ p, Y.S p ∈ C → L.Has (.other (.twist tr b k (Y.S p))) (y.2 (Y.S p)) ∧
    ∀ κ v, (m p).kappa (turnOf p b) = some κ → L.Later fun L' => Rec.Opens L' Y m pid b k p v → y.1 p = some (κ, v)

variable (C key part Y pid tr m) in
/-- The pass of the loop for one attempt. -/
def pass (b k : Serial) : M Γ Unit := if b < Y.blocks ∧ k < Y.size then do
    let s ← M.book
    let ω ← M.inner C key part (.toss pid b k fun p => do
      pure (← (m p).kappa (turnOf p b), ← s.descend pid b k (Y.S p) (2 ^ Y.depth + k) Y.depth (← (m p).root b)))
    (List.finRange _).forM fun p => if Y.S p ∈ C then M.program (.twist tr b k (Y.S p)) (ω (Y.S p)) else pure ()
  else pure ()

section
variable (fine : ¬ s₀.truth.bad) (hY : s₀.ledger.layout pid = some Y) (live : s₀.book.live pid = some tr)
  (shut : ∀ b j, ¬ s₀.ledger.Opened pid b j) (held : ∀ p b r, (m p).root b = some r → L₀.Saw r)
include fine hY live shut held
theorem Tossing.step (I : Tossing g C key s s₀ L L₀ Y pid tr m D) {b k : Serial} (new : ¬ D b k) :
    ∀ r ∈ (M.run g (pass C key part Y pid tr m b k) s L).support,
      Tossing g C key r.1.2 s₀ r.2 L₀ Y pid tr m fun b' k' => D b' k' ∨ b' = b ∧ k' = k := by
  intro r hr
  by_cases c : b < Y.blocks ∧ k < Y.size
  swap
  · cases M.mem_pure.1 (mem_neg c hr)
    refine { I with done := fun b' k' => (I.done b' k').trans ⟨fun h => ⟨.inl h.1, h.2⟩, fun h => ⟨h.1.resolve_right ?_, h.2⟩⟩
                    fresh := fun b k i a h => .inl (I.fresh b k i a h) }
    rintro ⟨rfl, rfl⟩; exact c h.2
  obtain ⟨t, l, rfl, hl⟩ := I.state
  have same : Same s₀.ledger (l ++ s₀.ledger) := .append l (fun e he => let ⟨_, _, _, h⟩ := hl e he; h ▸ trivial) _
  have hY' : Ledger.layout (l ++ s₀.ledger) pid = some Y := same.layout ▸ hY
  have none : Ledger.tossed (l ++ s₀.ledger) pid b k = none := by_contra fun h => new ((I.done b k).1 h).1
  have hr' := mem_pos c hr
  rw [M.book_seq] at hr'
  have ok := fun x => show Ledger.Allows C s₀.truth.tapes (l ++ s₀.ledger) s₀.truth.pick (.toss pid b k x) from
    ⟨none, ⟨Y, hY', c⟩, fun j h => shut b j (same.opened.1 h)⟩
  obtain ⟨t', ω, e, keep, suf, tabs, has, fresh⟩ := toss_run (T := I.tabs) (by exact fine) _ (by exact hY') (by exact live)
    (by exact ok _) (fun i a h => new (I.fresh b k i a h)) r hr'
  rw [e] at tabs ⊢
  refine ⟨⟨t', _ :: l, rfl, fun e he => ?_⟩, fun z a h => keep z a (I.keep z a h), I.record.trans suf, tabs, I.lawful.cons _ (ok _),
    fun b' k' => ?_, fun b' k' i a h => ?_, fun b' k' y h p cp => ?_⟩
  · exact (List.mem_cons.1 he).elim (fun h => ⟨_, _, _, congrArg Sigma.fst h⟩) (hl e)
  · dsimp only
    rw [Ledger.tossed_hit]
    split_ifs with q
    · cases q; simp [c]
    · refine (I.done b' k').trans ⟨fun h => ⟨.inl h.1, h.2⟩, fun h => ⟨h.1.resolve_right ?_, h.2⟩⟩
      rintro ⟨rfl, rfl⟩; exact q rfl
  · rcases fresh _ _ h with h | ⟨_, h⟩
    · exact .inl (I.fresh _ _ _ _ h)
    · cases h; exact .inr ⟨rfl, rfl⟩
  · dsimp only at h
    rw [Ledger.tossed_hit] at h
    split_ifs at h with q
    · cases q; cases h
      refine ⟨has p cp, fun κ v hκ => Rec.Later.mono (fun L' s' nc o h => ?_) suf⟩
      have := descend_opens (shows I.tabs I.lawful.legal cp) (fun r h => (held p b r h).mono I.record) L' s' nc o h
      obtain ⟨r, h₁, h₂⟩ := Option.bind_eq_some_iff.1 this
      dsimp only at h₂ ⊢
      rw [hκ, h₁]
      simp only [Option.bind_eq_bind, Option.bind_some, h₂, Option.pure_def]
    · exact ⟨(I.told b' k' y h p cp).1.mono suf, fun κ v hκ => ((I.told b' k' y h p cp).2 κ v hκ).mono suf⟩

theorem tosses_run (I : Tossing g C key s₀ s₀ L₀ L₀ Y pid tr m fun _ _ => False) (all : List Serial) (nd : all.Nodup) (mem : ∀ b, b ∈ all) :
    ∀ r ∈ (M.run g (all.forM fun b => all.forM fun k => pass C key part Y pid tr m b k) s₀ L₀).support,
      Tossing g C key r.1.2 s₀ r.2 L₀ Y pid tr m fun _ _ => True := by
  have congr : ∀ {D D' : Serial → Serial → Prop} {s L}, (∀ b k, D b k ↔ D' b k) → Tossing g C key s s₀ L L₀ Y pid tr m D →
      Tossing g C key s s₀ L L₀ Y pid tr m D' := fun e h => by rwa [← show _ = _ from funext₂ fun b k => propext (e b k)]
  have once : ∀ {l₁ l₂ : List Serial} {i}, all = l₁ ++ i :: l₂ → i ∉ l₁ := fun e h =>
    (List.nodup_append.1 (e ▸ nd)).2.2 _ h _ List.mem_cons_self rfl
  intro r hr
  refine congr (fun b k => by simp [mem]) (M.forM_inv (fun l s L => Tossing g C key s s₀ L L₀ Y pid tr m fun b _ => b ∈ l) _ ?_
    (congr (by simp) I) r hr)
  intro l₁ b l₂ s L e I r hr
  refine congr (fun b k => by simp [mem]) (M.forM_inv
    (fun l s L => Tossing g C key s s₀ L L₀ Y pid tr m fun b' k => b' ∈ l₁ ∨ b' = b ∧ k ∈ l) _ ?_ (congr (by simp) I) r hr)
  intro l₃ k l₄ s L e' I r hr
  refine congr (fun b' k' => ?_) (I.step fine hY live shut held (fun h => h.elim (once e) fun h => once e' h.2) r hr)
  simp only [List.mem_append, List.mem_singleton]; tauto
end
end Pingo.Game.Toss
