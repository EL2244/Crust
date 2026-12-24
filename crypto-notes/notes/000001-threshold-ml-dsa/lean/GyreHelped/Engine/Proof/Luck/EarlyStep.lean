import GyreHelped.Engine.Proof.Luck.EarlyAgree
import GyreHelped.Engine.Proof.Basic
/-! # Two tables that give the same answers

The game's answer to a move reads the table through the nodes at which the processes stand, their covers, what they send at a
dealing, the streams of key generation's first take, and the keys. Two tables that agree on these give the same answer
(`answer_congr`). -/
noncomputable section
namespace GyreHelped.Engine.Luck.Hide
open Classical Finset Function Common Polynomial

variable {p : Setup} {L : Layer.LockField} {κ : ℕ} {α : Type} {Q : Type} {R : Q → Type}

/-- The same node, with the same result at a pass and at the echo before a pass. -/
def Twin (c' c : Plan κ Fq α) : Prop := Same c' c ∧ (∀ a, c' = .pass a ↔ c = .pass a) ∧ ∀ a, c' = .echo (.pass a) ↔ c = .echo (.pass a)
theorem Twin.refl (c : Plan κ Fq α) : Twin c c := ⟨Same.refl c, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
theorem Twin.cases {c' c : Plan κ Fq α} (h : Twin c' c) : c' = c ∨ (∀ a, c' ≠ .pass a) ∧ (∀ a, c ≠ .pass a) ∧
    (∀ a, c' ≠ .echo (.pass a)) ∧ ∀ a, c ≠ .echo (.pass a) := by
  by_cases h1 : ∃ a, c = .pass a
  · obtain ⟨a, e⟩ := h1
    exact .inl (((h.2.1 a).2 e).trans e.symm)
  by_cases h2 : ∃ a, c = .echo (.pass a)
  · obtain ⟨a, e⟩ := h2
    exact .inl (((h.2.2 a).2 e).trans e.symm)
  exact .inr ⟨fun a e => h1 ⟨a, (h.2.1 a).1 e⟩, not_exists.1 h1, fun a e => h2 ⟨a, (h.2.2 a).1 e⟩, not_exists.1 h2⟩

theorem stepPlan_congr (mk : Marks p κ) (j : Fin p.M) (cv : ℕ → ℕ → Fq)
    {sent' sent : ℕ → (Role p → ℕ → Fq) → Deal.Count → List (List Fq)} {c' c : Plan κ Fq α} (mv : Move p L) (x : Proc p κ)
    (said : Log p) (h : Same c' c) (hs : ∀ r n k, c = .deal r n k → ∀ nm, sent' x.dealNamed.length nm ⟨r, n⟩ =
      sent x.dealNamed.length nm ⟨r, n⟩) :
    stepPlan (Q := Q) (R := R) mk j cv sent' c' mv x said = stepPlan mk j cv sent c mv x said := by
  unfold stepPlan
  split
  · rfl
  cases c' <;> cases c <;> simp only [Same] at h
  · obtain ⟨rfl, rfl⟩ := h
    cases mv <;> first | rfl | simp only [hs _ _ _ rfl]
  all_goals (try subst h); cases mv <;> rfl

variable (H : Bytes → Out) (E : Rho → Mat) (sl : Key.Slots L) (ω' ω : Table p L) (s : State p L)
/-- What the answers read of the table. -/
structure Reads : Prop where
  keys : ω'.2 = ω.2
  zero : ∀ x : Proc p 1, x.stream ω' (.inr ()) 0 = x.stream ω (.inr ()) 0
  batch : ∀ (n : ℕ) x j ns, s.batches[n]? = some x → x.party = .inl j → x.nonces = some ns →
    Twin (x.signAt E ω' x.view) (x.signAt E ω x.view) ∧
    (fun k => (x.held ω' (.inl (x.task, ns)) x.view k).2) = (fun k => (x.held ω (.inl (x.task, ns)) x.view k).2) ∧
    ∀ r m k, x.signAt E ω x.view = .deal r m k → ∀ nm j', Deal.sent p.toGeometry ⟨r, m⟩
      (Proc.streams ω' { x with dealNamed := x.dealNamed ++ [nm] } (.inl (x.task, ns)) x.dealNamed.length) j j' =
      Deal.sent p.toGeometry ⟨r, m⟩
        (Proc.streams ω { x with dealNamed := x.dealNamed ++ [nm] } (.inl (x.task, ns)) x.dealNamed.length) j j'
  key : ∀ x ∈ s.keys, ∀ j, x.party = .inl j → (∀ V, V <+: x.view → Twin (x.keyAt E sl ω' V) (x.keyAt E sl ω V)) ∧
    (fun k => (x.held ω' (.inr ()) x.view k).2) = (fun k => (x.held ω (.inr ()) x.view k).2) ∧
    ∀ r m k, x.keyAt E sl ω x.view = .deal r m k → ∀ nm j', Deal.sent (Key.geo p.M p.h) ⟨r, m⟩
      (Proc.streams ω' { x with dealNamed := x.dealNamed ++ [nm] } (.inr ()) x.dealNamed.length) j j' =
      Deal.sent (Key.geo p.M p.h) ⟨r, m⟩
        (Proc.streams ω { x with dealNamed := x.dealNamed ++ [nm] } (.inr ()) x.dealNamed.length) j j'
  accepted : ∀ i r rc, (i, r, rc) ∈ s.accepted → ∀ a x, s.keyProc (.inl a) r = some x → rc.view <+: x.view

variable {H E sl ω' ω s} (h : Reads E sl ω' ω s)
namespace Reads
include h
theorem key_eq : ω'.key = ω.key := by funext r i x; unfold Table.key; rw [h.keys]
theorem formsSent_eq (x : Proc p 1) : formsSent sl ω' x = formsSent sl ω x := by
  have e : dealtValues sl ω' = dealtValues sl ω := by
    funext r a
    unfold dealtValues Table.blind
    rw [h.key_eq, h.keys]
  funext b
  unfold formsSent
  rw [h.zero, e]
theorem maskStreams_eq (x : Proc p 1) : x.maskStreams ω' = x.maskStreams ω := by unfold Proc.maskStreams; rw [h.zero]
theorem helperKey_eq (j : Fin p.M) (r : Run p) : helperKey E sl ω' s j r = helperKey E sl ω s j r := by
  refine Option.bind_congr fun x hx => findSome_congr fun V hV => ?_
  obtain ⟨hm, hp, -⟩ := keyProc_mem hx
  rcases ((h.key x hm j hp).1 V ((List.mem_inits _ _).1 hV)).cases with e | ⟨h1, h2, -⟩
  · rw [e]
  · split
    · exact absurd ‹_› (h1 _)
    · rfl
theorem holderKey_eq (i : Fin p.N) (r : Run p) : holderKey E sl ω' s i r = holderKey E sl ω s i r := by
  unfold holderKey
  extract_lets share S n
  split_ifs
  · rw [h.helperKey_eq]
  · rfl
  refine Option.bind_congr fun y hy => ?_
  extract_lets kept' yv' mv' kept yv mv
  have hy' : (y.1, r, y.2.2) ∈ s.accepted := by
    have := List.find?_some hy
    simp only [decide_eq_true_eq] at this
    rw [← this.2]
    exact List.mem_of_find?_eq_some hy
  have e : kept' = kept := funext fun a => Option.bind_congr fun x hx => by
    obtain ⟨hm, hp, -⟩ := keyProc_mem hx
    rcases ((h.key x hm a hp).1 _ (h.accepted _ _ _ hy' a x hx)).cases with e | ⟨-, -, h1, h2⟩
    · rw [e]
    · split
      · exact absurd ‹_› (h1 _)
      · rfl
  simp only [yv', mv', yv, mv, e, h.maskStreams_eq]

theorem procStep_eq (mv : Move p L) (n : PId) :
    procStep (Q := Q) (R := R) E sl (fun _ _ _ _ v => v) ω' mv n s = procStep E sl (fun _ _ _ _ v => v) ω mv n s := by
  unfold procStep
  split
  · split
    · rename_i n x hx
      split
      · rename_i j ns hp hn
        obtain ⟨h1, h2, h3⟩ := h.batch _ x j ns hx hp hn
        dsimp only
        rw [h2]
        exact congrArg _ (stepPlan_congr _ j _ mv x s.said h1.1 fun r m k hk nm =>
          List.map_congr_left fun j' _ => h3 r m k hk nm j')
      · rfl
    · rfl
  · split
    · rename_i n x hx
      split
      · rename_i j hp
        obtain ⟨h1, h2, h3⟩ := h.key x (List.mem_of_getElem? hx) j hp
        have ht := h1 _ List.prefix_rfl
        extract_lets c' s₁' last' sent' c s₁ last sent
        have e1 : s₁' = s₁ ∧ last' = last := by
          simp only [s₁', s₁, last', last, Proc.toHolders, h.maskStreams_eq]
          change Twin c' c at ht
          clear_value c' c
          rcases ht.cases with rfl | ⟨-, -, n1, n2⟩
          · exact ⟨rfl, rfl⟩
          have hs := ht.1
          cases c' <;> cases c <;> simp only [Same] at hs <;> cases mv <;> (try exact ⟨rfl, rfl⟩)
          rename_i k' k _
          cases k' <;> cases k <;> first | exact ⟨rfl, rfl⟩ | exact absurd rfl (n1 _) | exact absurd rfl (n2 _)
        rw [e1.1, e1.2, h2, stepPlan_congr (sent := sent) _ j _ mv x s₁.said ht.1 fun r m k hk nm => ?_]
        simp only [sent', sent, h.formsSent_eq]
        split_ifs
        · rfl
        · exact List.map_congr_left fun j' _ => h3 r m k hk nm j'
      · simp only [h.formsSent_eq]
    · rfl

/-- **The same answer on both tables.** -/
theorem answer_congr (mv : Move p L) : answer (Q := Q) (R := R) H E sl ω' mv s = answer H E sl ω mv s := by
  cases mv with
  | handoff n rq named =>
    simp only [answerWith, h.helperKey_eq]
    split
    · rename_i x hx
      split
      · rename_i a ns hp hn
        rcases (h.batch n x a ns hx hp hn).1.cases with e | ⟨h1, h2, -⟩
        · rw [e]
        · split
          · exact absurd ‹_› (h1 _)
          · first | rfl | (split; exact absurd ‹_› (h2 _); rfl)
      · rfl
    · rfl
  | accept i lab named =>
    have e (ns) := (⟨h.keys, h.zero, h.batch, h.key, h.accepted⟩ : Reads E sl ω' ω { s with nonces := ns }).holderKey_eq
    simp only [answerWith, e]
  | deal n nm => exact h.procStep_eq _ _
  | take n nm got => exact h.procStep_eq _ _
  | send n => exact h.procStep_eq _ _
  | shown n o => exact h.procStep_eq _ _
  | echo n => exact h.procStep_eq _ _
  | pass n => exact h.procStep_eq _ _
  | lists n Ls => exact h.procStep_eq _ _
  | sealed n Ls => exact h.procStep_eq _ _
  | toss n => exact h.procStep_eq _ _
  | _ => simp only [answerWith, h.helperKey_eq, h.holderKey_eq, h.key_eq]
end Reads
end GyreHelped.Engine.Luck.Hide
