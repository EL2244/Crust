import LowerBounds.Resharing.Statement
/-! # The simulation

A party that takes no step keeps its start (`late_start`). Two states that agree on the parties of a set `A` and on
everything public stay in agreement while only parties of `A` act (`run_agree`). So the attack puts out the string of
the true run in which the late parties sign by `sim` (`replay_eq`). -/
noncomputable section
namespace LowerBounds.Resharing
open Classical
variable {T : Sorts}

theorem apply_other (R : Rule T) (pub : T.Pub) (sign : T.P → T.Sign) (ce : T.Coin × T.SignCoin) (c : Cfg T) (e : Ev T)
    (q : T.P) (h : ∀ pick oks, e ≠ .act q pick oks) :
    (c.apply R pub sign ce e).host q = c.host q ∧ (c.apply R pub sign ce e).minted q = c.minted q := by
  cases e with
  | tick => exact ⟨rfl, rfl⟩
  | act p pick oks =>
    have hq : q ≠ p := by rintro rfl; exact h pick oks rfl
    exact ⟨Function.update_of_ne hq _ _, Function.update_of_ne hq _ _⟩

/-- A party that the schedule never lets act keeps its start state and its tokens. -/
theorem late_start (R : Rule T) (pub : T.Pub) (sign : T.P → T.Sign) (sch : Schedule T) (L : Finset (Fin T.N))
    (hL : KeepsLate L sch) (i : Fin T.N) (hi : i ∈ L) : ∀ (d : ℕ) (ω : T.Coins) (c : Cfg T),
      (runFor R pub sign sch d ω c).host (.new i) = c.host (.new i) ∧
      (runFor R pub sign sch d ω c).minted (.new i) = c.minted (.new i)
  | 0, _, _ => ⟨rfl, rfl⟩
  | d + 1, ω, c => by
    have ih := late_start R pub sign sch L hL i hi d (fun k => ω (k + 1)) (c.apply R pub sign (ω 0) (sch.at c))
    have h1 := apply_other R pub sign (ω 0) c (sch.at c) (.new i) (hL c i hi)
    exact ⟨ih.1.trans h1.1, ih.2.trans h1.2⟩

/-- Two states agree on everything public and on the parties of `A`: their states, their new tokens, and the waiting
messages that `φ` selects. -/
structure Agree (A : T.P → Prop) (φ : T.P → Msg T → Bool) (c c' : Cfg T) : Prop where
  host : ∀ q, A q → c.host q = c'.host q
  queue : ∀ q, A q → (c.queue q).filter (φ q) = (c'.queue q).filter (φ q)
  minted : ∀ q, A q → c.minted q = c'.minted q
  board : c.board = c'.board
  orc : c.orc = c'.orc
  clock : c.clock = c'.clock
  out : c.out = c'.out

theorem filter_of_filter {α : Type} {φ ψ : α → Bool} (h : ∀ x, ψ x = true → φ x = true) (l : List α) :
    l.filter ψ = (l.filter φ).filter ψ := by
  rw [List.filter_filter]
  refine List.filter_congr fun x _ => ?_
  cases hψ : ψ x
  · rfl
  · simp [h x hψ]

theorem filter_swap {α : Type} (φ ψ : α → Bool) (l : List α) :
    (l.filter ψ).filter φ = (l.filter φ).filter ψ := by
  simp only [List.filter_filter, Bool.and_comm]

/-- A tick, or a step of a party of `A` that is delivered only messages that `φ` selects, keeps agreement. -/
theorem apply_agree (R : Rule T) (pub : T.Pub) (sign sign' : T.P → T.Sign) (ce : T.Coin × T.SignCoin) (A : T.P → Prop)
    (φ : T.P → Msg T → Bool) (hs : ∀ q, A q → sign q = sign' q) (c c' : Cfg T) (hc : Agree A φ c c') (e : Ev T)
    (he : ∀ p pick oks, e = .act p pick oks → A p ∧ ∀ x : Msg T, pick x.src x.sent = true → φ p x = true) :
    Agree A φ (c.apply R pub sign ce e) (c'.apply R pub sign' ce e) := by
  cases e with
  | tick => exact ⟨hc.host, hc.queue, hc.minted, hc.board, hc.orc, by simp [Cfg.apply, hc.clock], hc.out⟩
  | act p pick oks =>
    obtain ⟨hp, hφ⟩ := he p pick oks rfl
    have hin : (c.queue p).filter (fun m => pick m.src m.sent) = (c'.queue p).filter (fun m => pick m.src m.sent) := by
      rw [filter_of_filter hφ, hc.queue p hp, ← filter_of_filter hφ]
    simp only [Cfg.apply, hc.host p hp, hin, hc.minted p hp, hc.board, hc.orc, hc.clock, hs p hp]
    refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, rfl, rfl, rfl, by rw [hc.out]⟩
    · by_cases h : q = p
      · subst h; simp
      · simp [Function.update_of_ne h, hc.host q hq]
    · by_cases h : q = p
      · subst h
        simp only [if_true, List.filter_append]
        rw [filter_swap, hc.queue q hq, ← filter_swap]
      · simp only [if_neg h, List.filter_append, hc.queue q hq]
    · by_cases h : q = p
      · subst h; simp
      · simp [Function.update_of_ne h, hc.minted q hq]

/-- **The simulation.** While only parties of `A` act, two states that agree stay in agreement. -/
theorem run_agree (R : Rule T) (pub : T.Pub) (sign sign' : T.P → T.Sign) (A : T.P → Prop) (φ : T.P → Msg T → Bool)
    (hs : ∀ q, A q → sign q = sign' q) : ∀ (ord : List (Ev T)) (ω : T.Coins) (c c' : Cfg T),
      (∀ p pick oks, .act p pick oks ∈ ord → A p ∧ ∀ x : Msg T, pick x.src x.sent = true → φ p x = true) →
      Agree A φ c c' → Agree A φ (run R pub sign ω ord c) (run R pub sign' ω ord c')
  | [], _, _, _, _, hc => hc
  | e :: es, ω, c, c', ho, hc =>
    run_agree R pub sign sign' A φ hs es _ _ _ (fun p pick oks h => ho p pick oks (List.mem_cons_of_mem _ h))
      (apply_agree R pub sign sign' (ω 0) A φ hs c c' hc e fun p pick oks h => ho p pick oks (h ▸ List.mem_cons_self))

theorem filter_from {Z : Finset (Fin T.N)} {φ : Msg T → Bool} {l : List (Msg T)} (h : ∀ x ∈ l, φ x → From Z x) :
    (l.filter (From Z)).filter φ = l.filter φ := by
  rw [List.filter_filter]
  refine List.filter_congr fun x hx => ?_
  cases hφ : φ x
  · rfl
  · simp [h x hx hφ]

/-- **The attack puts out the true string**: that of the run after step `D` in which the late parties sign by `sim`. -/
theorem replay_eq (X : System T) (L F : Finset (Fin T.N)) (sch : Schedule T) (ord : List (Ev T)) (sim : T.Sim)
    (hord : ActsOutside F ord) (hL : KeepsLate L sch) (h3a : X.P3a L (L ∪ F)ᶜ sch ord) (h3b : X.P3b L)
    (w : World T) (hw : w ∈ X.μ.support) (ω : T.Coins) :
    X.replay sim ord (X.view (L ∪ F)ᶜ sch w) ω = (X.after sch ord (System.simFor L sim w) w ω).out := by
  have late := late_start X.rule w.pub w.sign sch L hL
  have hZ : ∀ i, i ∉ F → i ∉ (L ∪ F)ᶜ → i ∈ L := by intro i h1 h2; simpa [h1] using h2
  unfold System.replay System.after
  refine Agree.out (run_agree X.rule w.pub _ _ (fun q => ∃ i ∉ F, q = .new i) (Delivers ord) ?_ ord ω _ _ ?_ ?_)
  rotate_left 2
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
  rotate_right 2
  · rintro q ⟨i, hi, rfl⟩
    by_cases h : i ∈ (L ∪ F)ᶜ
    · have hL' : i ∉ L := fun h' => by simp [h'] at h
      simp only [dif_pos h, System.view, System.simFor]
      rw [if_neg]
      rintro ⟨j, hj, hij⟩
      cases hij; exact hL' hj
    · simp only [dif_neg h, System.view, System.simFor]
      rw [if_pos ⟨i, hZ i hi h, rfl⟩]
  · intro p pick oks h
    exact ⟨hord p pick oks h, fun x hx => decide_eq_true ⟨pick, oks, h, hx⟩⟩
  · rintro q ⟨i, hi, rfl⟩
    by_cases h : i ∈ (L ∪ F)ᶜ
    · simp only [dif_pos h, System.view]
    · simp only [dif_neg h, System.view]
      exact ((late i (hZ i hi h) _ _ _).1.trans (h3b w hw i (hZ i hi h)).1).symm
  · rintro q ⟨i, hi, rfl⟩
    by_cases h : i ∈ (L ∪ F)ᶜ
    · simp only [dif_pos h, System.view]
    · simp only [dif_neg h, System.view]
      exact filter_from (h3a w hw i (hZ i hi h))
  · rintro q ⟨i, hi, rfl⟩
    by_cases h : i ∈ (L ∪ F)ᶜ
    · simp only [dif_pos h, System.view]
    · simp only [dif_neg h]
      exact ((late i (hZ i hi h) _ _ _).2.trans (h3b w hw i (hZ i hi h)).2.1).symm

/-- If no signing changes a verdict, no run does. -/
theorem run_verdict {β : Type} (R : Rule T) (pub : T.Pub) (sign : T.P → T.Sign) (g : T.Oracle → β)
    (hs : ∀ q ms e o, g (sign q ms e o).2 = g o) :
    ∀ (ord : List (Ev T)) (ω : T.Coins) (c : Cfg T), g (run R pub sign ω ord c).orc = g c.orc
  | [], _, _ => rfl
  | e :: es, ω, c => by
    rw [run, run_verdict R pub sign g hs es]
    cases e with
    | tick => rfl
    | act p pick oks => exact hs _ _ _ _

end LowerBounds.Resharing
