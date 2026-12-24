import MoulinMajority.Counted.Proof.Coordinator.JudgeBench
import MoulinMajority.Counted.Proof.Coordinator.JudgeTrial
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Cheaters.Judge
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val MoulinMajority.Counted.Programs
open Cost.Data (code)
variable {G : Setup} {κ : Kit G} {E : Library} {v w : Val} {c c' c'' d : Code} {a b j k m m' m'' n N ρ f β π : ℕ} {s S : List (Party G)}

theorem morePairs_neat : ∀ {l' l : List (Finset (Party G))}, l.Nodup ∧ Duos ρ l → Duos ρ l' → (morePairs l l').Nodup ∧ Duos ρ (morePairs l l')
  | [], _, h, _ => h
  | e :: l', l, h, g => morePairs_neat (l' := l') (by
      dsimp only; split_ifs with u; · exact h
      exact ⟨List.nodup_append.2 ⟨h.1, by simp, fun a p b q t => u (by rwa [← List.mem_singleton.1 q, ← t])⟩,
        fun x p => (List.mem_append.1 p).elim (h.2 x) fun q => g x (by simp [List.mem_singleton.1 q])⟩) (g.mono (by simp))
theorem morePairs_made : Made 500 fun g => ∀ (G : Setup) [Fair G] E ρ (x : Cost.Held (Cost.both (duos (G := G) (2 ^ 13)) (duos (G := G) (2 ^ 14)))),
    x.a.1.Nodup ∧ Duos ρ x.a.1 → Duos ρ x.a.2 → Ev E x.w (morePairs x.a.1 x.a.2) (duos (2 ^ 13)) g (2 ^ 38) :=
  ⟨_, fun G _ E ρ x e e' => by
    have h := fun (s : Cost.Held (duos (G := G) (2 ^ 13))) (y : Cost.Held (few (G := G) 2)) =>
      (inferInstance : Ev E (pair (pair x.w s.w) y.w) (if y.a ∈ s.a then s.a else s.a ++ [y.a]) _ _ _)
    have g := (Ev.want : Ev E x.w x.a.2 (duos (2 ^ 14)) _ _).walk (e := morePairs x.a.1 x.a.2) (s₁ := duos (2 ^ 13))
      (fun d => duos (2 ^ 13) (morePairs x.a.1 d)) (Ev.want : Ev E x.w x.a.1 (duos (2 ^ 13)) _ _)
      (fun _ => id) (fun d y t e₁ u s p p' => (h ⟨_, s, p'⟩ ⟨y, u, p⟩).as fun _ q => by
        have D := morePairs_neat (l' := d ++ [y]) e (e'.mono (by simp [e₁]))
        have := D.2.length D.1
        rw [morePairs, List.foldl_append] at this ⊢
        exact many.le q this) fun _ => id
    exact g.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem moreNamed_neat {p : Selector G} {y : Finding G} {P} (h : Neat ρ p) (hy : ∀ j ∈ y.blamed, j ∈ G.members ρ) (hS : ∀ j ∈ S, j ∈ G.members ρ) :
    (moreNamed ρ p S y P).Nodup ∧ ∀ j ∈ moreNamed ρ p S y P, j ∈ G.members ρ :=
  ⟨List.nodup_append.2 ⟨h.named.1, sort_nodup .., fun a u b t e => by simp [← e, u] at t⟩, fun j u => (List.mem_append.1 u).elim (h.named.2 j) fun t => by
    simp only [mem_sort, mem_sdiff, List.mem_toFinset, List.mem_append, List.mem_filter] at t
    exact t.1.elim (hy j) fun g => hS j g.1⟩
theorem ev_spots [Lends E G κ β π] (h : Ev E v s (many seat 128) c m) : Ev E v s spots (walk (walk c (.num 0) (.pair (atCell (.pair .snd
    (.comp (placeCode 1) (.comp (.box 7) .snd)))) (.comp .snd .fst))) (.num 0) (.pair .snd (.comp .snd .fst))) (m + 2 ^ 14 + 128 * π) := by
  have := h.revMap (f := id) (s := placed) fun z => ((ev_snd z.ok).two (evPoint (h := ev_snd z.ok))).as fun _ ⟨_, _, e, p, p'⟩ =>
    e ▸ ⟨sized_le (by decide) p, sized_le (by decide +kernel) (upto_sized p')⟩
  have g := (inferInstance : Ev E v (s.map id).reverse.reverse _ _ _)
  exact (g.as fun _ u => by simpa using u).le (by rw [show Nat.size 128 = 8 from rfl]; omega)
theorem note_code (k : Kit G) : Made (2 ^ 18) fun c => ∀ E β π [Lends E G k β π] ρ (p : Selector G) S y a u t w,
    home ρ a → planner ρ p u → seatsOn ρ 128 S t → S ≠ [] → S.Nodup → (∀ i ∈ S, i ∉ p.suspects) → found ρ y w →
    Ev E (pair a (pair u (pair t w))) (p.note ρ S y) (planner ρ) c (2 ^ 49 + 2 ^ 46 + 2 ^ 10 * π) :=
  ⟨_, fun E β π _ ρ p S y a u t w h₁ h₂ h₃ e₁ e₂ e₃ h₄ => by
    have : Manned G ρ := ⟨let ⟨j, g⟩ := List.exists_mem_of_ne_nil S e₁; ⟨j, h₃.2 j g⟩⟩
    have n := h₂.neat
    obtain ⟨y₁, y₂, y₃, y₄⟩ : (∀ j ∈ y.blamed, j ∈ G.members ρ) ∧ Duos ρ y.disputes ∧ (∀ j ∈ y.silent, j ∈ G.members ρ) ∧ y.silent.Nodup :=
      let ⟨_, _, _, _, _, g₁, g₂, g₃, g₄, _⟩ := h₄; ⟨g₁.2, g₂.2, g₃.2, g₄⟩
    have nP := morePairs_neat n.pairs y₂
    obtain ⟨A, eA⟩ : ∃ A, A = (G.members ρ).sort (· ≤ ·) := ⟨_, rfl⟩
    have eN := note_eq (ρ := ρ) (S := S) p y
    rw [← eA] at eN
    have nN := moreNamed_neat (S := A) (P := morePairs p.disputes y.disputes) n y₁ fun j g => by simpa [eA] using g
    have inner (uA uf uS uP : Val) (hA : many seat 128 A uA) (hf : upto 63 (G.f ρ) uf) (hS : spots S uS) (hP : duos (2 ^ 13) (morePairs p.disputes y.disputes) uP) :=
      let V := pair (pair (pair (pair (pair u w) uA) uf) uS) uP
      have : Has (planner ρ) p u := ⟨h₂⟩; have : Has (found ρ) y w := ⟨h₄⟩; have : Has (upto 63) (G.f ρ) uf := ⟨hf⟩
      have : Has (duos (2 ^ 13)) (morePairs p.disputes y.disputes) uP := ⟨hP⟩
      have g₁ : Ev E V (moreNamed ρ p A y (morePairs p.disputes y.disputes), none) (ruled ρ) _ _ :=
        have : Has (many seat 128) A uA := ⟨hA⟩
        ((by unfold moreNamed; exact Ev.want : Ev E V (moreNamed ρ p A y (morePairs p.disputes y.disputes)) (many seat (128 + 256)) _ _).two
          (evNone (r := column (G := G)))).as fun _ ⟨_, _, e, q, q'⟩ => e ▸ ⟨⟨q.le (on_length nN.2 nN.1), q'⟩, nN⟩
      have : Has spots S uS := ⟨hS⟩
      have g₂ : Ev E V (judged ρ p S (moreNamed ρ p A y (morePairs p.disputes y.disputes)) y.misfit) (ruled ρ) _ _ :=
        Ev.caseOption (r' := ruled ρ) (judged ρ p S (moreNamed ρ p A y (morePairs p.disputes y.disputes)))
          (Ev.want : Ev E V y.misfit (maybe (table vals)) _ _) g₁ fun x =>
          (((Ev.want : Ev E (pair V x.w) (G.f ρ) (upto 63) _ _).two (Ev.want : Ev E (pair V x.w) (p.matched, S, x.a) court _ _)).two g₁.inRound).comp
            fun _ ⟨_, s, e, ⟨a, b, e', q₁, q₂⟩, q₃⟩ => e ▸ e' ▸ judge_made.spec G E ρ p ⟨_, b, q₂⟩ _ a s q₁ rfl e₂ h₃.2 q₃
      g₂.keep (y := p.note ρ S y) (r' := planner ρ) fun s q =>
        let r := judged ρ p S (moreNamed ρ p A y (morePairs p.disputes y.disputes)) y.misfit
        have : Has (Cost.both (many seat 128) (maybe column)) r s := ⟨q.1⟩
        have g₃ := ev_plan (E := E) (v := pair V s) (p := opened p y (morePairs p.disputes y.disputes) r.1) (n₁ := 128) (n₂ := 128 + 128) (n₃ := 128)
          (n₄ := 2 ^ 13) (n₅ := 64) ⟨q.2, ⟨List.nodup_append.2 ⟨n.queue.1.filter _, y₄, fun a g b g' e => by simp [e, g'] at g⟩, fun j g =>
            (List.mem_append.1 g).elim (fun g => n.queue.2 j (List.mem_of_mem_filter g)) (y₃ j)⟩, n.suspects, nP, n.matched, n.allowed⟩
          (by dsimp only [opened]; exact Ev.want)
        ((Ev.want : Ev E (pair V s) (G.f ρ) (upto 63) _ _).two
          (Ev.want : Ev E _ ((p.blamed.length, S), opened p y (morePairs p.disputes y.disputes) r.1, r.2) _ _ _)).comp fun _ ⟨a, b, e, q₁, q₂⟩ =>
            e ▸ eN ▸ closing_made.spec G E ρ ⟨_, b, q₂⟩ a q₁ e₂ fun i g => ⟨h₃.2 i g, e₃ i g⟩
    have g₀ : Ev E (pair a (pair u (pair t w))) ρ home .fst 1 := ⟨_, _, rfl, h₁, le_rfl⟩
    have g₁ : Ev E (pair a (pair u (pair t w))) p (planner ρ) (.comp .fst .snd) 3 := ⟨_, _, rfl, h₂, le_rfl⟩
    have g₂ : Ev E (pair a (pair u (pair t w))) S (many seat 128) (.comp .fst (.comp .snd .snd)) 5 := ⟨_, _, rfl, seats_of h₃.1, le_rfl⟩
    have g₃ : Ev E (pair a (pair u (pair t w))) y (found ρ) (.comp .snd (.comp .snd .snd)) 5 := ⟨_, _, rfl, h₄, le_rfl⟩
    have g₄ : Ev E (pair a (pair u (pair t w))) () (fun _ x => x = pair u w)
      (.pair (.comp .fst .snd) (.comp .snd (.comp .snd .snd))) 9 := ⟨_, _, rfl, rfl, le_rfl⟩
    have gA : Ev E (pair a (pair u (pair t w))) A (many seat 128) _ _ := (Ev.want : Ev E _ (G.members ρ) seatSet _ _).as fun _ q =>
      eA ▸ q.1 ▸ many_seats (by simpa using card_on ρ)
    have g₅ := (Ev.want : Ev E (pair a (pair u (pair t w))) (p.disputes, y.disputes) _ _ _).comp (e' := morePairs p.disputes y.disputes) (r' := duos (2 ^ 13))
      fun x q => morePairs_made.spec G E ρ ⟨_, x, q⟩ n.pairs y₂
    have g := ((((g₄.two gA).two (Ev.want : Ev E _ (G.f ρ) (upto 63) _ _)).two (ev_spots g₂)).two g₅).comp
      fun _ ⟨_, uP, e₁, ⟨_, uS, e₂, ⟨_, uf, e₃, ⟨_, uA, e₄, e₅, q₀⟩, q₁⟩, q₂⟩, q₃⟩ => e₁ ▸ e₂ ▸ e₃ ▸ e₄ ▸ e₅ ▸ inner uA uf uS uP q₀ q₁ q₂ q₃
    exact g.le (by simp only [wd_eq, widths, show Nat.size 63 = 6 from rfl]; omega), Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Counted.Cheaters.Judge
