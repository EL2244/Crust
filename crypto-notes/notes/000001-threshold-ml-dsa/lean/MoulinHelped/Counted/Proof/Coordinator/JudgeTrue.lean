import MoulinHelped.Counted.Proof.Coordinator.JudgeNote
open Cost MoulinMajority
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Counted.Cheaters.Judge
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val MoulinHelped.Counted.Programs
open Cost.Data (code)
variable {G : Setup} {κ : Kit G} {α : Type} {E : Library} {v w : Val} {c c' c'' d : Code} {a b j k m m' m'' n N ρ f β π : ℕ} {S : List (Party G)}

theorem unfit_made (k : Kit G) : Made 10000 fun c => ∀ E β π [Lends E G k β π] ρ (z : Cost.Held (Cost.both (upto 63) (Cost.both (table vals) seatSet) :
    Cost.Rep (ℕ × (Party G → Vals) × Finset (Party G)))), ((G.members ρ).Nonempty → z.a.1 = G.f ρ) → z.a.2.2 ⊆ G.members ρ →
    Ev E z.w (fit G.point z.a.2.2 (G.f ρ) z.a.2.1 = none) (sized 2) c (13 * 2 ^ 45 + 128 * π) :=
  ⟨_, fun E β π _ ρ z e e' => by
    have on : ∀ i ∈ z.a.2.2.sort (· ≤ ·), i ∈ G.members ρ := fun i u => e' (by simpa using u)
    have h := ev_spots ((Ev.want : Ev E z.w (z.a.2.2.sort (· ≤ ·)) (many seat 256) _ _).mono (fun _ u => u.le (on_length on (sort_nodup ..))) le_rfl)
    have g := (Ev.want : Ev E z.w (z.a.1, z.a.2.1, z.a.2.2.sort (· ≤ ·)) _ _ _).comp (e' := misfitValue ρ z.a.2.1 (z.a.2.2.sort (· ≤ ·)))
      (r' := maybe column) fun u p => misfit_made.spec G E ρ ⟨_, u, p⟩ (sort_nodup ..) on fun q => by
        obtain ⟨j, q⟩ := List.exists_mem_of_ne_nil _ q
        exact e ⟨j, on j q⟩
    have g' := (Ev.want : Ev E z.w ((misfitValue ρ z.a.2.1 (z.a.2.2.sort (· ≤ ·))).isSome = true) (sized 2) _ _).test
      (fit_none_iff.symm.trans (by rw [sort_toFinset]))
    exact g'.le (by omega), Sized.out.trans (by decide +kernel)⟩
def Truth (ρ : ℕ) (K : Party G → Prop) (T H : Finset (Party G)) (y : Finding G) : Prop :=
  (∀ i ∈ y.blamed, i ∈ T ∧ ¬ i ∈ H) ∧ (∀ e ∈ y.disputes, (∀ j ∈ e, j ∈ T) ∧ ¬ ∀ j ∈ e, j ∈ H) ∧ (∀ i ∈ y.silent, i ∈ T ∧ (¬ i ∈ H ∨ K i)) ∧
    y.misfit.elim True fun x => ¬ fit G.point H (G.f ρ) x = none ∧ fit G.point T (G.f ρ) x = none
theorem truth_iff {K : Finset (Party G)} {y : Finding G} (h : found ρ y w) :
    Truth ρ (· ∈ K) S.toFinset (S.toFinset \ G.corrupt) y ↔ y.Sound ρ G.corrupt (G.corrupt ∪ K) S := by
  obtain ⟨_, _, _, _, _, -, h₁, -, h₂, -⟩ := h
  refine and_congr (forall₂_congr fun i _ => by simp; tauto) (and_congr (forall₂_congr fun e u => ?_)
    (and_congr (by simp only [h₂, true_and]; exact forall₂_congr fun i _ => by simp; tauto) ?_))
  · simp only [(h₁.2 e u).1, true_and, subset_iff, disjoint_left, mem_sdiff]
    exact and_congr_right fun g => not_congr ⟨fun q j p => (q j p).2, fun q j p => ⟨g j p, q p⟩⟩
  · cases y.misfit <;> simp [Option.isSome_iff_ne_none]
theorem true_code (k : Kit G) : Made (2 ^ 15) fun c => ∀ E β π [Lends E G k β π] ρ (K : Finset (Party G)) S (y : Finding G) a u t w,
    home ρ a → table (sized 2) (· ∈ K) u → seatsOn ρ 128 S t → found ρ y w →
    Ev E (pair a (pair u (pair t w))) (y.Sound ρ G.corrupt (G.corrupt ∪ K) S) (sized 2) c (7 * 2 ^ 47 + 2 ^ 11 * π) :=
  ⟨_, fun E β π _ ρ K S y a u t w h₁ h₂ h₃ h₄ => by
    have inner (κ : Cost.Held (table (sized 2) : Cost.Rep (Party G → Prop))) (f : Cost.Held (upto 63)) (T H : Cost.Held (seatSet (G := G))) (e : (G.members ρ).Nonempty → f.a = G.f ρ)
        (e₁ : T.a ⊆ G.members ρ) (e₂ : H.a ⊆ G.members ρ) :=
      have : Has (found ρ) y w := ⟨h₄⟩
      have h₅ := Ev.caseOption (r' := sized 2) (fun o : Option (Party G → Vals) => o.elim True fun x =>
          ¬ fit G.point H.a (G.f ρ) x = none ∧ fit G.point T.a (G.f ρ) x = none)
        (Ev.want : Ev E (pair (pair (pair (pair κ.w w) f.w) T.w) H.w) y.misfit (maybe (table vals)) _ _) (ev_true trivial) fun x =>
        have := (Ev.want : Ev E (pair (pair (pair (pair (pair κ.w w) f.w) T.w) H.w) x.w) (f.a, x.a, T.a) _ _ _).comp
          (e' := fit G.point T.a (G.f ρ) x.a = none) (r' := sized 2) fun s p => (unfit_made k).spec E β π ρ ⟨_, s, p⟩ e e₁
        have := (Ev.want : Ev E (pair (pair (pair (pair (pair κ.w w) f.w) T.w) H.w) x.w) (f.a, x.a, H.a) _ _ _).comp
          (e' := fit G.point H.a (G.f ρ) x.a = none) (r' := sized 2) fun s p => (unfit_made k).spec E β π ρ ⟨_, s, p⟩ e e₂
        (Ev.want : Ev E (pair (pair (pair (pair (pair κ.w w) f.w) T.w) H.w) x.w)
          (¬ fit G.point H.a (G.f ρ) x.a = none ∧ fit G.point T.a (G.f ρ) x.a = none) (sized 2) _ _)
      (by unfold Truth; exact Ev.want : Ev E (pair (pair (pair (pair κ.w w) f.w) T.w) H.w) (Truth ρ κ.a T.a H.a y) (sized 2) _ _)
    have g₀ : Ev E (pair a (pair u (pair t w))) ρ home .fst 1 := ⟨_, _, rfl, h₁, le_rfl⟩
    have g₂ : Ev E (pair a (pair u (pair t w))) S (many seat 128) (.comp .fst (.comp .snd .snd)) 5 := ⟨_, _, rfl, seats_of h₃.1, le_rfl⟩
    have g₄ : Ev E (pair a (pair u (pair t w))) () (fun _ x => x = pair u w)
      (.pair (.comp .fst .snd) (.comp .snd (.comp .snd .snd))) 9 := ⟨_, _, rfl, rfl, le_rfl⟩
    have on : S.toFinset ⊆ G.members ρ := fun j q => h₃.2 j (List.mem_toFinset.1 q)
    have g := (((g₄.two (Ev.want : Ev E _ (min (G.f ρ % 256) 63) (upto 63) _ _)).two (Ev.want : Ev E _ S.toFinset seatSet _ _)).two
      (Ev.want : Ev E _ (S.toFinset \ G.corrupt) seatSet _ _)).comp (e' := y.Sound ρ G.corrupt (G.corrupt ∪ K) S) (r' := sized 2)
      fun _ ⟨_, s₃, e₁, ⟨_, s₂, e₂, ⟨_, s₁, e₃, e₄, q₁⟩, q₂⟩, q₃⟩ => e₁ ▸ e₂ ▸ e₃ ▸ e₄ ▸
        (inner ⟨_, u, h₂⟩ ⟨_, s₁, q₁⟩ ⟨_, s₂, q₂⟩ ⟨_, s₃, q₃⟩ (fun g => by have := f_le g; dsimp only; omega) on (sdiff_subset.trans on)).test (truth_iff h₄)
    exact g.le (by simp only [wd_eq, widths, show Nat.size 63 = 6 from rfl]; omega), Sized.out.trans (by decide +kernel)⟩

section
variable {l : List α} {r : Cost.Rep α}
theorem ev_every {p : α → Prop} (h : Ev E v l (many r N) c m) (hN : N < 2 ^ 299) (h' : ∀ z : Cost.Held r, Ev E (pair v z.w) (p z.a) (sized b) c' m') :
    Ev E v (∀ x ∈ l, p x) (sized 2) (walk c (.num 1) (.ite (.comp .snd .fst) (atCell c') (.num 0))) (m + N * (m' + 400) + 20) :=
  (inferInstance : Ev E v (∀ x ∈ l, p x) _ _ _).le (by
    have := Nat.size_le.2 hN
    have := Nat.mul_le_mul_left N (show 3 + max (5 + m' + 1) 1 + 1 + N.size + 23 ≤ m' + 400 by omega); omega)
theorem ev_tally {p : α → Bool} (h : Ev E v l (many r N) c m) (hN : N < 2 ^ 299) (h' : ∀ z : Cost.Held r, Ev E (pair v z.w) (p z.a) (sized b) c' m') :
    Ev E v (l.countP p) (sized 300) (walk c (.num 0) (ap .add (.comp .snd .fst) (atCell c'))) (m + N * (m' + 700) + 20) :=
  (inferInstance : Ev E v (l.countP p) (upto N) _ _).mono (fun _ u => ⟨u.1, u.1 ▸ size_le_of_lt (u.2.trans_lt hN)⟩) (by
    have := Nat.size_le.2 hN
    have := Nat.mul_le_mul_left N (show 3 + (5 + m' + 1) + 1 + (N.size + 2) + 1 + N.size + 23 ≤ m' + 700 by omega); omega)
end
theorem most_made : Made 600 fun g => ∀ E (z : Cost.Held (Cost.both (sized 10) (Cost.both (sized 10) (sized 10)) : Cost.Rep (ℕ × ℕ × ℕ))),
    Ev E z.w (maxFailures z.a.1 z.a.2.1 z.a.2.2) (sized 32) g (2 ^ 12) :=
  ⟨_, fun E z => by
    simp only [maxFailures, Nat.choose_two_right]
    exact Ev.wantCode.mono (fun _ => sized_le (by decide +kernel)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
def flag (p : Prop) : Code := .num (if p then 1 else 0)
instance {p : Prop} : Sized (flag p) 2 := ⟨by unfold flag; split_ifs <;> decide⟩
theorem ev_flag (p : Prop) : Ev E v p (sized 2) (flag p) 2 := by
  unfold flag; split_ifs with h; exacts [ev_true h, (ev_false h).le (by decide)]
theorem some_code : Made 128 fun c => ∀ (G : Setup) E ρ (y : Finding G) w, found ρ y w → Ev E w y.Nonempty (sized 2) c 128 :=
  ⟨_, fun _ E _ y _ ⟨a, b, c, d, g, h1, h2, h3, _, h4⟩ => by
    have g1 : Ev E (tuple [a, b, c, d]) y.blamed _ (placeCode 0) _ := ⟨_, _, run_place .., h1.1, le_rfl⟩
    have g2 : Ev E (tuple [a, b, c, d]) y.disputes _ (placeCode 1) _ := ⟨_, _, run_place .., h2.1, le_rfl⟩
    have g3 : Ev E (tuple [a, b, c, d]) y.silent _ (placeCode 2) _ := ⟨_, _, run_place .., h3.1, le_rfl⟩
    have g4 : Ev E (tuple [a, b, c, d]) y.misfit _ (placeCode 3) _ := ⟨_, _, run_place .., h4, le_rfl⟩
    subst g; exact Ev.le (by unfold Finding.Nonempty; exact Ev.want) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Counted.Cheaters.Judge
