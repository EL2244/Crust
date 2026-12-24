import MoulinMajority.Counted.Proof.Coordinator.JudgeMisfit
open Common Cost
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
variable {G : Setup} {E : Library} {v w : Val} {c c' c'' d : Code} {a b j k m m' m'' n N ρ f : ℕ} {x : Party G → Vals} {s : List (Party G)}

variable {α β : Type}

theorem again_credit (I : ℕ → ℕ → Val → Prop) (step : ∀ i < n, ∀ φ s, I i φ s → ∃ φ' j,
      Ev E (pair (pair v (num i)) s) () (fun _ => I (i + 1) φ') c j ∧ j + φ' ≤ m + φ) : ∀ k i φ s, i + k = n → I i φ s →
    ∃ s' j φ', Cost.again (run E (Cost.round c)) k (pair (pair v (num i)) s) = pure (pair (pair v (num n)) s', j) ∧ I n φ' s' ∧
      j + φ' ≤ k * (m + 2 * n.size + 17) + 1 + φ
  | 0, i, φ, s, e, h => ⟨s, 1, φ, by subst e; rfl, by subst e; exact h, by omega⟩
  | k + 1, i, φ, s, e, h => by
    obtain ⟨φ₁, j₀, h0, h0'⟩ := step i (by omega) φ s h
    obtain ⟨s₁, j₁, h1, h2, h3⟩ := h0.out
    obtain ⟨s', j, φ', h4, h5, h6⟩ := again_credit I step k (i + 1) φ₁ s₁ (by omega) h2
    have e1 : run E (Cost.round c) (pair (pair v (num i)) s) =
        pure (pair (num 1) (pair (pair v (num (i + 1))) s₁), 17 + i.size + j₁) := by
      simp only [run, h1]
      show Prog.ret (_, Nat.size 1 + 1 + (1 + 1 + 1 + (1 + 1 + 1 + (Nat.size 1 + 1) + 1 + (i.size + Nat.size 1 + 1) + 1) + 1 + j₁ + 1) + 1) =
        Prog.ret _
      exact congrArg Prog.ret (Prod.ext rfl (by simp only [Nat.size_one]; omega))
    refine ⟨s', 17 + i.size + j₁ + j + (k + 1).size, φ', ?_, h5, ?_⟩
    · rw [Cost.again, e1]; show (if num 1 = num 0 then _ else Cost.again _ k (pair (pair v (num (i + 1))) s₁)).bind _ = _
      rw [if_neg (by simp), h4]; rfl
    · have := Nat.size_le_size (show i ≤ n by omega); have := Nat.size_le_size (show k + 1 ≤ n by omega)
      rw [Nat.add_mul]; omega
theorem ev_credit {x : α} {e : β} {r : Cost.Rep α} {r' : Cost.Rep β} {φ t : ℕ} (I : ℕ → ℕ → Val → Prop) (hn : Ev E v n (upto N) c'' m'')
    (h : Ev E v x r c' m') (start : ∀ s, r x s → I 0 φ s)
    (step : ∀ i < n, ∀ φ s, I i φ s → ∃ φ' j, Ev E (pair (pair v (num i)) s) () (fun _ => I (i + 1) φ') c j ∧ j + φ' ≤ m + φ)
    (stop : ∀ φ' s, I n φ' s → r' e s ∧ φ ≤ t + φ') :
    Ev E v e r' (upToBy c'' c' c) (N * (m + 2 * N.size + 17) + m' + m'' + 9 + t) := by
  obtain ⟨s, j, h1, h2, h3⟩ := h.out; obtain ⟨_, i, g1, ⟨rfl, g2⟩, g3⟩ := hn.out
  obtain ⟨s', j', φ', h4, h5, h6⟩ := again_credit I step n 0 φ s (by omega) (start s h2)
  have := Nat.mul_le_mul g2 (show m + 2 * n.size + 17 ≤ m + 2 * N.size + 17 by have := Nat.size_le_size g2; omega)
  have := (stop φ' s' h5).2
  refine ⟨s', i + (1 + 1 + 1 + j + 1) + 1 + j' + 1 + 1 + 1, ?_, (stop φ' s' h5).1, by omega⟩
  simp only [run, h1, g1]
  show ((Cost.again (run E (Cost.round c)) n (pair (pair v (num 0)) s)).bind _).bind _ = _
  rw [h4]; rfl
theorem ev_cases {o : Option α} {y : β} {r : Cost.Rep α} {r' : Cost.Rep β} (h : Ev E v o (maybe r) c m)
    (h' : o = none → Ev E v y r' c' m') (h'' : ∀ z : Cost.Held r, o = some z.a → Ev E (pair v z.w) y r' c'' m') :
    Ev E v y r' (onSome c c' c'') (m + m' + 11) :=
  (h.keep fun u t => Ev.branch (p := o ≠ none) (t := ()) (rt := fun _ s => s = u) ⟨_, 1, rfl, rfl, le_rfl⟩
    (fun _ e => by
      subst e; cases o
      exacts [⟨fun _ g => g rfl, fun _ => t⟩, ⟨fun e => absurd (e ▸ t.1) (by simp [fst]), fun g => (g (by simp)).elim⟩])
    (fun g => by cases o; exacts [absurd rfl g, (h'' ⟨_, _, t.2⟩ rfl).under])
    fun g => by cases o; exacts [(h' rfl).inRound, (g (by simp)).elim]).le (by omega)

abbrev place' : ℕ := 102000100
section
variable {W : List (Vals × List (Twin × Vals))}
theorem firstOff_succ : firstOff W (n + 1) = (firstOff W n).or (if ¬ Lies W n then some n else none) := by
  rw [firstOff, List.range_succ, List.find?_append, show [n].find? (fun k => ¬ Lies W k) = if ¬ Lies W n then some n else none by
    by_cases e : Lies W n <;> simp [e]]; rfl
@[irreducible] def halt (W : List (Vals × List (Twin × Vals))) : ℕ := (firstOff W long).getD long
theorem halt_eq : halt W = (firstOff W long).getD long := by unfold halt; rfl
theorem halt_le : halt W ≤ long := by
  unfold halt; cases e : firstOff W long; · exact le_rfl
  exact (List.mem_range.1 (List.find?_range_eq_some.1 e).2.1).le
theorem halt_lies (h : k < halt W) : Lies W k := by
  unfold halt at h; cases e : firstOff W long <;> rw [e] at h
  · simpa using List.find?_range_eq_none.1 e k h
  · simpa using (List.find?_range_eq_some.1 e).2.2 k h
theorem le_halt (h : ∀ i < k, Lies W i) (l : k ≤ long) : k ≤ halt W := by
  unfold halt; cases e : firstOff W long; · exact l
  exact not_lt.1 fun g => of_decide_eq_true (List.find?_range_eq_some.1 e).1 (h _ g)
end
theorem look_made : Made 1200 fun g => ∀ E (z : Cost.Held scaled') (k y : Cost.Held (upto long)), (∀ i < k.a, Lies z.a i) →
    Ev E (pair (pair z.w k.w) y.w) (if ¬ Lies z.a y.a then some y.a else none) (maybe (upto long)) g (100 + if k.a ≤ y.a then place' else 1) :=
  ⟨_, fun E z k y e => by
    have := (⟨_, 5, rfl, rfl, le_rfl⟩ : Ev E (pair (pair z.w k.w) y.w) () (fun _ t => t = pair z.w y.w)
      (.pair (.comp .fst .fst) .snd) 5).comp (e' := ¬ Lies z.a y.a) (r' := sized 2) fun _ t => t ▸ lies_made.spec E z y
    have h : Ev E (pair (pair z.w k.w) y.w) (if ¬ Lies z.a y.a then some y.a else none) (maybe (upto long)) _ place' :=
      (Ev.into' (inferInstance : Ev E (pair (pair z.w k.w) y.w) (if ¬ Lies z.a y.a then some y.a else none) _ _ _)).le (by decide +kernel)
    obtain ⟨j, hj⟩ : ∃ j, j = if k.a ≤ y.a then place' else 1 := ⟨_, rfl⟩
    have g := (Ev.want : Ev E (pair (pair z.w k.w) y.w) (k.a ≤ y.a) (sized 2) _ _).branch (m' := j) (m'' := j) (fun _ => test_zero)
      (fun q => h.le (by rw [hj, if_pos q])) fun q => (evNone.as fun _ t => by rw [if_neg (not_not.2 (e _ (not_le.1 q)))]; exact t).le
        (by rw [hj, if_neg q])
    rw [← hj]; exact g.le (by simp only [wd_eq, show Nat.size long = 23 from rfl, max_self]; omega), Sized.out.trans (by decide +kernel)⟩
theorem scan_made : Made 1400 fun g => ∀ E (z : Cost.Held scaled') (k : Cost.Held (upto long)), (∀ i < k.a, Lies z.a i) →
    Ev E (pair z.w k.w) (firstOff z.a long) (maybe (upto long)) g (2 ^ 30 + place' * (halt z.a + 1 - k.a)) :=
  ⟨_, fun E z k e => by
    obtain ⟨C, hC⟩ : ∃ C, C = place' := ⟨_, rfl⟩
    have L (y : Cost.Held (upto long)) : Ev E (pair (pair z.w k.w) y.w) (if ¬ Lies z.a y.a then some y.a else none) (maybe (upto long))
        look_made.code (100 + if k.a ≤ y.a then C else 1) := by rw [hC]; exact look_made.spec E z k y e
    obtain ⟨n, hn⟩ : ∃ n, n = long := ⟨_, rfl⟩
    have g := ev_credit (E := E) (v := pair z.w k.w) (e := firstOff z.a n) (r' := maybe (upto long)) (φ := C * (halt z.a + 1 - k.a))
      (t := C * (halt z.a + 1 - k.a)) (m := 150) (n := n) (N := long) (fun i φ s => maybe (upto long) (firstOff z.a i) s ∧ φ = C * (halt z.a + 1 - max i k.a))
      ((ev_upto long_le).as fun _ p => hn ▸ p) (evNone (r := upto long)) (fun _ p => ⟨p, by simp⟩) (fun i l φ u p =>
        ⟨C * (halt z.a + 1 - max (i + 1) k.a), _, (ev_cases (y := firstOff z.a (i + 1)) (r' := maybe (upto long)) (ev_snd p.1)
          (m' := 110 + if firstOff z.a i = none ∧ k.a ≤ i then C else 0)
          (fun o => ((L ⟨i, num i, rfl, hn ▸ l.le⟩).inRound.as fun _ t => by rw [firstOff_succ, o]; exact t).le (by
            simp only [o, true_and]; split_ifs <;> omega))
          fun x o => ((evSome x.ok).as fun _ t => by rw [firstOff_succ, o]; exact t).le (by omega)).as fun _ t => ⟨t, rfl⟩, by
          rw [p.2]; split_ifs with q
          · have : i ≤ halt z.a := le_halt (fun a b => by simpa using List.find?_range_eq_none.1 q.1 a b) (hn ▸ l.le)
            rw [show halt z.a + 1 - max i k.a = halt z.a + 1 - max (i + 1) k.a + 1 by omega, Nat.mul_succ]; omega
          · have := Nat.mul_le_mul_left C (show halt z.a + 1 - max (i + 1) k.a ≤ halt z.a + 1 - max i k.a by omega); omega⟩)
      fun φ _ p => And.intro (And.left p) (Nat.le_add_right _ φ)
    rw [hn] at g
    refine g.le ?_
    rw [← hC]; generalize C * _ = t
    simp only [show Nat.size long = 23 from rfl]; simp only [long]; omega, Sized.out.trans (by decide +kernel)⟩

def Fits (ρ : ℕ) (x : Party G → Vals) (s : List (Party G)) (k : ℕ) : Prop := ∀ i < k, fit G.point s.toFinset (G.f ρ) (x · i) ≠ none
theorem Fits.sub {s' : List (Party G)} (h : Fits ρ x s k) (e : s' ⊆ s) : Fits ρ x s' k := fun i l => by
  have := h i l
  rw [← Option.isSome_iff_ne_none, fit_isSome] at this ⊢
  exact this.imp fun _ g j u => g j (by simpa using e (by simpa using u))
theorem seek_made : Made 9000 fun g => ∀ (G : Setup) [Fair G] E ρ (z : Cost.Held (Cost.both (upto 63) (Cost.both (table vals) spots) :
    Cost.Rep (ℕ × (Party G → Vals) × List (Party G)))) (k : Cost.Held (upto long)) T, z.a.2.2.Nodup → (∀ i ∈ z.a.2.2, i ∈ G.members ρ) → z.a.1 = G.f ρ →
    Fits ρ z.a.2.1 z.a.2.2 k.a → T = place' * (halt (scales z.a.1 z.a.2.1 z.a.2.2) + 1 - k.a) → Ev E (pair z.w k.w) (misfitValue ρ z.a.2.1 z.a.2.2, halt (scales z.a.1 z.a.2.1 z.a.2.2))
      (Cost.both (maybe column) (upto long)) g (2 ^ 38 + 2 ^ 34 + T) :=
  ⟨_, fun G _ E ρ z k T hs hon e l hT => by
    rw [misfit_eq hs hon (fun _ => e) fun j => (z.ok.2.1 j).2, halt_eq]
    have h := (((scales_made.spec G E z).inRound : Ev E (pair z.w k.w) (scales z.a.1 z.a.2.1 z.a.2.2) scaled' _ _).two (ev_snd k.ok)).comp (e' := firstOff (scales z.a.1 z.a.2.1 z.a.2.2) long)
      (r' := maybe (upto long)) (c' := scan_made.code) (m' := 2 ^ 30 + place' * (halt (scales z.a.1 z.a.2.1 z.a.2.2) + 1 - k.a))
      fun _ ⟨u, t, e', p, p'⟩ => by
        subst e'; exact scan_made.spec E ⟨_, u, p⟩ ⟨_, t, p'⟩ fun i q => (lies_iff hs hon fun _ => e).2 (l i q)
    have g := Ev.caseOption (r' := Cost.both (maybe column) (upto long)) (fun o => (o.map fun k j => z.a.2.1 j k, o.getD long)) h
      (ev_pair evNone (ev_upto long_le)) fun y =>
        (⟨pair (pair (num 1) (pair z.w.snd.fst y.w)) y.w, 14, rfl, ⟨⟨rfl, _, _, rfl, z.ok.2.1, y.ok⟩, y.ok⟩, le_rfl⟩ :
          Ev E (pair (pair z.w k.w) y.w) _ _ (.pair (.pair (.num 1) (.pair (.comp .fst (.comp .snd (.comp .fst .fst))) .snd)) .snd) 14)
    refine g.le ?_
    rw [← hT]; omega, Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Counted.Cheaters.Judge
