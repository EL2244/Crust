import MoulinHelped.Counted.Proof.Coordinator.HubBase
open Cost MoulinHelped.Counted.Programs
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 400
set_option linter.unusedVariables false
namespace MoulinHelped.Counted.Cheaters.Coordinator
open Classical Finset Function Shared.Games Moulin.Proof MoulinHelped Cost.Val MoulinHelped.Counted.Programs
open Cost.Data (code)
variable {G : Setup} {k : Kit G} {E : Library} {v w : Val} {c c' : Code} {a m m' n j β π : ℕ} {b : Turn G} {l : List (Party G)}

theorem evK (h : Ev E v b (turn β j) c m) : Ev E v b.K (upto 32) (.ite (.comp (placeCode 7) (.comp (placeCode 2) c)) (.num 4)
    (.comp (placeCode 1) (.comp (placeCode 0) c))) (2 * m + 40) :=
  have A : Ev E v b.c.K (upto 32) _ (m + 2 + 4) := inferInstance
  have B : Ev E v b.p _ _ (m + 6) := inferInstance
  have C : Ev E v 4 (upto 32) (.num 4) 4 := ⟨_, 4, rfl, ⟨rfl, by decide⟩, le_rfl⟩
  ((ev_failed B).branch (e := b.K) (p := b.p.failed = true) (m' := 4) (m'' := m + 2 + 4) (fun _ => test_bool)
    (fun e => by rw [Turn.K, if_pos e]; exact C) fun e => by rw [Turn.K, if_neg e]; exact A).le (by omega)
theorem seats_code (h : seatsOn a n l w) : w = code l := (code_of_many h.1).1
theorem turn.record (h : turn β j b w) : Programs.record b.c.a.key (code b.c.a.key) := h.1.1.1.1.1 ▸ h.1.1.1
theorem turn.task [Programs.Fair G] (h : turn β j b w) : Programs.task b.task (code b.task) := task_of_ok h.ok h.record
theorem turn.later [Programs.Fair G] (h : turn β j b w) : Programs.task b.task.afterCommit (code b.task.afterCommit) :=
  task_of_ok h.afterOk (by rw [h.after]; exact h.record)
theorem batch_made : Made 256 fun g => ∀ (G : Setup) [Programs.Fair G] E β j (b : Turn G) w, turn β j b w → Ev E w b.task task g 128 :=
  ⟨_, fun G _ E β j b w h => by
    have H := ev_id (E := E) h
    refine (((evTag 1).two (Ev.two (ev b.S) (Ev.two (ev b.c.a.key) (Ev.two (evK H) (Ev.two (ev b.size.slots) (Ev.two (ev b.size.holderCount) (ev b.T))))))).as ?_).le (by decide)
    rintro _ ⟨_, _, rfl, rfl, _, _, rfl, p, _, _, rfl, q, _, _, rfl, q₁, _, _, rfl, q₂, _, _, rfl, q₃, q₄⟩
    rw [seats_code p, q.1.1, q₁.1, q₂.1, q₃.1, q₄.1, ← h.sorted]; exact h.task, Sized.out.trans (by decide +kernel)⟩
theorem later_made : Made 256 fun g => ∀ (G : Setup) [Programs.Fair G] E β j (b : Turn G) w, turn β j b w → Ev E w b.task.afterCommit task g 128 :=
  ⟨_, fun G _ E β j b w h => by
    have H := ev_id (E := E) h
    refine (((evTag 1).two (Ev.two (ev (b.i :: b.W)) (Ev.two (ev b.c.a.key) (Ev.two (evK H) (Ev.two evEnd (Ev.two evEnd (ev b.T))))))).as ?_).le (by decide)
    rintro _ ⟨_, _, rfl, rfl, _, _, rfl, p, _, _, rfl, q, _, _, rfl, q₁, _, _, rfl, rfl, _, _, rfl, rfl, q₄⟩
    have := h.later
    rw [h.after] at this ⊢
    rw [seats_code p, q.1.1, q₁.1, q₄.1]; dsimp only; conv_rhs => rw [← h.holders]
    exact this, Sized.out.trans (by decide +kernel)⟩
theorem points_code [Programs.Fair G] {ρ : ℕ} (h : l.Pairwise (· < ·)) (e : ∀ i ∈ l, i ∈ G.members ρ) :
    code (l.toFinset.image G.point) = code (l.map G.point) ∧ #(l.toFinset.image G.point) = l.length := by
  have up : (l.map G.point).Pairwise (· < ·) := List.pairwise_map.2 (h.imp_of_mem fun a b q => ((Fair.ok (G := G)).2 ρ).1 (e _ a) (e _ b) q)
  have s : (l.toFinset.image G.point).sort (· ≤ ·) = l.map G.point :=
    List.Pairwise.eq_of_mem_iff (r := (· < ·)) (sortedLT_sort _).pairwise up fun x => by simp
  exact ⟨congrArg code s, by rw [← length_sort (· ≤ ·), s, List.length_map]⟩
def chosenList (ρ : ℕ) (W L : List (Party G)) : List (Party G) := if (∀ i ∈ L, i ∈ W) ∧ L.length = G.threshold ρ then L else W.take (G.threshold ρ)
theorem chosen_eq (ρ : ℕ) (W : List (Party G)) (T : Finset (Party G)) :
    chosenSigners ρ W T = (chosenList ρ W (T.sort (· ≤ ·))).toFinset.image G.point := by
  unfold chosenSigners chosenList
  by_cases e : T ⊆ W.toFinset ∧ #T = G.threshold ρ
  · rw [if_pos e, if_pos (by simpa [subset_iff] using e), sort_toFinset]
  · rw [if_neg e, if_neg (by simpa [subset_iff] using e)]
theorem chosen_made (k : Kit G) : Made (2 ^ 12) fun g => ∀ E β π [Lends E G k β π] ρ p W (T : Finset (Party G)) u w s, home ρ u → picked ρ p W w →
    sized β (T.sort (· ≤ ·)) s → Ev E (pair u (pair w s)) (chosenSigners ρ W T) (keptBy ρ W) g
      (Poly.pure ⟨2 ^ 25, 16, 0, 2 ^ 8, 0, 0, 0, 0⟩ β π) := by
  apply Exists.intro; refine ⟨fun E β π _ ρ p W T u w s h₀ h₁ h₂ => ?_, ?_⟩
  · have := h₁.manned
    have : Has home ρ u := ⟨h₀⟩; have : Has (many seat 128) W w := ⟨Judge.seats_of h₁.1.1⟩
    have up : (T.sort (· ≤ ·)).Pairwise (· < ·) := (sortedLT_sort _).pairwise
    have tl : G.threshold ρ ≤ W.length := (le_max_left ..).trans h₁.2.2.1
    have t₀ : G.threshold ρ ≤ 128 := (t_le (Manned.out (G := G) (ρ := ρ))).2.1
    rw [chosen_eq]
    generalize T.sort (· ≤ ·) = L at h₂ up
    have q : many seat β L s := h₂.1 ▸ many_seats (many_of_code L (h₂.1 ▸ h₂.2)).1.1
    have g : Ev E (pair u (pair w s)) L (many seat β) (.comp .snd .snd) 3 := ⟨_, _, rfl, q, le_rfl⟩
    have g₀ : Ev E (pair u (pair w s)) (L.drop 128 = []) (sized 2) _ _ := ev _
    clear g
    have N : Ev E (pair u (pair w s)) (G.threshold ρ) (upto 128) _ _ := Ev.want
    have F : Ev E (pair u (pair w s)) (W.take (G.threshold ρ)) (many seat 128) _ _ := Ev.want
    have A : Ev E (pair u (pair w s)) (chosenList ρ W L) (many seat 128) _ _ := g₀.branch (fun _ => test_zero) (fun e =>
      have g : Ev E (pair u (pair w s)) L (many seat 128) (.comp .snd .snd) 3 := ⟨_, _, rfl, q.le (by simpa using e), le_rfl⟩
      Safe.evIte (P := (∀ i ∈ L, i ∈ W) ∧ L.length = G.threshold ρ) (Ev.want (r := sized 2)) (fun _ => g) fun _ => F)
      fun e => F.as fun _ y => by rwa [chosenList, if_neg fun x => e (by simp; omega)]
    have sub : ∀ i ∈ chosenList ρ W L, i ∈ W := by
      unfold chosenList; split_ifs with e; exacts [e.1, fun _ => List.mem_of_mem_take]
    have c := points_code (l := chosenList ρ W L) (ρ := ρ) (by unfold chosenList; split_ifs; exacts [up, h₁.2.1.take]) fun i e => h₁.1.2 i (sub i e)
    have len : (chosenList ρ W L).length = G.threshold ρ := by unfold chosenList; split_ifs with e; exacts [e.2, by simp [tl]]
    apply Ev.le
    · apply A.comp; intro x y
      have S := ev_id (E := E) y
      have Q : ∀ z : Cost.Held seat, Ev E (pair x z.w) (G.point z.a) (upto 128) _ _ := fun z => evPoint (h := ev_snd z.ok)
      exact (inferInstance : Ev E x ((chosenList ρ W L).map G.point) (many (upto 128) 128) _ _).as fun _ g =>
        ⟨(code_of_many (many_mono (r' := sized 9) (fun _ _ => Sub.out _ _) g g.1)).1.trans c.1.symm, c.2.trans len,
          image_subset_image fun i e => by simpa using sub i (by simpa using e)⟩
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem passed_made : Made 1024 fun g => ∀ (G : Setup) [Programs.Fair G] E β j (b : Turn G) l wb wl, turn β j b wb → follows β b l wl → 0 < l.n → l.n ≤ 30 →
    Ev E (pair wb wl) (b.passed l) (fun l' w => trails β b l' w ∧ 0 < l'.n ∧ l'.n ≤ 30) g 1024 :=
  ⟨_, fun G _ E β j b l wb wl h h' e e' => by
    have B : Ev E (pair wb wl) b (turn β j) .fst 1 := ⟨_, _, rfl, h, le_rfl⟩
    have L : Ev E (pair wb wl) l (follows β b) .snd 1 := ev_snd h'
    have T := B.comp (later_made.spec G E β j b)
    have A : Ev E (pair wb wl) { l with task := b.task.afterCommit } (Wire.linkRep β <| Wire.linkParts ·) _ _ := evSet 1 L T fun _ _ p q => by
      have := p.1.1.1.1; revert this; unfold Wire.linkParts; apply setTail; exact setHead q
    have N : Ev E (pair wb wl) 17 cnt (.num 17) 6 := ⟨_, _, rfl, Wire.cnt_of (by decide), le_rfl⟩
    have C : Ev E (pair wb wl) { l with task := b.task.afterCommit, n := 17 } (Wire.linkRep β <| Wire.linkParts ·) _ _ := evSet 14 A N fun _ _ p q => by
      revert p; unfold Wire.linkParts; iterate 14 apply setTail
      exact setHead q
    refine ((ev b.size.slots (E := E) (v := pair wb wl)).branch (p := b.task.slots ≠ 0) (fun _ q => by rw [q.1]; exact num.injEq .. ▸ not_not.symm)
      (fun g => C.as fun _ q => ?_) fun g => L.as fun _ q => ?_).le (by decide)
    · rw [Turn.passed, if_neg g]
      exact ⟨⟨⟨⟨⟨q, .inl (h'.2.1 ▸ h.signer), fun g => absurd g (by simp), fun _ => (after_facts _ _ b.size).2.2.2⟩, ⟨_, _, _, h.after⟩,
        h'.1.1.2.2⟩, rfl⟩, h'.2.1, h.signer⟩, by simp, by simp⟩
    · have g : b.task.slots = 0 := not_not.1 g
      have : b.task.afterCommit = b.task := by
        unfold Turn.task at g ⊢; generalize b.size = s at g ⊢; obtain ⟨_, _, _, _⟩ := s; obtain rfl : _ = 0 := g; rfl
      rw [Turn.passed, if_pos g]; exact ⟨by unfold trails; rw [this]; exact q, e, e'⟩, Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Counted.Cheaters.Coordinator
