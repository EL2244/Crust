import MoulinHelped.Counted.Proof.Coordinator.JudgePick
import MoulinHelped.Counted.Proof.Coordinator.JudgeTrue
import MoulinHelped.Counted.Proof.Programs.GameLists
open Common Cost MoulinHelped.ByteBlame MoulinHelped.OnBytes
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
variable {G : Setup} {α : Type} {E : Library} {v w : Val} {c c' c'' d : Code} {a b j m m' m'' n N ρ f β π : ℕ}

theorem ev_not {p : Prop} (h : Ev E v p (sized a) c m) : Ev E v (¬ p) (sized 2) (.ite c (.num 0) (.num 1)) (m + 3) :=
  Ev.le inferInstance (by omega)

theorem lasts_made (k : Kit G) : Made (2 ^ 16) fun c => ∀ E β π [Lends E G k β π] (z : ℕ → Search G) b ψ [Searches E z b ψ] ρ (p : Selector G)
    (K : Finset (Party G)) (n : ℕ) a u t w, 1 ≤ b → home ρ a → planner ρ p u → table (sized 2) (· ∈ K) t → sized 300 n w →
    Ev E (pair (pair (pair a u) t) w) ((G.members ρ).Nonempty ∧ #((G.corrupt ∪ K) ∩ G.members ρ) ≤ #(G.members ρ) - G.minBatch ρ ∧
      (maxFailures (G.f ρ) (#(G.members ρ) - G.minBatch ρ) #((G.corrupt ∪ K) ∩ G.members ρ) < n ∨ ∃ z, (p.pick ρ z).2 = none)) (sized 2) c (2 ^ 40 + 2 ^ 30 + 2 ^ 10 * π + 2 ^ 9 * ψ) :=
  ⟨_, fun E β π _ z b ψ _ ρ p K n a u t w e h₁ h₂ h₃ h₄ => by
    have : Has home ρ a := ⟨h₁⟩; have : Has (planner ρ) p u := ⟨h₂⟩; have : Has _ n w := ⟨h₄⟩
    have h₅ (κ : Cost.Held (table (sized 2) : Cost.Rep (Party G → Prop))) :=
      (Ev.want : Ev E (pair (pair (pair a u) κ.w) w) ((G.members ρ).filter fun j => j ∈ G.corrupt ∨ κ.a j) seatSet _ _)
    have h₆ : Ev E (pair (pair (pair a u) t) w) ((G.corrupt ∪ K) ∩ G.members ρ) seatSet _ _ := (h₅ ⟨_, t, h₃⟩).as fun _ q => by
      convert q; ext; simp [and_comm]
    have h₇ := ((Ev.want : Ev E (pair (pair (pair a u) t) w) ρ home _ _).two ((ev_num 0 1).two (Ev.want : Ev E _ p (planner ρ) _ _))).comp
      (e' := (p.pick ρ (z 0)).2) (r' := maybe (picked ρ (p.pick ρ (z 0)).1)) fun _ ⟨a, _, e₁, q₁, s, u, e₂, q₂, q₃⟩ => e₁ ▸ e₂ ▸
        ((pick_code k).spec E β π z b ψ ρ 0 p a s u q₁ (sized_le e q₂) q₃).comp (c' := .snd) fun _ q => ⟨_, 1, rfl, q.2, le_rfl⟩
    have h₈ : Ev E (pair (pair (pair a u) t) w) (∃ z, (p.pick ρ z).2 = none) (sized 2) _ _ :=
      (Ev.want : Ev E _ ((p.pick ρ (z 0)).2 = none) (sized 2) _ _).test ⟨fun q => ⟨_, q⟩, fun ⟨x, q⟩ => (pick_any p x _).1 q⟩
    have g := (Ev.want : Ev E (pair (pair (pair a u) t) w) (G.members ρ).Nonempty (sized 2) _ _).andThen fun q =>
      have : Manned G ρ := ⟨q⟩
      have := (Ev.into' (inferInstance : Ev E (pair (pair (pair a u) t) w) (G.f ρ, #(G.members ρ) - G.minBatch ρ, #((G.corrupt ∪ K) ∩ G.members ρ)) _ _ _)).once
        (f := fun x => maxFailures x.1 x.2.1 x.2.2) (most_made.spec E)
      (by dsimp only at this; exact Ev.want : Ev E (pair (pair (pair a u) t) w) (#((G.corrupt ∪ K) ∩ G.members ρ) ≤ #(G.members ρ) - G.minBatch ρ ∧
        (maxFailures (G.f ρ) (#(G.members ρ) - G.minBatch ρ) #((G.corrupt ∪ K) ∩ G.members ρ) < n ∨ ∃ z, (p.pick ρ z).2 = none)) (sized 2) _ _)
    exact g.le (by simp only [wd_eq, widths, show Nat.size 63 = 6 from rfl]; omega), Sized.out.trans (by decide +kernel)⟩
theorem misled_code (k : Kit G) (level : ℕ) : Made (2 ^ 17) fun c => ∀ E β π [Lends E G k β π] (z : ℕ → Search G) b ψ [Searches E z b ψ] N
    (y : Account G) w, 1 ≤ b → N < 2 ^ 299 → account N y w →
    Ev E w (BlameFails level y.1) (sized 2) c (2 ^ 41 + 2 ^ 15 * π + 2 ^ 9 * ψ + N * (7 * 2 ^ 47 + 2 ^ 12 + 2 ^ 11 * π)) :=
  ⟨_, fun E β π _ z b ψ _ N ⟨⟨key, p, l, K⟩, r⟩ w e hN h => by
    have g₀ : Ev E w key record (placeCode 0) 1 := let ⟨_, _, _, _, _, q, u⟩ := h; ⟨_, _, run_place .., q ▸ u.1, le_rfl⟩
    have g₁ : Ev E w key.committee home _ _ := Ev.want
    have g₂ : Ev E w p (planner key.committee) (placeCode 1) 3 := let ⟨_, _, _, _, _, q, u⟩ := h; ⟨_, _, run_place .., q ▸ u.2.1, le_rfl⟩
    have g₃ : Ev E w l.reverse (many (Cost.both (seatsOn key.committee 128) (found key.committee)) N) (placeCode 2) 5 :=
      let ⟨_, _, _, _, _, q, u⟩ := h; ⟨_, _, run_place .., q ▸ u.2.2.1, le_rfl⟩
    have g₄ : Ev E w (· ∈ K) (table (sized 2)) (placeCode 3) 7 := let ⟨_, _, _, _, _, q, u⟩ := h; ⟨_, _, run_place .., q ▸ u.2.2.2.1, le_rfl⟩
    have some (x : Cost.Held (Cost.both (seatsOn (G := G) key.committee 128) (found (G := G) key.committee))) : Ev E (pair w x.w) x.a.2.Nonempty (sized 2) _ _ :=
      Ev.comp (r := found key.committee) (c := .comp .snd .snd) ⟨_, 3, rfl, x.ok.2, le_rfl⟩ (some_code.spec G E _ x.a.2)
    have a₁ : Ev E w (∃ i ∈ p.blamed, i ∉ G.corrupt) (sized 2) _ _ := Ev.want
    have a₂ : Ev E w (∃ e ∈ p.disputes, Disjoint e G.corrupt) (sized 2) _ _ := Ev.want
    have b₃ := ev_every (p := fun y => y.2.Sound key.committee G.corrupt (G.corrupt ∪ K) y.1) g₃ hN fun x =>
      (g₁.inRound.two (g₄.inRound.two (⟨_, 7, rfl, rfl, le_rfl⟩ : Ev E (pair w x.w) () (fun _ s => s = pair x.w.fst x.w.snd)
        (.pair (.comp .fst .snd) (.comp .snd .snd)) 7))).comp fun _ ⟨a, _, e₁, q₁, u, _, e₂, q₂, e₃⟩ => e₁ ▸ e₂ ▸ e₃ ▸
          (true_code k).spec E β π _ K x.a.1 x.a.2 a u _ _ q₁ q₂ x.ok.1 x.ok.2
    have a₃ : Ev E w (∃ y ∈ l, ¬ y.2.Sound key.committee G.corrupt (G.corrupt ∪ K) y.1) (sized 2) _ _ := (ev_not b₃).test (by simp)
    have b₄ := ev_tally (p := fun y => decide y.2.Nonempty) g₃ hN fun x => (some x).bool (by simp)
    have a₄ := (((g₁.two g₂).two g₄).two b₄).comp fun _ ⟨_, w, e₁, ⟨_, t, e₂, ⟨a, u, e₃, q₁, q₂⟩, q₃⟩, q₄⟩ => e₁ ▸ e₂ ▸ e₃ ▸
      (lasts_made k).spec E β π z b ψ key.committee p K (l.countP fun x : List (Party G) × Finding G => decide x.2.Nonempty) a u t w e q₁ q₂ q₃ (by simpa using q₄)
    have b₅ := ev_every (p := fun y => y.2.Nonempty) g₃ hN some
    have a₅ : Ev E w (∃ x ∈ l, ¬ x.2.Nonempty) (sized 2) _ _ := (ev_not b₅).test (by simp)
    have or {p q : Prop} {c c' m m'} (h : Ev E w p (sized 2) c m) (h' : Ev E w q (sized 2) c' m') : Ev E w (p ∨ q) (sized 2) _ (m + m' + 3) :=
      Ev.le inferInstance (by omega)
    have and {p q : Prop} {c c' m m'} (h : Ev E w p (sized 2) c m) (h' : Ev E w q (sized 2) c' m') : Ev E w (p ∧ q) (sized 2) _ (m + m' + 3) :=
      Ev.le inferInstance (by omega)
    refine (or (and (ev_flag (1 ≤ level)) (or a₁ (or a₂ (or a₃ a₄)))) (and (ev_flag (2 ≤ level)) a₅)).le ?_
    simp only [wd_eq, widths, Nat.mul_add N]; omega, Sized.out.trans (by decide +kernel)⟩

def batchKey : Task G → Option KeyInfo | .batch _ key _ => some key | _ => none
theorem batchKey_made : Made 128 fun c => ∀ (G : Setup) E (t : Task G) w, task t w → Ev E w (batchKey t) (maybe record) c 64 :=
  ⟨byKind (.num 0) (.pair (.num 1) (placeCode 1)) (.num 0), fun _ E t _ ⟨⟨e, _⟩, _, h⟩ => e ▸
    (evByKind (n := 6) (fun _ e => by subst e; exact ⟨_, 1, rfl, rfl, by omega⟩) (fun _ _ _ e => by subst e; exact ⟨_, 6, rfl, ⟨rfl, h⟩, le_rfl⟩)
      fun _ _ _ e => by subst e; exact ⟨_, 1, rfl, rfl, by omega⟩).le (by omega), by decide +kernel⟩
def Filed (R : List Bytes) (Q : List KeyInfo) (d : Transcript G) : Prop := List.ofFn (d.reply 1).sid ∈ R → (batchKey d.task).elim True (· ∈ Q)
theorem rid_sized {r : Broadcast G} (h : common β r w) : sized 520 (List.ofFn r.sid : Bytes) (place 4 w) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl, -, -, -, -, rfl, -⟩ := h
  exact ⟨rfl, (Small.out (α := Dig) r.sid).trans (by decide)⟩
theorem filed_made (G : Setup) : Made 2000 fun c => ∀ E β (R : Cost.Held (asSet : Cost.Rep (List Bytes))) (Q : Cost.Held (asSet : Cost.Rep (List KeyInfo)))
    (d : Transcript G) w, 2 ≤ β → Programs.digest β d w → Ev E (pair (pair R.w Q.w) w) (Filed R.a Q.a d) (sized 2) c (2 ^ 18) :=
  ⟨_, fun E β R Q d w e h => by
    have h₁ := ((ev_snd (E := E) (v := pair R.w Q.w) h).two (ev_num 1 2)).comp (e' := d.reply 1) (r' := common β)
      fun _ ⟨u, t, e₁, q, q'⟩ => e₁ ▸ (reply_made G).spec E β d 1 u t e q ⟨q'.1, by decide⟩
    have h₂ : Ev E (pair (pair R.w Q.w) w) (List.ofFn (d.reply 1).sid : Bytes) (sized 520) _ _ :=
      h₁.place 4 fun _ => rid_sized
    have h₃ := ((ev_snd (E := E) (v := pair R.w Q.w) h).place 0 (r' := task) fun _ u => u.1).comp (batchKey_made.spec G E d.task)
    exact Ev.le (by unfold Filed; exact Ev.want) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem runs_made (G : Setup) : Made 4000 fun c => ∀ E β N j (y : Account G) (s : State G) u w, 2 ≤ β → j + N < 2 ^ 299 →
    account N y u → state β j s w → Ev E (pair u w) (∀ a ∈ s.runs, List.ofFn (a.transcript.reply 1).sid ∈ y.2 → ∀ S key K, a.transcript.task = .batch S key K →
      ∃ j, (j, key) ∈ s.reports) (sized 2) c (2 ^ 10 + (j + N) * 2 ^ 20) :=
  ⟨_, fun E β N j y s u w e hN h h' => by
    obtain ⟨adds, tests, l₁, l₂, -⟩ := h'.2.1
    have h₁ : Ev E (pair u w) y.2.reverse (many (sized 520) N) (.comp (placeCode 4) .fst) 11 :=
      let ⟨_, _, _, _, _, q, p⟩ := h; ⟨_, _, by subst q; rfl, p.2.2.2.2, le_rfl⟩
    have h₂ : Ev E (pair u w) s.reports (many reported j) (.comp (placeCode 3) .snd) 9 := ⟨_, _, rfl, h'.2.2.2.2.1, le_rfl⟩
    have h₃ := (h₂.revMap (f := (·.2)) (s := sized (2 ^ 16)) (c' := .comp .snd .snd) (m' := 3) fun z => ⟨_, _, rfl, z.ok.1.2.1, le_rfl⟩).members
    have inner (R Q : Val) (q₁ : asSet y.2.reverse R) (q₂ : asSet (s.reports.map (·.2)).reverse Q) :=
      evAllBelow (E := E) (v := pair (pair u w) (pair R Q)) (n := s.runs.length) (N := j) (f := fun i => (s.runs[i]?.map (less adds tests)).elim True fun a =>
        Filed y.2.reverse (s.reports.map (·.2)).reverse a.transcript) (c' := .comp (placeCode 0) (.comp (placeCode 0) (.comp .snd .fst)))
        (hn := ⟨_, 7, rfl, ⟨l₁, h'.1.1⟩, le_rfl⟩) (h := fun i =>
        Ev.caseOption (r := lateRun β) (r' := sized 2) (fun o : Option (OnlineRun G) => o.elim True fun a => Filed y.2.reverse (s.reports.map (·.2)).reverse a.transcript)
          (Ev.op (x := ()) (r := fun _ t => t = place 1 (place 0 w)) (r' := sized 300) (k := 600) .get
            (c := .comp (placeCode 1) (.comp (placeCode 0) (.comp .snd (.comp .fst .fst)))) ⟨_, 11, rfl, rfl, le_rfl⟩
            (ev_snd (x := i.a) ⟨i.ok.1, i.ok.1 ▸ size_le_of_lt (d := 299) (by have := i.ok.2; omega)⟩)
            fun _ _ p p' => ⟨p ▸ p'.1 ▸ l₂ i.a, Nat.mul_le_mul_left 2 p'.2⟩) (ev_true trivial) fun a =>
          Ev.comp (e := ()) (r := fun _ t => t = pair (pair R Q) (place 1 a.w)) (c := .pair (.comp .snd (.comp .fst .fst)) (.comp (placeCode 1) .snd))
            ⟨_, 11, rfl, rfl, le_rfl⟩ fun _ t => t ▸ (filed_made G).spec E β ⟨_, R, q₁⟩ ⟨_, Q, q₂⟩ a.a.transcript _ e a.ok.2.2.1)
    have g := (h₁.members.two h₃).keep (y := ∀ i, i < s.runs.length → (s.runs[i]?.map (less adds tests)).elim True fun a =>
        Filed y.2.reverse (s.reports.map (·.2)).reverse a.transcript) (r' := sized 2) fun _ ⟨R, Q, e₁, q₁, q₂⟩ => e₁ ▸ inner R Q q₁ q₂
    refine (g.test ⟨fun q a p p' S key K t => ?_, fun q i p => ?_⟩).le ?_
    · obtain ⟨i, l, rfl⟩ := List.getElem_of_mem p
      have := q i l
      simp only [List.getElem?_eq_getElem l, Option.map_some, Option.elim, Filed, less, t, batchKey] at this
      simpa using this (by simpa using p')
    · simp only [List.getElem?_eq_getElem p, Option.map_some, Option.elim, Filed, less]
      intro p'
      have := q _ (List.getElem_mem p) (by simpa using p')
      cases t : s.runs[i].transcript.task <;> simp only [batchKey]
      simpa using this _ _ _ t
    · have := Nat.size_le.2 (show j < 2 ^ 299 by omega); have := Nat.size_le.2 (show N < 2 ^ 299 by omega)
      have := Nat.mul_le_mul_left N (show 2 * 520 + 9 + N.size + 23 ≤ 2 ^ 20 by omega)
      have := Nat.mul_le_mul_left j (show 5 + 3 + 1 + 3 + 1 + j.size + 23 ≤ 2 ^ 18 by omega)
      have := Nat.mul_le_mul_left j (show 2 * 2 ^ 16 + 9 + j.size + 23 ≤ 2 ^ 18 by omega)
      have := Nat.mul_le_mul_left j (show 1 + max (1 + (11 + 1 + 1 + 600 + 1 + max 2 (11 + 2 ^ 18 + 1) + 11) + 1) 1 + 1 + 2 * j.size + 17 ≤ 2 ^ 19 by omega)
      omega, Sized.out.trans (by decide +kernel)⟩
theorem ended_code (k : Kit G) (level : ℕ) : Made (2 ^ 18) fun c => ∀ E β π [Lends E G k β π] (z : ℕ → Search G) b ψ [Searches E z b ψ] N j
    (y : Account G) (s : State G) u w, 1 ≤ b → j + N < 2 ^ 299 → account N y u → state β j s w →
    Ev E (pair u w) (BlameFails level y.1 ∧ ∀ a ∈ s.runs, List.ofFn (a.transcript.reply 1).sid ∈ y.2 → ∀ S key K, a.transcript.task = .batch S key K →
      ∃ j, (j, key) ∈ s.reports) (sized 2) c (2 ^ 42 + 2 ^ 15 * π + 2 ^ 9 * ψ + N * (7 * 2 ^ 47 + 2 ^ 21 + 2 ^ 11 * π) + j * 2 ^ 20) :=
  ⟨_, fun E β π l z b ψ _ N j y s u w e hN h h' => by
    have g := ((misled_code k level).spec E β π z b ψ N y u e (by omega) h).inRound.andThen fun _ =>
      (runs_made G).spec E β N j y s u w (le_trans (by decide) l.large.1) hN h h'
    exact g.le (by simp only [Nat.add_mul j N, Nat.mul_add N, Nat.mul_add j]; omega), Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Counted.Cheaters.Judge
