import MoulinHelped.Adaptive.Counted.Proof.PatchHand
/-! # The draws of a session after a patch -/
open Common Cost Moulin Moulin.Proof MoulinMajority.IdealSigner
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Moulin.Proof MoulinMajority MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {k : Kit G} {α γ : Type} {E : Library} {v w : Val} {c c' : Code} {m m' β π : ℕ}
  {D : Finset (Party G)} {j : Party G} {S : SessionView G} {d : Transcript G}

theorem ev_both {x : α} {y : γ} {r r'} (h : Ev E v x r c m) (h' : Ev E v y r' c' m') :
    Ev E v (x, y) (Cost.both r r') (.pair c c') (m + m' + 1) := (h.two h').as fun _ ⟨_, _, e, p, q⟩ => e ▸ ⟨p, q⟩
/-- The wide masks of j and h change places. -/
theorem swapped_made (k : Kit G) : Made (2 ^ 12) fun c => ∀ E β π [Lends E G k β π] (t : Task G) f (j h : Party G) wt wf, task t wt →
    widesAt t f wf → j ∈ seats t → h ∈ seats t →
    Ev E (pair (pair wt wf) (pair (code j) (code h))) (f ∘ Equiv.swap j h) (widesAt t) c (2 ^ 21 + 2 * π) :=
  ⟨_, fun E β π _ t f j h wt wf h₀ h₁ hj hh => by
    have g₀ : Ev E (pair (pair wt wf) (pair (code j) (code h))) t task (.comp .fst .fst) 3 := ⟨_, _, rfl, h₀, le_rfl⟩
    have g₁ : Ev E (pair (pair wt wf) (pair (code j) (code h))) (seats t) (many seat 256) _ _ := inferInstance
    refine' ((evCells (s := 2 ^ 30) (r := vals) (f := fun i => wideOf (f (Equiv.swap j h i))) g₁ fun i hi => ?a).as
      (r' := widesAt t) (e' := f ∘ Equiv.swap j h) fun _ q => handed_of_cells q g₁.long).le ?b
    case a =>
      have gj : Ev E (pair (pair (pair wt wf) (pair (code j) (code h))) i.w) j seat (.comp .fst (.comp .snd .fst)) 5 :=
        ⟨_, _, rfl, ⟨rfl, seat_size j⟩, le_rfl⟩
      have gh : Ev E (pair (pair (pair wt wf) (pair (code j) (code h))) i.w) h seat (.comp .snd (.comp .snd .fst)) 5 :=
        ⟨_, _, rfl, ⟨rfl, seat_size h⟩, le_rfl⟩
      have gi : Ev E (pair (pair (pair wt wf) (pair (code j) (code h))) i.w) i.a seat .snd 1 := ev_snd i.ok
      have gf : Ev E (pair (pair (pair wt wf) (pair (code j) (code h))) i.w) f _ (.comp .snd (.comp .fst .fst)) 5 := ⟨_, _, rfl, h₁.1, le_rfl⟩
      have g := Safe.evIte (d := instDecidableEqFin _ _ _) (inferInstance : Ev E _ (i.a = j) (sized _) _ _) (fun _ => gh) fun _ =>
        Safe.evIte (d := instDecidableEqFin _ _ _) (inferInstance : Ev E _ (i.a = h) (sized _) _ _) (fun _ => gj) fun _ => gi
      rw [← Equiv.swap_apply_def] at g
      exact (atSeats.get gf g (by rw [Equiv.swap_apply_def]; split_ifs <;> assumption)).as fun _ => id
    case b => simp only [sizes]; omega, Sized.out.trans (by decide +kernel)⟩
theorem mended (H₀ : DeltaPlain k) (H₁ : DeltaPacked k) (H₂ : Shift k) (H₃ : Repadded k) (H₄ : Passed k) (H₅ : Rerounded k) (H₆ : Relate k) :
    Mended k :=
  ⟨_, fun E β π _ D j S d w ⟨y, ω, T⟩ u hw hu _ => by
    obtain ⟨h, e⟩ := heir_some hw.said.1.2.1 hw.home.2.2.2
    have g₀ : Ev E (pair w u) () (same w) .fst 1 := ⟨_, _, rfl, rfl, le_rfl⟩
    have gD : Ev E (pair w u) D flags _ _ := g₀.place 0 fun _ q => (show _ = w from q) ▸ hw.fallen
    have gj : Ev E (pair w u) j seat _ _ := g₀.place 1 fun _ q => (show _ = w from q) ▸ hw.party.symm ▸ ⟨rfl, seat_size j⟩
    have gt : Ev E (pair w u) d.task task _ _ := (g₀.place (r' := digest β) 3 fun _ q => (show _ = w from q) ▸ hw.said).place 0 fun _ q => q.1
    have gy : Ev E (pair w u) y moved (.comp .fst .snd) 3 := ⟨_, _, rfl, hu.1, le_rfl⟩
    have gω : Ev E (pair w u) ω (coinsAt d.task) (.comp .fst (.comp .snd .snd)) 5 := ⟨_, _, rfl, hu.2.1, le_rfl⟩
    have gT : Ev E (pair w u) T (streams d.task) (.comp .snd (.comp .snd .snd)) 5 := ⟨_, _, rfl, hu.2.2, le_rfl⟩
    have ge : Ev E (pair w u) ω.dith (dithsAt d.task) _ _ := gω.place 0 fun _ q => q.1
    have gv : Ev E (pair w u) ω.wide (widesAt d.task) _ _ := gω.place 1 fun _ q => q.2.1
    have gx : Ev E (pair w u) y.total keep _ _ := gy.place 0 fun _ q => q.1
    have gh := ((heir_made k).spec E β π D j S d w h hw e).inRound (s := u)
    have g₂ : Ev E (pair w u) (Patch.delta d y.total) (sides vals) _ _ :=
      Safe.evIte (inferInstance : Ev E _ (d.task.slots = 0) (sized _) _ _) (fun p => H₀.ev hw g₀ gx p) fun p => Ev.sides ev_vals0 (H₁.ev hw g₀ gx ⟨p, hu.1.2.2.2.2.1⟩)
    have g₃ := H₂.ev hw g₀ (ev_both g₂ gT) fun p => by simp only [Patch.delta, if_neg p]; rfl
    have g₄ := H₃.ev hw g₀ (ev_both gh (ev_both ge (ev_both gT g₃))) e
    have g₅ := H₅.ev hw g₀ (ev_both gh (ev_both ge (ev_both gT g₄))) e
    have g₆ := H₆.ev hw g₀ (ev_both gh (ev_both gy (ev_both gω g₅))) e
    have g₇ : Ev E (pair w u) (@Task.IsLeader (Bad.of D) G d.task j) (sized 2) _ _ := use2 (gt.two gj) gD (by
      rintro _ _ ⟨_, _, rfl, p, p'⟩ p''
      letI := Bad.of D
      exact (leads_made G).spec k E β π d.task j _ _ _ (Sub.out _ _ p) p' (mem_fallen.symm ▸ p''))
    have g₈ : Ev E (pair w u) (Stored.Role D j d.task) (sized 2) _ _ :=
      (inferInstance : Ev E _ (d.task.attempts = 0 ∧ @Task.IsLeader (Bad.of D) G d.task j) (sized 2) _ _)
    have seat {i : Party G} {F : Finset (Party G)} (p : (d.task.holders \ F).min = some i) : i ∈ seats d.task :=
      mem_seats.2 (mem_union_left _ (holders_sub _ (mem_sdiff.1 (mem_of_min p)).1))
    have g₉ := Safe.evIte (d := propDecidable _) g₈ (fun p => use2 (gt.two gv) (gj.two gh) (by
      rintro _ _ ⟨_, _, rfl, a, a'⟩ ⟨_, _, rfl, ⟨rfl, -⟩, rfl, -⟩
      exact (swapped_made k).spec E β π d.task ω.wide j h _ _ a a' (seat p.2) (seat e))) fun _ => gv
    refine ((ev_three g₆ (H₄.ev hw g₀ ge trivial) g₉).as ?_).le (by omega)
    rintro _ ⟨_, _, _, rfl, p, p', p''⟩
    simp only [Stored.mended, e]
    exact ⟨p, p', p''⟩, by
    unfold DeltaPlain DeltaPacked Shift Repadded Passed Rerounded Relate at *
    exact Sized.out.trans (by decide +kernel)⟩
/-- A party that has fallen keeps its dithers. -/
theorem passed_fallen {i : Party G} (hj : j ∉ D) (hi : i ∈ D) (y : Moved G) (ω : Coins G) (T : Table G) :
    (Stored.mended D j S d y ω T).dith i = ω.dith i := by
  have e : Patch.source D j d i = i := by
    have : i ≠ j := fun q => hj (q ▸ hi)
    simp only [Patch.source]
    split_ifs with a b
    · exact absurd (mem_insert_of_mem hi) (mem_sdiff.1 ((mem_sort _).1 (List.mem_of_mem_take b))).2
    all_goals rfl
  unfold Stored.mended
  cases (d.task.holders \ insert j D).min with
  | top => rfl
  | coe h => funext c; show Stored.passed D j d ω.dith i c = _; simp only [Stored.passed, e, ite_self]
end MoulinHelped.Adaptive.Code
