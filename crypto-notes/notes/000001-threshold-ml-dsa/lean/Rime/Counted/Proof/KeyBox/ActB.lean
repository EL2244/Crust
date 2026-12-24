import Rime.Counted.Proof.KeyBox.Fee
import Rime.Counted.Proof.KeyBox.Keys
import Rime.Counted.Proof.KeyBox.Step
open Cost
noncomputable section
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
namespace Rime.Counted.KeyBox
open Classical Function Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog call sample unif each)
open Cost.Data (code)
open scoped ENNReal
variable {x : Caps} {E : Library} {φ : Fees} {θ : Ghost x} {δ : ℝ≥0∞} {v w a : Val} {α β : Type} {b j k lv m n n' : ℕ} {c c' : Code} {s : Box' x.T}
open scoped Rime.Counted.Kem Rime.Kem
theorem dealt_step (x : Caps) (lv : ℕ) [h : Level lv] : Made 3000 (Step x (α := Dig) (β := ℕ × Party x.G × List Key)
    (fun s y => act (T := x.T) x.U x.dl lv s (.dealt y.1 y.2.1 y.2.2)) (fun _ y => y.1 < 2 ^ 300 ∧ y.2.2.length ≤ 9) (fun _ _ => True) (light lv)) := by
  rcases h.out with rfl | rfl | rfl
  all_goals
    apply Exists.intro; refine ⟨fun E φ _ θ δ a j s z t hj ok g => ?_, ?_⟩
    · have := rowed E; have : Has _ s t := ⟨g⟩
      have : Has (both cnt (both party (many key 10))) z (code z) := ⟨⟨rfl, below_size ok.1⟩, tight rfl, many_tight (ok.2.trans (by decide))⟩
      simp only [act, Nat.reduceLeDiff, Nat.reduceLT, ↓reduceIte, ne_eq, and_true, and_false, true_and, false_and, base_typed, cell_typed, Ora.Ans, Point.Ans, Cell.Ans]
      exact ex_same inferInstance (by unfold light; simp only [Price.at, sizes, wd_eq, pick3_eq, keyFee, pairFee, kidFee, blockSteps]; omega)
    · exact Sized.out.trans (by decide +kernel)
theorem ek_step (x : Caps) : Made 2000 fun c => ∀ lv [Level lv], Step x (α := B 1568) (β := ℕ × Dig) (fun s y => act (T := x.T) x.U x.dl lv s (.ek y.1 y.2))
    (fun _ y => y.1 < 2 ^ 300) (fun _ _ => True) { a := 5000, cell := 40, μ := 1 } c := by
  apply Exists.intro; refine ⟨fun lv _ E φ _ θ δ a j s z t hj ok g => ?_, ?_⟩
  · have := rowed E; have : Has _ s t := ⟨g⟩; have : Has (both cnt dig) z (code z) := ⟨⟨rfl, below_size ok⟩, tight rfl⟩
    simp only [act]
    exact ex_same inferInstance (by simp only [Price.at, sizes, wd_eq, pick3_eq, keyFee, pairFee, kidFee, blockSteps]; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem dec_step (x : Caps) : Made 2000 fun c => ∀ lv [Level lv], Step x (α := Key) (β := ℕ × B 1568) (fun s y => act (T := x.T) x.U x.dl lv s (.dec y.1 y.2))
    (fun _ y => y.1 < 2 ^ 300) (fun _ _ => True) { a := 12000, cell := 40, μ := 2 } c := by
  apply Exists.intro; refine ⟨fun lv _ E φ _ θ δ a j s z t hj ok g => ?_, ?_⟩
  · have := rowed E; have : Has _ s t := ⟨g⟩; have : Has (both cnt (sized 12546)) z (code z) := ⟨⟨rfl, below_size ok⟩, tight rfl⟩
    simp only [act, ne_eq, base_typed, cell_typed, Ora.Ans, Point.Ans, Cell.Ans]
    exact ex_same inferInstance (by simp only [Price.at, sizes, wd_eq, pick3_eq, keyFee, pairFee, kidFee, blockSteps]; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem coinDig_step (x : Caps) (lv : ℕ) [h : Level lv] : Made 1000 (Step x (α := Dig) (β := Unit) (fun s _ => act (T := x.T) x.U x.dl lv s .coinDig) (fun _ _ => True)
    (fun _ _ => True) (light lv)) := by
  rcases h.out with rfl | rfl | rfl
  all_goals
    apply Exists.intro; refine ⟨fun E φ _ θ δ a j s z t hj ok g => ?_, ?_⟩
    · have := rowed E; have : Has _ s t := ⟨g⟩
      simp only [act, coinOf, Nat.reduceLeDiff, Nat.reduceLT, ↓reduceIte, ne_eq, and_true, and_false, true_and, false_and, base_typed, cell_typed, Ora.Ans, Point.Ans, Cell.Ans]
      exact ex_same inferInstance (by unfold light; simp only [Price.at, sizes, wd_eq, pick3_eq, keyFee, pairFee, kidFee, blockSteps]; omega)
    · exact Sized.out.trans (by decide +kernel)
theorem toss_step (x : Caps) (lv : ℕ) [h : Level lv] : Made 1500 (Step x (α := Key) (β := Dig × (Party x.G → Key) × (Party x.G → Dig))
    (fun s y => act (T := x.T) x.U x.dl lv s (.toss y.1 y.2.1 y.2.2)) (fun _ _ => True) (fun _ _ => True) (light lv)) := by
  rcases h.out with rfl | rfl | rfl
  all_goals
    apply Exists.intro; refine ⟨fun E φ _ θ δ a j s z t hj ok g => ?_, ?_⟩
    · have := rowed E; have : Has _ s t := ⟨g⟩
      have : Has (both dig (both (sized 1296) (sized 2576))) z (code z) := ⟨tight rfl, tight rfl, tight rfl⟩
      simp only [act, coinOf, Nat.reduceLeDiff, Nat.reduceLT, ↓reduceIte, ne_eq, and_true, and_false, true_and, false_and, base_typed, cell_typed, Ora.Ans, Point.Ans, Cell.Ans]
      exact ex_same inferInstance (by unfold light; simp only [Price.at, sizes, wd_eq, pick3_eq, keyFee, pairFee, kidFee, blockSteps]; omega)
    · exact Sized.out.trans (by decide +kernel)
theorem act_send (h : 6 ≤ lv) (i e V l) : act (T := x.T) x.U x.dl lv s (.send i e V l) = starOf s i >>= fun _ => starOf s e >>= fun m =>
    kemOf lv s m >>= fun k => must (i < e ∧ s.sent i e = none ∧ e ∉ s.taken ∧ l.length = (sent i e).length) >>= fun _ =>
    up (typed Key (call (Sum.inr (Cell.enc i e)))) >>= fun y => once (x.k.enc k.1 y).1 fun ct =>
    once { s with sent := update s.sent i (update (s.sent i) e (some (ct, 0, V))) } fun s : Box' x.T => up (sample (unif (Fin x.G.width → Key))) >>= fun f =>
      up (sample (unif Dig)) >>= fun d => pure (((ct, (List.ofFn f).take l.length), d), s) := by
  simp only [act, if_pos h, if_pos (show 3 ≤ lv by omega), if_pos (show 4 ≤ lv by omega)]; rfl
theorem send_step (x : Caps) (lv : ℕ) [Level lv] (h : lv = 10 ∨ lv = 13) : Made 5000 (Step x (α := (B 1568 × List Key) × Dig) (β := Party x.G × Party x.G × Dig × List Key)
    (fun s y => act (T := x.T) x.U x.dl lv s (.send y.1 y.2.1 y.2.2.1 y.2.2.2)) (fun _ y => y.2.2.2.length ≤ 9) (fun _ r => r.1.2.length ≤ 15) (light lv)) := by
  rcases h with rfl | rfl
  all_goals
    apply Exists.intro; refine ⟨fun E φ _ θ δ a j s z t hj ok g => ?_, ?_⟩
    · have := rowed E; have : Has _ s t := ⟨g⟩
      have : Has (both party (both party (both dig (many key 10)))) z (code z) := ⟨tight rfl, tight rfl, tight rfl, many_tight (ok.trans (by decide))⟩
      dsimp only; rw [act_send (by decide)]
      apply ex_cert (r := both (both (sized 12546) (many key 15)) dig) (S := boxAt a j) (g := fun _ _ e => e.1.2.1)
      · iterate 3 (apply ex_bind inferInstance; intro _)
        apply ex_must inferInstance; intro _
        apply ex_bind inferInstance; intro _
        apply ex_once (ev_tight inferInstance); intro _ _
        exact Ex.mono inferInstance Sub.out le_rfl
      · unfold light; simp only [Price.at, sizes, wd_eq, pick3_eq, keyFee, pairFee, kidFee, blockSteps]; omega
    · exact Sized.out.trans (by decide +kernel)
theorem decide_classical (P : Prop) (h : Decidable P) : @decide P h = @decide P (propDecidable P) := by congr
theorem act_take (e i V) (ct : B 1568) : act (T := x.T) x.U x.dl lv s (.take e i V ct) = starOf s e >>= fun m => kemOf lv s m >>= fun k => must (¬ Honest i) >>= fun _ =>
    once { s with taken := e :: s.taken } fun s : Box' x.T => (·, s) <$> ((parties (Masked.setting x.ρ x.W)).find? fun a => Honest a ∧ (s.sent a e).map (·.1) = some ct).elim
      (up (typed Dig (call (Sum.inl (Ora.h (.pair (x.k.dec k.2 ct) V (number i) (number e) ct)))))) fun a => Keygen.pairOf lv s a e V (number i) := by
  simp only [act, once, decide_classical]; congr; funext m; congr; funext k; congr; funext _; congr 1; split <;> rename_i h <;> erw [h] <;> rfl
theorem take_step (x : Caps) (lv : ℕ) [Level lv] (h : lv = 10 ∨ lv = 13) : Made 4000 (Step x (α := Dig) (β := Party x.G × Party x.G × Dig × B 1568)
    (fun s y => act (T := x.T) x.U x.dl lv s (.take y.1 y.2.1 y.2.2.1 y.2.2.2)) (fun _ _ => True) (fun _ _ => True) (light lv)) := by
  rcases h with rfl | rfl
  all_goals
    apply Exists.intro; refine ⟨fun E φ _ θ δ a j s z t hj ok g => ?_, ?_⟩
    · have := rowed E; have : Has _ s t := ⟨g⟩
      have : Has (both party (both party (both dig (sized 12546)))) z (code z) := ⟨tight rfl, tight rfl, tight rfl, tight rfl⟩
      dsimp only; rw [act_take]
      exact ex_same inferInstance (by unfold light; simp only [Price.at, sizes, wd_eq, pick3_eq, keyFee, pairFee, kidFee, blockSteps]; omega)
    · exact Sized.out.trans (by decide +kernel)
theorem kid_step (x : Caps) (lv : ℕ) [h : Level lv] : Made 6000 (Step x (α := Dig) (β := Party x.G) (fun s y => act (T := x.T) x.U x.dl lv s (.kid y)) (fun _ _ => True)
    (fun _ _ => True) (light lv)) := by
  rcases h.out with rfl | rfl | rfl
  all_goals
    apply Exists.intro; refine ⟨fun E φ _ θ δ a j s z t hj ok g => ?_, ?_⟩
    · have := rowed E; have : Has _ s t := ⟨g⟩
      have : Has party z (code z) := ⟨tight rfl⟩
      simp only [act]
      exact ex_same inferInstance (by unfold light; simp only [Price.at, sizes, wd_eq, pick3_eq, keyFee, pairFee, kidFee, blockSteps]; omega)
    · exact Sized.out.trans (by decide +kernel)
theorem ids_step (x : Caps) (lv : ℕ) [h : Level lv] : Made 6000 (Step x (α := Dig) (β := Party x.G × Party x.G)
    (fun s y => act (T := x.T) x.U x.dl lv s (.ids y.1 y.2)) (fun _ _ => True) (fun _ _ => True) (light lv)) := by
  rcases h.out with rfl | rfl | rfl
  all_goals
    apply Exists.intro; refine ⟨fun E φ _ θ δ a j s z t hj ok g => ?_, ?_⟩
    · have := rowed E; have : Has _ s t := ⟨g⟩
      have : Has (both party party) z (code z) := ⟨tight rfl, tight rfl⟩
      simp only [act, bothF, show must (T := x.T) True = pure () from if_pos trivial, pure_bind, Use.Ans, use_id, Nat.reduceLeDiff, Nat.reduceLT, ↓reduceIte, ne_eq, and_true, and_false, true_and, false_and, base_typed, cell_typed, Ora.Ans, Point.Ans, Cell.Ans]
      exact ex_same inferInstance (by unfold light; simp only [Price.at, sizes, wd_eq, pick3_eq, keyFee, pairFee, kidFee, blockSteps]; omega)
    · exact Sized.out.trans (by decide +kernel)
theorem guessKid_step (x : Caps) (lv : ℕ) [h : Level lv] : Made 6000 (Step x (α := Unit) (β := Party x.G × Dig) (fun s y => act (T := x.T) x.U x.dl lv s (.guessKid y.1 y.2))
    (fun _ _ => True) (fun _ _ => True) (light lv)) := by
  rcases h.out with rfl | rfl | rfl
  all_goals
    apply Exists.intro; refine ⟨fun E φ _ θ δ a j s z t hj ok g => ?_, ?_⟩
    · have := rowed E; have : Has _ s t := ⟨g⟩
      have : Has (both party dig) z (code z) := ⟨tight rfl, tight rfl⟩
      simp only [act, Nat.reduceLeDiff, Nat.reduceLT, ↓reduceIte, ne_eq, and_true, and_false, true_and, false_and, base_typed, cell_typed, Ora.Ans, Point.Ans, Cell.Ans]
      exact ex_same inferInstance (by unfold light; simp only [Price.at, sizes, wd_eq, pick3_eq, keyFee, pairFee, kidFee, blockSteps]; omega)
    · exact Sized.out.trans (by decide +kernel)
theorem guessSi_step (x : Caps) (lv : ℕ) [h : Level lv] : Made 2000 (Step x (α := Unit) (β := Seed) (fun s y => act (T := x.T) x.U x.dl lv s (.guessSi y))
    (fun _ _ => True) (fun _ _ => True) (light lv)) := by
  rcases h.out with rfl | rfl | rfl
  all_goals
    apply Exists.intro; refine ⟨fun E φ _ θ δ a j s z t hj ok g => ?_, ?_⟩
    · have := rowed E; have : Has _ s t := ⟨g⟩
      have : Has (sized 386) z (code z) := ⟨tight rfl⟩
      simp only [act, Nat.reduceLeDiff, Nat.reduceLT, ↓reduceIte, ne_eq, and_true, and_false, true_and, false_and, base_typed, cell_typed, Ora.Ans, Point.Ans, Cell.Ans]
      exact ex_same inferInstance (by unfold light; simp only [Price.at, sizes, wd_eq, pick3_eq, keyFee, pairFee, kidFee, blockSteps]; omega)
    · exact Sized.out.trans (by decide +kernel)
theorem close_step (x : Caps) : Made 3000 fun c => ∀ lv [Level lv], Step x (α := Bytes × Dig) (β := Party x.G × Dig × (Party x.G → Key) × (PieceSet x.G → Key))
    (fun s y => act (T := x.T) x.U x.dl lv s (.close y.1 y.2.1 y.2.2.1 y.2.2.2)) (fun _ _ => True) (fun _ r => r.1.length ≤ 480) { a := 70000 } c := by
  apply Exists.intro; refine ⟨fun lv L E φ _ θ δ a j s z t hj ok g => ?_, ?_⟩
  · have := rowed E; have : Has _ s t := ⟨g⟩; have : Has (both party (both dig any)) z (code z) := ⟨tight rfl, tight rfl, trivial⟩
    have (v : Val) : _root_.Cost.Up E v (32 * x.G.width) 480 (cst 9 (32 * x.G.width)) 10 := ⟨ev_cst (by have := width_le (x := x); omega) (by decide)⟩
    simp only [act, if_pos (show 1 ≤ lv from le_trans (by decide) L.le), ne_eq, LawfulMonad.bind_assoc, pure_bind, base_typed, cell_typed, Ora.Ans, Point.Ans, Cell.Ans]
    apply ex_cert (r := both (sized 3842) dig) (S := boxAt a j) (g := fun _ _ e => by have := (sized_pack.1 e.1).2; omega)
    · apply ex_bind inferInstance; intro _
      apply ex_must inferInstance; intro q
      apply ex_bind inferInstance; intro d
      apply ex_bind (r' := sized 3842) (Ex.mono (r := maybe (sized _)) inferInstance (maybe_mono fun _ _ e => tight e.1) le_rfl); intro y
      exact ex_pure (ev_both Ev.want (set_closed (r := both party (both dig dig)) inferInstance Ev.want q.2.2))
    · have : Nat.size 3842 = 12 := by decide +kernel
      simp only [Price.at, sizes, wd_eq, pick3_eq, keyFee, pairFee, kidFee, blockSteps]; omega
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.KeyBox
