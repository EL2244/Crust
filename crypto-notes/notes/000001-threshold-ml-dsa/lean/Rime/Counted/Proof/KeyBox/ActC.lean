import Rime.Counted.Proof.Kem.Tries
import Rime.Counted.Proof.KeyBox.Fee
import Rime.Counted.Proof.KeyBox.Image
import Rime.Counted.Proof.KeyBox.Keys
import Rime.Counted.Proof.KeyBox.ReadMat
import Rime.Counted.Proof.Library.Run.Loop
import Rime.Proof.KeyGeneration.PrfReal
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

theorem seen_step (x : Caps) (lv : ℕ) [h : Level lv] : Made 9000 (Step x (β := Party x.G → Key) (fun s y => act (T := x.T) x.U x.dl lv s (.seen y))
    (fun _ _ => True) (fun _ _ => True) (opening lv)) := by
  apply Exists.intro; refine ⟨fun E φ _ θ δ a j s z t hj ok g => ?_, ?_⟩
  · have := rowed E; have : Has _ s t := ⟨g⟩; have : Has (sized 1296) z (code z) := ⟨tight rfl⟩
    simp only [act, Keygen.hash, base_typed, cell_typed, Ora.Ans, Point.Ans, Cell.Ans]
    refine ex_cert (r := both key (both dig matrix)) (S := boxAt a j) (ex_bind inferInstance fun y => by
      exact ex_bind inferInstance fun p => by
       exact ex_bind inferInstance fun _ => by
        exact ex_bind inferInstance fun d => by
         exact ex_must inferInstance fun _ => by
          exact ex_bind inferInstance fun r => by
           exact ex_bind inferInstance fun A => by
            exact ex_pure (ev_both Ev.want inferInstance)) ?_
    rcases h.out with rfl | rfl | rfl <;> simp only [opening, rhoPrice, Price.at, sizes, wd_eq, pick3_eq] <;> omega
  · exact Sized.out.trans (by decide +kernel)
theorem showSi_step (x : Caps) : Made 3000 fun c => ∀ lv [Level lv], Step x (β := Listing x.G) (fun s y => act (T := x.T) x.U x.dl lv s (.showSi y))
    (fun _ y => (code y).size ≤ 2 ^ 21) (fun _ _ => True) { a := 3000000, cell := 40 } c := by
  apply Exists.intro; refine ⟨fun lv _ E φ _ θ δ a j s z t hj ok g => ?_, ?_⟩
  · have := rowed E; have : Has _ s t := ⟨g⟩; have : Has (sized (2 ^ 21)) z (code z) := ⟨rfl, ok⟩
    change _root_.Cost.Ex _ _ _ _ (OptionT.run (got s.image >>= fun o => must (s.si = none ∧ z x.dl = some o.2.2) >>= fun _ => siOf (T := x.T) x.dl lv s o.1 >>= fun y =>
      once ({ s with si := some y } : Box' x.T) fun s => pure (y, { s with listed := some z }))) _ _ _
    exact ex_same inferInstance (by simp only [Price.at, sizes, wd_eq, pick3_eq, keyFee, pairFee, kidFee, blockSteps]; omega)
  · exact Sized.out.trans (by decide +kernel)
instance : Inj (PieceSet x.G → Vec 6 Fq) := ⟨fun f g h => funext fun C =>
  List.map_inj_left.1 (Inj.out (α := List (Vec 6 Fq)) (show code ((pieceSets x.G).map f) = code ((pieceSets x.G).map g) from h)) C (mem_sets C)⟩
theorem opened_step (x : Caps) (lv : ℕ) [h : Level lv] : Made 14000 (Step x (β := Party x.G → Seed) (fun s y => act (T := x.T) x.U x.dl lv s (.opened y))
    (fun _ _ => True) (fun _ _ => True) (opening lv)) := by
  apply Exists.intro; refine ⟨fun E φ _ θ δ a j s z t hj ok g => ?_, ?_⟩
  · have := rowed E; have : Has _ s t := ⟨g⟩; have : Has (sized 1936) z (code z) := ⟨tight rfl⟩
    simp only [act, ne_eq, base_typed, cell_typed, Ora.Ans, Point.Ans, Cell.Ans]
    refine ex_same (r := sized 384021) (S := boxAt a j) (ex_bind inferInstance fun y => by
      exact ex_bind inferInstance fun l => by
       exact ex_must inferInstance fun _ => by
        exact ex_bind (r' := table (both dig (many wides 10))) inferInstance fun o => by
         exact ex_must inferInstance fun _ => by
          have : Ev E _ (fun i => (o.a i).2) (table (many wides 10)) _ _ := evTable (s := fun _ => many wides 10) (h := fun i =>
            (inferInstance : Ev E (pair (pair (pair (pair (pair (code z) t) y.w) l.w) o.w) i.w) (o.a i.a).2 _ _ _))
          exact ex_bind inferInstance fun m => by
           exact ex_must inferInstance fun _ => by
            exact ex_pure (ev_both inferInstance inferInstance)) ?_
    rcases h.out with rfl | rfl | rfl <;> simp only [opening, imagePrice, Price.at, sizes, wd_eq, pick3_eq] <;> omega
  · exact Sized.out.trans (by decide +kernel)
theorem act_name (d vs) : act (T := x.T) x.U x.dl lv s (.name d vs) = got s.img >>= fun img => got s.seen >>= fun y =>
    must (s.group = none ∧ (∀ i, Honest i → (s.shares i).isSome) ∧ ∀ a j, Honest a → Honest j → a < j → (s.sent a j).isSome) >>= fun _ =>
      pure ((), { s with group := some ⟨d, y.2.1, y.2.2.2, img, vs⟩ }) := by
  simp only [act, not_true_eq_false, and_false, ↓reduceIte, List.mapM_pure, pure_bind]
  congr; funext img; congr; funext y; congr; funext _; congr; funext j
  simp [parties]
theorem name_step (x : Caps) : Made 3000 fun c => ∀ lv, Step x (β := Dig × (Party x.G → Option (B 2592))) (fun s y => act (T := x.T) x.U x.dl lv s (.name y.1 y.2))
    (fun _ _ => True) (fun _ _ => True) { a := 20000 } c := by
  apply Exists.intro; refine ⟨fun lv E φ _ θ δ a j s z t hj ok g => ?_, ?_⟩
  · have := rowed E; have : Has _ s t := ⟨g⟩; have : Has (both dig (sized 103711)) z (code z) := ⟨tight rfl, tight rfl⟩
    have {v a b c d e k c' n} [h : Ev E v (a, b, c, d, e) (sized k) c' n] [l : Le k (2 ^ 20)] : Ev E v (⟨a, b, c, d, e⟩ : Group x.G) group c' n :=
      h.as fun _ g => ⟨g.1, g.2.trans l.out⟩
    simp only [act_name]
    exact ex_same inferInstance (by simp only [Price.at, sizes, wd_eq, pick3_eq, keyFee, pairFee, kidFee, blockSteps]; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem tries_eq (k : Key) (d : Dig) (l used) : triesOf (T := x.T) x.U k d l used = triesBy (G := x.G)
    (fun r => (base (T := x.T) (.h (.piece d x.U r)) : Keygen.Low x.T Dig)) (fun y => pure (x.W₀.prf.use k (.piece y))) l used := Prf.triesOf_eq ..
theorem ev_strings [Lends E x φ] {y : Key} {l : Dig} (h : Ev E v y key c n) (h' : Ev E v l dig c' n') : Ev (α := Strings) E v (x.W₀.prf.use y (.piece l)) exact
    (.comp use_made.code (.pair c (.pair (.num 6) c'))) (n + n' + 320 * φ.ψ + 320 * blockSteps + 300) :=
  (Ev.prf (x := x) h (inferInstance : Ev E v (Use.piece l) use _ _)).mono (fun _ e => e) (by simp only [blocks]; omega)
theorem tries_step (x : Caps) : Made 120000 (Step x (β := Unit) (fun s _ => act (T := x.T) x.U x.dl 3 s .tries) (fun _ _ => True) (fun _ _ => True) (drawn x)) := by
  apply Exists.intro; refine ⟨fun E φ _ θ δ a j s z t hj ok g => ?_, ?_⟩
  · have := rowed E; have : Has _ s t := ⟨g⟩
    simp only [act, tries_eq, LawfulMonad.bind_assoc, Nat.reduceLeDiff, Nat.reduceLT, ↓reduceIte, ne_eq, and_true, and_false, true_and, false_and, base_typed, cell_typed, Ora.Ans, Point.Ans, Cell.Ans]
    refine ex_cert (S := boxAt a j) (r := maybe (sized 7)) (ex_must inferInstance fun _ => by
      exact ex_bind inferInstance fun m => by
       exact ex_bind inferInstance fun y => by
        exact ex_bind inferInstance fun e => by
         exact ex_bind inferInstance fun k => by
          exact ex_bind (Kem.ex_tries (fun r => by have : Has (sized 7) r (code r) := ⟨tight rfl⟩; infer_instance) fun l => by
            have : Has dig l (code l) := ⟨tight rfl⟩
            exact Ex.pure (h := ev_strings inferInstance inferInstance)) fun r => by infer_instance) ?_
    unfold drawn; simp only [Price.at, sizes, wd_eq, blockSteps, blocks]
    rcases Protocol.hold_cases x with ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> simp only [e] <;> omega
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.KeyBox
