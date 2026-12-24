import Cost.Proof.EachHost
import Rime.Counted.Proof.KeyBox.Plan
import Rime.Counted.Proof.KeyBox.Step
import Rime.Counted.Proof.Protocol.Msg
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

abbrev Reading (x : Caps) (p : (s : Box' x.T) → β → Keygen.Low x.T α) [_root_.Cost.Data β] (ok : β → Prop) (r : _root_.Cost.Rep α) (n : Price) (c : Code) : Prop :=
  ∀ E φ [Lends E x φ] (θ : Ghost x) δ j (s : Box' x.T) y t, ok y → dataAt j s.data t → _root_.Cost.Ex E δ (lowPort θ φ) (pair (code y) t) (p s y) r c (n.at φ)
instance (priority := 1100) evHonestAt [Lends E x φ] {i : Party x.G} [h : Ev E v i (sized b) c n] :
    Ev E v (Honest i) (sized 2) (atParty 2 (Honest (G := x.G)) c) (n + 5 * 2 + 71) := have := rowed E; ev_party _ (fun _ => Small.out _) h
def honestCoins (y : Party x.G → Key) : Party x.G → Key := fun j => if Honest j ∧ ¬ j = x.W.h then y j else 0
theorem honestCoins_made (x : Caps) : Made 800 fun c => ∀ E φ [Lends E x φ] (y : Party x.G → Key), Ev E (code y) (honestCoins y) (sized 1296) c 4000 := by
  apply Exists.intro; refine ⟨fun E φ _ y => ?_, ?_⟩
  · have := rowed E; have : Has (sized 1296) y (code y) := ⟨tight rfl⟩
    exact (ev_tight (written (evTable (f := honestCoins y) (s := fun _ => key) (h := fun i =>
      ev_tight (inferInstance : Ev _ _ (if Honest i.a ∧ ¬ i.a = x.W.h then y i.a else 0) _ _ _))))).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
instance [Lends E x φ] {y : Party x.G → Key} [h : Ev E v y (sized b) c n] : Ev E v (honestCoins y) (sized 1296) (.comp (honestCoins_made x).code c) (n + 4000 + 1) :=
  h.comp fun _ e => e.1 ▸ (honestCoins_made x).spec E φ y
theorem read_rho (V) (c : Party x.G → Key) : Keygen.read (T := x.T) x.U x.dl lv s (.rho V c) = s.toss.elim (base (.h (.rho V c))) fun y => if 5 ≤ lv ∧ c x.W.h = y.1 then
    if 11 ≤ lv ∧ V = y.2.1 then (each x.ρ.n fun j : Party x.G => if Honest j then pure 0 else base (.h (.coin (s.pid.getD 0) j (c j)))) >>= fun d =>
      if ∀ j : Party x.G, if Honest j then ¬ j = x.W.h → c j = y.2.2.1 j else d j = y.2.2.2 j then pure (s.rho₀, s.sid₀)
      else Keygen.cell (.toss (honestCoins c) d)
    else Keygen.cell (.rho V (update c x.W.h 0)) else base (.h (.rho V c)) := by
  cases h : s.toss <;> simp only [Keygen.read, h] <;> rfl
def rhoPrice (lv : ℕ) : Price := { a := pick3 lv 2000 6000 60000, big := 1, call := pick3 lv 0 1 6, bit := pick3 lv 1820 4096 8031 }
theorem rho_made (x : Caps) (lv : ℕ) [h : Level lv] : Made 6000 (Reading x (α := Key × Dig) (β := Dig × (Party x.G → Key)) (fun s y => Keygen.read (T := x.T) x.U x.dl lv s (.rho y.1 y.2)) (fun _ => True)
    (both key dig) (rhoPrice lv)) := by
  rcases h.out with rfl | rfl | rfl
  all_goals
    apply Exists.intro; refine ⟨fun E φ _ θ δ j s ⟨V, y⟩ t _ g => ?_, ?_⟩
    · have := rowed E; have : Has _ s.data t := ⟨g⟩; have : Has dig V (code V) := ⟨tight rfl⟩; have : Has (sized 1296) y (code y) := ⟨tight rfl⟩
      change _root_.Cost.Ex _ _ _ (pair (pair (code V) (code y)) t) _ _ _ _
      simp only [read_rho, Nat.reduceLeDiff, false_and, true_and, ↓reduceIte, base_typed, cell_typed, Ora.Ans, Point.Ans, Cell.Ans]
      exact Ex.mono inferInstance Sub.out (by simp only [wd_eq, sizes, rhoPrice, pick3_eq, Price.at]; omega)
    · exact Sized.out.trans (by decide +kernel)
instance (priority := 1200) [Lends E x φ] {i : Party x.G} [h : Ev E v (slot (G := x.G) x.U x.dl i) (sized b) c n] : _root_.Cost.Up E v (slot (G := x.G) x.U x.dl i) 10 c n :=
  have := rowed E; ⟨h.upto (List.idxOf_le_length.trans (sent_le ..))⟩
theorem read_dealt (d) (i j : Party x.G) (l) : Keygen.read (T := x.T) x.U x.dl lv s (.dealDigest d i j l) = ((l[slot (G := x.G) x.U x.dl j]?).bind (Keygen.named s)).elim (base (.h (.dealDigest d i j l)))
    fun m => if 8 ≤ lv ∧ i = x.dl ∧ x.U ∈ sent (G := x.G) x.dl j ∧ l.length = (sent (G := x.G) x.dl j).length then Keygen.cell (.dealt m d j (l.set (slot (G := x.G) x.U x.dl j) 0))
      else base (.h (.dealDigest d i j l)) := by
  cases h : (l[slot (G := x.G) x.U x.dl j]?).bind (Keygen.named s) <;> simp only [Keygen.read, h] <;> rfl
theorem read_pieceKey (k d) (C : PieceSet x.G) : Keygen.read (T := x.T) x.U x.dl lv s (.pieceKey k d C) = (Keygen.named s k).elim (base (.h (.pieceKey k d C)))
    fun m => if 8 ≤ lv ∧ C = x.U then Keygen.cell (.pieceKey m d) else base (.h (.pieceKey k d C)) := by
  cases h : Keygen.named s k <;> simp only [Keygen.read, h] <;> rfl
def shortPrice (lv : ℕ) : Price := { a := 16000, call := 1, bit := pick3 lv 3125 4096 4096 }
theorem dealt_made (x : Caps) (lv : ℕ) [h : Level lv] : Made 4000 (Reading x (α := Dig) (β := Dig × Party x.G × Party x.G × List Key)
    (fun s y => Keygen.read (T := x.T) x.U x.dl lv s (.dealDigest y.1 y.2.1 y.2.2.1 y.2.2.2))
    (fun y => y.2.2.2.length ≤ 10) dig (shortPrice lv)) := by
  rcases h.out with rfl | rfl | rfl
  all_goals
    apply Exists.intro; refine ⟨fun E φ _ θ δ j s z t l g => ?_, ?_⟩
    · have := rowed E; have : Has _ s.data t := ⟨g⟩
      have : Has (both dig (both party (both party (many key 10)))) z (code z) := ⟨tight rfl, tight rfl, tight rfl, many_tight l⟩
      simp only [read_dealt, Nat.reduceLeDiff, false_and, true_and, ↓reduceIte, base_typed, cell_typed, Ora.Ans, Point.Ans, Cell.Ans]
      exact Ex.mono inferInstance Sub.out (by simp only [wd_eq, sizes, shortPrice, pick3_eq, Price.at]; omega)
    · exact Sized.out.trans (by decide +kernel)
theorem pieceKey_made (x : Caps) (lv : ℕ) [h : Level lv] : Made 2000 (Reading x (α := Key) (β := Key × Dig × PieceSet x.G)
    (fun s y => Keygen.read (T := x.T) x.U x.dl lv s (.pieceKey y.1 y.2.1 y.2.2))
    (fun _ => True) key (shortPrice lv)) := by
  rcases h.out with rfl | rfl | rfl
  all_goals
    apply Exists.intro; refine ⟨fun E φ _ θ δ j s z t l g => ?_, ?_⟩
    · have := rowed E; have : Has _ s.data t := ⟨g⟩
      have : Has (both key (both dig (sized 6))) z (code z) := ⟨tight rfl, tight rfl, tight rfl⟩
      simp only [read_pieceKey, Nat.reduceLeDiff, false_and, true_and, ↓reduceIte, base_typed, cell_typed, Ora.Ans, Point.Ans, Cell.Ans]
      exact Ex.mono inferInstance Sub.out (by simp only [wd_eq, sizes, shortPrice, pick3_eq, Price.at]; omega)
    · exact Sized.out.trans (by decide +kernel)
theorem coin_made (x : Caps) (lv : ℕ) [h : Level lv] : Made 2000 (Reading x (α := Dig) (β := Dig × Party x.G × Key)
    (fun s y => Keygen.read (T := x.T) x.U x.dl lv s (.coin y.1 y.2.1 y.2.2))
    (fun _ => True) dig (shortPrice lv)) := by
  rcases h.out with rfl | rfl | rfl
  all_goals
    apply Exists.intro; refine ⟨fun E φ _ θ δ j s z t l g => ?_, ?_⟩
    · have := rowed E; have : Has _ s.data t := ⟨g⟩
      have : Has (both dig (both party key)) z (code z) := ⟨tight rfl, tight rfl, tight rfl⟩
      simp only [Keygen.read, Nat.reduceLeDiff, false_and, true_and, ↓reduceIte, base_typed, cell_typed, Ora.Ans, Point.Ans, Cell.Ans]
      exact Ex.mono inferInstance Sub.out (by simp only [wd_eq, sizes, shortPrice, pick3_eq, Price.at]; omega)
    · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.KeyBox
