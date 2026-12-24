import Potluck.Quantum.Pair
import Faest.QProof.HopH3B
/-! Hashing a fresh secret gives a fresh value (one-way to hiding), for any quantum program. -/
namespace Faest.Quantum.Sign
open Prog hiding pure bind
variable {m d N : Nat} {α β X R Y Z : Type}

/-- The random oracle, and a classical oracle for the signer's coins. -/
abbrev KSig (m : Nat) (X R : Type) : Sig := ⟨Query ⊕ X, fun | .inl _ => BitVec m | .inr _ => R⟩
def onRO (V : Query → Bool) : Query ⊕ X → Bool | .inl q => V q | .inr _ => false

def coinsBy (g : X → Prog (RO m) R) : (q : Query ⊕ X) → Prog (RO m) ((KSig m X R).R q)
  | .inl q => ask (S := RO m) q
  | .inr x => g x

abbrev given (g : X → Prog (RO m) R) (p : QProg (KSig m X R) m d α) : QProg (RO m) m d α :=
  p.lift (S := KSig m X R) (coinsBy g)

theorem given_coin (g : X → Prog (RO m) R) (x) (k : R → QProg (KSig m X R) m d α) (H ψ K) :
    (given g (.query (.inr x) k)).runK H ψ K = (g x).ev H fun r => (given g (k r)).runK H ψ K := runK_ofProg_bind ..

theorem given_congr {V : Query → Bool} {H G : Fn m} (hV : ∀ q, V q = false → H q = G q) {g g' : X → Prog (RO m) R}
    (h : ∀ x f, (g x).ev H f = (g' x).ev G f) {p : QProg (KSig m X R) m d α} (hp : p.AtMost (onRO V) V 0) (ψ K) :
    (given g p).runK H ψ K = (given g' p).runK G ψ K := by
  induction p generalizing ψ with
  | pure a => rfl
  | unif n k ih => exact avg_congr fun i => ih i (hp i) ψ
  | gate U _ k ih => exact ih hp _
  | measure b k ih => simp only [given, QProg.lift, QProg.runK]; rw [ih true (hp _), ih false (hp _)]
  | qquery x put _ k ih =>
    obtain ⟨a, b⟩ := QProg.atMost_qquery.1 hp
    have t : ¬ QProg.touches V x = true := fun e => absurd (a e) (by omega)
    simp only [given, QProg.lift, QProg.runK, hV _ (untouched t _)]
    exact ih (b.mono (by split <;> omega)) _
  | query q k ih =>
    obtain ⟨a, b⟩ := QProg.atMost_query.1 hp
    have ih := fun r => ih r ((b r).mono (by split <;> omega)) ψ
    cases q with
    | inr x => rw [given_coin, given_coin, h]; exact congrArg _ (funext ih)
    | inl x =>
      show (given g (k (H x))).runK H ψ K = (given g' (k (G x))).runK G ψ K
      rw [hV x (Bool.eq_false_iff.2 fun e => absurd (a e) (by omega)), ih]

/-- Call number `i` is answered by `F i`. -/
def fill (F : Fin (N + 1) → X → Prog (RO m) R) : QProg (KSig m X R) m d α → Nat → QProg (RO m) m d α
  | .pure a, _ => .pure a
  | .unif n k, i => .unif n fun j => fill F (k j) i
  | .gate U h k, i => .gate U h (fill F k i)
  | .measure b k, i => .measure b fun r => fill F (k r) i
  | .qquery x put h k, i => .qquery x put h (fill F k i)
  | .query (.inl q) k, i => .query q fun r => fill F (k r) i
  | .query (.inr x) k, i => (QProg.ofProg (F ⟨min i N, by omega⟩ x)).bind fun r => fill F (k r) (i + 1)

theorem fill_future {F F' : Fin (N + 1) → X → Prog (RO m) R} (p : QProg (KSig m X R) m d α) (i)
    (h : ∀ j : Fin (N + 1), min i N ≤ j.val → F j = F' j) : fill F p i = fill F' p i := by
  induction p generalizing i with
  | query q k ih =>
    cases q with
    | inl q => simp only [fill, ih _ i h]
    | inr x => simp only [fill, ih _ (i + 1) fun j e => h j (by omega)]; rw [h _ (Nat.le_refl _)]
  | pure a => rfl
  | unif n k ih => simp only [fill, ih _ i h]
  | gate U _ k ih => simp only [fill, ih i h]
  | measure b k ih => simp only [fill, ih _ i h]
  | qquery x put _ k ih => simp only [fill, ih i h]

theorem tape [Enum Y] [Nonempty Y] {H : Fn m} {g : X → Prog (RO m) R} (a : Y → X → Prog (RO m) R)
    (hg : ∀ x f, (g x).ev H f = avg fun y => (a y x).ev H f) {p : QProg (KSig m X R) m d α} {n}
    (hp : p.AtMost Sum.isRight (fun _ => false) n) (i) (hi : i + n ≤ N) (ψ K) :
    (given g p).runK H ψ K = avg fun ω : Fin (N + 1) → Y => (fill (fun j => a (ω j)) p i).runK H ψ K := by
  induction p generalizing ψ i n with
  | pure a => exact (avg_const _).symm
  | unif j k ih => exact (avg_congr fun r => ih r (hp r) i hi ψ).trans (avg_comm _)
  | gate U _ k ih => exact ih hp i hi _
  | measure b k ih =>
    simp only [fill, QProg.runK, avg_add]; rw [← ih true (hp _) i hi, ← ih false (hp _) i hi]; rfl
  | qquery x put _ k ih => simp only [QProg.atMost_qquery, QProg.touches_false] at hp; exact ih hp.2 i hi _
  | query q k ih =>
    obtain ⟨c, b⟩ := QProg.atMost_query.1 hp
    cases q with
    | inl q => exact ih _ (b _) i hi ψ
    | inr x =>
      have c := c rfl
      rw [given_coin, hg, avg_upd (⟨min i N, by omega⟩ : Fin (N + 1)), avg_comm]
      refine avg_congr fun y => ?_
      simp only [fill, runK_ofProg_bind, upd_same]
      rw [← ev_avg]
      refine congrArg _ (funext fun r => (ih r (n := n - 1) (b r) (i + 1) (by omega) ψ).trans (avg_congr fun ω => ?_))
      rw [fill_future (k r) (i + 1) fun j hj => congrArg a (upd_ne ω (x := ⟨min i N, by omega⟩) (y := j) y fun e => by
        rw [e] at hj; dsimp only at hj; omega).symm]

theorem fill_count {V n} {F : Fin (N + 1) → X → Prog (RO m) R} (hF : ∀ i x, (F i x).AtMost V 0)
    {p : QProg (KSig m X R) m d α} (h : p.AtMost (onRO V) V n) (i) : (fill F p i).AtMost V V n := by
  induction p generalizing n i with
  | pure a => trivial
  | unif _ k ih => exact fun j => ih j (h j) i
  | gate U _ k ih => exact ih h i
  | measure b k ih => exact fun r => ih r (h r) i
  | qquery x put _ k ih => obtain ⟨a, b⟩ := QProg.atMost_qquery.1 h; exact QProg.atMost_qquery.2 ⟨a, ih b i⟩
  | query q k ih =>
    obtain ⟨a, b⟩ := QProg.atMost_query.1 h
    cases q with
    | inl q => exact QProg.atMost_query.2 ⟨a, fun r => ih r (b r) _⟩
    | inr x => exact (QProg.atMost_ofProg (hF _ _)).bind0 fun r => ih r (b r) _

end Faest.Quantum.Sign
