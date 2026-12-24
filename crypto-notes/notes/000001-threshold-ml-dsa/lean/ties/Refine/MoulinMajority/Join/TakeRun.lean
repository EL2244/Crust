import Refine.MoulinMajority.Join.StartEval
import Refine.MoulinMajority.Statement.Here
open MoulinMajority
noncomputable section
namespace Refine.Moulin
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} (k : Kit G) (X : Tables) (ch : Pick)

theorem runP_ask_ret {Q σ : Type} {R : Q → Type} (ans : (q : Q) → σ → Feed → R q × σ × Feed) (q : Q) (s : σ) (f : Feed) :
    runP ch ans (.ask q .ret) s f = ans q s f := rfl
theorem runP_each_fn {ρ : Type} (ans : (q : KemCall G ⊕ Fun) → ρ → Feed → Two KemCall.Reply Fun.Ans q × ρ × Feed)
    (hans : ∀ g r f, ans (.inr g) r f = ((X.fn g : Two KemCall.Reply Fun.Ans (.inr g)), r, f)) (w : String) :
    ∀ (n : ℕ) (ps : Fin n → List Bytes) (r : ρ) (f : Feed),
      runP ch ans (each n fun j => (Safe.gAt (G := G) w (ps j))) r f = (fun j => X.fn (.g (label w) (encode (ps j))), r, f)
  | 0, ps, r, f => by
    show (Fin.elim0, r, f) = _
    congr 1; funext j; exact j.elim0
  | n + 1, ps, r, f => by
    simp only [each]
    rw [runP_bind]
    have h0 : runP ch ans (Safe.gAt (G := G) w (ps 0)) r f = (X.fn (.g (label w) (encode (ps 0))), r, f) :=
      (runP_ask_ret ch ans _ r f).trans (hans _ r f)
    rw [h0]; dsimp only
    rw [runP_bind, runP_each_fn ans hans w n (fun i => ps i.succ) r f, runP_pure]
    congr 1; funext j; refine Fin.cases rfl (fun i => rfl) j

theorem safeAt_hash (y : Bytes) (s : Safe G × KemState G) (f : Feed) :
    safeAt k X ch (.hash y) s f = (List.ofFn (X.fn (.hash y)), s, f) := rfl
theorem safeAt_ask (g : Fun) (s : Safe G × KemState G) (f : Feed) : safeAt k X ch (.ask g) s f = (X.fn g, s, f) := rfl
theorem safeAt_check (n : ℕ) (y : List Bytes) (τ : Bytes) (s : Safe G × KemState G) (f : Feed) :
    safeAt k X ch (.check n y τ) s f =
      (decide (τ = (X.fn (.prf (s.1.pairs.getD n []) (label "echo") (encode y))).read 0 32), s, f) := rfl
theorem safeAt_run (n : ℕ) (y : List Bytes) (s : Safe G × KemState G) (f : Feed) :
    safeAt k X ch (.run n y) s f = (s.1.names.length,
      ({ s.1 with names := s.1.names ++ [(X.fn (.prf (s.1.pairs.getD n []) (label "run") (encode y))).read 0 64] }, s.2), f) := by
  simp only [safeAt, Safe.answer, Safe.prfAt, runP_map, runP_ask_ret]
theorem safeAt_late (n : ℕ) (y : List Bytes) (h : Bool) (s : Safe G × KemState G) (f : Feed) :
    safeAt k X ch (.onlinePad n y h) s f =
      (drawnOf h (X.fn (.prf (s.1.pairs.getD n []) (label "pad") (encode (y ++ [le 8 (modulus h)])))), s, f) := by
  simp only [safeAt, Safe.answer, Safe.drawn, Safe.prfAt, runP_map, runP_ask_ret]; rfl
theorem safeAt_draws (n : ℕ) (x : StreamId) (s : Safe G × KemState G) (f : Feed) :
    safeAt k X ch (.draws n x) s f = x.input.elim (0, s, f) fun y =>
      (drawnOf x.2.1 (X.fn (.g (label y.1) (encode (s.1.names.getD n [] :: y.2)))), s, f) := by
  rcases hx : x.input with _ | y
  · simp only [safeAt, Safe.answer, hx, Option.elim, runP_pure]
  · simp only [safeAt, Safe.answer, hx, Option.elim, Safe.drawn, Safe.gAt, runP_map, runP_ask_ret]; rfl
theorem safeAt_dith (n : ℕ) (y : List Bytes) (r : Row) (s : Safe G × KemState G) (f : Feed) :
    safeAt k X ch (.dither n y r) s f =
      (ditherOf r (nth fun j : Fin 8 => X.fn (.g (label "dither") (encode (s.1.names.getD n [] :: y ++ [le 2 j])))), s, f) := by
  simp only [safeAt, Safe.answer, runP_map]
  rw [runP_each_fn X ch _ (fun _ _ _ => rfl) "dither" 8 (fun j => s.1.names.getD n [] :: y ++ [le 2 j])]
theorem ringAt_dec (h : Party G) (ct : Bytes) (r : KemState G) (f : Feed) :
    (ringAt k ch (.dec h ct) r f).1.1 = List.ofFn (k.K.dec (k.K.gen (r.1 h)).2 ct) ∧ (ringAt k ch (.dec h ct) r f).2 = (r, f) := by
  have e : ∀ o : Option (Party G × Bytes × Bytes), o.filter (fun _ => false) = none := fun o => by cases o <;> rfl
  refine ⟨?_, rfl⟩
  unfold ringAt; simp only [KemCall.answer, e]; rfl
theorem safeAt_pair (h : Party G) (ct : Bytes) (n : ℕ) (x y : List Bytes) (s : Safe G × KemState G) (f : Feed) :
    safeAt k X ch (.pair h ct n x y) s f = (s.1.pairs.length, ({ s.1 with pairs := s.1.pairs ++
      [xor64 (X.fn (.prf (s.1.kems.getD n []) (label "pair") (encode x)))
        (X.fn (.prf (List.ofFn (k.K.dec (k.K.gen (s.2.1 h)).2 ct)) (label "pair") (encode y)))] }, s.2), f) := by
  obtain ⟨h1, h2⟩ := ringAt_dec k ch h ct s.2 f
  simp only [safeAt, Safe.answer, Safe.ringed, Safe.prfAt, runP_bind, runP_ask_ret, runP_pure, h2]
  rw [h1]
end Refine.Moulin
