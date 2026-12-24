import Gyre.Unfiltered.Proof.StrongSplitServe
open Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered.StrongSplit
open Classical Finset Gyre.Unfiltered.Ending
open scoped ENNReal

variable {α β : Type}

theorem gameListing_eq : GameListingEq := by
  intro α 𝒜 A fin void last
  unfold gameListing setup
  generalize keygen (S := Fq) A = c
  simp only [bind_assoc]
  refine congrArg _ (funext fun rho => congrArg _ (funext fun ⟨squares, c1⟩ => congrArg _ (funext fun ⟨cubes, c2⟩ =>
    congrArg _ (funext fun ⟨_, c3⟩ => ?_))))
  rcases c3 with (_ | ⟨s1, t₀⟩) | _ | _ <;> rfl

theorem respond_unread (A : Mat) (t : Vec 6 Fq) (tr : Bytes) (fin : Finisher) (x : Call) (s : St)
    (made : List Forgery) {k : x.Reply × St × List Forgery → Coin.P α} {k' : x.Reply × St → Coin.P α}
    (h : ∀ v s made, Eqv (k (v, s, made)) (k' (v, s))) :
    Eqv (respondListing A t tr fin x (s, made) >>= k) (respond tr fin x s >>= k') := by
  cases x with
  | hash y =>
    simp only [listing_hash, respond, map_def, bind_assoc, pure_bind]
    exact Eqv.bind_right fun o _ => h o s made
  | step i =>
    simp only [listing_step, respond, bind_assoc, pure_bind]
    exact Eqv.bind_right fun r _ => h r.1 r.2 made
  | message i m =>
    simp only [respondListing, respond]
    generalize s.attempts i = c
    rcases c with (_ | r) | _ | _
    swap
    · simp only [bind_assoc, pure_bind]
      refine Eqv.bind_right fun o _ => Eqv.bind_right fun e _ => ?_
      exact (Eqv.bind_right fun g _ => Eqv.bind_right fun r _ => h r.1 r.2 _).trans (Eqv.drop _ _)
    all_goals exact h _ s made

theorem serve_unread (A : Mat) (t : Vec 6 Fq) (tr : Bytes) (fin : Finisher) (last : Forgery → St → Coin.P α)
    (p : Coin.Prog Call Call.Reply Forgery) : ∀ (s : St) (made : List Forgery),
    Eqv (p.serve (respondListing A t tr fin) (s, made) >>= fun r => last r.1 r.2.1)
      (p.serve (respond tr fin) s >>= fun r => last r.1 r.2) := by
  induction p with
  | ret f => exact fun s made => Eqv.refl _
  | coin n k ih => exact fun s made => Eqv.bind_right (p := .coin n .ret) fun i _ => ih i s made
  | ask x k ih =>
    intro s made
    rw [serve_ask, serve_ask, bind_assoc, bind_assoc]
    exact respond_unread A t tr fin x s made fun v s made => ih v s made

theorem play_unread (p : Coin.Prog Call Call.Reply Forgery) (A : Mat) (rho : Fin 32 → Fin 256) (t : Vec 6 Fq)
    (fin : Finisher) (last : Forgery → St → Coin.P α) :
    Eqv (playListing p A rho t fin fun f s => last f s.1) (play p A rho t fin last) :=
  Eqv.bind_right fun o _ => serve_unread A t (take 64 o) fin last p (St.init A) []

theorem prob_bind_le₂ {p : Coin.P α} {f g h : α → Coin.P Bool} {T : Table} {ε : ℝ≥0∞}
    (H : ∀ r ∈ (run p T).support, prob (f r.1) r.2 ≤ prob (g r.1) r.2 + prob (h r.1) r.2 + ε) :
    prob (p >>= f) T ≤ prob (p >>= g) T + prob (p >>= h) T + ε := by
  rw [prob_bind, prob_bind, prob_bind]
  calc _ ≤ ∑' r, (run p T r * prob (g r.1) r.2 + run p T r * prob (h r.1) r.2 + run p T r * ε) :=
        ENNReal.tsum_le_tsum fun r => by
          by_cases hr : run p T r = 0
          · simp only [hr, zero_mul, zero_le]
          · rw [← mul_add, ← mul_add]; exact mul_le_mul_right (H r hr) _
    _ = _ := by rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

theorem noAsk_le₂ {p : Coin.P α} (hp : NoAsk p) {f g h : α → Coin.P Bool} {T : Table} {ε : ℝ≥0∞}
    (H : ∀ a, Leaf p a → prob (f a) T ≤ prob (g a) T + prob (h a) T + ε) :
    prob (p >>= f) T ≤ prob (p >>= g) T + prob (p >>= h) T + ε := by
  refine prob_bind_le₂ fun r hr => ?_
  have hl := leaf_of_run hr
  rw [hp.run, PMF.support_map] at hr
  obtain ⟨a, -, rfl⟩ := hr
  exact H a hl

theorem prob_or_le (p : Coin.P Bool) (c : Bool) (T : Table) :
    prob (p >>= fun b => pure (b || c)) T ≤ prob p T + prob (pure c) T := by
  cases c
  · simp only [Bool.or_false, bind_pure]
    exact le_self_add
  · rw [pure_def true, prob_true]
    exact (prob_le_one _ _).trans le_add_self

def test (A : Mat) (z : Vec 5 Fq) : Coin.P Bool := pure (decide (short A z))

theorem play_split {A : Mat} {s1 : Vec 5 Fq} {t : Vec 6 Fq} (k1 : infNorm s1 ≤ 4) (k2 : infNorm (t - A.app s1) ≤ 4)
    {rho : Fin 32 → Fin 256} {qH N : ℕ} {p : Coin.Prog Call Call.Reply Forgery} (hp : Caps p qH N) :
    prob (playListing p A rho t (keyedFin A s1 t) (winsStrongly A rho t)) (fun _ => none) ≤
    prob (play p A rho t (keyedFin A s1 t) (passesFree A rho t)) (fun _ => none) +
    prob (playListing p A rho t (keyedFin A s1 t) (fun f s => pure (found A f s.2)) >>= test A) (fun _ => none) +
      cost (qH + 3 * N + 4) (qH + 3 * N + 4) := by
  refine (play_le k1 k2 hp).trans (add_le_add ?_ le_rfl)
  rw [← (play_unread p A rho t _ _).prob, ← add_zero (_ + _)]
  simp only [playListing, bind_assoc]
  refine prob_bind_le₂ fun o _ => prob_bind_le₂ fun r _ => ?_
  rw [add_zero]
  exact prob_or_le _ _ _

attribute [local irreducible] setup playListing play in
theorem games_split {𝒜 : Attacker} {qH N : ℕ} (hc : ∀ rho A t v, Caps (𝒜 rho A t v) qH N) (A : Mat) :
    prob (gameListing 𝒜 A (keyedFin A) false (winsStrongly A)) (fun _ => none) ≤
    prob (game 𝒜 A (fun s1 t => (t, keyedFin A s1 t)) false (passesFree A)) (fun _ => none) +
    prob (toMsis 𝒜 A >>= test A) (fun _ => none) + cost (qH + 3 * N + 4) (qH + 3 * N + 4) := by
  rw [toMsis, gameListing_eq, gameListing_eq, game_eq, bind_assoc]
  refine noAsk_le₂ (NoAsk.unif _) fun rho _ => ?_
  rw [bind_assoc]
  refine noAsk_le₂ (NoAsk.setup A) fun ⟨v, key⟩ hl => ?_
  cases key with
  | none => simp only [Option.elim]; rw [pure_def, prob_false]; exact zero_le
  | some key =>
    obtain ⟨k1, k2⟩ := key_of_leaf (s1 := key.1) (t := key.2) hl
    exact play_split k1 k2 (hc rho A key.2 v)

attribute [local irreducible] Coin.unif in
theorem msis_eq (B : Mat → Coin.P (Vec 5 Fq)) : msis B = Coin.Pr (Coin.unif Mat >>= fun A => B A >>= test A) := rfl

end Gyre.Unfiltered.StrongSplit

namespace Gyre.Unfiltered
open Gyre.Unfiltered.Ending Gyre.Unfiltered.StrongSplit
open scoped ENNReal

theorem strongSplit : StrongSplit := by
  intro 𝒜 qH N hc
  have h : prob (keyedListing 𝒜 fun _ => True) (fun _ => none) ≤ prob (keyedFree 𝒜) (fun _ => none) +
      prob (Coin.unif Mat >>= fun A => toMsis 𝒜 A >>= test A) (fun _ => none) + cost (qH + 3 * N + 4) (qH + 3 * N + 4) :=
    noAsk_le₂ (NoAsk.unif _) fun A _ => games_split hc A
  have hcost : cost (qH + 3 * N + 4) (qH + 3 * N + 4) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top (by simp))
  have hfin := fun (p : Coin.P Bool) => ne_top_of_le_ne_top ENNReal.one_ne_top (prob_le_one p fun _ => none)
  have hsum := fun (p p' : Coin.P Bool) => ENNReal.add_ne_top.2 ⟨hfin p, hfin p'⟩
  have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hsum _ _, hcost⟩) h
  rw [ENNReal.toReal_add (hsum _ _) hcost, ENNReal.toReal_add (hfin _) (hfin _)] at h'
  have e : (cost (qH + 3 * N + 4) (qH + 3 * N + 4)).toReal = (qH + 3 * N + 4) ^ 2 / 2 ^ 512 := by
    rw [cost, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_ofNat, inv_pow, div_eq_mul_inv, sq]
    push_cast; rfl
  rw [e] at h'
  rw [msis_eq, Pr_eq, Pr_eq, Pr_eq]
  exact h'

end Gyre.Unfiltered
