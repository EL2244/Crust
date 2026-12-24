import Faest.Proof.IdealLink
/-! One call of A2: a fresh key for each list of inputs. -/
namespace Faest.Ideal.Mu
open Prog hiding pure bind
variable {κ : Nat} {D : Draw}

def body (κ : Nat) (l : List (List Block)) : Prog (ChalSig κ) (List (List Block)) :=
  mapList (fun xs => (bits κ).bind fun k => ask (S := ChalSig κ) (k, xs)) l

def draws (κ : Nat) (D : Draw) : List (List Block) → Prog Sig.empty (List (List Block) × List (Chal κ))
  | [] => .pure ([], [])
  | xs :: l => (bits κ).bind fun k => (D xs).bind fun ys => (draws κ D l).bind fun r =>
      .pure (ys :: r.1, r.2 ++ [⟨k, xs, ys⟩])

theorem body_simulate (l : List (List Block)) (cs : List (Chal κ)) :
    (body κ l).simulate (logged D) cs = (draws κ D l).bind fun r => .pure (r.1, r.2 ++ cs) := by
  induction l generalizing cs with
  | nil => rfl
  | cons xs l ih =>
    unfold body at ih ⊢
    have e (k : BitVec κ) : (ask (S := ChalSig κ) (k, xs)).simulate (logged D) cs =
      (D xs).bind fun ys => .pure (ys, ⟨k, xs, ys⟩ :: cs) := simulate_ask ..
    simp only [mapList, draws, simulate_bind, simulate_bits, e, bind_assoc', pure_bind', ih,
      simulate_pure, List.append_assoc, List.singleton_append]

theorem draws_ins (l : List (List Block)) : All (fun r => r.2.map (·.ins) = l.reverse) (draws κ D l) := by
  induction l with
  | nil => rfl
  | cons xs l ih =>
    refine all_bind.2 (all_of_forall (fun k => all_bind.2 (all_of_forall (fun ys => ih.bind fun r hr => ?_) _)) _)
    simp [hr]

theorem body_small {P : (ChalSig κ).Q → Bool} {l : List (List Block)} (h : ∀ k, ∀ xs ∈ l, P (k, xs) = false) :
    (body κ l).AtMost P 0 := by
  have := atMost_mapList (p := P) (n := 0) (l := l)
    (f := fun xs => (bits κ).bind fun k => ask (S := ChalSig κ) (k, xs)) fun xs hx =>
      AtMost.bind (n := 0) (m := 0) (atMost_bits _ _) fun k => by simpa [h k xs hx] using atMost_ask (p := P) (k, xs)
  exact this

theorem draws_key (l : List (List Block)) (g : List (List Block) → List Block → List Block → BitVec κ → Rat) :
    (draws κ D l).expect (fun r => lsum r.2 fun c => g r.1 c.ins c.outs c.k) =
      (draws κ D l).expect fun r => lsum r.2 fun c => avg (g r.1 c.ins c.outs) := by
  induction l generalizing g with
  | nil => rfl
  | cons xs l ih =>
    simp only [draws, expect_bind, expect_bits, expect_pure, lsum_append, lsum, Rat.add_zero, expect_add, avg_const]
    congr 1
    · congr 1; funext ys; exact ih fun r => g (ys :: r)
    · simp only [expect_avg_comm]

theorem pairSum_snoc {β : Type} (f : β → β → Rat) (l : List β) (c : β) :
    pairSum f (l ++ [c]) = pairSum f l + lsum l fun a => f a c := by
  induction l with
  | nil => simp [pairSum, lsum, Rat.add_zero]
  | cons a l ih => simp only [List.cons_append, pairSum, lsum, lsum_append, ih]; grind

theorem lsum_length (l : List (List Block)) : lsum l (fun a => (a.length : Rat)) = l.flatten.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [lsum, ih, Rat.natCast_add]

theorem draws_pair (l : List (List Block)) : (draws κ D l).expect (fun r =>
    pairSum (fun c c' => ind (c.k = c'.k) * c.ins.length * c'.ins.length) r.2) ≤
      (l.flatten.length : Rat) * l.flatten.length / 2 * (1 / 2 ^ κ) := by
  induction l with
  | nil => simp [draws, pairSum, Rat.div_def]
  | cons xs l ih =>
    simp only [draws, expect_bind, expect_bits, expect_pure, pairSum_snoc, expect_add, expect_const]
    have : (avg fun k : BitVec κ => (draws κ D l).expect fun r =>
        lsum r.2 fun a => ind (a.k = k) * a.ins.length * xs.length) = l.flatten.length * xs.length * (1 / 2 ^ κ) := by
      rw [← expect_avg_comm, expect_congr_on (g := fun _ => l.flatten.length * xs.length * (1 / 2 ^ κ)) (draws_ins l),
        expect_const]
      intro r hr
      rw [avg_lsum, lsum_congr (g := fun a => a.ins.length * (xs.length * (1 / 2 ^ κ))), lsum_mul_right,
        ← lsum_map r.2 (·.ins) fun a => (a.length : Rat), hr, lsum_perm (List.reverse_perm l), lsum_length, Rat.mul_assoc]
      intro a _
      simp only [avg_mul_right, eq_comm (a := a.k), avg_ind_eq, card_bitVec]
      push_cast; grind
    rw [this, List.flatten_cons, List.length_append]
    have h1 : (0 : Rat) ≤ 1 / 2 ^ κ := by
      have := div_le_div_right' (a := 0) (b := 1) (Rat.le_of_lt (Rat.pow_pos (a := 2) (n := κ) (by decide))) (by decide)
      simpa [Rat.div_def] using this
    have h2 : (0 : Rat) ≤ xs.length := Rat.natCast_nonneg
    have := Rat.mul_nonneg (Rat.mul_nonneg h2 h2) h1
    push_cast; grind

end Faest.Ideal.Mu
