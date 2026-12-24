-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.PkEngineWeigh`.
import Moulin.Proof.Majority.Alg.Field
import MoulinMajority.Adaptive.Counted.Proof.Code.AlgRoot
import MoulinMajority.Adaptive.Counted.Proof.Code.EarlyCheckWeigh
import MoulinMajority.Adaptive.Counted.Proof.Code.PkEngineShow
open Cost Moulin MoulinMajority.Check MoulinMajority.Adaptive.Packed
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.Code.Engine
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums)
open MoulinMajority.Adaptive.Code.Early MoulinMajority.Adaptive.Code.PkDeal MoulinMajority.Run MoulinMajority.Adaptive.Run
variable {G : Setup} {E : Library} {v w : Val} {c c' c'' d g c₁ c₂ c₃ c₄ : Code} {a b j k m m' m'' n s N m₁ m₂ m₃ m₄ β : ℕ}
variable {x : Ctx G} {y : ℕ → Broadcast G} {r σ : Kp}

def rootLines (x : Ctx G) (n : ℕ) : List Line := [([(vA x n - vG x false 3 n, vA x n + vG x false 3 n)], 0),
  ([(vG x false 3 (Packed.roots x.t + n), vG x false 3 n)], lit (-1))]
def upToV (x : Ctx G) (n : ℕ) : List Line :=
  (List.range (Packed.roots x.t)).flatMap (rootLines x) ++ (List.range n).flatMap fun e => lessV x (e + 4) true
theorem checked_eq : linesOf x (checked x.t y) = upToV x 7 ++ claimsV x 11 := by
  have e (n) (h : 4 ≤ n) (h' : n < 11) : linesOf x (checkedAt x.t y n) = lessV x n true := by
    rw [checkedAt, if_neg (by omega), if_pos h', ← less_eq (r := y 3)]; rfl
  have e₃ : linesOf x (checkedAt x.t y 3) = (List.range (Packed.roots x.t)).flatMap (rootLines x) := by
    rw [checkedAt, if_pos rfl, linesOf, List.map_flatMap]; rfl
  have e₁ : linesOf x (checkedAt x.t y 11) = claimsV x 11 := by
    rw [checkedAt, if_neg (by omega), if_neg (by omega), linesOf, List.map_map, claimsV]
    exact (List.map_map (g := fun z : Relation Affine => lineOf (hv x) (z.pairs, z.v)) (f := Prod.fst)).symm.trans (by rw [List.zipIdx_map_fst])
  have a (p q : List SlotRelation) : linesOf x (p ++ q) = linesOf x p ++ linesOf x q := List.map_append
  simp only [checked, upToV, List.range', List.range_succ, List.range_zero, List.flatMap_cons, List.flatMap_nil, List.flatMap_append,
    List.append_nil, List.nil_append, List.append_assoc, a, e₃, e₁, e 4 (by omega) (by omega), e 5 (by omega) (by omega), e 6 (by omega) (by omega),
    e 7 (by omega) (by omega), e 8 (by omega) (by omega), e 9 (by omega) (by omega), e 10 (by omega) (by omega)]
theorem less_short (F : Facts x.t) (h : 4 ≤ n) (h' : n < 11) (b : Bool) : (lessV x n b).length ≤ 147392 := by
  have := claims_len F coins_prof (n := n) (by simp; omega)
  have := F.B_le; have := F.T_le
  simp only [lessV, claimsV, List.length_append, List.length_map, List.length_range, List.length_zipIdx]
  interval_cases n <;> simp_all [Packed.ahead] <;> omega
theorem upTo_short (F : Facts x.t) : ∀ n ≤ 7, (upToV x n).length ≤ 2 ^ 21 + n * 147392
  | 0, _ => by have := F.B_le; have := F.T_le; simp [upToV, rootLines, Packed.roots, List.length_flatMap]; omega
  | n + 1, h => by
    have := upTo_short F n (by omega); have := less_short F (n := n + 4) (by omega) (by omega) true
    simp only [upToV, List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton] at *; omega
def seenOf (L : List Line) : List Early.Seen := L.map (·, 0)
theorem lines_made : Made (2 ^ 19 + 60000) fun g => ∀ (G : Setup) E (x : Ctx G) u₁ u₂, pk x u₁ → ready x u₂ →
    Ev E (pair u₁ u₂) (seenOf (upToV x 7 ++ claimsV x 11)) (many seen (2 ^ 22)) g (9 * 2 ^ 38) := by
  apply Exists.intro; refine ⟨fun G E x u₁ u₂ h₁ h₂ => ?_, ?_⟩
  · have F := h₁.ok.facts
    have : Has pk x u₁ := ⟨h₁⟩
    have g0 := fun i : Held (upto (2 ^ 20)) => seek E (pair (pair u₁ u₂) i.w) (vA x i.a, vG x false 3 i.a, vG x false 3 (Packed.roots x.t + i.a))
    have g1 := fun z : Held (_root_.Cost.both fp (_root_.Cost.both fp fp)) => ev_pair (seekAs E z.w ([(z.a.2.2, z.a.2.1)], lit (-1 : Fp)) line)
      (seekAs E z.w ([(z.a.1 - z.a.2.1, z.a.1 + z.a.2.1)], (0 : Fp)) line)
    have h0 := ev_loop (f := fun n => ((List.range n).flatMap (rootLines x)).reverse) (many line (2 ^ 22)) (seek E (pair u₁ u₂) (Packed.roots x.t)) evNil
      fun i e u p => (((call1 (f := fun z : Fp × Fp × Fp => (([(z.2.2, z.2.1)], lit (-1 : Fp)), ([(z.1 - z.2.1, z.1 + z.2.1)], (0 : Fp)))) g1 (g0 i)).inRound.two
        (ev_snd p)).comp (c' := .pair (.comp .fst .fst) (.pair (.comp .snd .fst) .snd)) (m' := 9) (e' := ())
          (r' := fun _ t => ∃ a s, t = pair a s ∧ line ([(vG x false 3 (Packed.roots x.t + i.a), vG x false 3 i.a)], lit (-1)) a ∧ ∃ b c, s = pair b c ∧
            line ([(vA x i.a - vG x false 3 i.a, vA x i.a + vG x false 3 i.a)], 0) b ∧ many line (2 ^ 22) ((List.range i.a).flatMap (rootLines x)).reverse c)
          fun _ ⟨_, _, e, a, b⟩ => e ▸ ⟨_, _, rfl, ⟨_, _, rfl, a.1, _, _, rfl, a.2, b⟩, le_rfl⟩).as
        fun _ ⟨_, _, e₁, a, _, _, e₂, b, c⟩ => by
          rw [e₁, e₂, List.range_succ, List.flatMap_append, List.reverse_append]
          exact (many.cons a (many.cons b c)).le (by have := i.ok.2; simp [rootLines, List.length_flatMap]; omega)
    have h1 := ev_loop (f := fun n => (upToV x n).reverse) (many line (2 ^ 22)) (ev_upto (N := 7) (by decide))
      (h0.as fun _ p => by simpa [upToV] using p) fun i e u p =>
        ((use4 (seek E (pair (pair (pair u₁ u₂) i.w) u) x) (ev_at' (.comp .snd (.comp .fst .fst)) 5 h₂) (seekTo E _ (i.a + 4) 11) (ev_bool true)
          fun _ _ _ _ p₁ p₂ p₃ p₄ => less_made.spec G E x _ true _ _ _ _ p₁ p₂ p₃ p₄ (by omega)).revAppend (ev_snd p)).as fun _ q => by
          have := upTo_short F (i.a + 1) e
          simp only [upToV, List.range_succ, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc, List.reverse_append] at this q ⊢
          exact q.le (by simp only [List.length_append, List.length_reverse] at this ⊢; omega)
    have h2 := ((use3 (seek E (pair u₁ u₂) x) (ev_snd h₂) (seekTo E _ 11 11) fun _ _ _ p₁ p₂ p₃ =>
      claims_made.spec G E x 11 _ _ _ p₁ p₂ p₃ (by omega)).revAppend h1).as (r' := many line (2 ^ 22)) fun _ q => q.le (by
        have := upTo_short F 7 le_rfl; have := claims_short F (n := 11) (by omega) le_rfl
        simp [claimsV] at this ⊢; omega)
    have h3 := h2.revMap (f := (·, (0 : Fp))) (s := seen) fun z => ev_pair (ev_snd z.ok) Ev.blank
    rw [← List.reverse_append, List.map_reverse, List.reverse_reverse] at h3
    exact h3.le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

theorem ev_series {f : ℕ → Kp} (hn : Ev E v n (upto N) d j) (hN : N ≤ 2 ^ 16) (hr : Ev E v r four c' m')
    (h : ∀ i : Held (upto N), i.a < n → Ev E (pair v i.w) (f i.a) four c m) : Ev E v (∑ p ∈ range n, f p * r ^ (p + 1)) four
      (.comp .fst (upToBy d (.pair (.num 0) c') (.pair (.comp add4.code (.pair (.comp .fst .snd) (.comp mul4.code (.pair (.comp c .fst) (.comp .snd .snd)))))
        (.comp mul4.code (.pair (.comp .snd .snd) (.comp (.comp c' .fst) .fst)))))) (N * (m + m' + 2 ^ 20 + 2 ^ 14 + 80) + m' + j + 20) :=
  ((ev_loop (f := fun i => (∑ p ∈ range i, f p * r ^ (p + 1), r ^ (i + 1))) (_root_.Cost.both four four) hn
    ((ev_pair (x := (0 : Kp)) Ev.blank hr).as fun _ p => by simpa using p) fun i e u p =>
      Ev.le (n := m + m' + 2 ^ 20 + 2 ^ 14 + 29) ((ev_pair (call2 (f := (· + ·)) (add4.spec E) (ev_at' (.comp .fst .snd) 3 p.1) (call2 (f := (· * ·)) (mul4.spec E) (h i e).inRound
        (ev_at' (.comp .snd .snd) 3 p.2))) (call2 (f := (· * ·)) (mul4.spec E) (ev_at' (.comp .snd .snd) 3 p.2) hr.inRound.inRound)).as
        fun _ q => by rw [sum_range_succ, pow_succ _ (i.a + 1)]; exact q) (by omega)).comp (c' := .fst) (m' := 1) fun _ p => ⟨_, _, rfl, p.1, le_rfl⟩).le (by
    have : N.size ≤ 17 := Nat.size_le.2 (by omega)
    have := Nat.mul_le_mul_left N (show m + m' + 2 ^ 20 + 2 ^ 14 + 29 + 2 * N.size + 17 ≤ m + m' + 2 ^ 20 + 2 ^ 14 + 80 by omega)
    omega)
theorem ev_power (h : four r w) (e : n.size + 1 ≤ 360) : Ev E w (r ^ n) four (.comp (.comp .snd .snd) (upToBy (ap .bits (.num n) (.num 0))
    (.pair .id (.pair (.num n) (.comp map4.code (.num 1)))) (.comp (powRound mul4.code) .snd))) (3 * 2 ^ 27) :=
  (evPow (h := ev_id h) (h' := ev_num n 360 e)).le (by decide +kernel)
theorem inv4_made : Made 3800 fun g => ∀ E (z : Held four), Ev E z.w z.a⁻¹ four g (3 * 2 ^ 27) :=
  ⟨_, fun E z => by
    have e : z.a⁻¹ = z.a ^ (P ^ 8 - 2) := by
      rcases eq_or_ne z.a 0 with e | e
      · rw [e, inv_zero, zero_pow (by decide +kernel)]
      · refine inv_eq_of_mul_eq_one_right ?_
        rw [← pow_succ', show P ^ 8 - 2 + 1 = Fintype.card Kp - 1 by rw [card_F4]; decide +kernel,
          FiniteField.pow_card_sub_one_eq_one _ e]
    rw [e]; exact ev_power (n := P ^ 8 - 2) z.ok (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem slotWeight_made : Made 6000 fun g => ∀ E (k s e : ℕ) u₁ u₂ u₃, Has (upto 63) k u₁ → Has (upto 63) s u₂ → Has (upto 128) e u₃ →
    Ev E (pair (pair u₁ u₂) u₃) (weight slotAt (range k) s e) twin g (2 ^ 25 + 2 ^ 16) :=
  ⟨_, fun E k s e u₁ u₂ u₃ _ _ _ => (ev_weight (L := (List.range k).reverse) ⟨List.nodup_reverse.2 List.nodup_range, by simp⟩
    (ev_pair ((ev_down (f := fun a => (a, slotAt a)) (seek E _ k) fun i _ => seekAs E _ (i.a, slotAt i.a) node).as fun _ p => by
      rw [List.map_reverse]; exact p.le (p.1.trans (by norm_num))) (seekAs E _ ((s, slotAt s), e) (_root_.Cost.both node (_root_.Cost.sized 32))))).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem omega_made : Made 26000 fun g => ∀ (G : Setup) E (x : Ctx G) (r σ : Kp) u₁ u₂ u₃, Has pk x u₁ → Has four r u₂ → Has four σ u₃ →
    Ev E (pair (pair u₁ u₂) u₃) (fun e => mixWeight x.t r σ e (G.point x.i)) (lower (polysPerUnit x.t) four) g (2 ^ 37) := by
  apply Exists.intro; refine ⟨fun G E x r σ u₁ u₂ u₃ h _ _ => ?_, ?_⟩
  · have F := h.out.ok.facts
    let V := pair (pair u₁ u₂) u₃
    have h1 := ev_lower (N := 320) (f := fun p => r ^ (p % polysPerUnit x.t) * σ ^ (p / polysPerUnit x.t + 1)) (r := four) (ev_upto (E := E) (v := V) (by decide))
      fun i _ => Ev.want
    have h2 := hold (fun z : Kp => fun s => (weight slotAt (range x.t.slots) s (G.point x.i)).1 • z ^ (s + 1))
      (call1 (inv4_made.spec E) (seek E V σ)) fun z => ev_lower (r := four) (seek E (pair V z.w) x.t.slots) fun s _ =>
        have := (use3 (seek E (pair (pair V z.w) s.w) x.t.slots) (seek E _ s.a) (seek E _ (G.point x.i)) fun _ _ _ p₁ p₂ p₃ =>
          slotWeight_made.spec E _ _ _ _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩)
        Ev.want
    have h3 := fun (z : Held (_root_.Cost.both (lower 320 four) (lower x.t.slots four) : _root_.Cost.Rep ((ℕ → Kp) × (ℕ → Kp)))) (e : Held (upto 128)) (q : e.a < polysPerUnit x.t) =>
      ev_sum (r := four) (f := fun s => unmix z.a.1 (polysPerUnit x.t * s + e.a) * z.a.2 s) (seek E (pair (pair V z.w) e.w) x.t.slots) fun s q' =>
        call2 (f := (· * ·)) (mul4.spec E) (call2 (f := unmix) (unmix4_made.spec E) (seek E _ z.a.1)
          ((seek E _ (polysPerUnit x.t * s.a + e.a)).upto (N := 319) (by
            have := F.c_k; have := F.k63; have := Nat.mul_le_mul_left (polysPerUnit x.t) (show s.a + 1 ≤ x.t.slots from q'); rw [Nat.mul_succ] at this; omega)))
          (ev_at (ev_at' (p := lower x.t.slots four) (.comp .snd (.comp .snd (.comp .fst .fst))) 7 z.ok.2) (ev_snd (upto_sized s.ok)) q')
    exact ((ev_pair h1 h2).keep fun u p => ev_lower (seek E _ (polysPerUnit x.t)) fun e q => (h3 ⟨_, u, p⟩ e q).as fun _ g => by
      simpa only [mixWeight, mul_smul_comm, inv_pow] using g).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
def extraAt (x : Ctx G) (r σ : Kp) (e : ℕ) : Kp × Kp := (-∑ u ∈ range (11 * x.t.attempts), vMixed x (polysPerUnit x.t * u + e) •
  r ^ (2 * Packed.roots x.t + zeroed x.t 4 + polysPerUnit x.t * u + 1), mixWeight x.t r σ e (G.point x.i))
theorem extra_made : Made 33000 fun g => ∀ (G : Setup) E (x : Ctx G) (r σ : Kp) u₁ u₂ u₃, Has pk x u₁ → Has four r u₂ → Has four σ u₃ →
    Ev E (pair (pair u₁ u₂) u₃) ((List.range (polysPerUnit x.t)).map (extraAt x r σ)) (many (_root_.Cost.both four four) 128) g (2 ^ 37 + 2 ^ 34) := by
  apply Exists.intro; refine ⟨fun G E x r σ u₁ u₂ u₃ h h' h'' => ?_, ?_⟩
  · have ht : x.t.attempts ≤ 32 := h.out.1.1.1.tries.2
    let V := pair (pair u₁ u₂) u₃
    have h1 := ev_lower (N := 353) (f := fun u => r ^ (2 * Packed.roots x.t + zeroed x.t 4 + polysPerUnit x.t * u + 1)) (r := four)
      (ev_upto (E := E) (v := V) (by decide)) fun i _ => Ev.want
    have h2 := fun (z : Held (_root_.Cost.both (lower 353 four) (lower (polysPerUnit x.t) four) : _root_.Cost.Rep ((ℕ → Kp) × (ℕ → Kp)))) (e : Held (upto 128)) (q : e.a < polysPerUnit x.t) =>
      have := ev_sum (r := four) (f := fun u => vMixed x (polysPerUnit x.t * u + e.a) • z.a.1 u)
        ((seek E (pair (pair V z.w) e.w) (11 * x.t.attempts)).upto (N := 352) (by omega)) fun _ _ => Ev.want
      ev_pair (seek E (pair (pair V z.w) e.w) (-∑ u ∈ range (11 * x.t.attempts), vMixed x (polysPerUnit x.t * u + e.a) • z.a.1 u))
        (ev_at (ev_at' (p := lower (polysPerUnit x.t) four) (.comp .snd (.comp .snd .fst)) 5 z.ok.2) (ev_snd (upto_sized e.ok)) q)
    exact ((ev_pair h1 (omega_made.spec G E x r σ u₁ u₂ u₃ h h' h'')).keep fun u p =>
      ev_turn (ev_down (seek E _ (polysPerUnit x.t)) fun e q => h2 ⟨_, u, p⟩ e q)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.Code.Engine
