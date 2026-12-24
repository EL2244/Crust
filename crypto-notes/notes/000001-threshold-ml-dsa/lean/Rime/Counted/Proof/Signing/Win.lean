import Rime.Counted.Proof.Signing.Rec
import Rime.Counted.Proof.Steering.StubHash
open Cost Rime.Counted.Steering Rime.Model
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
namespace Rime.Counted
open Classical Finset Common Cost.Val
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog PK call sample unif each)
open Cost.Data (code)
open scoped ENNReal
open Rime.Counted.Steering (hashAt pubKey)
variable {x : Caps} {E : Library} {v : Val}

theorem format_made : Made 120 fun c => ∀ E b (y z : Bytes) u w, exact y u → exact z w → (_root_.Cost.Data.code y).size + (_root_.Cost.Data.code z).size ≤ b →
    Ev E (pair u w) (format y z) (sized (b + 14)) c (13 * b + 16 * wd b + 400) :=
  ⟨_, fun E b y z u w p q e => by
    have : Has (sized b) y u := ⟨p, by rw [p]; omega⟩; have : Has (sized b) z w := ⟨q, by rw [q]; omega⟩
    have h : Ev E (pair u w) (format y z) (sized _) _ _ := Ev.wantCode
    have a : wd (b + 8 + 8) ≤ wd b + 5 := by
      have := Nat.lt_size_self b
      simp only [wd_eq]; exact Nat.succ_le_succ (Nat.size_le.2 (by rw [pow_add]; omega))
    refine (h.as fun _ t => sized_pack.2 ⟨t.1, ?_⟩).le (by
      rw [show wd 256 = 10 by rw [wd_eq]; decide +kernel, show wd 0 = 1 by rw [wd_eq]; rfl]; omega)
    have := (sized_pack.1 (⟨rfl, le_rfl⟩ : sized _ y (_root_.Cost.Data.code y))).2; have := (sized_pack.1 (⟨rfl, le_rfl⟩ : sized _ z (_root_.Cost.Data.code z))).2
    simp only [format, List.length_append, List.length_cons]; omega, Sized.out.trans (by decide +kernel)⟩

def Unsigned (x : Caps) (l : Records x) (y z : Bytes) : Prop := if x.weak then boundOn l y = [] else ¬ x.T.Released l y z
theorem unsigned_made (x : Caps) : Made 700 fun c => x.ρ ∈ Rime.rows → ∀ E j b (l : Records x) (y z : Bytes) s t u, recordAt j l s →
    j < 2 ^ 300 → sized b y t → sized 6658 z u → Ev E (pair (pair s t) u) (Unsigned x l y z) (sized 2) c (14010 + 2 * b + 176500 * j) :=
  ⟨_, fun row E j b l y z s t u p e h g => by
    have h1 := (given_made x).spec row E j b l y z s t u p e h g
    have h2 : Ev E (pair (pair s t) u) (boundOn l y) (many (sized 530) j)
        (ap .get (.comp .fst (.comp .snd (.comp .fst .fst))) (.comp .snd .fst)) (12 + 2 * b) :=
      ⟨_, _, rfl, by obtain ⟨rfl, -⟩ := h; exact p.2.2.1 y, by have := h.2; simp only [fst, snd]; omega⟩
    have h3 : Ev E (pair (pair s t) u) x.weak (sized 2) (cst 1 x.weak.toNat) 2 :=
      (ev_cst (Bool.toNat_le _) (by decide)).as fun _ q => ⟨q.1, q.1 ▸ Small.out x.weak⟩
    exact Ev.le (by unfold Unsigned; exact Ev.want) (by omega), Sized.out.trans (by decide +kernel)⟩
def judged (z : PK × Bytes × Prop × Records x × Bytes × Bytes) : P Bool := do
  let a ← pointOf call z.1 z.2.1 z.2.2.2.2.1; let _ ← pointOf call z.1 z.2.1 z.2.2.2.2.2
  pure (decide (z.2.2.1 ∧ ∃ y ∈ a, Unsigned x z.2.2.2.1 z.2.1 y))
theorem verdict_eq (k l y₁ y₂ y₃ y₄) : verdict x.T (claim x.weak) call k l y₁ y₂ y₃ y₄ =
    judged (k, format y₁ y₂, y₁.length < 256, l, y₃, y₄) := by
  simp only [verdict, judged, Unsigned, claim]
  cases x.weak <;> simp only [weak_iff, Bool.false_eq_true, if_true, if_false]
abbrev verdictSteps (β j f g : ℕ) : ℕ := 2 * pointSteps + 4700000 + 300 * β + 14 * f + (79500 + 4 * β) * g + 177000 * j
theorem verdict_made (x : Caps) : Made 118000 fun c => ∀ E φ [Lends E x φ], ∀ δ B f g j φ' (z : Group x.G × Records x × Dealt.Output) w,
    15618 ≤ B → φ'.β + 600 ≤ B → j < 2 ^ 300 → _root_.Cost.both group (_root_.Cost.both (recordAt j) (strings φ')) z w → _root_.Cost.Ex E δ (hashAt B f g) w
      (verdict x.T (claim x.weak) call z.1.pk z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2) (sized 2) c
      (verdictSteps φ'.β j f g) :=
  ⟨_, fun E φ L δ B f g j φ' z w e e' hj p => by
    generalize hβ : φ'.β = β at *
    obtain ⟨G, l, y₁, y₂, y₃, y₄⟩ := z
    obtain ⟨p₁, p₂, ⟨p₃, p₄⟩, p₅⟩ := p
    rw [hβ] at p₄ p₅
    change (_root_.Cost.Data.code y₁).size + ((_root_.Cost.Data.code y₂).size + (_root_.Cost.Data.code y₃).size + 1) + 1 ≤ β at p₅
    have q : _root_.Cost.both (sized β) (_root_.Cost.both exact (_root_.Cost.both (sized β) (sized (2 * β)))) (y₁, y₂, y₃, y₄) w.snd.snd := by
      rw [p₃] at p₄ ⊢; exact ⟨⟨rfl, by change (_root_.Cost.Data.code y₁).size ≤ β; omega⟩, rfl, ⟨rfl, by change (_root_.Cost.Data.code y₃).size ≤ β; omega⟩, rfl,
        (le_pair (le_pair (le_pair p₄).2).2).2⟩
    have h1 : Ev E w G group .fst 1 := ⟨_, _, rfl, p₁, le_rfl⟩
    have h2 := evAfter (v := w) (c' := .pair (.comp .fst (.comp .snd .snd)) (.comp .fst (.comp .snd (.comp .snd .snd)))) (k := 13)
      (format_made.spec E β y₁ y₂ _ _ q.1.1 q.2.1 (by omega)) rfl
    have h3 : Ev E w y₁ (sized β) (.comp .fst (.comp .snd .snd)) 5 := ⟨_, _, rfl, q.1, le_rfl⟩
    have h4 : Ev E w l (recordAt j) (.comp .fst .snd) 3 := ⟨_, _, rfl, p₂, le_rfl⟩
    have h5 : Ev E w (y₃, y₄) (_root_.Cost.both (sized β) (sized (2 * β))) (.comp .snd (.comp .snd (.comp .snd .snd))) 7 := ⟨_, _, rfl, q.2.2, le_rfl⟩
    have h6 : Ev E w (G.pk, format y₁ y₂, y₁.length < 256, l, y₃, y₄)
      (_root_.Cost.both pubKey (_root_.Cost.both (sized (β + 14)) (_root_.Cost.both (sized 2) (_root_.Cost.both (recordAt j) (_root_.Cost.both (sized β) (sized (2 * β))))))) _ _ := Ev.want
    rw [verdict_eq]
    have h7 := Ex.from (δ := δ) (J := hashAt B f g) (p := judged (G.pk, format y₁ y₂, y₁.length < 256, l, y₃, y₄)) (r' := sized 2) h6
      fun u t => by
        generalize (G.pk, format y₁ y₂, y₁.length < 256, l, y₃, y₄) = z at t
        have : Has _ z u := ⟨t⟩
        have : Le 15618 B := ⟨e⟩; have : Le (β + 14 + 514) B := ⟨by omega⟩
        have k (a b) (o : _root_.Cost.Held (len 832)) : Ev E (pair (pair (pair u a) b) o.w) (Unsigned x z.2.2.2.1 z.2.1 o.a) (sized 2) _ _ :=
          evAfter (c' := .pair (.pair (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .fst (.comp .fst .fst))))))
            (.comp .fst (.comp .snd (.comp .fst (.comp .fst .fst))))) .snd) (k := 25)
            ((unsigned_made x).spec L.row E j _ _ _ _ _ _ _ t.2.2.2.1 hj t.2.1 (len_sized o.ok)) rfl
        unfold judged; infer_instance
    refine h7.mono (fun _ _ => id) ?_
    have := Nat.size_le.2 (Nat.lt_two_pow_self (n := β)); have := Nat.size_le.2 (Nat.lt_two_pow_self (n := β * 2))
    simp only [verdictSteps, wd_eq, show Nat.size 256 = 9 by decide +kernel]; ring_nf
    have top (a b : ℕ) : max (14 + max 1 (14064 + a + b)) 1 = 14078 + a + b := by omega
    rw [top, max_eq_left one_le_two]; clear hj; omega,
    Sized.out.trans (by decide +kernel)⟩
end Rime.Counted
