import Rime.Counted.Proof.Chain.Sound
import Rime.Counted.Proof.Chain.Tool
import Rime.Counted.Proof.Library.LimitCap
import Rime.Counted.Proof.Library.Programs.TopClose
open Rime.Counted.Library.Programs
noncomputable section
set_option linter.unusedVariables false
namespace Cost
open Classical Shared.Games Shared.GamesRime Common Cost.Val
open Cost.Data (code)
open Common (Layer)
open scoped ENNReal
variable {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} {δ : ℝ≥0∞} {E : Library} {M : Reduction} {L : Layer I R α I' R' α'} {U : Port Q R}
  {J : Port (Q' ⊕ L.Z) (Two R' L.V)} {S : ℕ → Rep L.σ} {rα : Rep α} {rα' : Rep α'} {out : α → ℕ} {next : α' → ℕ} {K : Val}

def Port.beside (U : Port Q R) (K : Val) (n : ℕ) : Port Q R :=
  ⟨fun x u => ∃ v, u = .inl (pair v K) ∧ U.call x (.inl v), U.reply, fun x => U.fee x + n⟩
def Reduction.strip (M : Reduction) : Reduction := { M with host := .comp M.host (.pair (.comp .fst .fst) .snd) }
theorem Cert.strip (C : Cert E δ M (fun _ => false) L U J S never rα never rα' 0 out next) :
    Cert E δ M.strip (fun _ => false) L (U.beside K 6) J S never rα never rα' 0 out next where
  first _ _ h := h.elim
  ans _ _ _ _ _ h := nomatch h
  host x v s t k hx := by
    rintro ⟨v, ⟨⟩, hc⟩ hS
    exact (C.host x v s t k hx hc hS).right _ fun _ _ _ ⟨a, k', b, c⟩ => ⟨a, k', b, by simp only [Port.beside]; omega⟩
  last := C.last
def Reduction.carry (M : Reduction) (c : Code) : Reduction where
  first := .comp (.pair .fst (.pair c .snd)) M.first
  ans := .num 0
  host := .comp (.pair (.comp .fst .fst) (.pair .snd (.comp .snd .fst)))
    (.pair (.comp M.host (.pair (.pair .fst (.comp .fst .snd)) (.comp .snd .snd))) (.comp .fst .snd))
  last := .comp M.last uncount
def carried {σ : Type} (K : Val) (S : ℕ → Rep σ) (k : ℕ) : Rep σ := fun s w => w.fst = K ∧ S k s w.snd
theorem Cert.carry {c : Code} {fee : Q → ℕ} {st} (C : Cert E δ M (fun _ => false) L { U.beside K 0 with fee := fee } J S never rα never rα' st out next) :
    Cert E δ (M.carry c) (fun _ => false) L { U with fee := fun x => fee x + 24 } J (carried K S) never rα never rα' 0 (fun a => out a + 6) next where
  first _ _ h := h.elim
  ans _ _ _ _ _ h := nomatch h
  host x v s t k hx hc := by
    rintro ⟨rfl, hS⟩
    refine (((C.host x (pair v t.fst) s t.snd k hx ⟨v, rfl, hc⟩ hS).right' _).right' _).right _ ?_
    rintro y _ g ⟨_, ⟨z, ⟨a, k', b, c⟩, rfl⟩, rfl⟩
    exact ⟨a, k', ⟨rfl, b⟩, by simp only at c ⊢; omega⟩
  last a w s t k hw hS := (C.last a w s _ k hw hS.2).right _ fun _ _ _ ⟨a, b⟩ => ⟨a, by simp only; omega⟩
def Reduction.halts (M : Reduction) (n : ℕ) (mark c b k : Code) : Reduction :=
  ((strip { M with host := handler M mark }).stopping n (.comp mark .fst) c b).carry k
theorem size_halts (M : Reduction) (n : ℕ) (mark c b k : Code) :
    (M.halts n mark c b k).size ≤ M.size + M.ans.size + 2 * mark.size + 2 * c.size + b.size + k.size + (n + 1).size + 140 := by
  simp only [Reduction.halts, Reduction.carry, Reduction.strip, Reduction.stopping, handler, Reduction.size, Code.size, Nat.size_zero]; omega
variable {o : Q → Bool} {n a m m' : ℕ} {d : (x : Q) → R x} {blank : α} {mark c b k : Code} {fee : Q → ℕ}
theorem Cert.halts {st out : ℕ} (C : Cert E δ M o L U J S never rα never rα' st (fun _ => out) next)
    (hm : ∀ x v, U.call x (.inl v) → ∃ j ≤ m, run E mark v = pure (code (o x), j))
    (split : ∀ x, U.fee x + m + 12 ≤ fee x + a * (o x).toNat) (hd : ∀ x v, U.call x (.inl v) → Ev E (pair v K) (d x) (U.reply x) c (fee x))
    (hb : ∀ v, Ev E v blank rα b m') :
    Cert E δ (M.halts n mark c b k) (fun _ => false) (Cost.stopping L o n d blank) { U with fee := fun x => fee x + n.size + (m + 2) + 44 + 24 } J
      (carried K (halting n a S)) never rα never rα' 0 (fun _ => out + m' + 10 + 6) next := by
  have C₁ := (C.later.fewer (o' := fun _ => false) nofun hm).strip (K := K)
  have C₂ := C₁.stopping (p := o) (n := n) (d := d) (c := c) (mark := .comp mark .fst) (m := m + 2) (a := a) (fee := fee) nofun
    (fun x => le_trans (by simp only [Port.beside]; omega) (split x)) (by rintro x _ ⟨v, ⟨⟩, h⟩; exact hd x v h) (by
      rintro x _ - ⟨v, ⟨⟩, h⟩
      obtain ⟨j, l, e⟩ := hm x v h
      refine ⟨_, 1 + j + 1, (congrArg (Prog.bind · _) e).trans rfl, ⟨rfl, ?_⟩, by omega⟩
      cases o x <;> decide) hb
  simp only [max_self] at C₂
  exact Cert.carry (U := U) C₂
theorem Picks.halts {Θ : Type} {S : Θ → ℕ → Rep L.σ} {rI : Rep I} {rI' : Rep I'} {start j : ℕ}
    (h : Picks E δ M.first J L.first rI rI' S start) (hk : ∀ v, ∃ i ≤ j, run E k v = pure (K, i)) :
    Picks E δ (M.halts n mark c b k).first J (stopping L o n d blank).first rI rI' (fun θ => carried K (halting n a (S θ)))
      (start + a * n + n.size + j + 12) := fun i w hw => by
  have : (n + 1).size ≤ n.size + 1 := Nat.size_le.2 (by have := Nat.lt_size_self n; omega)
  change Sim _ _ _ (Prog.bind _ _) (Prog.bind (Prog.bind (run E M.first w) _) _)
  refine ((h i w hw).right' _).bind ?_
  rintro y _ g ⟨z, ⟨h1, θ, κ, h2, h3⟩, rfl⟩
  obtain ⟨i', l, e⟩ := hk (pair z.1.fst (pair (num (n + 1)) z.1.snd))
  change Sim _ _ _ _ (Prog.bind (Prog.bind (Prog.bind (run E k _) _) _) _)
  rw [e]
  exact .ret ⟨h1, θ, κ + a * n, ⟨rfl, fun _ e => by cases e; exact le_rfl, rfl, κ, le_rfl, h2⟩, by simp only; omega⟩
theorem Cert.lands [Data Q'] [∀ x, Data (R' x)] {J₀ : Port (Q' ⊕ L.Z) (Two R' L.V)} {rI rI' st}
    (C : Cert E δ M o L U J S rI rα rI' rα' st out next) (h : Lands J J₀) : Cert E δ M o L U J₀ S rI rα rI' rα' st out next :=
  ⟨fun i w a => (Sim.lands h (C.first i w a)).mono fun _ _ _ ⟨_, l, a, k, b, c⟩ => ⟨a, k, b, by omega⟩,
    fun x v s t k a b c => (Sim.lands h (C.ans x v s t k a b c)).mono fun _ _ _ ⟨_, l, a, b, c⟩ => ⟨a, b, by omega⟩,
    fun x v s t k a b c => (Sim.lands h (C.host x v s t k a b c)).mono fun _ _ _ ⟨_, l, a, k, b, c⟩ => ⟨a, k, b, by omega⟩,
    fun x v s t k a b => (Sim.lands h (C.last x v s t k a b)).mono fun _ _ _ ⟨_, l, a, b⟩ => ⟨a, by omega⟩⟩
end Cost
