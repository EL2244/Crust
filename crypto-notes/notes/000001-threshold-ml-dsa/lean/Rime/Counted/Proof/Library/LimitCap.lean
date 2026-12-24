import Rime.Counted.Proof.Library.Limit
import Rime.Proof.Core.Spec
noncomputable section
set_option linter.unusedVariables false
namespace Cost
open Classical Shared.Games Shared.GamesRime Common Cost.Val
open Cost.Data (code)
open Shared.Games.Roster.Core (cut)
open scoped ENNReal
variable {I Q α β I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} {δ : ℝ≥0∞} {E : Library}

@[reducible] def stopping (L : Layer I R α I' R' α') (p : Q → Bool) (n : ℕ) (d : (x : Q) → R x) (blank : α) :
    Layer I R α I' R' α' where
  σ := Option ℕ × L.σ
  Z := L.Z
  V := L.V
  ν := L.ν
  first i := (fun y => (y.1, some n, y.2)) <$> L.first i
  host x s := s.1.elim (pure (d x, s)) fun m => if p x ∧ m = 0 then pure (d x, none, s.2)
    else (fun y => (y.1, some (m - (p x).toNat), y.2)) <$> L.host x s.2
  last a s := L.last (s.1.elim blank fun _ => a) s.2
variable {L : Layer I R α I' R' α'} {p o : Q → Bool} {n : ℕ} {d : (x : Q) → R x} {blank : α}
theorem stopped (a : Prog Q R α) (s : L.σ) : Alike ((a.serve (stopping L p n d blank).host (none, s)).bind fun r =>
    (stopping L p n d blank).last r.1 r.2) (L.last blank s) := by
  induction a with
  | ret a => exact .refl _
  | draw l k ih => exact alike_const l fun b _ => ih b
  | ask x k ih => exact ih (d x)
theorem stopping_served (a : Prog Q R α) : ∀ m s, Alike ((a.serve (stopping L p n d blank).host (some m, s)).bind fun r =>
    (stopping L p n d blank).last r.1 r.2) (((cut p blank a m).serve L.host s).bind fun r => L.last r.1 r.2) := by
  induction a with
  | ret a => exact fun _ _ => .refl _
  | draw l k ih => exact fun m s => Alike.draw l fun b _ => ih b m s
  | ask x k ih =>
    intro m s
    simp only [Prog.serve, cut, Option.elim]
    split_ifs with e
    · exact stopped (n := n) (k (d x)) s
    · simp only [Prog.serve, bind_bind]
      exact (congrArg₂ Alike (bind_bind _ _ _) rfl).mpr (Alike.bind_right _ fun r => ih r.1 _ r.2)
theorem stopping_alike (A : I → Prog Q R α) (i : I') :
    Alike ((stopping L p n d blank).run A i) (L.run (fun y => cut p blank (A y) n) i) :=
  aside_alike _ ((congrArg₂ Alike (bind_bind _ _ _) rfl).mpr (Alike.bind_right _ fun y => stopping_served _ n y.2))
def Reduction.stopping (M : Reduction) (n : ℕ) (mark c b : Code) : Reduction where
  first := .comp (.pair .fst (.pair (.num (n + 1)) .snd)) M.first
  ans := .ite (.comp .fst .snd) (.comp M.ans uncount) (.comp c .fst)
  host := .comp (.ite .snd (.comp (.pair (.comp .fst .fst) (.pair .snd (.comp .snd .fst)))
    (.pair (.comp M.host (.comp uncount .fst)) .snd)) (.pair (.comp c (.comp .fst .fst)) (.pair .snd (.comp .snd (.comp .snd .fst)))))
    (.pair .id (ap .sub (.comp .fst .snd) (.comp mark .fst)))
  last := .comp M.last (.pair (.ite (.comp .fst .snd) .fst b) (.comp .snd .snd))
def halting {σ : Type} (n a : ℕ) (S : ℕ → Rep σ) (k : ℕ) : Rep (Option ℕ × σ) := fun s w =>
  (∀ m ∈ s.1, m ≤ n) ∧ w.fst = num (s.1.elim 0 (· + 1)) ∧ ∃ k₀, k₀ + a * s.1.getD 0 ≤ k ∧ S k₀ s.2 w.snd
theorem Cert.stopping {M : Reduction} {U : Port Q R} {J : Port (Q' ⊕ L.Z) (Two R' L.V)} {S : ℕ → Rep L.σ} {rI : Rep I}
    {rα : Rep α} {rI' : Rep I'} {rα' : Rep α'} {start : ℕ} {out : α → ℕ} {next : α' → ℕ} {mark c b : Code} {m m' a : ℕ} {fee : Q → ℕ}
    (C : Cert E δ M o L U J S rI rα rI' rα' start out next) (apart : ∀ x, o x → ¬ p x)
    (split : ∀ x, U.fee x ≤ fee x + a * (p x).toNat) (hd : ∀ x v, U.call x (.inl v) → Ev E v (d x) (U.reply x) c (fee x))
    (hp : ∀ x v, ¬ o x → U.call x (.inl v) → Ev E v (p x) (sized 2) mark m) (hb : ∀ v, Ev E v blank rα b m') :
    Cert E δ (M.stopping n mark c b) o (Cost.stopping L p n d blank) { U with fee := fun x => fee x + n.size + m + 44 } J
      (halting n a S) rI rα rI' rα' (start + a * n + n.size + 7) (fun x => max (out x) (out blank) + m' + 10) next where
  first i w hw := by
    refine (C.first i w hw).map _ _ ?_
    rintro y z g ⟨h1, k, h2, h3⟩
    have : (n + 1).size ≤ n.size + 1 := Nat.size_le.2 (by have := Nat.lt_size_self n; omega)
    exact ⟨h1, k + a * n, ⟨fun _ e => by cases e; exact le_rfl, rfl, k, le_rfl, h2⟩, by simp only; omega⟩
  ans x v := by
    rintro ⟨_ | j, s⟩ t k hx hc ⟨h1, h2, k₀, hk, h3⟩ <;> rw [Reduction.stopping, run] <;>
      change Sim _ _ _ _ (Prog.bind (if t.fst = num 0 then _ else _) _)
    · obtain ⟨w, i, e, h4, h5⟩ := (hd x v hc).out
      rw [if_pos (show t.fst = num 0 from h2)]
      change Sim _ _ _ _ (Prog.bind (Prog.bind (run E c v) _) _)
      rw [e]
      exact .ret ⟨h4, rfl, by simp only; omega⟩
    · have hp' : p x = false := by simpa using apart x hx
      dsimp only [Cost.stopping, Option.elim]
      rw [if_neg (show ¬ (p x ∧ j = 0) by simp [hp']), if_neg (show ¬ t.fst = num 0 by rw [h2]; simp), hp']
      refine ((C.ans x v _ _ k₀ hx hc h3).maps (fun y => (y.1, some (j - false.toNat), y.2)) _).right _ ?_
      rintro _ _ g ⟨y, z, ⟨h4, h5, h6⟩, rfl, rfl⟩
      exact ⟨h4, Prod.ext rfl h5, by have := split x; simp only [hp', Bool.toNat_false] at *; omega⟩
  host x v s t k hx hc := by
    rintro ⟨h1, h2, k₀, hk, h3⟩
    obtain ⟨_, i, e, ⟨rfl, -⟩, hi⟩ := (hp x v hx hc).out
    obtain ⟨w, i', e', h4, h5⟩ := (hd x v hc).out
    have size : (s.1.elim 0 (· + 1)).size ≤ n.size + 1 := Nat.size_le.2 (by
      have := Nat.lt_size_self n
      rcases s with ⟨_ | j, s⟩
      exacts [Nat.two_pow_pos _, by have := h1 j rfl; change j + 1 < _; omega])
    have bit : (p x).toNat.size ≤ 1 := by cases p x <;> simp
    have run₁ : run E (.pair .id (ap .sub (.comp .fst .snd) (.comp mark .fst))) (pair v t) = pure (pair (pair v t)
        (num (t.fst.nat - (p x).toNat)), 1 + (3 + (1 + i + 1) + 1 + (t.fst.nat.size + (p x).toNat.size + 1) + 1) + 1) := by
      simp only [run]
      change Prog.bind (Prog.bind (Prog.bind (Prog.bind (run E mark v) _) _) _) _ = _
      rw [e]; rfl
    rw [Reduction.stopping, run, run₁, show t.fst.nat = s.1.elim 0 (· + 1) from congrArg Val.nat h2]
    change Sim _ _ _ _ (Prog.bind (Prog.bind (if num _ = num 0 then _ else _) _) _)
    by_cases z : s.1.elim 0 (· + 1) - (p x).toNat = 0
    · have eq : (Cost.stopping L p n d blank).host x s = pure (d x, none, s.2) := by
        rcases s with ⟨_ | j, s⟩
        exacts [rfl, if_pos (by cases hp : p x <;> simp_all)]
      rw [eq, if_pos (congrArg num z)]
      change Sim _ _ _ _ (Prog.bind (Prog.bind (Prog.bind (Prog.bind (run E c v) _) _) _) _)
      rw [e']
      exact .ret ⟨h4, k₀, ⟨fun _ e => (by cases e), congrArg num z, k₀, le_rfl, h3⟩, by simp only; omega⟩
    · rw [if_neg fun e => z (Val.num.inj e)]
      rcases s with ⟨_ | j, s⟩
      · exact absurd (Nat.zero_sub _) z
      have pos : j + 1 - (p x).toNat = j - (p x).toNat + 1 := by cases hp : p x <;> simp_all; omega
      dsimp only [Cost.stopping, Option.elim] at size z ⊢
      rw [if_neg (show ¬ (p x ∧ j = 0) by rintro ⟨a, rfl⟩; simp [a] at z)]
      refine ((((C.host x v _ _ k₀ hx hc h3).maps (fun y => (y.1, some (j - (p x).toNat), y.2)) _).right' _).right' _).right' _ |>.right _ ?_
      rintro _ _ g ⟨_, ⟨_, ⟨_, ⟨y, u, ⟨h6, k', h7, h8⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      have pay : a * (j - (p x).toNat) + a * (p x).toNat = a * j := by rw [← Nat.mul_add]; congr 1; omega
      exact ⟨h6, k' + a * (j - (p x).toNat), ⟨fun _ e => by cases e; have := h1 j rfl; omega, congrArg num pos, k', le_rfl, h7⟩,
        by have := split x; simp only [Option.getD] at *; omega⟩
  last x w := by
    rintro ⟨_ | j, s⟩ t k hw ⟨h1, h2, k₀, hk, h3⟩ <;> simp only [Reduction.stopping, run] <;>
      change Sim _ _ _ _ (Prog.bind (Prog.bind (Prog.bind (if t.fst = num 0 then _ else _) _) _) _)
    · obtain ⟨u, i, e, h4, h5⟩ := (hb (pair w t)).out
      rw [if_pos (show t.fst = num 0 from h2), e]
      exact (C.last _ u _ _ k₀ h4 h3).right _ fun b z g ⟨h6, h7⟩ => ⟨h6, by simp only; omega⟩
    · rw [if_neg (by rw [h2]; simp)]
      exact (C.last _ w _ _ k₀ hw h3).right _ fun b z g ⟨h6, h7⟩ => ⟨h6, by simp only [Option.elim] at *; omega⟩
end Cost
