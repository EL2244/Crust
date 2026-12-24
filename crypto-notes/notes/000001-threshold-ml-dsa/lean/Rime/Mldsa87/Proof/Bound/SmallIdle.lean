import Rime.Mldsa87.Proof.Bound.SmallIdleKey
import Rime.Mldsa87.Proof.Bound.WitChoice
import Rime.Witness.Live.KeyWorld
open Common
noncomputable section
namespace Rime.Mldsa87.Bound
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen Rime.Mldsa87.Stamped
namespace Idle
open Rime.Bound.Idle (Only None Any Below run_quiet only_sample only_all only_call)
section
variable {Q Z α β σ : Type} {R : Q → Type} {V : Z → Type}
theorem lawWith_quiet {Q' : Type} {R' : Q' → Type} {p : Prog Q R α} {a : α} (h : Only None (· = a) p)
    (g : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) : Only None (· = (a, s)) (p.serve g s) :=
  (h.serve (K := (· = s)) (fun _ _ e => e.elim) rfl).mono (fun _ e => e) fun _ e => Prod.ext e.1 e.2
theorem fixed_aside {p : Prog (Empty ⊕ Z) (Two Nothing V) α} {a : α} (ν : (z : Z) → PMF (V z)) (h : Only None (· = a) p) (T) :
    fixed (fun _ => ()) (Prod.fst <$> p.serve (Common.keeps ν) T) = pure a := by
  induction p with
  | ret b => exact h ▸ rfl
  | draw q k ih => exact (congrArg q.bind (funext fun b => ih b (h b))).trans (PMF.bind_const ..)
  | ask x k ih => exact h.1.elim
end
section layers
variable {ρ : Row} {W : World ρ.n} {Cn : Type} [Fintype Cn] [Nonempty Cn] (C' : PieceSet (setting ρ W)) (O : Opener ρ Cn)
theorem box_only {B : Share.Player ρ W} {P} (b : ∀ i, Only None P (B i)) (i) : Only None Any ((Share.toBox C').run B i) :=
  run_quiet (Share.toBox C') (fun s : Share.Above ρ W => s.group = none) i ((only_sample _).map fun _ _ => rfl) b fun a s _ k => by
    simp only [Share.toBox, k]; exact trivial
variable {B : Box.Caller ρ W} (b : ∀ i, Only None Any (B i))
include b
theorem tokens_only (A) : Only None (· = false) ((Box.toTokens C').run B A) :=
  run_quiet (Box.toTokens C') (fun s => s.img = none) A
    ((only_sample _).bind fun _ _ => (only_sample _).bind fun _ _ => (only_sample _).bind fun _ _ => rfl) b fun a s _ k => by
    show Only _ _ (Box.Front.ending s _ a)
    unfold Box.Front.ending; rw [k]; exact rfl
omit [Fintype Cn] [Nonempty Cn] in
theorem ideal_only (i) : Only None Any ((Box.toIdeal C' O).run B i) :=
  run_quiet (Box.toIdeal C' O) Any i ((only_sample _).bind fun _ _ => trivial) b fun _ _ _ _ => trivial
omit b
theorem key_zero {T : ℕ} {D : Ideal.Caller ρ T} (d : ∀ i, Only None Any (D i)) (χ : PMF Pair) :
    mlweAt χ ((Ideal.toKey T O).run D) = 0 :=
  mlwe_zero fun x => run_quiet (Ideal.toKey T O) (fun s : Ideal.State ρ T => s.dealt = none) x ((only_sample _).bind fun _ _ => rfl) d
    fun a s _ k => by
      show Only _ _ (Hop.lower (Ideal.ending _ _ _ a s))
      unfold Ideal.ending; rw [k]; exact rfl
theorem sis_zero {T : ℕ} {D : Ideal.Caller ρ T} (d : ∀ i, Only None Any (D i)) : selfTarget ((Ideal.toSis T O).run D) = 0 :=
  selfTarget_zero fun x => run_quiet (Ideal.toSis T O) (fun s : Ideal.State ρ T => s.dealt = none) x
    ((only_sample _).bind fun _ _ => rfl) d fun a s _ k => by simp only [Ideal.toSis, k]; exact rfl
theorem solver_law {n : ℕ} {E : Tokens.Caller ρ n} (e : ∀ A, Only None (· = false) (E A)) (M pre) (x : Mat × Vec 8 Fq) :
    fixed (fun _ => ()) ((Tokens.solver O M pre).run E x) = (pre x.1 x.2).bind fun c => pure c.flip :=
  congrArg (PMF.bind _) (funext fun c => fixed_aside _ ((lawWith_quiet (e x.1) _ _).bind fun r h => by
    subst h; show (c.flip != false) = c.flip; simp) _)
theorem joined_zero {n : ℕ} {E : Tokens.Caller ρ n} (e : ∀ A, Only None (· = false) (E A)) (M) {ι : Type} (I : Finset ι) (x cast)
    (V₁ V₂ : ℝ) : mlwe V₁ V₂ ((Tokens.solver O M (Tokens.mixed I x cast)).run E) = 0 := by
  refine mlwe_blind (q := (Lemmas.Hybrids.wP fun o : Option ι => o.elim 0 fun i => if i ∈ I then .ofReal |x i| else 0).bind fun o =>
    pure (o.elim false fun i => decide (x i < 0))) fun y => ?_
  rw [solver_law O e, Tokens.mixed, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun o => ?_)
  cases o with
  | none => exact PMF.pure_bind ..
  | some i =>
    simp only [Option.elim, PMF.bind_map, Function.comp_def]
    exact PMF.bind_const _ _
end layers
variable {ρ : Row} {W : World ρ.n} {Cn : Type} [Fintype Cn] [Nonempty Cn] (C' : PieceSet (setting ρ W))
theorem box_zero {B : Box.Caller ρ W} (b : ∀ i, Only None Any (B i)) (x : Choice ρ Cn) :
    mlweAt ρ.dist.exact ((Ideal.toKey W.qC x.O).run ((Box.toIdeal C' x.O).run B)) = 0 ∧
    selfTarget ((Ideal.toSis W.qC x.O).run ((Box.toIdeal C' x.O).run B)) = 0 ∧
    mlwe x.w.one.Z x.w.two.Z ((Tokens.toMarks W.qC x.O x.w (rates x.s x.A x.M)).run ((Box.toTokens C').run B)) = 0 ∧
    (∀ b', mlwe x.w.one.P x.w.two.P ((Tokens.toMates W.qC x.O x.w b').run ((Box.toTokens C').run B)) = 0) ∧
    mlwe ρ.vc1 ρ.vc2 ((Tokens.toNever W.qC x.O).run ((Box.toTokens C').run B)) = 0 ∧
    mlwe ρ.vc1 ρ.vc2 ((Tokens.toCols W.qC x.O).run ((Box.toTokens C').run B)) = 0 :=
  have d := ideal_only C' x.O b
  have e := tokens_only C' b
  ⟨key_zero x.O d _, sis_zero x.O d, joined_zero x.O e _ _ _ _ _ _, fun _ => joined_zero x.O e _ _ _ _ _ _,
    joined_zero x.O e _ _ _ _ _ _, joined_zero x.O e _ _ _ _ _ _⟩
theorem hard (ld : Fin ρ.n) (f : Forgery (setting ρ W)) (x : Choice ρ Cn) : Hard C' ld x (fun _ => .ret f) 0 0 0 0 0 := by
  refine ⟨hardKey C' ld f, fun r _ => ?_⟩
  intro B D E
  obtain ⟨k, s, a, m, n, c⟩ := box_zero C' (B := B) (box_only C' (dealt_only (T := signer ρ W) C' ld r f)) x
  exact ⟨k.le, s.le, a.le, fun b => (m b).le, n.le, c.le⟩
def world (n : ℕ) (C : Finset (Fin n)) (h : Fin n) : World n :=
  ⟨C, h, Rime.Live.toyScheme, Rime.Live.toyKem, fun _ _ _ _ => 0, 1, 2 ^ 24, 2 ^ 92, 2 ^ 68, 2 ^ 64⟩
def junk (G : Setting) (s : G.W.identity.Sig) : Forgery G := ⟨⟨0, ⟨0, 0, fun _ => (0, [], none), fun _ => 0⟩, fun _ => (([], 0), s)⟩, [], [], [], []⟩
def still {G : Setting} {T : Signer G} (f : Forgery G) : Foe T := ⟨{ X := Unit, V := Unit, W := Unit, K := 1 }, fun _ => 1, fun _ => .ret f⟩
theorem unit_mass : Quantum.mass (S := { X := Unit, V := Unit, W := Unit, K := 1 }) (fun _ => 1) = 1 := by
  simp only [Quantum.mass, norm_one, one_pow, sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast (by decide)
theorem keeps {G : Setting} {T : Signer G} (f : Forgery G) : Keeps (still (T := T) f) (2 ^ 120) (2 ^ 30) (2 ^ 90) (2 ^ 93) :=
  ⟨by norm_num [Inside], ⟨unit_mass, fun _ => trivial⟩, fun _ => trivial⟩
end Idle
open Rime.Mldsa87.Bound.Idle in
theorem idle_of (op : Box.Wit.Openers) : Idle := by
  obtain ⟨e, he, t2, n3⟩ : ∃ e ∈ Num.table, e.row.t = 2 ∧ e.row.n = 3 := by decide +kernel
  obtain ⟨n, x, ok, -, -, -, -, -, sh, f1, f2, f3⟩ := chosen_of op e he 0 (1 / 2 ^ 382) 10 (by positivity) le_rfl
  obtain ⟨C, h, hc, hh⟩ : ∃ (C : Finset (Fin e.row.n)) (h : Fin e.row.n), #C = 1 ∧ h ∉ C := by
    rw [n3]; exact ⟨{1}, 0, rfl, by decide⟩
  let C' : PieceSet (setting e.row (world _ C h)) := ⟨C, by show #C = e.row.t - 1; rw [hc, t2]⟩
  obtain ⟨ld, l⟩ := lead_some C' ⟨h, hh⟩
  exact ⟨e, he, t2, n3, world _ C h, C', ld, n, x.O, x.w, still (junk _ (0, [], [])), hc,
    ⟨hh, subset_rfl, l, by show 2 ^ 24 ≤ _; norm_num, ⟨by show 1 ≤ 2 ^ 68; norm_num, le_rfl⟩,
      fun _ _ _ _ _ e => by cases e; exact decide_eq_true rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, Bound.Idle.keeps _,
    ⟨ok.2.2.2.1, sh, f1, f2, f3.trans_le (by positivity)⟩, if_pos (.inl (by show e.row.t < e.row.n; omega)), hard _ _ _ _⟩
end Rime.Mldsa87.Bound
