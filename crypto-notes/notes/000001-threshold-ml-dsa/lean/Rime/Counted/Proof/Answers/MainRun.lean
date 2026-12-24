import Rime.Counted.Proof.Answers.Main
import Rime.Counted.Proof.Answers.Prog
import Rime.Counted.Proof.Library.AnsListCount
import Rime.Counted.Proof.Library.AnsListKey
open Common Cost Cost.Circuit
noncomputable section
set_option linter.unusedVariables false
namespace Rime.Counted.Answers
open Cost.Val Shared.Games Shared.GamesRime Cost.Flat
variable {Q : Type} {R : Q → Type} (M : Ms) (σ : ℕ → ℕ)

def hiV (x k : ℕ) : ℕ := x / 2 ^ k * 2 ^ k
def keyV : Val := pair (num (σ M.tag)) (pair (num (σ M.ka)) (pair (num (σ M.km)) (num (σ M.kb))))
def cellP (long : Val → Prog Q R ℕ) : Prog Q R ℕ := (long (keyV M σ)).bind fun c => pure (if σ M.fA = 0 then c else σ M.d + hiV c 512)
def restP (img : ℕ) (below cell : Prog Q R ℕ) : Prog Q R ℕ :=
  if σ M.fS ≠ 0 then pure (σ M.small) else if σ M.fK ≠ 0 then pure img else if σ M.fB ≠ 0 then below else if σ M.fC ≠ 0 then cell else pure 0
def altP (rest : Prog Q R ℕ) (cv : ℕ) : Prog Q R ℕ := if σ M.fM ≠ 0 ∧ cv % 2 ≠ 0 then pure (cv / 2) else rest
def lowV (x : ℕ) : List (ℕ × ℕ) → ℕ | [] => 0 | c :: l => if σ c.1 = 0 then lowV x l else x % 2 ^ c.2
def highV (x : ℕ) : List (ℕ × ℕ) → ℕ | [] => x | c :: l => if σ c.1 = 0 then highV x l else hiV x c.2
def mainP (alt : Prog Q R ℕ) (o : ℕ) : Prog Q R ℕ := alt.bind fun x => pure (lowV σ x M.cuts + highV σ o M.cuts)
variable {M σ} {E : Library} {J : Port Q R} {tail u T : Val} {D W l m τ τ' x k : ℕ} {Γ : ℕ → ℕ × ℕ} {img below cell rest reg cells alt : Code}
theorem to_var (h : l < D) : To E (stack σ tail D) (var D l) (num (σ l)) (2 * D + 1) := by
  have := to_down (E := E) (σ := σ) (tail := tail) (D - 1 - l) (l + 1)
  rw [show l + 1 + (D - 1 - l) = D by omega] at this
  exact (this.comp (.now (j := 1) rfl)).le (by omega)
theorem to_var' (h : l < D) : To E (pair (stack σ tail D) u) (var' D l) (num (σ l)) (2 * D + 3) := (to_fst.comp (to_var h)).le (by omega)
theorem hiV_le (x k : ℕ) : hiV x k ≤ x := Nat.div_mul_le_self ..
theorem to_hi (hx : x.size ≤ W) (hk : k < W) (hW : W < 2 ^ 30) : To E (pair u (num x)) (hi k) (num (hiV x k)) (2 * W + 130) := by
  have : k.size ≤ 30 := Nat.size_le.2 (by omega); have := shr_size (j := k) hx
  exact ((to_snd.shr (.lit k)).shl (.lit k)).le (by omega)
variable (o : M.Ok D Γ W) (hσ : ∀ i < D, (σ i).size ≤ (Γ i).1)
include o hσ
theorem ex_cell {long : Val → Prog Q R ℕ} (h : _root_.Cost.Ex E 0 J (pair (num 0) (keyV M σ)) (long (keyV M σ)) (numOf W) (.keep 3) τ) :
    _root_.Cost.Ex E 0 J (stack σ tail D) (cellP M σ long) (numOf (W + 1)) (cellC M D) (τ + 3 * W + 12 * D + 700) := by
  have lt := o.lt; have wd := o.wide; simp only [List.forall_mem_cons] at lt
  have key : To E (stack σ tail D) (keyC M D) (pair (num 0) (keyV M σ)) _ := (To.lit 0).pair ((to_var lt.2.2.2.2.2.2.2.2.1).pair
    ((to_var lt.2.2.2.2.2.2.2.2.2.1).pair ((to_var lt.2.2.2.2.2.2.2.2.2.2.1).pair (to_var lt.2.2.2.2.2.2.2.2.2.2.2.1))))
  refine (ex_behind (n := 3 * W + 4 * D + 660) (.now (j := 1) rfl) (ex_from key h) ?_).mono (fun _ _ => id) (by simp only [Nat.size_zero]; omega)
  rintro c _ ⟨rfl, hc⟩
  have f := to_var' (E := E) (σ := σ) (tail := tail) (u := num c) lt.2.2.2.2.2.1
  split_ifs with e
  · exact (ex_else (e ▸ f) (ex_of to_snd ⟨rfl, by omega⟩)).mono (fun _ _ => id) (by omega)
  · have s1 := (hσ _ lt.2.2.2.2.2.2.2.1).trans wd.2.1; have s2 := less_size (hiV_le c 512) hc
    exact (ex_if f e (ex_of ((to_var' lt.2.2.2.2.2.2.2.1).add (to_hi hc (by omega) wd.2.2.2.1)) ⟨rfl, (sum_size s1 s2).trans (by omega)⟩)).mono
      (fun _ _ => id) (by omega)
theorem ex_rest {i : ℕ} {p q : Prog Q R ℕ} (hI : σ M.fK ≠ 0 → To E (stack σ tail D) img (num i) m ∧ i.size ≤ W)
    (hB : σ M.fB ≠ 0 → _root_.Cost.Ex E 0 J (stack σ tail D) p (numOf W) below τ) (hC : σ M.fC ≠ 0 → _root_.Cost.Ex E 0 J (stack σ tail D) q (numOf (W + 1)) (cellC M D) τ) :
    _root_.Cost.Ex E 0 J (stack σ tail D) (restP M σ i p q) (numOf (W + 1)) (restC M D img below) (τ + m + 10 * D + 10) := by
  have lt := o.lt; have wd := o.wide; simp only [List.forall_mem_cons] at lt
  have f (l) (h : l < D) := to_var (E := E) (σ := σ) (tail := tail) h
  unfold restP; split_ifs with e1 e2 e3 e4
  · exact (ex_if (f _ lt.1) e1 (ex_of (f _ lt.2.1) ⟨rfl, by have := hσ _ lt.2.1; omega⟩)).mono (fun _ _ => id) (by omega)
  all_goals refine (ex_else (not_not.1 e1 ▸ f _ lt.1) (n := τ + m + 8 * D + 8) ?_).mono (fun _ _ => id) (by omega)
  · exact (ex_if (f _ lt.2.2.1) e2 (ex_of (hI e2).1 ⟨rfl, by have := (hI e2).2; omega⟩)).mono (fun _ _ => id) (by omega)
  all_goals refine (ex_else (not_not.1 e2 ▸ f _ lt.2.2.1) (n := τ + 4 * D + 6) ?_).mono (fun _ _ => id) (by omega)
  · exact (ex_if (f _ lt.2.2.2.1) e3 (hB e3)).mono (fun _ _ q => ⟨q.1, q.2.trans (by omega)⟩) (by omega)
  all_goals refine (ex_else (not_not.1 e3 ▸ f _ lt.2.2.2.1) (n := τ + 2 * D + 3) ?_).mono (fun _ _ => id) (by omega)
  · exact (ex_if (f _ lt.2.2.2.2.1) e4 (hC e4)).mono (fun _ _ => id) (by omega)
  · exact (ex_else (not_not.1 e4 ▸ f _ lt.2.2.2.2.1) (ex_of (To.lit 0) ⟨rfl, Nat.zero_le _⟩)).mono (fun _ _ => id) (by simp only [Nat.size_zero]; omega)
theorem ex_alt {r cv : ℕ} {p : Prog Q R ℕ} (hR : _root_.Cost.Ex E 0 J (stack σ tail D) p (numOf (W + 1)) rest τ) (h1 : To E (stack σ tail D) reg (num r) m) (hr : r.size ≤ 512)
    (h2 : To E (stack σ tail D) cells T m) (hT : σ M.fM ≠ 0 → ∃ i, T.get (pair (num (σ M.ci)) (num (σ M.cs))).path = num i ∧ i.size ≤ W + 2 ∧
      i % 2 = cv % 2 ∧ (i % 2 ≠ 0 → i = cv)) :
    _root_.Cost.Ex E 0 J (stack σ tail D) (altP M σ p cv) (numOf (W + 1)) (altC M D rest reg cells) (τ + 2 * W + 2 * m + 6 * D + 2800) := by
  have lt := o.lt; have wd := o.wide; simp only [List.forall_mem_cons] at lt
  have s1 := (hσ _ lt.2.2.2.2.2.2.2.2.2.2.2.2.1).trans wd.2.2.2.2.1; have s2 := (hσ _ lt.2.2.2.2.2.2.2.2.2.2.2.2.2.1).trans wd.2.2.2.2.2
  have b := Nat.mod_lt r (show 0 < 2 ^ 1 by decide)
  have s3 := shl_size (e := 1) s2 le_rfl; have s4 : (r % 2 ^ 1).size ≤ 1 := Nat.size_le.2 b; have s5 := sum_size s3 s4
  have key := (((to_var (E := E) (σ := σ) (tail := tail) lt.2.2.2.2.2.2.2.2.2.2.2.2.2.1).shl (.lit 1)).add (h1.low (.lit 1))).shr (.lit 1)
  rw [show (σ M.cs * 2 ^ 1 + r % 2 ^ 1) / 2 ^ 1 = σ M.cs by omega] at key
  have get := (To.now (j := 1) (c := .id) rfl).pair (h2.get ((to_var lt.2.2.2.2.2.2.2.2.2.2.2.2.1).pair key))
  refine (ex_from get (n := τ + 2 * W + 2 * D + 30) ?_).mono (fun _ _ => id) (by simp only [Val.size, Nat.size_one]; omega)
  have f := to_var' (E := E) (σ := σ) (tail := tail) (u := T.get (pair (num (σ M.ci)) (num (σ M.cs))).path) lt.2.2.2.2.2.2.1
  by_cases e : σ M.fM = 0
  · rw [altP, if_neg (by simp [e])]
    exact (ex_else ((e ▸ f).no (.lit 0)) (ex_from to_fst hR)).mono (fun _ _ => id) (by simp only [Nat.size_zero]; omega)
  · obtain ⟨i, e1, e2, e3, e4⟩ := hT e
    rw [e1] at f ⊢
    have t := f.yes (fun q => e (num.inj q)) ((to_snd (x := stack σ tail D) (y := num i)).low (.lit 1)) (f' := .num 0)
    rw [pow_one] at t
    rw [altP]; split_ifs with c
    · have := e4 (e3 ▸ c.2); subst this
      have := (to_snd (E := E) (x := stack σ tail D) (y := num i)).shr (.lit 1)
      exact (ex_if t c.2 (ex_of this ⟨rfl, (shr_size (j := 1) e2).trans (by omega)⟩)).mono (fun _ _ => id) (by simp only [Nat.size_one]; omega)
    · rw [e3, not_not.1 fun q => c ⟨e, q⟩] at t
      exact (ex_else t (ex_from to_fst hR)).mono (fun _ _ => id) (by simp only [Nat.size_one]; omega)
omit o hσ
theorem to_cuts (hW : W < 2 ^ 30) {y : ℕ} (hx : x.size ≤ W + 1) (hy : y.size ≤ W) : ∀ l : List (ℕ × ℕ), (∀ x ∈ l, x.1 < D ∧ (Γ x.1).1 ≤ 1 ∧ x.2 < W) →
    (To E (pair (stack σ tail D) (num x)) (lows D l) (num (lowV σ x l)) (l.length * (2 * D + 4) + W + 70) ∧ (lowV σ x l).size ≤ W) ∧
    To E (pair (stack σ tail D) (num y)) (highs D l) (num (highV σ y l)) (l.length * (2 * D + 4) + 2 * W + 130) ∧ (highV σ y l).size ≤ W
  | [], _ => ⟨⟨(To.lit 0).le (by simp), Nat.zero_le _⟩, to_snd.le (by omega), hy⟩
  | c :: l, h => by
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := List.forall_mem_cons.1 h
    obtain ⟨u, v⟩ := to_cuts hW hx hy l h4
    have : c.2.size ≤ 30 := Nat.size_le.2 (by omega)
    simp only [lowV, highV, List.length_cons, Nat.add_mul]; split_ifs with e
    · exact ⟨⟨((e ▸ to_var' (σ := σ) h1).no u.1).le (by omega), u.2⟩, ((e ▸ to_var' (σ := σ) h1).no v.1).le (by omega), v.2⟩
    · exact ⟨⟨((to_var' h1).yes (fun q => e (num.inj q)) (to_snd.low (.lit _))).le (by omega), (low_size hx).trans (by omega)⟩,
        ((to_var' h1).yes (fun q => e (num.inj q)) (to_hi hy h3 hW)).le (by omega), less_size (hiV_le ..) hy⟩
theorem ex_main (o : M.Ok D Γ W) {p : Prog Q R ℕ} {y : ℕ} (hy : y.size ≤ W) (hA : _root_.Cost.Ex E 0 J (stack σ tail D) p (numOf (W + 1)) alt τ) :
    _root_.Cost.Ex E 0 J (pair (stack σ tail D) (num y)) (mainP M σ p y) (fun a w => w = num a ∧ ∃ x, a = lowV σ x M.cuts + highV σ y M.cuts) (mainC M D alt) (τ + M.cuts.length * (4 * D + 8) + 5 * W + 220) := ⟨by
  have c (x : ℕ) (hx : x.size ≤ W + 1) := to_cuts (E := E) (σ := σ) (tail := tail) o.wide.2.2.2.1 hx hy _ o.cut
  have A := ex_from (to_fst (y := num y)) (ex_behind (k := fun x => pure (lowV σ x M.cuts)) (r' := fun z w => numOf W z w ∧ ∃ x, z = lowV σ x M.cuts) (.now (j := 1) (c := .id) rfl) hA
    fun x _ q => by rw [q.1]; exact ex_of (c x q.2).1.1 ⟨⟨rfl, (c x q.2).1.2⟩, x, rfl⟩)
  obtain ⟨j, hj, e⟩ := (c 0 (Nat.zero_le _)).2.1
  have : M.cuts.length * (4 * D + 8) = 2 * (M.cuts.length * (2 * D + 4)) := by ring
  have hs := (c 0 (Nat.zero_le _)).2.2
  have : mainP M σ p y = (p.bind fun x => pure (lowV σ x M.cuts)).bind fun z => .ret (z + highV σ y M.cuts) := by rw [bind_bind]; rfl
  rw [this, run, run]
  refine (congrArg _ (bind_bind ..)).mpr (A.out.bind ?_)
  rintro z ⟨_, n⟩ g ⟨⟨⟨rfl, q1⟩, x, q3⟩, q2⟩
  dsimp only; rw [e]
  exact .ret ⟨⟨rfl, x, by rw [q3]⟩, by change n + j + 1 + (z.size + (highV σ y M.cuts).size + 1) + 1 + (g + 0) ≤ _; dsimp only at q2; omega⟩⟩
end Rime.Counted.Answers
