import Potluck.Tight.SandwichForms
/-! The invariant that links a test to the first hit, and the steps that keep it. -/
namespace Faest.Tight.Sandwich
open Prog hiding pure bind
open Quantum
variable {C : Ctx} {d : Nat} {α : Type}

/-- The forger's last hash, `T₀` and `T₁`. -/
abbrev Tabs (C : Ctx) := Fn C.P.M × Fn C.P.M × Fn C.P.M
/-- The probability of acceptance, from the states of the two branches of the qubit. -/
abbrev Acc (C : Ctx) (d : Nat) := Tabs C → QState d → QState d → Rat

section
variable (n : Nat) (H0 : Fn C.P.M) (od : Bool)

noncomputable def E3 (f : Tabs C → Rat) : Rat :=
  Es (pts23 n) (fun M => Es (pts23 n) (fun X => Es (pts23 n) (fun Y => f (M, X, Y)) H0) H0) H0

/-- The oracle in branch `e` while the sessions `P` are not finished. -/
def tab (P : List (Card C)) (e : Bool) (t : Tabs C) : Fn C.P.M := fun q =>
  if q ∈ pts23 n then
    if P.any (·.has od q) then (if e then t.2.2 q else t.2.1 q) else if P.any (·.has (!od) q) then t.2.1 q else t.1 q
  else H0 q

/-- The inner product of the final states of the two branches. -/
def overlap (R : Acc C d) (t : Tabs C) (u v : QState d) : Rat := 1 / 2 * (qnorm u + qnorm v) + -625 / 288 * R t u v

noncomputable def form (P : List (Card C)) (R : Acc C d) (ψ χ : PState C.P.M d) : Rat :=
  E3 n H0 fun t => overlap R t (ψ (tab n H0 od P false t)) (χ (tab n H0 od P true t))

def Off (P : List (Card C)) (q : Query) : Prop := ∀ c ∈ P, c.both q = false

structure Inv (P : List (Card C)) (R : Acc C d) (A B : PState C.P.M d → Rat) : Prop where
  left : ∀ t a u u' v, overlap R t (comb a u u') v = a * overlap R t u v + overlap R t u' v
  right : ∀ t a u v v', overlap R t u (comb a v v') = a * overlap R t u v + overlap R t u v'
  free : ∀ b : Query → Bool, (∀ q, b q = true → Off P q) → ∀ (t : Tabs C) X Y, R (t.1, mix n b X t.2.1, mix n b Y t.2.2) = R t
  pos : ∀ ψ, 0 ≤ form n H0 od P R ψ ψ
  le : ∀ ψ, form n H0 od P R ψ ψ ≤ pnorm n H0 ψ
  lower : ∀ ψ, A ψ + form n H0 od P R ψ ψ ≤ pnorm n H0 ψ
  upper : ∀ ψ, pnorm n H0 ψ ≤ B ψ + form n H0 od P R ψ ψ

theorem E3_resample (b) (f : Tabs C → Rat) : E3 n H0 f =
    Es (pts23 n) (fun X => Es (pts23 n) (fun Y => E3 n H0 fun t => f (t.1, mix n b X t.2.1, mix n b Y t.2.2)) H0) H0 := by
  unfold E3
  refine (Es_congr fun M => resample n b _ H0).trans ((Es_swap ..).trans (Es_congr fun X => ?_))
  refine Eq.trans (Es_congr fun M => ?_) (Es_swap ..)
  exact (Es_congr fun T => resample n b _ H0).trans (Es_swap ..)
end

variable {n : Nat} {H0 : Fn C.P.M} {od : Bool} {P : List (Card C)}

theorem both_eq (c : Card C) (od q) : c.both q = (c.has od q || c.has (!od) q) := by
  cases od
  · rfl
  · exact Bool.or_comm _ _

theorem Off.any {q} (h : Off P q) (b) : P.any (·.has b q) = false :=
  List.any_eq_false.2 fun c hc e => by have := h c hc; simp [both_eq c b, e] at this

theorem tab_off {q} (h : Off P q) (e t) : tab n H0 od P e t q = tab n H0 od [] false t q := by simp [tab, h.any]

theorem tab_free {b : Query → Bool} (h : ∀ q, b q = true → Off P q) (e) (t : Tabs C) (X Y) :
    tab n H0 od P e (t.1, mix n b X t.2.1, mix n b Y t.2.2) = tab n H0 od P e t := funext fun q => by
  by_cases k : b q = true
  · simp [tab, (h q k).any]
  · simp [tab, mix, k]

theorem Inv.zero {R : Acc C d} {A B} (h : Inv n H0 od P R A B) (t) : R t (fun _ => 0) (fun _ => 0) = 0 := by
  have := h.left t 1 (fun _ => 0) (fun _ => 0) fun _ => 0
  unfold comb at this
  simp only [Rat.mul_zero, Rat.add_zero, overlap, qnorm_zero] at this; grind

theorem inv_nil : Inv n H0 od [] (fun _ (u v : QState d) => 144 / 625 * dist2 u v) (fun _ => 0) fun _ => 0 := by
  have e : ∀ (t : Tabs C) (u v : QState d), overlap (fun _ u v => 144 / 625 * dist2 u v) t u v = ip u v := fun t u v => by
    simp only [overlap, dist2, qnorm_eq, ip, ← lsum_mul_left, ← lsum_add, qsub]; exact lsum_congr fun _ _ => by grind
  have f : ∀ ψ, form n H0 od [] (fun _ (u v : QState d) => 144 / 625 * dist2 u v) ψ ψ = pnorm n H0 ψ := fun ψ =>
    Es_congr_on fun M s => by
      have : ∀ e X Y, tab n H0 od [] e (M, X, Y) = M := fun e X Y => funext fun q => by
        by_cases k : q ∈ pts23 n <;> simp [tab, k, s q]
      simp only [this, e, ip_self, Es_const]
  constructor <;> intros <;> simp only [e, f, ip_left, ip_right, pnorm_pos, Rat.zero_add, Rat.le_refl]

theorem Inv.visit {R : Acc C d} {A B} (h : Inv n H0 od P R A B) {c : Card C} {P'} (hP : ∀ x, x ∈ P' ↔ x ∈ c :: P)
    (off : ∀ q, c.both q = true → Off P q) :
    Inv n H0 od P' R (inspect C n H0 (·.has od) c A) (inspect C n H0 Card.both c B) := by
  have any : ∀ p : Card C → Bool, P'.any p = (c :: P).any p := fun p => by
    rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, hP]
  have bi : Bi (form n H0 od P R) := by
    constructor <;> intro _ _ _ _ <;> simp only [form, E3, h.left, h.right, Es_add, Es_mul_left]
  have tb : ∀ e (t : Tabs C) X Y, tab n H0 od P' e (t.1, mix n c.both X t.2.1, mix n c.both Y t.2.2) =
      mix n c.both (if e then mix n (c.has od) Y X else X) (tab n H0 od P e t) := fun e t X Y => funext fun q => by
    have o := fun k => (off q k).any od
    rw [both_eq c od] at o
    cases e <;> simp only [tab, mix, any, List.any_cons, both_eq c od, Bool.false_eq_true, ite_false, ite_true] <;>
      generalize P.any (·.has od q) = x at o ⊢ <;> generalize P.any (·.has (!od) q) = y <;> clear any off hP <;> grind
  have key := fun ψ => retire bi h.pos h.le (k := c.has od) (b := c.both) (fun q e => by simp [both_eq c od, e]) ψ
    (S := form n H0 od P' R ψ ψ) (by
      rw [form, E3_resample n H0 c.both]
      simp only [tb, form, overlap, h.free _ off, pin, Bool.false_eq_true, ite_false, ite_true])
  refine ⟨h.left, h.right, fun b hb => h.free b fun q k x hx => hb q k x ((hP x).2 (.tail _ hx)), ?_, ?_, ?_, ?_⟩ <;> intro ψ <;>
    (have := key ψ; have := h.pos (miss n c.both ψ); have := h.le (miss n c.both ψ); have := h.lower (miss n c.both ψ)
     have := h.upper (miss n c.both ψ); have := miss_le n H0 (c.has od) ψ; clear key tb any off hP; grind [inspect])

/-- One step of the forger: branch `i` applies `Φ i`, which may read the oracle. -/
theorem inv_step {ι : Type} (l : List ι) {c : Rat} (hc : 0 ≤ c) (Φ : ι → Fn C.P.M → QState d → QState d)
    {R' : ι → Acc C d} {A' B' : ι → PState C.P.M d → Rat} (h : ∀ i, Inv n H0 od P (R' i) (A' i) (B' i)) {R : Acc C d} {A B}
    (lin : ∀ i H a u v, Φ i H (comb a u v) = comb a (Φ i H u) (Φ i H v))
    (len : ∀ H u, qnorm u = c * lsum l fun i => qnorm (Φ i H u))
    (hR : ∀ t u v, R t u v = c * lsum l fun i => R' i t (Φ i (tab n H0 od P false t) u) (Φ i (tab n H0 od P true t) v))
    (hA : ∀ ψ, A ψ = c * lsum l fun i => A' i fun H => Φ i H (ψ H))
    (hB : ∀ ψ, B ψ = c * lsum l fun i => B' i fun H => Φ i H (ψ H)) : Inv n H0 od P R A B := by
  have o : ∀ t u v, overlap R t u v =
      c * lsum l fun i => overlap (R' i) t (Φ i (tab n H0 od P false t) u) (Φ i (tab n H0 od P true t) v) := fun t u v => by
    rw [overlap, len (tab n H0 od P false t) u, len (tab n H0 od P true t) v, hR]
    simp only [overlap, lsum_add, lsum_mul_left]; clear h lin len hR hA hB; grind
  have f : ∀ ψ, form n H0 od P R ψ ψ = c * lsum l fun i => form n H0 od P (R' i) (fun H => Φ i H (ψ H)) fun H => Φ i H (ψ H) :=
    fun ψ => by simp only [form, E3, o, Es_mul_left, Es_lsum]
  have p : ∀ ψ : PState C.P.M d, pnorm n H0 ψ = c * lsum l fun i => pnorm n H0 fun H => Φ i H (ψ H) := fun ψ => by
    rw [pnorm, Es_congr fun H => len H (ψ H), Es_mul_left, Es_lsum]; rfl
  have ar : ∀ a x y : Rat, c * (a * x + y) = a * (c * x) + c * y := fun a x y => by
    rw [Rat.mul_add, ← Rat.mul_assoc, Rat.mul_comm c a, Rat.mul_assoc]
  refine ⟨?_, ?_, fun b hb t X Y => ?_, fun ψ => ?_, fun ψ => ?_, fun ψ => ?_, fun ψ => ?_⟩
  · intros; simp only [o, lin, (h _).left, lsum_add, lsum_mul_left, ar]
  · intros; simp only [o, lin, (h _).right, lsum_add, lsum_mul_left, ar]
  · funext u v; simp only [hR, tab_free hb, (h _).free b hb]
  · rw [f]; exact Rat.mul_nonneg hc (lsum_nonneg fun i _ => (h i).pos _)
  · rw [f, p ψ]; exact Rat.mul_le_mul_of_nonneg_left (lsum_mono fun i _ => (h i).le _) hc
  · rw [f, p ψ, hA, ← Rat.mul_add, ← lsum_add]; exact Rat.mul_le_mul_of_nonneg_left (lsum_mono fun i _ => (h i).lower _) hc
  · rw [f, p ψ, hB, ← Rat.mul_add, ← lsum_add]; exact Rat.mul_le_mul_of_nonneg_left (lsum_mono fun i _ => (h i).upper _) hc

theorem Inv.congr {R R' : Acc C d} {A B} (h : Inv n H0 od P R' A B) (e : ∀ t u v, R t u v = R' t u v) : Inv n H0 od P R A B := by
  rwa [show R = R' from funext fun t => funext fun u => funext (e t u)]

theorem inv_avg {k : Nat} {R : Fin (k + 1) → Acc C d} {A B : Fin (k + 1) → PState C.P.M d → Rat}
    (h : ∀ i, Inv n H0 od P (R i) (A i) (B i)) :
    Inv n H0 od P (fun t u v => avg fun i => R i t u v) (fun ψ => avg fun i => A i ψ) fun ψ => avg fun i => B i ψ := by
  have e : ∀ f : Fin (k + 1) → Rat, avg f = (Faest.card (Fin (k + 1)) : Rat)⁻¹ * lsum Enum.elems f := fun f => by
    rw [avg, Rat.div_def, Rat.mul_comm]
  exact inv_step Enum.elems (Rat.le_of_lt (Rat.inv_pos.2 card_pos')) (fun _ _ u => u) h (fun _ _ _ _ _ => rfl)
    (fun _ u => (avg_const _).symm.trans (e _)) (fun _ _ _ => e _) (fun _ => e _) fun _ => e _

theorem sum_one (y : C.Ans) (x : Rat) : lsum Enum.elems (fun z => if y = z then x else 0) = x := by
  have := lsum_ite_eq (L := Enum.elems) Enum.nodup y fun _ => x
  rw [ite_eq_left (Enum.complete y)] at this
  exact (lsum_congr fun z _ => by grind).trans this

/-- A classical query. -/
theorem inv_read (q : Query) {R : C.Ans → Acc C d} {A B : C.Ans → PState C.P.M d → Rat} (h : ∀ y, Inv n H0 od P (R y) (A y) (B y)) :
    Inv n H0 od P (fun t u v => if tab n H0 od P false t q = tab n H0 od P true t q then R (tab n H0 od P false t q) t u v
        else R (tab n H0 od P true t q) t (fun _ => 0) v + R (tab n H0 od P false t q) t u fun _ => 0)
      (fun ψ => lsum Enum.elems fun y => A y (keep q y ψ)) fun ψ => lsum Enum.elems fun y => B y (keep q y ψ) := by
  refine inv_step Enum.elems (c := 1) (by decide) (fun y H u w => if H q = y then u w else 0) h (fun y H a u v => ?_) (fun H u => ?_)
    (fun t u v => ?_) (fun _ => (Rat.one_mul _).symm) fun _ => (Rat.one_mul _).symm
  · funext w; simp only [comb]; split <;> simp [Rat.add_zero]
  · rw [Rat.one_mul]
    refine (sum_one (H q) _).symm.trans (lsum_congr fun y _ => ?_)
    split <;> simp only [qnorm_zero]
  · rw [Rat.one_mul]
    generalize tab n H0 od P false t q = y0; generalize tab n H0 od P true t q = y1
    by_cases e : y0 = y1
    · subst e; rw [ite_eq_left rfl]
      refine (sum_one y0 _).symm.trans (lsum_congr fun y _ => ?_)
      by_cases k : y0 = y <;> simp only [k, ite_true, ite_false, (h _).zero]
    · rw [ite_eq_right e, ← sum_one y1 (R y1 _ _ _), ← sum_one y0 (R y0 _ _ _), ← lsum_add]
      refine lsum_congr fun y _ => ?_
      by_cases k : y0 = y <;> by_cases k' : y1 = y <;> simp only [k, k', ite_true, ite_false, (h _).zero, Rat.add_zero, Rat.zero_add]
      exact absurd (k.trans k'.symm) e

/-- A classical program that stays off the diverted blocks. -/
theorem inv_prog {p : Prog C.O α} (hp : p.AtMost (fun q : Query => P.any (·.both q)) 0) {R : α → Acc C d} {A B : α → PState C.P.M d → Rat}
    (h : All (fun r => Inv n H0 od P (R r) (A r) (B r)) p) :
    Inv n H0 od P (fun t u v => p.ev (tab n H0 od [] false t) fun r => R r t u v) (fun ψ => pev p ψ A) fun ψ => pev p ψ B := by
  induction p with
  | pure a => exact h
  | unif k f ih => exact inv_avg fun i => ih i (hp i) (h i)
  | query q f ih =>
    obtain ⟨a, b⟩ := Prog.atMost_query.1 hp
    have hq : ¬ P.any (·.both q) = true := fun h => by have := a h; omega
    have o : Off P q := by simpa [Off] using hq
    refine (inv_read q fun y => ih y ((b y).mono (by simp)) (h y)).congr fun t u v => ?_
    rw [tab_off o, tab_off o, ite_eq_left rfl]; rfl

end Faest.Tight.Sandwich
