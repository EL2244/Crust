import Faest.QProof.IcmBase
import Faest.QProof.BBBV2
import Faest.Proof.IdealSpr
/-! A4: the target is fixed in advance and planted in one call. -/
namespace Faest.QI.Spr
open Prog hiding pure bind
open Ideal Ideal.Spr Ctx SimBad
variable {C : Ctx} {H : Fn C.P.M} {d : Nat}

/-- The restriction to `H₄`. -/
def h4 (H : Fn C.P.M) : D4 C → C.Ans := fun x => H (enc4 C x)

/-- `sprOracles` under a fixed oracle. -/
def hSpr (H : Fn C.P.M) : Handler C.SprSig Sig.empty (List (SprCall C))
  | .ro q, s => .pure (H q, s)
  | .new mu δ, s => (bits 128).bind fun p => (vec (bits C.P.lam) (C.revealed δ).length).bind fun v =>
      .pure ((p, v.toList), ⟨mu, δ, p, v.toList⟩ :: s)

def preimages (H : Fn C.P.M) (mu : C.Mu) (v : Block) : List Block :=
  (Enum.elems : List Block).filter fun p => (h4 H (p, mu)).setWidth 128 = v

/-- After `j` more calls, use preimage number `i` of `v` and the key `k` at node `α`. The final state says whether this succeeded. -/
def hPlant (H : Fn C.P.M) (α : Nat) (v : Block) (k : C.Key) (i : Nat) : Handler C.SprSig Sig.empty (Nat ⊕ Bool)
  | .ro q, s => .pure (H q, s)
  | .new mu δ, s => if s = .inl 0 then ((preimages H mu v)[i]?).elim (.pure ((0, []), .inr false)) fun p =>
      (vec (bits C.P.lam) (C.revealed δ).length).bind fun u =>
        .pure ((p, u.toList.set ((C.revealed δ).idxOf α) k), .inr (decide (α ∈ C.revealed δ)))
    else (bits 128).bind fun p => (vec (bits C.P.lam) (C.revealed δ).length).bind fun u =>
      .pure ((p, u.toList), s.map (· - 1) id)

theorem avg_set {α : Type} [Enum α] [Nonempty α] {n i : Nat} (hi : i < n) (g : List α → Rat) :
    avg (fun u : Vector α n => g u.toList) = avg fun k => avg fun u : Vector α n => g (u.toList.set i k) := by
  rw [avg_comm, ← avg_prod fun p : Vector α n × α => g (p.1.toList.set i p.2)]
  have := avg_inj (fun p : Vector α n × α => (p.1.set i p.2 hi, p.1[i])) (fun p q h => by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    refine Prod.ext (Vector.ext fun j hj => ?_) ?_
    · by_cases e : i = j
      · subst e; exact h2
      · have := congrArg (·[j]) h1
        simpa [Vector.getElem_set_ne, e] using this
    · simpa using congrArg (·[i]) h1) fun p => g p.1.toList
  simp only [Vector.toList_set] at this
  rw [this, avg_prod]; simp

theorem lsum_range_get {α : Type} (l : List α) {K : Nat} (h : l.length ≤ K) {g : α → Rat} :
    lsum l g = lsum (List.range K) fun i => (l[i]?).elim 0 g := by
  induction l generalizing K with
  | nil => simp [lsum, lsum_zero]
  | cons a l ih =>
    obtain ⟨K, rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by simp at h; omega⟩
    rw [H3.lsum_range_succ, lsum, ih (K := K) (by simpa using h)]
    simp

theorem avg_fibres {α : Type} [Enum α] [DecidableEq α] {K : Nat} (φ : α → α)
    (hl : ∀ v, ((Enum.elems : List α).filter fun p => φ p = v).length ≤ K) (g : α → α → Rat) :
    avg (fun p => g p (φ p)) = avg fun v => lsum (List.range K) fun i =>
      (((Enum.elems : List α).filter fun p => φ p = v)[i]?).elim 0 fun p => g p v := by
  rw [avg_congr fun v => (lsum_range_get _ (hl v)).symm]
  simp only [lsum_filter, avg]
  rw [lsum_comm]
  congr 1
  refine lsum_congr fun p _ => ?_
  rw [lsum_congr (g := fun v => g p (φ p) * ind (v = φ p)) fun v _ => by
    by_cases e : φ p = v
    · subst e; simp [ind_true]
    · rw [ind_false fun q => e q.symm]; simp [e]]
  rw [lsum_mul_left, lsum_ind_eq_of_nodup Enum.nodup, ind_true (Enum.complete _), Rat.mul_one]

theorem avg_preimages {K : Nat} (hH : ¬FatK K (h4 H)) (mu : C.Mu) (g : Block → Block → Rat) :
    avg (fun p => g p ((h4 H (p, mu)).setWidth 128)) =
      avg fun v => lsum (List.range K) fun i => ((preimages H mu v)[i]?).elim 0 fun p => g p v :=
  avg_fibres (fun p => (h4 H (p, mu)).setWidth 128) (fun v => Nat.le_of_not_lt fun e => hH ⟨mu, v, by
    rw [List.countP_eq_length_filter]; exact e⟩) g

attribute [local irreducible] avg Prog.bits Prog.vec preimages

def hU (H : Fn C.P.M) : Handler C.SprSig Sig.empty Unit
  | .ro q, s => .pure (H q, s)
  | .new _ δ, s => (bits 128).bind fun p => (vec (bits C.P.lam) (C.revealed δ).length).bind fun u =>
      .pure ((p, u.toList), s)

theorem hPlant_done (α v k i mu δ b) : hPlant H α v k i (.new mu δ) (.inr b) = (bits 128).bind fun p =>
    (vec (bits C.P.lam) (C.revealed δ).length).bind fun u => .pure ((p, u.toList), .inr b) := by
  rw [hPlant, ite_eq_right (by simp)]; rfl
theorem hPlant_succ (α v k i mu δ j) : hPlant H α v k i (.new mu δ) (.inl (j + 1)) = (bits 128).bind fun p =>
    (vec (bits C.P.lam) (C.revealed δ).length).bind fun u => .pure ((p, u.toList), .inl j) := by
  rw [hPlant, ite_eq_right (by simp)]; rfl
theorem hPlant_zero (α v k i mu δ) : hPlant H α v k i (.new mu δ) (.inl 0) =
    ((preimages H mu v)[i]?).elim (.pure ((0, []), .inr false)) fun p =>
      (vec (bits C.P.lam) (C.revealed δ).length).bind fun u =>
        .pure ((p, u.toList.set ((C.revealed δ).idxOf α) k), .inr (decide (α ∈ C.revealed δ))) := by
  rw [hPlant, ite_eq_left rfl]

variable (E : C.Ciph)

noncomputable def U (H : Fn C.P.M) (B : C.QAdv C.SprSig d (Out C)) (ψ : QState d) (g : Out C → Rat) : Rat :=
  runC H (hU H) (ans E) (ans E) B () ψ fun o _ χ => g o * qnorm χ

theorem plant_done (α v k i) (b : Bool) (g : Out C → Rat) (B : C.QAdv C.SprSig d (Out C)) (ψ : QState d) :
    runC H (hPlant H α v k i) (ans E) (ans E) B (.inr b) ψ
      (fun o s χ => ind (s = .inr true) * g o * qnorm χ) = ind (b = true) * U E H B ψ g := by
  unfold U
  induction B generalizing ψ with
  | pure a => simp only [runC, Sum.inr.injEq, Rat.mul_assoc]
  | unif n k ih => simp only [runC, ih, avg_mul_left]
  | query q k ih =>
    rcases q with (q | ⟨mu, δ⟩) | c | u
    · simp only [runC, hPlant, hU, expect_pure, ih]
    · simp only [runC, hPlant_done, hU, expect_bind, expect_pure, ih, expect_mul_left]
    · simp only [runC, ih]
    · simp only [runC, ih]
  | gate U h k ih => simp only [runC, ih]
  | measure b k ih => simp only [runC, ih, Rat.mul_add]
  | qquery x put h k ih => simp only [runC, ih]

variable {E}

theorem U_mul (c : Rat) (g : Out C → Rat) (B : C.QAdv C.SprSig d (Out C)) (ψ) :
    U E H B ψ (fun o => c * g o) = c * U E H B ψ g := by
  unfold U; rw [← runC_mul_left]; simp only [Rat.mul_assoc]

/-- The sum over all ways to plant. -/
noncomputable def PL (H : Fn C.P.M) (E : C.Ciph) (K : Nat) (pr : Nat × Nat × Nat) (f : Tgt C → Out C → Rat)
    (B : C.QAdv C.SprSig d (Out C)) (ψ : QState d) (j : Nat) : Rat :=
  avg fun v => avg fun k => lsum (List.range K) fun i =>
    runC H (hPlant H pr.1 v k i) (ans E) (ans E) B (.inl j) ψ fun o s χ =>
      ind (s = .inr true) * f ⟨v, k, pr.1, pr.2⟩ o * qnorm χ

variable {K : Nat} {pr : Nat × Nat × Nat} {f : Tgt C → Out C → Rat}

theorem PL_nonneg (hf : ∀ x o, 0 ≤ f x o) (B : C.QAdv C.SprSig d (Out C)) (ψ j) : 0 ≤ PL H E K pr f B ψ j :=
  avg_nonneg fun _ => avg_nonneg fun _ => lsum_nonneg fun _ _ => runC_nonneg
    (fun _ _ χ => Rat.mul_nonneg (Rat.mul_nonneg (ind_nonneg _) (hf _ _)) (H3.qn_nonneg χ)) ..

theorem PL_succ (mu δ) (k : Block × List C.Key → C.QAdv C.SprSig d (Out C)) (ψ j) :
    PL H E K pr f (.query (.ask (.new mu δ)) k) ψ (j + 1) =
      avg fun p => avg fun u : Vector C.Key (C.revealed δ).length => PL H E K pr f (k (p, u.toList)) ψ j := by
  simp only [PL, runC, hPlant_succ, expect_bind, expect_pure, expect_bits, (isUnif_bits _).vec _ _, ← avg_lsum]
  rw [avg_congr fun _ => avg_comm _, avg_comm]
  refine avg_congr fun p => ?_
  rw [avg_congr fun _ => avg_comm _, avg_comm]

theorem PL_zero (hH : ¬FatK K (h4 H)) (hf : ∀ x o, 0 ≤ f x o) (mu δ)
    (k : Block × List C.Key → C.QAdv C.SprSig d (Out C)) (ψ) :
    (avg fun p => avg fun u : Vector C.Key (C.revealed δ).length => U E H (k (p, u.toList)) ψ fun o =>
      ind (pr.1 ∈ C.revealed δ) * f (tgt (h4 H) ⟨mu, δ, p, u.toList⟩ pr) o) ≤
    PL H E K pr f (.query (.ask (.new mu δ)) k) ψ 0 := by
  by_cases e : pr.1 ∈ C.revealed δ
  · have hi := List.idxOf_lt_length_of_mem e
    simp only [ind_true e, Rat.one_mul, tgt]
    rw [avg_preimages hH mu fun p v => avg fun u : Vector C.Key (C.revealed δ).length => U E H (k (p, u.toList)) ψ
      fun o => f ⟨v, u.toList.getD ((C.revealed δ).idxOf pr.1) 0, pr.1, pr.2⟩ o]
    refine avg_mono fun v => ?_
    rw [avg_lsum]
    refine lsum_mono fun i _ => ?_
    simp only [runC, hPlant_zero]
    generalize (preimages H mu v)[i]? = o
    cases o with
    | none => simp only [Option.elim, expect_pure, plant_done, ind_false Bool.false_ne_true, Rat.zero_mul, avg_zero, Rat.le_refl]
    | some p =>
      simp only [Option.elim, expect_bind, expect_pure, (isUnif_bits _).vec _ _, plant_done, e, decide_true, ind_true,
        Rat.one_mul]
      rw [avg_set hi fun l => U E H (k (p, l)) ψ fun o => f ⟨v, l.getD ((C.revealed δ).idxOf pr.1) 0, pr.1, pr.2⟩ o]
      refine avg_mono fun a => avg_mono fun u => ?_
      rw [show (u.toList.set ((C.revealed δ).idxOf pr.1) a).getD ((C.revealed δ).idxOf pr.1) 0 = a by simp [hi]]
      exact Rat.le_refl
  · simp only [U_mul]
    simp only [ind_false e, Rat.zero_mul, avg_zero]
    exact PL_nonneg hf ..

theorem plant_gen (hH : ¬FatK K (h4 H)) (hf : ∀ x o, 0 ≤ f x o) (B : C.QAdv C.SprSig d (Out C)) :
    ∀ n, B.Asks C.isSprNew n → ∀ l ψ, runC H (hSpr H) (ans E) (ans E) B l ψ (fun o l χ =>
      lsum l (fun s => ind (pr.1 ∈ C.revealed s.δ) * f (tgt (h4 H) s pr) o) * qnorm χ) ≤
    lsum l (fun s => U E H B ψ fun o => ind (pr.1 ∈ C.revealed s.δ) * f (tgt (h4 H) s pr) o) +
      lsum (List.range n) (PL H E K pr f B ψ) := by
  induction B with
  | pure a =>
    intro n _ l ψ
    have := lsum_nonneg (l := List.range n) fun j _ => PL_nonneg (H := H) (E := E) (K := K) (pr := pr) hf (.pure a) ψ j
    simp only [runC, U, lsum_mul_right]
    grind
  | unif m k ih =>
    intro n h l ψ
    have e : PL H E K pr f (.unif m k) ψ = fun j => avg fun i => PL H E K pr f (k i) ψ j := by
      funext j
      simp only [PL, runC, ← avg_lsum]
      rw [avg_congr fun _ => avg_comm _, avg_comm]
    simp only [runC, U, e, ← avg_lsum, ← avg_add]
    exact avg_mono fun i => ih i n (h i) l ψ
  | query q k ih =>
    intro n h l ψ
    rcases q with (q | ⟨mu, δ⟩) | c | u
    · exact ih (H q) n (h _) l ψ
    · obtain ⟨h1, h2⟩ := h
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      have h0 := PL_zero (E := E) (pr := pr) hH hf mu δ k ψ
      rw [H3.lsum_range_succ, lsum_congr fun j _ => PL_succ mu δ k ψ j]
      simp only [runC, hSpr, expect_bind, expect_pure, expect_bits, (isUnif_bits _).vec _ _]
      refine Rat.le_trans (avg_mono fun p => avg_mono fun u => ih (p, u.toList) n (h2 _) _ ψ) ?_
      have e (g) : U E H (.query (.ask (.new mu δ)) k) ψ g =
          avg fun p => avg fun u : Vector C.Key (C.revealed δ).length => U E H (k (p, u.toList)) ψ g := by
        simp only [U, runC, hU, expect_bind, expect_pure, expect_bits, (isUnif_bits _).vec _ _]
      simp only [lsum, e, avg_add, avg_lsum]
      grind
    · exact ih _ n (h _) l ψ
    · exact ih () n (h _) l _
  | gate U hU k ih => intro n h l ψ; exact ih n h l _
  | measure b k ih =>
    intro n h l ψ
    have e : PL H E K pr f (.measure b k) ψ =
        fun j => PL H E K pr f (k true) (cut b true ψ) j + PL H E K pr f (k false) (cut b false ψ) j := by
      funext j; simp only [PL, runC, lsum_add, avg_add]
    have h1 := ih true n (h _) l (cut b true ψ)
    have h2 := ih false n (h _) l (cut b false ψ)
    simp only [runC, U, e, lsum_add] at *
    grind
  | qquery x put hk k ih =>
    intro n h l ψ
    exact ih n (by simpa [QProg.Asks, QProg.AtMost] using h) l _

theorem plant_le (hH : ¬FatK K (h4 H)) (pr : Nat × Nat × Nat) {f : Tgt C → Out C → Rat} (hf : ∀ x o, 0 ≤ f x o)
    (E : C.Ciph) {B : C.QAdv C.SprSig d (Out C)} {qs : Nat} (hq : B.Asks C.isSprNew qs) (ψ : QState d) :
    runC H (hSpr H) (ans E) (ans E) B [] ψ (fun o l χ =>
      lsum l (fun s => ind (pr.1 ∈ C.revealed s.δ) * f (tgt (h4 H) s pr) o) * qnorm χ) ≤
    lsum (List.range qs) fun j => avg fun v => avg fun k => lsum (List.range K) fun i =>
      runC H (hPlant H pr.1 v k i) (ans E) (ans E) B (.inl j) ψ fun o s χ =>
        ind (s = .inr true) * f ⟨v, k, pr.1, pr.2⟩ o * qnorm χ := by
  have := plant_gen (E := E) (pr := pr) hH hf B qs hq [] ψ
  rwa [lsum, Rat.zero_add] at this

end Faest.QI.Spr
