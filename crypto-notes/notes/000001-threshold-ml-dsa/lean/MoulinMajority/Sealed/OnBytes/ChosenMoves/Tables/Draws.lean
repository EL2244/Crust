import MoulinMajority.Sealed.OnBytes.ChosenMoves.Tables.Par
import MoulinMajority.Sealed.OnBytes.Tables.Swaps
import Common.Ladder.Proof.Each
/-! # Equal keys are paid for -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup plain Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}
open MoulinMajority.Byte
set_option exponentiation.threshold 2100

/-! ## Two coordinates of a uniform table -/
theorem unif_two {ι D : Type} [Fintype ι] [Fintype D] [Nonempty D] [Fintype (ι → D)] [Fintype (D × D)] {i j : ι} (n : i ≠ j) :
    (unif (ι → D)).map (fun x => (x i, x j)) = unif (D × D) := by
  let e : (ι → D) ≃ (D × D) × ({k // k ≠ i ∧ k ≠ j} → D) :=
    { toFun x := ((x i, x j), fun k => x k)
      invFun y k := if a : k = i then y.1.1 else if b : k = j then y.1.2 else y.2 ⟨k, a, b⟩
      left_inv x := funext fun k => by dsimp only; split_ifs with a b; exacts [a ▸ rfl, b ▸ rfl, rfl]
      right_inv y := Prod.ext (Prod.ext (dif_pos rfl) ((dif_neg n.symm).trans (dif_pos rfl))) (funext fun k => (dif_neg k.2.1).trans (dif_neg k.2.2)) }
  rw [← Ladder.unif_fst (α := D × D) (β := {k // k ≠ i ∧ k ≠ j} → D), ← Ladder.unif_map_equiv e, PMF.map_comp]; rfl
theorem avg_ind (p : PMF β) (S : Set β) : avg p (fun b => if b ∈ S then 1 else 0) = p.toOuterMeasure S := by
  rw [PMF.toOuterMeasure_apply]; exact tsum_congr fun b => by by_cases c : b ∈ S <;> simp [c]
theorem avg_clash {ι D E : Type} [Fintype ι] [Fintype D] [Nonempty D] [Fintype (ι → D)] [Fintype (D × D)] (φ : D → E) :
    avg (unif (ι → D)) (fun x => if Injective (fun i => φ (x i)) then 0 else 1) ≤
      (Fintype.card ι ^ 2 : ℕ) * (unif (D × D)).toOuterMeasure {x | φ x.1 = φ x.2} := by
  let S : Set (D × D) := {x | φ x.1 = φ x.2}
  refine le_trans (avg_le_avg (F' := fun x => ∑ c ∈ (univ : Finset ι).offDiag, if (x c.1, x c.2) ∈ S then 1 else 0) fun x _ => ?_) ?_
  · split_ifs with c
    · exact zero_le
    · obtain ⟨a, b, e, n⟩ : ∃ a b, φ (x a) = φ (x b) ∧ a ≠ b := by simpa only [Injective, not_forall, exists_prop] using c
      exact le_trans (if_pos (show (x a, x b) ∈ S from e)).ge (single_le_sum (f := fun c : ι × ι => if (x c.1, x c.2) ∈ S then (1 : ℝ≥0∞) else 0)
        (fun _ _ => zero_le) (show (a, b) ∈ _ from mem_offDiag.2 ⟨mem_univ _, mem_univ _, n⟩))
  rw [Key.avg_sum]
  refine (sum_le_card_nsmul _ _ ((unif (D × D)).toOuterMeasure S) fun c m => le_of_eq ?_).trans ?_
  · rw [← unif_two (mem_offDiag.1 m).2.2, PMF.toOuterMeasure_map_apply, ← avg_ind]; rfl
  · rw [nsmul_eq_mul, offDiag_card, card_univ, sq]
    exact mul_le_mul_left (Nat.cast_le.2 (Nat.sub_le ..)) _

/-! ## The run -/
variable {K : MoulinMajority.Kem} {pk : Party G → Bytes} {w : Pinned G}
theorem plain_serve (z : Oracle G) (l : Tops) : serve w.1 z l = (keeping w.1 z l).via (asPlain w) := by
  have plain (z) : ((·, l) <$> oracle w.1 l.read z) = Prog.via (asPlain w) (.ask (.inr (.inl (z, l.read))) fun y => .ret (y, l)) := rfl
  rcases z with z | x
  · exact plain _
  cases x with
  | context parts ρ ρ' => rw [serve, keeping]; split_ifs; exacts [rfl, rfl]
  | cohort y ρ => rw [serve, keeping]; split_ifs; exacts [rfl, rfl]
  | _ => exact plain _
abbrev byteModel (K : MoulinMajority.Kem) (G : Setup) : Model (onBytes K G) := Model.static fun c => c.T - 1
theorem plain_answer (g : (z : Octet G) → Octet.Ans G z) (x) (c : Config (onBytes K G)) (h : ∀ i, (c.state i).1.2.pk = w.1) :
    fixed g ((byteModel K G).answer x c) = fixed g (answering K w call (fun z l => (keeping w.1 z l).via (asPlain w)) x c) := by
  cases x with
  | oracle z => rfl
  | corrupt i => rw [Model.answer, if_neg fun u => u.1]; rfl
  | ideal b j => rw [Model.answer, answering]; split_ifs <;> rfl
  | step i run x =>
    rw [Model.answer, answering]
    by_cases u : ¬ c.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ c.log.Started i run t)
    swap; · rw [if_neg u, if_neg fun v => u ⟨v.1, v.2.2⟩]
    rw [if_pos u, if_pos ⟨u.1, trivial, u.2⟩]
    refine (PMF.pure_bind ..).trans (congrArg (fixed g) ?_)
    show Prog.serve _ (onOracles _) _ >>= _ = _
    rw [serve_link, bind_map_left, h i, Common.via_self, LawfulMonad.bind_assoc]
    refine congrArg _ (funext fun o => ?_)
    rw [bind_map_left]
    simp only [← plain_serve]
    rfl
theorem leaves_answering {Z : Type} {V : Z → Type} (left right) (x) (c : Config (onBytes K G)) (h : ∀ i, (c.state i).1.2.pk = w.1) :
    Leaves (fun y => ∀ i, (y.2.state i).1.2.pk = w.1) (answering (R := V) K w left right x c) := by
  cases x with
  | oracle z => exact Rule.leaves_bind (Rule.leaves_true _) fun _ _ => h
  | corrupt i => exact h
  | ideal b j => exact h
  | step i run x =>
    rw [answering]; split_ifs
    swap; · exact h
    refine Rule.leaves_bind (Rule.leaves_true _) fun o _ => Rule.leaves_bind (leaves_first _ (acting_keeps i (c.state i).1 o) _) fun y v j => ?_
    by_cases q : j = i
    · subst q; simp only [stepped, update_self]; exact v.trans (h j)
    · simp only [stepped]; rw [@update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ q]; exact h j
variable (K) (win : Goal (layered (wire K G)) α)
/-- The verdict, and the run on bytes after the set-up y. -/
def verdict (a : α) (g : Config (onBytes K G)) : Octets G Prop :=
  (· ∨ RealKem.Twice K (wire K G) (asRead g) ∨ Split g) <$> (win a (RealKem.plain (asRead g))).via (oracle (fun _ => []) fun _ => [])
def plainRun (A : Threshold.Adversary (onBytes K G) α) (y : Dealt K G) : Octets G Prop :=
  (A (begun (onBytes K G) G.corrupt y).1).serve (byteModel K G).answer (begun (onBytes K G) G.corrupt y).2 >>= fun r => verdict K win r.1 r.2
theorem countable_octet : ∀ z, Countable (Octet.Ans G z) := fun z => by
  rcases z with z | f | x | x
  · cases z <;> infer_instance
  · cases f <;> infer_instance
  · cases x with
    | keyed _ u => cases u <;> infer_instance
    | _ => infer_instance
  · cases x <;> infer_instance
theorem plain_run (good : w.Good) (A) (y : Dealt K G) (h : ∀ i, (y.2.1 i).1.2.pk = w.1) :
    lazy (Octet.law G) (plainRun K win A y) (fun _ => none) True ≤
      lazy (Octet.law G) (parRun K win w call (fun z l => (keeping w.1 z l).via (asPlain w)) A y) (fun _ => none) True := by
  have := countable_octet (G := G)
  refine Common.Threshold.Witness.lazy_le_lazy _ _ _ _ fun g => le_of_eq (congrArg (fun p : PMF Prop => p True) ?_)
  rw [plainRun, parRun, fixed_bind, fixed_bind, serve_same (fun c => ∀ i, (c.state i).1.2.pk = w.1) (plain_answer g) (leaves_answering _ _) _ _ h]
  refine congrArg _ (funext fun r => congrArg (fixed g) ?_)
  rw [verdict, ending, Common.via_self]
  simp only [good, true_and]
theorem bind_le' {p : PMF β} {f f' : β → PMF Prop} {ε : ℝ≥0∞} (h : ∀ b, f b True ≤ f' b True + ε) : p.bind f True ≤ p.bind f' True + ε :=
  (bind_le h).trans_eq (by rw [avg_const])
theorem keys_clash : avg (unif (Party G → Dig)) (fun x => if Injective (RealKem.publicKeys K x) then 0 else 1) ≤
    (G.n ^ 2 : ℕ) * (unif (Dig × Dig)).toOuterMeasure {x | (K.gen x.1).1 = (K.gen x.2).1} := by
  have := avg_clash (ι := Party G) (D := Dig) fun d => (K.gen d).1
  rw [Fintype.card_fin] at this
  refine le_trans (avg_le_avg fun x _ => le_of_eq ?_) this
  congr
theorem keys_run (len : ∀ j, (pk j).length = 1568) (A) (y : Dealt K G) (h : ∀ i, (y.2.1 i).1.2.pk = pk) :
    lazy (Octet.law G) (plainRun K win A y) (fun _ => none) True ≤ ((unif (Low → Mask)).bind fun c => lazy (Octet.law G)
      (parRun K win (pk, c) call (fun z l => (keeping pk z l).via (asPlain (pk, c))) A y) fun _ => none) True + if Injective pk then 0 else 1 := by
  split_ifs with i
  swap; · exact (PMF.coe_le_one _ _).trans le_add_self
  rw [add_zero, ← PMF.bind_const (unif (Low → Mask)) (lazy (Octet.law G) (plainRun K win A y) fun _ => none)]
  exact (bind_le' (ε := 0) fun c => (plain_run K win (w := (pk, c)) ⟨len, i⟩ A _ h).trans le_self_add).trans_eq (add_zero _)
theorem draws : Draws := fun G K α win A even => by
  let start (u : Party G × Party G → Dig) (hedge x : Party G → Dig) : Dealt K G :=
    (([], ()), fun i => ((((fun j => u (pairOf i j), hedge i), {}), { seed := x i, pk := RealKem.publicKeys K x }), [], []), RealKem.publicKeys K x)
  have l : reach K win A = (lazy (Octet.law G) (.draw (unif (Party G × Party G → Dig)) fun u => .draw (unif (Party G → Dig)) fun hedge =>
      .draw (unif (Party G → Dig)) fun x => plainRun K win A (start u hedge x)) (fun _ => none) True).toReal := by
    rw [reach, Model.adv, Env.Pr, Env.law_random, game_play]; rfl
  have fa : (unif (Dig × Dig)).toOuterMeasure {x | (K.gen x.1).1 = (K.gen x.2).1} ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((PMF.toOuterMeasure_mono _ (Set.subset_univ _)).trans_eq ((PMF.toOuterMeasure_apply_eq_one_iff ..).2 (Set.subset_univ _)))
  have k := keys_clash (G := G) K
  rw [l, keptGame, chance_run, sameKey]
  generalize (unif (Dig × Dig)).toOuterMeasure {x | (K.gen x.1).1 = (K.gen x.2).1} = s at fa k
  have sum : (G.n : ℝ) ^ 2 * s.toReal = (((G.n ^ 2 : ℕ) : ℝ≥0∞) * s).toReal := by rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_pow]
  have fin : ((G.n ^ 2 : ℕ) : ℝ≥0∞) * s ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) fa
  rw [sum, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) fin]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, fin⟩) (bind_le' fun u => bind_le' fun hedge => ?_)
  exact (bind_le (ε := fun x => if Injective (RealKem.publicKeys K x) then 0 else 1) fun x =>
    keys_run K win (fun _ => even _) A (start u hedge x) fun _ => rfl).trans (add_le_add le_rfl k)
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
