import Gyre.Async.ReadsOn.Statement
import Gyre.Async.Proof.Approval
import Gyre.Async.Proof.Verifier
import Fips204.ReadsOn.Proof.Last
open Gyre.Async.Approval Gyre.Async.Game Common Common.Coin
noncomputable section
namespace Gyre.Async.ReadsOn
open Gyre.Async.Arith Gyre.Async.Circuit Classical
open _root_.ReadsOn (whole whole_eq RunsOut)
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L]

theorem bind_union {α : Type} {q : Coin.P α} {f g h : α → Coin.P Bool} (k : ∀ a T, prob (f a) T ≤ prob (g a) T + prob (h a) T) (T) :
    prob (q >>= f) T ≤ prob (q >>= g) T + prob (q >>= h) T := by
  rw [prob_bind, prob_bind, prob_bind, ← ENNReal.tsum_add]
  exact ENNReal.tsum_le_tsum fun r => (mul_le_mul_right (k _ _) _).trans_eq (mul_add ..)
theorem pure_union {a b c : Prop} (k : a → b ∨ c) (T) : prob (pure (decide a)) T ≤ prob (pure (decide b)) T + prob (pure (decide c)) T := by
  by_cases h : b
  · exact le_add_right (pure_le (fun _ => decide_eq_true h) T)
  · exact le_add_left (pure_le (fun e => decide_eq_true ((k (of_decide_eq_true e)).resolve_left h)) T)
theorem chance_union {p : Game.Setup L} {H Ex S 𝒜 a b c} (k : ∀ u x σ f, a u x σ f → b u x σ f ∨ c u x σ f) :
    chance p H Ex S 𝒜 a ≤ chance p H Ex S 𝒜 b + chance p H Ex S 𝒜 c := by
  have fin (q T) : prob q T ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (prob_le_one q T)
  unfold chance run
  rw [Pr_eq, Pr_eq, Pr_eq, ← ENNReal.toReal_add (fin _ _) (fin _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin _ _, fin _ _⟩) (bind_union (fun _ => bind_union fun _ => bind_union fun _ =>
    bind_union fun _ => bind_union fun _ => bind_union fun _ => bind_union fun r T => ?_) _)
  exact pure_union (k _ _ _ _) T
theorem bind_zero {α : Type} {q : Coin.P α} {f : α → Coin.P Bool} (k : ∀ a T, prob (f a) T = 0) (T) : prob (q >>= f) T = 0 := by
  simp [prob_bind, k]
theorem chance_never {p : Game.Setup L} {H Ex S 𝒜 a} (k : ∀ u x σ f, ¬ a u x σ f) : chance p H Ex S 𝒜 a = 0 := by
  unfold chance run
  rw [Pr_eq]
  refine (congrArg ENNReal.toReal (bind_zero (fun _ => bind_zero fun _ => bind_zero fun _ => bind_zero fun _ => bind_zero fun _ =>
    bind_zero fun _ => bind_zero fun r T => ?_) _)).trans ENNReal.toReal_zero
  exact (congrArg (fun b => prob (pure b) T) (decide_eq_false (k _ _ _ _))).trans (by simp [prob, pure, Coin.law])
/-- The verdict of the verifier at a fixed hash. -/
def verdict (H : Bytes → Common.Out) (rho : Circuit.Seed) (A : Arith.Mat) (t : Vec 6 Fq) (f : Forgery) : Bool :=
  decide (infNorm f.z < 524288 - 196 ∧ f.ct = take 48 (H (take 64 (H (take 64 (H (pkEncode rho t)) ++ f.msg)) ++ w1Encode fun k =>
    Arith.useHint (f.h k) ((A.app f.z - Arith.scale (Arith.sampleInBall (H f.ct)) fun i => (Arith.high (t i) * 2 ^ 13 : Fq)) k))))
theorem verdict_whole (X : Fips204.Xof) (rho A t) {f : Forgery} (h : ¬ RunsOut X.out f.ct) :
    verdict (whole X) rho A t f = verdict X.out rho A t f := by
  have a1 : whole X (pkEncode rho t) = X.out _ := whole_eq X fun l => by
    rw [pkEncode_form, List.length_append, List.length_ofFn, bitPack, List.length_ofFn] at l; omega
  have a2 (o m) : whole X (take 64 o ++ m) = X.out _ := whole_eq X fun l => by
    rw [List.length_append, take, List.length_take, List.length_ofFn] at l; omega
  simp only [verdict, a1, a2, whole_eq X (x := f.ct) fun l e => h ⟨l, e⟩]
theorem step_all : Step L := by
  refine fun p Ex S 𝒜 => ⟨fun _ => ⟨congrArg Coin.Pr (bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ =>
    bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => congrArg pure (decide_eq_decide.2 .rfl)), rfl⟩, fun X => ⟨chance_union fun u c σ f ⟨y, hy, h, r⟩ => ?_, chance_union fun u c σ f ⟨y, hy, h, r⟩ => ?_⟩⟩
  all_goals refine or_iff_not_imp_right.2 fun n => ⟨y, hy, Eq.trans ?_ h, r⟩
  · exact congrArg Coin.Prog.ret (verdict_whole X _ _ _ n).symm
  · exact congrArg (fun b => (PMF.pure (b && decide (hints f.h ≤ 55)) true).toReal) (verdict_whole X _ _ _ n).symm
theorem passes_of {H : Bytes → Common.Out} {rho A t} {f : Forgery} (h : verdict H rho A t f = true) (w : hints f.h ≤ 55) :
    Common.fixed H (accepts Common.call 55 ⟨rho, A, Common.high t⟩ f.msg ⟨f.ct, f.z, f.h⟩) = PMF.pure True := by
  obtain ⟨p, e, e'⟩ := verify_common H rho A t f
  have hp : p := of_decide_eq_true ((Coin.Prog.ret.inj e').symm.trans h)
  exact _root_.ReadsOn.passes_fixed ⟨(Common.Prog.ret.inj e).symm ▸ hp, w⟩
theorem strong_of {H : Bytes → Common.Out} {rho A t} {f : Forgery} (h : PrH H (Circuit.verify rho A t f) = 1) : verdict H rho A t f = true ∧ hints f.h ≤ 55 := by
  replace h : (PMF.pure (verdict H rho A t f && decide (hints f.h ≤ 55)) true).toReal = 1 := h
  generalize verdict H rho A t f = b at h ⊢
  by_cases w : hints f.h ≤ 55 <;> cases b <;> simp [w] at h ⊢
section
variable {p : Game.Setup L} {H : Bytes → Common.Out} {Ex : Game.Rho → Arith.Mat} {S : Game.Inputs L} {𝒜 : Adv L}
theorem chance_imp {a b} (k : ∀ u x σ f, a u x σ f → b u x σ f) : chance p H Ex S 𝒜 a ≤ chance p H Ex S 𝒜 b :=
  (chance_union (c := fun _ _ _ _ => False) fun u x σ f h => .inl (k u x σ f h)).trans_eq
    (by rewrite [chance_never (a := fun _ _ _ _ => False) fun _ _ _ _ => id]; exact add_zero _)
theorem wins_passes (H') : wins p H H' Ex S 𝒜 ≤ chance p H Ex S 𝒜 fun u c σ f => ∃ y ∈ p.keysIn u c σ,
    Common.fixed H' (accepts Common.call 55 ⟨y.1.rho, y.1.A, Common.high y.1.t⟩ f.msg ⟨f.ct, f.z, f.h⟩) = PMF.pure True :=
  chance_imp fun _ _ _ _ h => h.imp fun _ h => ⟨h.1, passes_of (Coin.Prog.ret.inj h.2.1) h.2.2.1⟩
theorem strong_passes (H') : winsStrong p H H' Ex S 𝒜 ≤ chance p H Ex S 𝒜 fun u c σ f => ∃ y ∈ p.keysIn u c σ,
    Common.fixed H' (accepts Common.call 55 ⟨y.1.rho, y.1.A, Common.high y.1.t⟩ f.msg ⟨f.ct, f.z, f.h⟩) = PMF.pure True :=
  chance_imp fun _ _ _ _ h => h.imp fun _ h => ⟨h.1, passes_of (strong_of h.2.1).1 (strong_of h.2.1).2⟩
theorem finds_zero (h : ∀ y, ¬ RunsOut H y) : finds p H Ex S 𝒜 = 0 := chance_never fun _ _ _ f => h f.ct
end
attribute [local irreducible] chance wins winsStrong finds in
theorem pins_all : Pins L := fun _ _ _ _ _ => ⟨fun _ => ⟨wins_passes _, strong_passes _⟩, finds_zero⟩
theorem lead_of (h : Claim.Unforgeable L) : Lead L := fun p X Ex 𝒜 e n a passes k l =>
  (h p X.out Ex 𝒜 e n a passes k l).1.mono fun S b => have s := step_all p Ex S (Claim.seeded 𝒜)
    ⟨(s.2 X).1.trans (add_le_add ((s.1 _).1.trans_le b.1) le_rfl), (s.2 X).2.trans (add_le_add ((s.1 _).2.trans_le b.2) le_rfl)⟩
end Gyre.Async.ReadsOn
