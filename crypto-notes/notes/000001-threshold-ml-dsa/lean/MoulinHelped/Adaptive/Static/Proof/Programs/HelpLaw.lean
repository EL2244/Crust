-- Counterpart under static corruption: `MoulinHelped.Proof.Programs.HelpLaw`.
import Moulin.Proof.Links.Name.RedrawCount
import Moulin.Proof.Signer.Whole.FrameMean
import MoulinHelped.Adaptive.Static.Proof.Programs.HelpTop
open Common Moulin Moulin.Base MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Prog
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)

def outM (r : Row) (b : SpaceM) : Output → ℕ → Fp
  | .key => fun k => (cut (2944, 0) (keyAndGram r (keyOf b.1)) k).1
  | .quotient => fun k => nth (fun c => ((b.2.1 c).val : Fp)) k
  | .seedCoin => fun k => nth b.2.2.1 k
  | .testBits => fun k => nth ![((bits r (keyOf b.1)).1.toNat : Fp), ((bits r (keyOf b.1)).2.toNat : Fp)] k
  | .tieMask => fun k => nth b.2.2.2 k
  | _ => fun _ => 0
theorem idealFirst_eq (r : Row) : idealFirst r = (unif SpaceM).map (outM r) := by
  refine Up.ext_mean fun g => ?_
  simp only [idealFirst, keyLaw, Up.mean_bind', Up.mean_pure', Up.mean_map]
  conv_rhs => rw [Up.mean_unif_prod]
  refine Up.mean_congr _ fun e _ => ?_
  rw [Up.mean_unif_prod]
  refine Up.mean_congr _ fun qm _ => ?_
  rw [Up.mean_unif_prod]
  refine Up.mean_congr _ fun ω _ => Up.mean_congr _ fun u _ => ?_
  rfl
theorem map_val_trueM {inst : Fintype {b : SpaceM // True}} {ne : Nonempty {b : SpaceM // True}} :
    (@unif {b : SpaceM // True} inst ne).map Subtype.val = unif SpaceM := by
  refine PMF.ext fun c => ?_
  rw [PMF.map_apply, tsum_eq_single (⟨c, trivial⟩ : {b : SpaceM // True}) (fun a ha => by
    rw [if_neg fun e => ha (Subtype.ext e.symm)])]
  rw [if_pos rfl]
  simp only [unif, unif, PMF.uniformOfFintype_apply]
  have hc : ∀ inst : Fintype {b : SpaceM // True}, @Fintype.card _ inst = Fintype.card SpaceM :=
    fun inst => @Fintype.card_congr _ _ inst _ (Equiv.subtypeUnivEquiv fun _ => trivial)
  rw [hc]
theorem joinedM {r : Row} {y : Vals} {g o : ℕ → Fp} {Fr : Bool → ℕ → Prop} {base : Dealt} :
    ∀ a b, FibM r y g o Fr base a b → (Rooted y (mergeWith Fr base a) ∧ CondMake r y (mergeWith Fr base a) g o) ∧ True ∧
      idealVal r y (mergeWith Fr base a) = outM r b := by
  intro a b h
  refine ⟨⟨h.1, h.2.1⟩, trivial, ?_⟩
  obtain ⟨-, -, hB, hu, hω, hT⟩ := h
  have hkey := keyAt_of (y := y) hT
  funext nm k
  cases nm with
  | key => show (cut (2944, 0) (keyAndGram r (keyAt y (mergeWith Fr base a))) k).1 = (cut (2944, 0) (keyAndGram r (keyOf b.1)) k).1
           rw [hkey]
  | testBits => show nth ![((bits r (keyAt y (mergeWith Fr base a))).1.toNat : Fp), ((bits r (keyAt y (mergeWith Fr base a))).2.toNat : Fp)] k =
                 nth ![((bits r (keyOf b.1)).1.toNat : Fp), ((bits r (keyOf b.1)).2.toNat : Fp)] k
                rw [hkey]
  | quotient => show nth (fun c : Fin 1536 => ((qmNat y (mergeWith Fr base a) c : ℕ) : Fp)) k = nth (fun c => ((b.2.1 c).val : Fp)) k
                have e : (fun c : Fin 1536 => ((qmNat y (mergeWith Fr base a) c : ℕ) : Fp)) = (fun c => ((b.2.1 c).val : Fp)) :=
                  funext fun c => by rw [qmNat_of hB c]
                rw [e]
  | seedCoin => show (if k < 12 then mergeWith Fr base a true (21 + k) else 0) = nth b.2.2.1 k
                split_ifs with hk
                · rw [hω k hk, nth, dif_pos hk]
                · rw [nth, dif_neg hk]
  | tieMask => show (if k < 21 then mergeWith Fr base a true k else 0) = nth b.2.2.2 k
               split_ifs with hk
               · rw [hu k hk, nth, dif_pos hk]
               · rw [nth, dif_neg hk]
  | _ => rfl
set_option linter.constructorNameAsVariable false in
theorem lawMakeCore' (r : Row) (y : Vals) (g o : ℕ → Fp) (Fr : Bool → ℕ → Prop) (base : Dealt)
    (hFr : (∀ n < 30984, Fr false n) ∧ ∀ n < 5665, Fr true n)
    (hne : ∃ x, Rooted y (mergeWith Fr base x) ∧ CondMake r y (mergeWith Fr base x) g o) :
    (given (unif Fresh) fun x => Rooted y (mergeWith Fr base x) ∧ CondMake r y (mergeWith Fr base x) g o).map
      (fun x => idealVal r y (mergeWith Fr base x)) = idealFirst r := by
  obtain ⟨x₀, hx₀⟩ := hne
  have : Nonempty {a : Fresh // Rooted y (mergeWith Fr base a) ∧ CondMake r y (mergeWith Fr base a) g o} := ⟨⟨x₀, hx₀⟩⟩
  have e1 : ∀ p : Fresh → Prop, given (unif Fresh) p = given (unif Fresh) p :=
    fun p => rfl
  rw [e1, Names.given_flat, idealFirst_eq]
  obtain ⟨b₀⟩ : Nonempty SpaceM := ⟨drawM y (mergeWith Fr base x₀)⟩
  have : Nonempty {b : SpaceM // True} := ⟨⟨b₀, trivial⟩⟩
  have h1 : ∀ a, (Rooted y (mergeWith Fr base a) ∧ CondMake r y (mergeWith Fr base a) g o) →
      #{b : SpaceM | FibM r y g o Fr base a b} = 1 := fun a ha =>
    Finset.card_eq_one.2 ⟨drawM y (mergeWith Fr base a), Finset.ext fun b => by
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => fibM_unique h (fibM_drawM ha), fun e => e ▸ fibM_drawM ha⟩⟩
  have h2 : ∀ b : SpaceM, True → #{a : Fresh | FibM r y g o Fr base a b} = #{a : Fresh | FibM r y g o Fr base a b₀} := by
    intro b _
    refine Finset.card_nbij' (moveM r g o b b₀) (moveM r g o b₀ b) ?_ ?_ ?_ ?_
    · intro a ha; simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha ⊢; exact fibM_move hFr ha
    · intro a ha; simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha ⊢; exact fibM_move hFr ha
    · intro a _; exact moveM_moveM r g o b b₀ a
    · intro a _; exact moveM_moveM r g o b₀ b a
  exact (Names.law_of_joint (A := Fresh) (B := SpaceM)
    (p := fun a => Rooted y (mergeWith Fr base a) ∧ CondMake r y (mergeWith Fr base a) g o) (p' := fun _ => True)
    (FibM r y g o Fr base) (f := fun a => idealVal r y (mergeWith Fr base a)) (f' := outM r) joinedM one_ne_zero h1 h2).trans
    (congrArg _ map_val_trueM)
end MoulinHelped.Adaptive.Prog
