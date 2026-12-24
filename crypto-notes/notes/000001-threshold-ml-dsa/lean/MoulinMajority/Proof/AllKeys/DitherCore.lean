import Common.Hops.Proof.LawVal
import MoulinMajority.Proof.AllKeys.DitherDraw
open Common.Hop Moulin.Proof MoulinMajority.Reduction
noncomputable section
namespace MoulinMajority.AllKeys.Dither
open Classical Function Shared.Games Common Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Moulin.Proof.Chain (Good)
open Moulin.Proof.Chain.Dither (Kernel Weight fillT fillL keys keys_fill length_keys val_fill)
open scoped ENNReal

def Inv (j : Store) : Prop := ∀ k ∈ j.1, Good k.cls k.A ∧ (keys k.tries.blocks).Nodup
theorem blocks_set {l : List Kept} {i : ℕ} (hi : i < l.length) (a : Kept) :
    blocksOf (l.set i a) = blocksOf (l.eraseIdx i) + a.tries.blocks.length := sum_set _ l i hi a
theorem opens_set {l : List Kept} {i : ℕ} (hi : i < l.length) (a : Kept) :
    opensOf (l.set i a) = opensOf (l.eraseIdx i) + a.tries.mus.length := sum_set _ l i hi a
theorem core_eq (C : Caps) (m) :
    core C m = Game.on (fun _ : Bytes => unif Out) (pure ((), [], fun _ => none)) (reply C m) ending := rfl

variable (κ : Row → Pair → Mat → Kernel) (g : Bytes → Out)
theorem fin_filled (o : Box.Output) (j : Store) :
    mean (filled κ j) (fun σ => fixed g (ending o σ) true) = fixed g (ending o j) true := by
  obtain ⟨l, set⟩ := j
  rw [mean_filled]
  refine (mean_congr _ fun u hu => ?_).trans (mean_const _ _)
  have e : u.map clear = l.map clear := by
    have := congrArg (List.map Prod.fst) (shape_fill κ hu)
    simpa [List.map_map, comp_def, shape] using this
  show fixed g (ending o (u, set)) true = fixed g (ending o (l, set)) true
  rw [ending_clear o u, ending_clear o l, e]

theorem core_le (C : Caps) (m m' : Moulin.Proof.Class → Chain.Mode) (κ κ' : Row → Pair → Mat → Kernel) (W : Caps → Weight)
    (one : ∀ n k, 1 ≤ W C n k) (top : W C 0 0 ≠ ⊤)
    (shift : ∀ a b n k, W { C with blocks := C.blocks - a, opens := C.opens - b } n k = W C (a + n) (b + k))
    (step : ∀ C' g (cls : Moulin.Proof.Class) rho A s u, Good cls A → Chain.Dither.Step (κ cls.row s A) (κ' cls.row s A) (W C')
      (Dither.ans (code C' (m cls) s cls.row ⟨rho, A, high (image A s)⟩ (image A s)) g u)
      (Dither.ans (code C' (m' cls) s cls.row ⟨rho, A, high (image A s)⟩ (image A s)) g u))
    (B : Inner) : (core C m).chance B ≤ (W C 0 0).toReal * (core C m').chance B := by
  have a := fixes _ _ _ _ _ _ _ (fun _ : Bytes => unif Out) (pure ((), [], fun _ => none)) (reply C m) ending B
  have b := fixes _ _ _ _ _ _ _ (fun _ : Bytes => unif Out) (pure ((), [], fun _ => none)) (reply C m') ending B
  have := a.2.2 (play (pure ((), [], fun _ => none)) (reply C m) ending B)
    (play (pure ((), [], fun _ => none)) (reply C m') ending B) (pure false) (W C 0 0) 0 top ENNReal.zero_ne_top
    fun g => by
    rw [a.1 g, b.1 g]
    refine le_add_right (le_add_right ?_)
    have v := val_fill (h := run C m g) (h' := run C m' g)
      (fin := fun o σ => fixed g (ending o σ) true) (fin' := fun o σ => fixed g (ending o σ) true)
      (filled κ) (filled κ') (fun j => W C (blocksOf j.1) (opensOf j.1)) Inv (fun _ => False)
      (fun _ _ d => d.elim) (fun _ _ d => d.elim)
      (fun o j _ => by rw [fin_filled, fin_filled]; exact le_mul_of_one_le_left' (one _ _)) ?_ (B ())
      ([], fun _ => none) (by simp [Inv])
    · simp only [mean_filled, mean_nil, blocksOf, opensOf, List.map_nil, List.sum_nil] at v
      exact (avg_pure _ _).trans_le (v.trans_eq (congrArg _ (avg_pure (((), [], fun _ => none) : Unit × Store)
        fun y => val (run C m' g) (fun o σ => fixed g (ending o σ) true) (B y.1) y.2).symm))
    intro x F F' _ H j hj
    obtain ⟨l, set⟩ := j
    simp only [mean_filled]
    cases x with
    | f y =>
      simp only [run_f, mean_pure]
      simpa only [mean_filled] using H _ (l, set) hj
    | join cls rho A s =>
      simp only [run, reply, Shared.Games.Lifted.fixed_pure', mean_pure']
      split_ifs with ok
      · have inv : Inv (l ++ [⟨cls, rho, A, s, ⟨[], []⟩⟩], set) := by
          intro k hk
          rcases List.mem_append.1 hk with hk | hk
          · exact hj k hk
          · obtain rfl := List.mem_singleton.1 hk
            exact ⟨ok.2, List.nodup_nil⟩
        have := H true _ inv
        simp only [mean_filled, mean_append, fillK_empty κ ⟨cls, rho, A, s, ⟨[], []⟩⟩ rfl,
          fillK_empty κ' ⟨cls, rho, A, s, ⟨[], []⟩⟩ rfl, mean_pure] at this
        simpa [blocksOf, opensOf] using this
      · simpa only [mean_filled] using H false (l, set) hj
    | use i u =>
      rcases h : l[i]? with _ | k
      · have off : ∀ (κ : Row → Pair → Mat → Kernel) mm (G : Option u.Value × Store → ℝ≥0∞),
            mean (fillKs κ l) (fun v => mean (run C mm g (.use i u) (v, set)) G) =
            mean (fillKs κ l) fun v => G (none, v, set) := by
          intro κ mm G
          refine mean_congr _ fun v hv => ?_
          have len : v.length = l.length := by simpa using congrArg List.length (shape_fill κ hv)
          have e : (v, set).1[i]? = none := by
            rw [List.getElem?_eq_none_iff] at h ⊢; simpa [len] using h
          rw [run_none C mm g e, mean_pure]
        rw [off κ m F, off κ' m' F']
        simpa only [mean_filled] using H none (l, set) hj
      · have hi : i < l.length := (List.getElem?_eq_some_iff.1 h).1
        have hk : k ∈ l := List.mem_of_getElem? h
        have e : l.set i k = l := by
          obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 h
          exact List.set_getElem_self _
        have wt : W C (blocksOf l) (opensOf l) = W (share C l i) k.tries.blocks.length k.tries.mus.length := by
          rw [share_def, shift, ← blocks_set hi, ← opens_set hi, e]
        rw [mean_use κ C m g h, mean_use κ' C m' g h, wt]
        refine step (share C l i) g k.cls k.rho k.A k.s u (hj k hk).1
          (fun o => mean (fillKs κ l) fun v => F (o.1, v.set i { k with tries := o.2.1 }, o.2.2))
          (fun o => mean (fillKs κ' l) fun v => F' (o.1, v.set i { k with tries := o.2.1 }, o.2.2))
          (fun y t set' nd => ?_) k.tries set (hj k hk).2
        show mean (fillT _ t) (fun t' => mean (fillKs κ l) fun v => F (y, v.set i { k with tries := t' }, set')) ≤
          _ * mean (fillT _ t) (fun t' => mean (fillKs κ' l) fun v => F' (y, v.set i { k with tries := t' }, set'))
        rw [mean_put κ l hi k t (fun w => F (y, w, set')), mean_put κ' l hi k t (fun w => F' (y, w, set'))]
        have inv : Inv (l.set i { k with tries := t }, set') := by
          intro k' hk'
          rcases List.mem_or_eq_of_mem_set hk' with hk' | rfl
          · exact hj k' hk'
          · exact ⟨(hj k hk).1, nd⟩
        have := H y _ inv
        simp only [mean_filled] at this
        rw [blocks_set hi, opens_set hi, ← shift, ← share_def] at this
        exact this
  rw [core_eq, core_eq, a.2.1, b.2.1]
  simpa [lazy_pure] using this
end MoulinMajority.AllKeys.Dither
