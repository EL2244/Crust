import Refine.Serac.Statement.Labels
noncomputable section
namespace Refine.Serac.Proof.Trails
open _root_.MoulinCores Terms Finset Classical

theorem split_sum {ι β : Type} [DecidableEq ι] [AddCommMonoid β] (O C : Finset ι) (g : ι → β) : ∑ i ∈ O \ ∅, g i = ∑ i ∈ O \ C, g i + ∑ i ∈ O ∩ C, g i := by
  rw [sdiff_empty, add_comm, sum_inter_add_sum_sdiff]
theorem split_erase {ι β : Type} [DecidableEq ι] [AddCommMonoid β] (O C : Finset ι) (j : ι) (g : ι → β) :
    ∑ i ∈ (O \ ∅).erase j, g i = ∑ i ∈ (O \ C).erase j, g i + ∑ i ∈ (O ∩ C).erase j, g i := by
  rw [← erase_sdiff_comm, ← erase_sdiff_comm, ← erase_inter, split_sum _ C]
theorem returns_of {Z α : Type} {V : Z → Type} {T : ∀ z, V z} {x y : Common.Prog _ _ α} {a b m n : α} (hx : Returns T x a) (hy : Returns T y b)
    (h : Returns T x m) (e : a = m → b = n) : Returns T y n := e (Common.Prog.ret.inj ((hx fun _ => default).symm.trans (h _))) ▸ hy

theorem weigh_add {π} {R : Wire.Rings π} (a a' : (Wire.First.Lot.pool 0).Msg R) (b b' : (Wire.First.Lot.kit 0).Msg R)
    (c c' : (Wire.First.Lot.nonce 0).Msg R) (v : View) :
    (Wire.First.joined (a + a') (b + b') (c + c')).weigh v = (Wire.First.joined a b c).weigh v + (Wire.First.joined a' b' c').weigh v := by
  refine Prod.ext ?_ ?_ <;> simp only [Wire.First.Products.weigh, Wire.First.joined, Wire.Rings.Outputs.masked, Wire.Rings.Outputs.passes,
    Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, sum_add_distrib] <;> abel

theorem shifted_holds : Shifted := by
  intro π R C C' j
  refine ⟨fun T σ x y l m h => ?_, fun panel T c named s₂ x ζ y ν l m h => ?_⟩
  · cases l with
    | top a msg =>
      refine returns_of (fun _ => rfl) (fun _ => rfl) h ?_
      rintro rfl
      funext e
      simp only [Wire.Label.gather, split_erase _ C, Pi.add_apply]
      split <;> simp [add_assoc]
    | stage a s v =>
      refine returns_of (fun _ => rfl) (fun _ => rfl) h ?_
      rintro rfl
      simp only [Wire.Label.gather, split_erase _ C]
      refine Prod.ext (funext fun e => ?_) ?_ <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> split <;> simp [add_assoc]
    | release a v =>
      by_cases k : ∃ n, R.keeper σ.crew n = j
      · refine returns_of (fun _ => by rw [Run.ownSend, Wire.secretsOf]; simp only [Wire.cover, dif_pos k]; rfl)
          (fun _ => by rw [Run.ownSend, Wire.secretsOf]; simp only [Wire.cover, dif_pos k]; rfl) h ?_
        rintro rfl
        simp only [Wire.Label.gather, split_erase _ C]
        refine Prod.ext (funext fun t => ?_) (by simp only [Prod.snd_add]; abel)
        by_cases e : t = .pass
        · subst e
          simp only [Prod.fst_add, Pi.add_apply, Function.update_self]; abel
        · simp only [Prod.fst_add, Pi.add_apply, Function.update_of_ne e]; abel
      · refine returns_of (fun _ => by rw [Run.ownSend, Wire.secretsOf]; simp only [Wire.cover, dif_neg k]; rfl)
          (fun _ => by rw [Run.ownSend, Wire.secretsOf]; simp only [Wire.cover, dif_neg k]; rfl) h ?_
        rintro rfl
        simp only [Wire.Label.gather, split_erase _ C, add_assoc]
  · cases l <;> refine returns_of (fun _ => rfl) (fun _ => rfl) h ?_ <;> rintro rfl <;>
      simp only [Wire.First.Label.gather, split_erase _ C, split_sum _ C, Run.First.ownTerm, sub_zero]
    · funext e
      simp only [Pi.add_apply]
      split <;> simp [add_assoc]
    · refine Prod.ext (funext fun e => ?_) ?_ <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> split
      · simp [add_assoc]
      · simp
      · refine Prod.ext (by simp [add_assoc]) (funext fun i => ?_)
        simp only [Prod.snd_add, Pi.add_apply]
        split <;> simp [add_assoc]
      · simp
    · rw [weigh_add]
      abel
    · refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) ?_) <;>
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Pi.add_apply, Pi.sub_apply, Wire.First.joined, sub_zero]
      · split <;> abel
      · split <;> abel
      · abel

end Refine.Serac.Proof.Trails
