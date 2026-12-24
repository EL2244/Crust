import DepthBound.Walk
import DepthBound.SaltedGame
/-! The salted argument meets the conditions that the lemmas on walks use. -/
open Finset Classical
noncomputable section
namespace DepthBound
namespace Salting

variable {Pos X Sym Dg Y Last Wit K : Type} {h R : ℕ} {F : Format Pos X Sym Dg Y h R} (σ : Salting F K)

theorem c_lt {i k : ℕ} (hi : 1 ≤ i) (l : i < k) (hk : k ≤ σ.u + 1) :
    Relation.TransGen (fun b a => b ≠ F.root ∧ F.par b = a) (σ.c i) (σ.c k) := by
  induction k, l using Nat.le_induction with
  | base => exact .single (σ.c_par i hi (by omega))
  | succ k l ih => exact (ih (by omega)).tail (σ.c_par k (by omega) (by omega))
theorem c_inj {i k : ℕ} (hi : 1 ≤ i) (hi' : i ≤ σ.u + 1) (hk : 1 ≤ k) (hk' : k ≤ σ.u + 1) (e : σ.c i = σ.c k) : i = k := by
  rcases lt_trichotomy i k with l | l | l
  exacts [absurd (up_lt (σ.c_lt hi l hk')) (by rw [e]; exact lt_irrefl _), l,
    absurd (up_lt (σ.c_lt hk l hi')) (by rw [e]; exact lt_irrefl _)]
theorem c_below {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ σ.u) : F.Below (σ.c i) (F.e 0) :=
  (σ.c_lt hi (Nat.lt_succ_of_le hi') le_rfl).to_reflTransGen.trans σ.c_top
theorem names_lt {x b v} (k : σ.Names x b v) : F.cls b < F.cls (F.pos x) := by
  rcases k with k | ⟨a, rfl, -⟩
  exacts [links_plain.lt k.1, a ▸ up_lt (σ.c_lt (σ.att_mem x).1 (Nat.lt_succ_of_le (σ.att_mem x).2) le_rfl)]
theorem reach_le {Γ : DB X Y} {z x} (k : F.Reach σ.Names Γ z x) : F.cls (F.pos x) ≤ F.cls (F.pos z) := by
  induction k with
  | top => rfl
  | down _ _ c ih => exact (σ.names_lt c).le.trans ih
theorem top_below (r) : F.Below (σ.c (σ.u + 1)) (F.e r) := σ.c_top.trans (zero_below r)
/-- An input that names a salt position attaches there, or sits at the next salt position. -/
theorem names_salt {x v} {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ σ.u) (k : σ.Names x (σ.c i) v) :
    (i < σ.u ∧ F.pos x = σ.c (i + 1)) ∨ (F.pos x = σ.c (σ.u + 1) ∧ σ.att x = i) := by
  rcases k with k | ⟨a, e, -⟩
  · exact Or.inl ⟨hi'.lt_of_ne fun e => k.2 (e ▸ rfl), k.1.2.1.symm.trans (σ.c_par i hi hi').2⟩
  · exact Or.inr ⟨a, (σ.c_inj hi (by omega) (σ.att_mem x).1 (Nat.le_succ_of_le (σ.att_mem x).2) e).symm⟩
/-- A walk from above reaches a salt position through an input that attaches at or above it. -/
theorem reach_salt {Γ : DB X Y} {z x} (hz : F.cls (σ.c (σ.u + 1)) ≤ F.cls (F.pos z)) (k : F.Reach σ.Names Γ z x) :
    ∀ i, 1 ≤ i → i ≤ σ.u → F.pos x = σ.c i → ∃ t, F.Reach σ.Names Γ z t ∧ F.pos t = σ.c (σ.u + 1) ∧ i ≤ σ.att t := by
  induction k with
  | top => exact fun i hi hi' e => absurd (up_lt (σ.c_lt hi (Nat.lt_succ_of_le hi') le_rfl)) (e ▸ hz).not_gt
  | @down w x y k _ nm ih =>
    intro i hi hi' e
    rcases σ.names_salt hi hi' (e ▸ nm) with ⟨l, a⟩ | ⟨a, b⟩
    · obtain ⟨t, k, a, b⟩ := ih (i + 1) (by omega) l a
      exact ⟨t, k, a, by omega⟩
    · exact ⟨w, k, a, b.ge⟩

theorem links : Links F σ.Names where
  lt := σ.names_lt
  fn := by
    rintro x b v v' (k | ⟨a, rfl, e⟩) (k' | ⟨a', b', e'⟩)
    · exact links_plain.fn k.1 k'.1
    · have m := σ.att_mem x
      exact absurd (b'.trans (congrArg σ.c (by
        have := σ.c_inj (i := σ.att x + 1) (by omega) (by omega) (by omega) le_rfl
          ((σ.c_par _ m.1 m.2).2.symm.trans (b' ▸ k.1.2.1.trans a'))
        omega))) k.2
    · have m := σ.att_mem x
      exact absurd (congrArg σ.c (by
        have := σ.c_inj (i := σ.att x + 1) (by omega) (by omega) (by omega) le_rfl
          ((σ.c_par _ m.1 m.2).2.symm.trans (k'.1.2.1.trans a))
        omega)) k'.2
    · exact e.symm.trans e'
  one := by
    have key : ∀ {Γ : DB X Y} {z w w' v}, F.Reach σ.Names Γ z w → F.Reach σ.Names Γ z w' → F.pos w' = σ.c (σ.u + 1) →
        σ.Names w (σ.c (σ.att w')) v → (∀ x x', F.cls (σ.c (σ.att w')) < F.cls (F.pos x) → F.Reach σ.Names Γ z x →
          F.Reach σ.Names Γ z x' → F.pos x = F.pos x' → x = x') → F.pos w = F.pos w' := fun {Γ z w w' v} k k' a nm un => by
      have m := σ.att_mem w'
      rcases σ.names_salt m.1 m.2 nm with ⟨l, b⟩ | ⟨b, -⟩
      · have hz : F.cls (σ.c (σ.u + 1)) ≤ F.cls (F.pos z) := a ▸ σ.reach_le k'
        obtain ⟨t, kt, e, le⟩ := σ.reach_salt hz k _ (by omega) l b
        have := un t w' (e ▸ up_lt (σ.c_lt m.1 (Nat.lt_succ_of_le m.2) le_rfl)) kt k' (e.trans a.symm)
        subst this; omega
      · exact b.trans a.symm
    rintro Γ z w w' b v v' k k' nm (nm' | ⟨a, rfl, -⟩) un
    · rcases nm with nm | ⟨a, rfl, -⟩
      exacts [nm.1.2.1.symm.trans nm'.1.2.1, (key k' k a (Or.inl nm') un).symm]
    · exact key k k' a nm un
  up := by
    rintro x c v hc (k | ⟨a, -, -⟩)
    · exact links_plain.up hc k.1
    · have u1 : 1 ≤ σ.u := (σ.att_mem x).1.trans (σ.att_mem x).2
      exact a ▸ (σ.c_par _ u1 le_rfl).2 ▸ F.chain_up _ (σ.c_chain _ u1 le_rfl) (σ.c_par _ u1 le_rfl).1
  below := by
    rintro x b v (k | ⟨a, -, -⟩) r l
    exacts [links_plain.below k.1 r l, Or.inr (a ▸ σ.top_below r)]

variable {σ}
theorem Accepting.opens {P : Iop F Last Wit} {π : Record Pos X Y Last} (a : σ.Accepting P π) : Opens σ.Names P π := by
  have out : ∀ i, σ.att (π.x (σ.c (σ.u + 1))) < i → i ≤ σ.u → σ.c i ∉ π.I := fun i l hi => by
    induction hi using Nat.decreasingInduction with
    | self =>
      intro m
      obtain ⟨b, hb, nm⟩ := a.link _ m (σ.c_par _ (by omega) le_rfl).1
      rcases σ.names_salt (by omega) le_rfl nm with ⟨k, -⟩ | ⟨e, k⟩
      · omega
      · rw [a.tag b hb] at e; subst e; omega
    | of_succ i hi ih =>
      intro m
      obtain ⟨b, hb, nm⟩ := a.link _ m (σ.c_par _ (by omega) hi.le).1
      rcases σ.names_salt (by omega) hi.le nm with ⟨-, e⟩ | ⟨e, k⟩ <;> rw [a.tag b hb] at e <;> subst e
      · exact ih (by omega) hb
      · omega
  refine ⟨fun r => a.chain _ (F.e_chain r) fun i l hi e => ?_, fun b hb c hc v nm => a.chain c hc fun i l hi e => ?_,
    a.stmt, a.tag, a.link, a.acc⟩
  · have := up_lt ((σ.c_lt (by omega) (Nat.lt_succ_of_le hi) le_rfl).trans_left (σ.top_below r))
    rw [e] at this; exact lt_irrefl _ this
  · subst e
    rcases σ.names_salt (by omega) hi nm with ⟨k, e⟩ | ⟨e, k⟩ <;> rw [a.tag b hb] at e <;> subst e
    · exact out _ (by omega) k hb
    · omega

end Salting
end DepthBound
