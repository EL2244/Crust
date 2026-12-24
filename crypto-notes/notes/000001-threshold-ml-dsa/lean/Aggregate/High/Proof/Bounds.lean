import Aggregate.High.Proof.Games
import Aggregate.High.Statement
open Aggregate.Iop.KeyLists

/-! # The form near category 3: the bounds, given extraction -/

noncomputable section
namespace Aggregate.High
open Classical Finset Aggregate.Iop Aggregate.Reader Aggregate.Form Digest.Family
open Aggregate.Iop.KeyLists (Addr addr Refuses)

theorem Proof.digestDecodes : Decodes := tail

theorem headline_of (hE : Extracts) : Headline := fun F b U n A hA =>
  (twoLayer _ _ _ (scheme F b) U A.machine addr fun _ _ => rfl).trans (add_le_add
    (extraction _ _ _ (scheme F b) U A n error (hE F).1 hA) (sum_le_sum fun _ _ =>
      add_le_add_left (add_le_add_left ((Streams.carries source Addr).2.2.1 _) _) _))

theorem weaken {Stmt : Type} {S : ProofSystem Stmt} [Fintype S.In] [AddCommGroup S.Out] {ext ε} (ok : Stmt → Prop)
    (h : Quantum.QExtracts S ext ε) : Quantum.QExtracts (S.on ok) ext ε := fun W _ K P ψ q d n hP hψ => by
  refine le_trans ?_ (h W K P ψ q d n hP hψ)
  rw [chance_eq, chance_eq]
  refine ENNReal.toReal_mono (wp_ind_ne_top _) ?_
  simp only [bind_eq, wp_bind]
  exact wp_mono _ fun _ => ind_mono fun a => ⟨a.1, fun r => a.2 fun _ => r⟩

theorem headlineQuantum_of (hE : Extracts) : HeadlineQuantum := by
  intro F b U W _ K i g A q d n a e ha he hA
  exact (Quantum.shown (scheme F b) U W K A _ _ q d n addr (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ => weaken _ (@(hE F).2 i g a e ha he)) hA).1.trans (add_le_add_right (sum_le_sum fun _ _ =>
      add_le_add_left (add_le_add_left ((Streams.carries source Addr).2.2.1 _) _) _) _)

theorem onDemand_of (hE : Extracts) : OnDemand := by
  intro F b U n B hn aim P solver
  have c := Streams.carries source Addr
  have hl := form_local F (engine F) b
  refine ⟨(((Lazy.Proof.bounds (names := named) B c.2.2.2.1 (fun test => (c.2.2.2.2 test).1) n error hl hn).1 addr
    fun _ _ => rfl).1 (hE F).1).trans_eq ?_, fun t L u h => ?_⟩
  · exact congrArg _ (sum_congr rfl fun u _ => by rw [Fin.sum_univ_one]; rfl)
  · have := (c.2.2.2.2 _).2 0 _ ((Lazy.same Addr U P named B c.2.2.2.1 hl (aim u) (· = u) (Relation F) u).2 t L h).1
    rwa [one_mul] at this

theorem Proof.weighted : Weighted := fun F b t U M => Silent.tallied _ U _ M fun T s l o w ⟨_, ht, hl, _⟩ hr => by
  change Sub at o
  change Relation F (o.claim F T) w at hr
  obtain ⟨y, -, fits, -⟩ := hr.2
  have n : listSize o.shown = o.list.length := (congrArg listSize hr.1).trans (seats_build hl)
  have lt : ∀ j ∈ o.seen.signers, j < o.list.length ∧ True := fun j hj => ⟨mem_range.1 (n ▸ fits.2.2.2.2.1 hj), trivial⟩
  refine Silent.Proof.sum_signed (F := scheme F b) o (key o.list)
    (fun i hi j hj e => by rw [← idx_key ht (lt i hi).1, e, idx_key ht (lt j hj).1]) fun j hj => ⟨?_, ?_,
      _, List.mem_map.2 ⟨j, (mem_sort _).2 hj, rfl⟩, rfl⟩
  · exact ((congrArg (weightOf · j) hr.1).trans (weight_build ht hl (lt j hj).1)).trans (by simp only [tally, idx_key ht (lt j hj).1])
  · show key o.list j ∈ (keys o.list).toFinset
    exact List.mem_toFinset.2 (key_eq (lt j hj).1 ▸ List.getElem_mem _)

end Aggregate.High
