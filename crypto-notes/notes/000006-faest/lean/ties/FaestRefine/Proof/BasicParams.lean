import FaestRefine.Proof.Env
/-! The parameters. -/
namespace FaestRefine
open Aeneas Aeneas.Std Aeneas.Std.WP Result Faest Faest.Ctx TfCore faest tf_core tf_core.bits
variable (E : Env)

/-- The numbers of the small and of the fast sets. -/
theorem Env.cases : E.tau = 11 ∧ E.w = 7 ∧ E.P.nD = 121 ∧ E.P.tau1 = 0 ∧ E.P.k = 12 ∧ E.P.L = 22528 ∨
    E.tau = 17 ∧ E.w = 8 ∧ E.P.nD = 120 ∧ E.P.tau1 = 1 ∧ E.P.k = 8 ∧ E.P.L = 2304 := by
  refine E.speed.imp ?_ ?_ <;> rintro ⟨h, h'⟩ <;> simp [Params.L, Params.k, Params.tau1, Params.nD, h, h']
theorem Env.ell_cases : E.em = true ∧ E.ell = 640 ∧ E.blocks = 6 ∧ E.P.ncom = 256 ∨
    E.em = false ∧ E.ell = 960 ∧ E.blocks = 9 ∧ E.P.ncom = 384 := by
  have := E.ell_eq
  cases h : E.em <;> simp_all [Env.blocks, Params.ncom]
theorem Env.d_le (i : Nat) : E.P.d i ≤ 11 := by
  have := E.cases; unfold Params.d; split <;> omega

theorem Env.sizes : E.P.nD ≤ 121 ∧ E.P.tau1 ≤ 1 ∧ 8 ≤ E.P.k ∧ E.P.k ≤ 12 ∧ E.P.d 0 ≤ 11 ∧ E.P.L ≤ 22528 ∧ E.tau ≤ 17 ∧
    E.ell ≤ 960 ∧ E.ell % 64 = 0 ∧ 640 ≤ E.ell ∧ E.P.lhat ≤ 128 * E.blocks ∧ E.P.ncom ≤ 384 ∧ E.P.ncom % 128 = 0 := by
  have := E.cases; have := E.ell_cases; have := E.d_le 0
  have : E.P.lhat = E.ell + 10 * E.P.d 0 := rfl
  omega
theorem Env.ok : ParamsOK E.P := by
  have := E.cases; have := E.sizes; have := E.ell_cases
  refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i _ => ?_, ?_, ?_⟩ <;> try (first | omega | (dsimp only; omega))
  have h7 : 2 ^ 7 ≤ E.P.N i := Nat.pow_le_pow_right (by omega) (by unfold Params.d; split <;> omega)
  have := Nat.mul_le_mul (show 256 ≤ E.P.ncom by omega) h7
  dsimp only; omega

theorem Env.first_zero : E.first 0 = 0 := by simp [Env.first]
theorem Env.first_succ (i : Nat) : E.first (i + 1) = E.first i + E.P.N i := by
  have := Params.sum_N_aux E.ok i; have := Params.sum_N_aux E.ok (i + 1)
  simp only [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at this
  simp only [Env.first, Nat.add_mul] at *; omega
theorem Env.first_tau : E.first E.tau = E.P.L := by
  rcases E.cases with h | h <;> simp [Env.first, h]
theorem Env.first_mono {i j : Nat} (h : i ≤ j) : E.first i ≤ E.first j :=
  Nat.mul_le_mul_right _ (by omega)

theorem Basic.min_spec (x y : Usize) :
    core.cmp.Ord.min.trait_default core.cmp.OrdUsize x y ⦃ r => r.val = min x.val y.val ⦄ := by
  step*
theorem Basic.shl_spec (x y : Usize) (hx : x.val < 2 ^ 16) (hy : y.val < 16) : x <<< y ⦃ r => r.val = x.val * 2 ^ y.val ⦄ := by
  have := Nat.mul_lt_mul'' hx (Nat.pow_lt_pow_right (a := 2) (by omega) hy)
  step*
  · have := System.Platform.numBits_eq; omega
  · rw [r_post, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by scalar_tac)]
attribute [local step] Basic.min_spec Basic.shl_spec

theorem n_delta_spec : E.p.n_delta ⦃ r => r.val = E.P.nD ⦄ := by
  have := E.p_w
  unfold params.Params.n_delta; have := E.p_tau
  rcases E.cases with ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ <;> step*
attribute [local step] n_delta_spec
theorem deep_vectors_spec : E.p.deep_vectors ⦃ r => r.val = E.P.tau1 ⦄ := by
  unfold params.Params.deep_vectors; have := E.p_tau
  rcases E.cases with ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ <;> step*
  all_goals simp_all
attribute [local step] deep_vectors_spec
theorem depth_spec (i : Usize) : E.p.depth i ⦃ r => r.val = E.P.d i.val ⦄ := by
  unfold params.Params.depth Params.d; have := E.p_tau
  rcases E.cases with ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ <;> step*
  all_goals by_cases i.val = 0 <;> simp_all <;> scalar_tac
attribute [local step] depth_spec
theorem columns_spec (i : Usize) (h : i.val < E.tau) :
    E.p.columns i ⦃ r => r.start.val = E.P.lo i.val ∧ r.end.val = E.P.lo i.val + E.P.d i.val ⦄ := by
  have := E.d_le i.val
  unfold params.Params.columns Params.lo; have := E.p_tau
  rcases E.cases with ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ <;> step*
  all_goals split <;> simp_all <;> omega
theorem vector_leaves_spec (i : Usize) : E.p.vector_leaves i ⦃ r => r.val = E.P.N i.val ⦄ := by
  have := E.d_le i.val
  unfold params.Params.vector_leaves Params.N; step*
theorem leaves_spec : E.p.leaves ⦃ r => r.val = E.P.L ⦄ := by
  unfold params.Params.leaves; have := E.p_tau
  rcases E.cases with ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ <;> step*
  all_goals simp_all
attribute [local step] leaves_spec
theorem nodes_spec : E.p.nodes ⦃ r => r.val = 2 * E.P.L - 1 ⦄ := by
  unfold params.Params.nodes; have := E.p_tau
  rcases E.cases with ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ <;> step*
theorem leaf_node_spec (i j : Usize) (hi : i.val < E.tau) (hj : j.val < E.P.N i.val) :
    E.p.leaf_node i j ⦃ r => r.val = E.P.pos i.val j.val ⦄ := by
  unfold Params.N Params.d at hj
  unfold params.Params.leaf_node Params.pos; have := E.p_tau
  rcases E.cases with ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ <;> step*
  · simp_all; step*
  · split at hj <;> simp_all <;> (try split) <;> step* <;> simp_all <;> scalar_tac
theorem leaf_index_spec (i j : Usize) (hi : i.val ≤ E.tau) (hj : j.val < 2 ^ 12) :
    E.p.leaf_index i j ⦃ r => r.val = E.first i.val + j.val ⦄ := by
  unfold params.Params.leaf_index Env.first; have := E.p_tau
  rcases E.cases with ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ <;> step*
  all_goals simp_all; scalar_tac
theorem leaf_commitment_bytes_spec : E.p.leaf_commitment_bytes ⦃ r => 8 * r.val = E.P.ncom ⦄ := by
  rcases E.ell_cases with h | h <;> simp [params.Params.leaf_commitment_bytes, E.p_em, h]
@[step] theorem n_mask_spec : params.N_MASK ⦃ r => r.val = 10 ⦄ := by
  unfold params.N_MASK params.DEGREE; step*
theorem stream_bits_spec : E.p.stream_bits ⦃ r => r.val = E.P.lhat ⦄ := by
  have := E.sizes; have := E.p_ell
  unfold params.Params.stream_bits Params.lhat; step*
attribute [local step] leaf_commitment_bytes_spec
theorem signature_bytes_spec : E.p.signature_bytes ⦃ r => 8 * r.val = E.P.sigLen ⦄ := by
  have := E.p_ell; have := E.p_open; have := E.open_le
  unfold params.Params.signature_bytes params.N_MULT params.DEGREE Params.sigLen
  rcases E.ell_cases with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> have := E.p_tau <;>
    rcases E.cases with ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ <;> step*
  all_goals simp_all; scalar_tac
theorem constraints_spec : E.p.constraints ⦃ _ => True ⦄ := by
  have := E.sizes; have := E.p_ell
  unfold params.Params.constraints; step*
theorem tables_spec : E.p.tables ⦃ r => r = E.t ⦄ := by simp [E.tables]

end FaestRefine
