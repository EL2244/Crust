import Refine.RimeWider.Proof.Keygen.Setup.Whole
/-! # The call describe -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
namespace Describing
/-- The first party from 1 to n that fails a test, or 0. -/
def failing (q : ℕ → Prop) (n : ℕ) : ℕ := ((List.range' 1 n).find? (¬ q ·)).getD 0
theorem failing_succ (q : ℕ → Prop) (n : ℕ) : failing q (n + 1) = if failing q n = 0 ∧ ¬ q (n + 1) then n + 1 else failing q n :=
  first_succ q n
theorem blame_failing (ρ : Row) (q : ℕ → Prop) :
    blame ρ.parties q = if failing q ρ.N = 0 then .ok () else .error (.party (failing q ρ.N)) := blame_first (zero_not_party ρ) q
theorem misfit_spec (e : Values) (h : e.val.length ≤ 64) : keygen.misfit e
    ⦃ j => j.val = failing (fun j => ((owned e.val)[j - 1]!).length = 4160) e.val.length ⦄ := by
  unfold keygen.misfit keygen.misfit_loop
  refine index_loop _ (fun k (y : U16) => y.val = failing (fun j => ((owned e.val)[j - 1]!).length = 4160) k)
    _ _ _ _ (by simp) rfl ?_ ?_
  · intro k it it' y hk ek hy
    have hk : k.val < e.val.length := by simpa using hk
    simp only [keygen.misfit_loop.body, ek, bind_tc_ok]
    rw [failing_succ, ← hy]
    have own : ((owned e.val)[k.val + 1 - 1]!).length = (e.val[k.val]!).val.length := by
      rw [Nat.add_sub_cancel, getElem!_pos (owned e.val) _ (by simpa [owned] using hk), getElem!_pos e.val _ hk]; simp [owned]
    rw [own]
    split_ifs with c1 c2 c2
    all_goals try (refine (spec_ok _).2 ⟨_, rfl, ?_⟩; first | rfl | exact absurd (UScalar.eq_of_val_eq c2.1) c1)
    all_goals
      refine spec_bind (AllLive.Tie.slice_index e k hk) fun v hv => spec_bind ENROLMENT_spec fun n hn => ?_
      rw [← hv] at c2
      split_ifs with c3
    · simp only [lift, bind_tc_ok]
      exact spec_bind (cast16 k (by omega)) fun i hi => (spec_ok _).2 ⟨_, rfl, hi⟩
    · exact absurd (by scalar_tac) c2.2
    · exact absurd ⟨by rw [c1]; rfl, by scalar_tac⟩ c2
    · exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  · intro it it' y ek hy
    simp only [keygen.misfit_loop.body, ek, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hy⟩
theorem describe_loop_spec (e : Values) (h : e.val.length ≤ 64) (hl : ∀ v ∈ e.val, v.val.length = 4160) (out : alloc.vec.Vec U8)
    (ho : out.val.length = 69) : keygen.describe_loop ⟨0#usize, e.len⟩ e out
      ⦃ y => bytes y.val = bytes out.val ++ (owned e.val).flatten ⦄ := by
  have big := usize_big
  unfold keygen.describe_loop
  refine index_loop _ (fun k (y : alloc.vec.Vec U8) => y.val.length = 69 + 4160 * k ∧
    bytes y.val = bytes out.val ++ (owned (e.val.take k)).flatten) _ _ _ _ (by simp) ⟨by simpa using ho, by simp [owned]⟩ ?_ ?_
  · rintro k it it' y hk ek ⟨h1, h2⟩
    have hk : k.val < e.val.length := by simpa using hk
    simp only [keygen.describe_loop.body, ek, bind_tc_ok]
    refine spec_bind (AllLive.Tie.slice_index e k hk) fun v hv => ?_
    rw [getElem!_pos e.val _ hk] at hv
    have lv : v.val.length = 4160 := hl v (hv ▸ List.getElem_mem hk)
    refine spec_bind (extend_spec _ _ (by rw [deref_val]; omega)) fun z hz => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [hz, List.length_append, deref_val]; omega
    · rw [hz, bytes_append, deref_val, h2, List.take_add_one, List.getElem?_eq_getElem hk, ← hv]
      simp [owned]
  · rintro it it' y ek ⟨-, h2⟩
    simp only [keygen.describe_loop.body, ek, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h2⟩
theorem describe_call [rime_wider.Ext] {φ : Fns} (hX : Computes φ) {x : params.Row} {ρ : Row} (hF : Fills φ ρ) (e : Values)
    (h : IsRow x ρ) (h9 : ρ ∈ nine) :
    keygen.describe x e ⦃ (Gives Same · (describe φ ρ (owned e.val))) ⦄ := by
  have big := usize_big
  have hN := (tame h.listed).sizes.2.2.1
  have len : (owned e.val).length = e.val.length := by simp [owned]
  unfold keygen.describe describe
  refine spec_bind (parties_spec h) fun n hn => ?_
  split_ifs with c1
  · rw [need_bind_neg (by rw [len]; scalar_tac)]
    exact (spec_ok _).2 rfl
  have hl : e.val.length = ρ.N := by scalar_tac
  rw [need_bind_pos (by rwa [len])]
  refine spec_bind (misfit_spec e (by omega)) fun j hj => ?_
  have first := blame_failing ρ fun j => ((owned e.val)[j - 1]!).length = 4160
  rw [hl] at hj
  rw [← hj] at first
  split_ifs with c2
  · rw [first, if_neg (by scalar_tac), error_bind]
    exact (spec_ok _).2 rfl
  rw [if_pos (by scalar_tac)] at first
  rw [first, ok_bind]
  have all : ∀ v ∈ e.val, v.val.length = 4160 := fun v hv => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
    have := blame_ok first (k + 1) (mem_parties.2 (by omega))
    rwa [Nat.add_sub_cancel, getElem!_pos (owned e.val) _ (by omega), show ((owned e.val)[k]'(by omega)).length = e.val[k].val.length by
      simp [owned]] at this
  refine spec_bind (name_spec h) fun a ha => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (to_vec_spec _) fun out ho => spec_bind (digest_spec h hX) fun a1 ha1 => ?_
  rw [to_slice_val] at ho
  refine spec_bind (extend_spec _ _ (by rw [ho]; simp; omega)) fun out1 ho1 => ?_
  rw [to_slice_val, ho] at ho1
  refine spec_bind (describe_loop_spec e (by omega) all out1 (by rw [ho1]; simp)) fun out2 ho2 => ?_
  rw [ho1, bytes_append, ha, ha1] at ho2
  have served : Served φ (bytes out2.deref.val) := fun ρ' k => by
    have ⟨t1, t2⟩ := (tame h.listed).title
    rw [deref_val, ho2, List.append_assoc, List.take_left' t1, t2 h9] at k
    exact Option.some.inj k ▸ hF
  refine spec_bind (setup_keys_spec hX _ served) fun r hr => ?_
  rw [deref_val, ho2] at hr
  obtain ⟨s, d, rfl, e2, -⟩ | ⟨w, rfl, e2⟩ := hr.cases
  · rw [e2, ok_bind, branch_ok, bind_tc_ok]
    exact (spec_ok _).2 (ho2.trans (described e2).1.symm)
  · rw [e2, error_bind, branch_err, bind_tc_ok]
    dsimp only
    rw [from_err]
    exact (spec_ok _).2 rfl
end Describing
end Refine.RimeWider
