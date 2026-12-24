import Refine.Flat.Statement.Game
import Aggregate.Proof.Wp
import Refine.Flat.Proof.Witness.Bytes
import Fips204.Proof.Sample
import Aggregate.Flat.Proof.Frame
import Fips204.Witness.Main
/-! # A published key and signature as inputs, a table of streams that give pairs, and a game that is won -/
noncomputable section
namespace Refine.Flat.Witness
open Aeneas Aeneas.Std Classical Common Finset _root_.Aggregate Refine.Aggregate
open Fips204 (real ml65 verifyInternal)
open Fips204.Witness (verify65)

theorem hex_length (n N : ℕ) : (Fips204.Witness.hex n N).length = n := by simp [Fips204.Witness.hex, Fips204.integerToBytes]
theorem expands_of {pk M sig} (h : verifyInternal ml65 real .least pk M sig = some true) : Expands pk := by
  simp only [verifyInternal, Fips204.verifyMu, Bind.bind, pure] at h
  split_ifs at h with hl
  · cases h
  split at h
  · obtain ⟨A, a, -⟩ := Option.bind_eq_some_iff.1 h
    exact Option.isSome_iff_exists.2 ⟨A, Fips204.expandA_keeps _ .least ⟨221, 481, 1024, 814⟩
      (by simp [Fips204.Bound.Le, Fips204.Bound.least]) _ a⟩
  · cases h
theorem inputs {pk M : Bytes} (l : pk.length = 1952) (lm : M.length ≤ 2 ^ 31) :
    ∃ (list : Slice (Array U8 1952#usize)) (m : Slice U8), (list.val.map fun k => bytes k.val) = [pk] ∧ bytes m.val = M := by
  have e := bytes_slice (b := pk) (by omega)
  have le : (slice pk).val.length = 1952 := by simpa [bytes, l] using congrArg List.length e
  obtain ⟨a, ea⟩ : ∃ a : Array U8 1952#usize, a.val = (slice pk).val := ⟨.from _ (by simpa using le), Array.from_val ..⟩
  exact ⟨.from [a] (by scalar_tac), slice M, by simp [ea, e], bytes_slice lm⟩
theorem published : ∃ (list : Slice (Array U8 1952#usize)) (m : Slice U8),
    (list.val.map fun k => bytes k.val) = [verify65.pk] ∧ Holdable [verify65.pk] ∧
      verifyInternal ml65 real .least verify65.pk (bytes m.val) verify65.sig = some true := by
  obtain ⟨l1, l2, l3⟩ : verify65.pk.length = 1952 ∧ verify65.ctx.length = 133 ∧ verify65.msg.length = 961 := by
    simp only [verify65, hex_length, and_self]
  have h := Fips204.Witness.accepts_published.2.1
  generalize verify65 = c at *
  rw [Fips204.Witness.VerifyCase.Gives, Fips204.verify, if_neg (by omega)] at h
  obtain ⟨v, h1, h2⟩ := Option.map_eq_some_iff.1 h
  cases h2
  obtain ⟨list, m, e1, e2⟩ := inputs l1 (M := Fips204.integerToBytes 0 1 ++ Fips204.integerToBytes c.ctx.length 1 ++ c.ctx ++ c.msg)
    (by simp [l2, l3, Fips204.integerToBytes])
  exact ⟨list, m, e1, ⟨by simp, by simp, fun pk hp => List.mem_singleton.1 hp ▸ ⟨l1, expands_of h1⟩⟩, e2 ▸ h1⟩

theorem placed_zero (pk : Bytes) : Placed (fun _ _ => 0) [pk] {0} := by
  refine ⟨by simp, fun i _ => ?_⟩
  have : (Aggregate.Flat.Ring.kept fun _ => 0).length = 8211 := by
    rw [Aggregate.Flat.Ring.kept, List.filter_eq_self.2, Aggregate.Flat.Ring.draws, List.length_ofFn]
    intro d hd
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hd
    simp [Aggregate.Flat.Ring.pairAt]
  show (Aggregate.Flat.Ring.read fun _ => 0).isSome
  rw [Aggregate.Flat.Ring.read, if_neg (by omega)]
  rfl

theorem sized {keys : List Bytes} (hk : Holdable keys) {s : Finset ℕ} (h0 : s.Nonempty) (hs : s ⊆ range keys.length) (text sm) :
    Aggregate.Flat.Claim.Sized ⟨keys, s, text, sm⟩ := ⟨hk.2.1, h0, hs, fun pk h => ⟨(hk.2.2 pk h).1, _, (hk.2.2 pk h).2⟩⟩
theorem index_rank {x : Aggregate.Flat.Claim} {i : ℕ} (hi : i ∈ x.signers) : x.rank i < #x.signers ∧ x.index (x.rank i) = i := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((mem_sort (· ≤ ·)).2 hi)
  have hj' : j < #x.signers := by simpa using hj
  have e : x.index j = (x.signers.sort (· ≤ ·))[j] := List.getD_eq_getElem _ _ hj
  rw [← e, Aggregate.Flat.rank_index hj']
  exact ⟨hj', rfl⟩
theorem verdict_of {nk k : ℕ} {s : Finset ℕ} {c w count} (hc : c.length = 8 * k) (hs : s ⊆ range nk) (h0 : s.Nonempty)
    (hn : ∀ n ∈ count, n = nk) {placed accepts : Prop} (hp : placed) (ha : accepts) :
    verdict nk (objectOf nk s c w) count placed accepts = .accepted := by
  rw [verdict, if_neg (not_not.2 (laid_object hc hs)), signers_object hc hs, if_neg, if_neg (not_not.2 hp), if_pos ha]
  rintro (h | ⟨n, h1, h2⟩)
  exacts [h0.ne_empty h, h2 (hn n h1)]

theorem won {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} (F : Form Γ D) [Fintype (Slice U8)]
    [Fintype Block] : onBytes (F := F) (U := 1) (fun _ pk => .ok (some [(pk, [])])) id (fun pk => pure (pk 0)) = 1 := by
  rw [onBytes, chance_eq, show wp _ Aggregate.ind = 1 from ?_, ENNReal.toReal_one]
  simp only [contest, Aggregate.bind_eq, Aggregate.pure_eq, wp_bind, Prog.via, serve_ret, wp_ret]
  rw [← wp_const (sample (unif Sha)) 1]
  refine congrArg _ (funext fun _ => ?_)
  rw [← wp_const (each 1 fun _ => Γ.keygen) 1]
  refine congrArg _ (funext fun keys => ind_true fun r e => ?_)
  obtain rfl := Result.ok.injEq.mp e
  exact ⟨_, rfl, 0, _, List.mem_singleton_self _, rfl, List.not_mem_nil, List.not_mem_nil⟩
theorem failed {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} (F : Form Γ D) [Fintype (Slice U8)]
    [Fintype Block] : onBytes (F := F) (U := 0) (fun _ _ => .fail .panic) id (fun _ => pure ()) = 1 := by
  rw [onBytes, chance_eq, show wp _ Aggregate.ind = 1 from ?_, ENNReal.toReal_one]
  simp only [contest, Aggregate.bind_eq, Aggregate.pure_eq, wp_bind, Prog.via, serve_ret, wp_ret]
  rw [← wp_const (sample (unif Sha)) 1]
  refine congrArg _ (funext fun _ => ?_)
  rw [← wp_const (each 0 fun _ => Γ.keygen) 1]
  exact congrArg _ (funext fun keys => ind_true fun r e => by simp at e)

end Refine.Flat.Witness
