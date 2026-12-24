import Aggregate.Outer.Statement.Named
import Refine.Flat.Proof.Game.Carry
import Refine.Flat.Statement.Tables
import Aggregate.Flat.Statement.Digest
/-! # Facts on statements that both builds use -/
noncomputable section
namespace Refine.Flat
open Aeneas Aeneas.Std Classical Common Finset _root_.Aggregate Refine.Aggregate
open Aggregate.Flat (Addr addr Claim Table)
open Aggregate.Flat.Ring (Stream)

theorem bytes_slice {b : Bytes} (h : b.length ≤ 2 ^ 31) : bytes (slice b).val = b := by
  rw [slice_val, List.take_of_length_le h, bytes, List.map_map]
  exact List.map_id'' (fun x => Fin.ext ((byte_mk _).trans (Nat.mod_eq_of_lt x.2))) b
theorem terms_slice : bytes (slice Tables.terms).val = Tables.terms :=
  bytes_slice (by simp [Tables.terms, Tables.bytes])
theorem constants_slice : bytes (slice Tables.constants).val = Tables.constants :=
  bytes_slice (by simp [Tables.constants, Tables.bytes])

theorem verdict_accepted {nk o count} {placed accepts : Prop} (h : verdict nk o count placed accepts = .accepted) :
    placed ∧ accepts := by
  unfold verdict at h
  split_ifs at h with h1 h2 h3 h4
  exact ⟨h3, h4⟩
theorem card_signers (nk : ℕ) (o : Bytes) : #(signersOf nk o) ≤ nk :=
  (card_filter_le _ _).trans_eq (card_range nk)
theorem index_mem (x : Claim) {j : ℕ} (h : j < #x.signers) : x.index j ∈ x.signers := by
  have hl : j < (x.signers.sort (· ≤ ·)).length := by rwa [length_sort]
  rw [Claim.index, List.getD_eq_getElem _ _ hl]
  exact (mem_sort _).1 (List.getElem_mem hl)
theorem cut_index (x : Aggregate.Flat.Shown) (T : Table) {j : ℕ} (h : j < #x.signers) :
    x.cut T (addr (x.key (x.index j))) = T (addr (x.key (x.index j))) :=
  if_pos (List.mem_map.2 ⟨_, (mem_sort _).2 (index_mem x.toClaim h), rfl⟩)
theorem under_self (M : Table) (x : Aggregate.Flat.Shown) : Aggregate.Flat.Under M (M, x) := fun _ _ => rfl
theorem source_read : Aggregate.Flat.Ring.source.read = Aggregate.Flat.Ring.read := by dsimp only [Aggregate.Flat.Ring.source]
/-- The tests of admission by the digest. -/
theorem admitted_of {T : Addr → Stream} (x : Aggregate.Flat.Shown) (hk : #x.signers ≤ 1024) (h : Placed T x.keys x.signers) :
    #x.signers ≤ 1024 ∧ Set.InjOn (fun i => addr (x.key i)) x.signers ∧
      ∀ α ∈ x.places, (Aggregate.Flat.Ring.source.read (T α)).isSome := by
  refine ⟨hk, h.1, fun α hα => ?_⟩
  obtain ⟨i, hi, e⟩ := List.mem_map.1 hα
  have := h.2 i ((mem_sort _).1 hi)
  rw [← e, source_read]
  exact this
theorem places_length (x : Aggregate.Flat.Shown) : x.places.length = #x.signers := by
  rw [Aggregate.Flat.Shown.places, List.length_map, length_sort]
theorem pairs_of {α : Type} {l : List Usize} {s : Finset ℕ} (h : l.map (·.val) = s.sort (· ≤ ·)) (f : ℕ → α) :
    (l.map fun i => f i.val) = (s.sort (· ≤ ·)).map f := by
  rw [← h, List.map_map]; rfl

/-- Two statements that give one name, one list, one cell for the key and one rest have one check. -/
theorem verify_congr {T : Iop.Compile.Sorts} {Stmt I : Type} (X : Outer.Check T Stmt) (key : T.Val → I) [Fintype T.Val] [Nonempty T.Val]
    (names : Stmt → T.Keys) {x y : Stmt} (π : X.Pf) (h0 : names x = names y) (h1 : X.list x = X.list y) (h2 : X.name x π = X.name y π) (h3 : X.rest x π = X.rest y π) :
    (X.named names key).system.verify x π = (X.named names key).system.verify y π := by
  simp only [Outer.Check.named, Outer.Check.under, Outer.Check.keyed, Outer.Compiled.system, h0, h1, h2, h3]

/-! ## The three ways to answer frames -/

variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {U : ℕ} {Play In : Type} {w : ℕ}
  [Fintype (Slice U8)] [Fintype Block] {Φ : Framing In} (hi : Φ.withStreams.Inj) (hw : ∀ c, Φ.width c ≤ w)
  (i : Fintype (In → Fin w → Iop.Word)) (n : Nonempty (In → Fin w → Iop.Word))
include hi hw

theorem unif_plain {τ : Type} (l : PMF τ) (k : Sha → Aggregate.Closed Prop) :
    (sample (@unif _ i n) >>= fun G => sample l >>= fun _ => sample (unif Sha) >>= fun r =>
      k (Φ.patch (fun c => padded (G c)) r)).Same (sample (unif Sha) >>= k) :=
  (Prog.Same.right _ fun _ => Prog.Same.sample_const _ _).trans (Framing.patch_unif (Φ := Φ) hi.left hw i n k)
theorem unif_fixed {τ : Type} (l : PMF τ) (T : Addr → Stream) (k : Sha → Aggregate.Closed Prop) :
    (sample (@unif _ i n) >>= fun G => sample l >>= fun _ => sample (unif Sha) >>= fun r =>
      k (Φ.withStreams.patch (both G T) r)).Same (sample (unif Sha) >>= fun h => k (withStreams T h)) := by
  simp only [Framing.patch_both hi]
  exact unif_plain hi hw i n l fun h => k (withStreams T h)
theorem unif_read (j : Fintype (Addr → Stream)) (m : Nonempty (Addr → Stream)) (k : Sha → Aggregate.Closed Prop) :
    (sample (@unif _ i n) >>= fun G => sample (@unif _ j m) >>= fun T => sample (unif Sha) >>= fun r =>
      k (Φ.withStreams.patch (both G T) r)).Same (sample (unif Sha) >>= k) := by
  refine (Prog.Same.sample_swap _ _ _).trans ?_
  simp only [Framing.patch_both hi]
  refine (Prog.Same.right _ fun T => Framing.patch_unif (Φ := Φ) hi.left hw i n fun h => k (withStreams T h)).trans ?_
  simp only [Framing.withStreams_eq]
  exact Framing.patch_unif Framing.empty_inj.right (fun _ => le_rfl) j m k

end Refine.Flat
