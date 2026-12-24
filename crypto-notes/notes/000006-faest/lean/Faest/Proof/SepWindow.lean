import Faest.Proof.SepDefs
import Faest.Proof.SufWalk2
/-! A leaf commitment under a key with unknown inputs. -/
namespace Faest.Sep
open Prog hiding pure bind
open Ctx Ideal
variable {C : Ctx}

theorem pts_prg_nodup (iv : Block) (t : Nat) {m : Nat} (hm : nblk m ≤ 8) : (Tree.pts iv (prgSet t m)).Nodup := by
  simp only [Tree.pts, prgSet, List.map_map]
  refine List.pairwise_map.2 (List.nodup_range.imp_of_mem fun {a b} h h' hne e => hne ?_)
  have := List.mem_range.1 h
  have := List.mem_range.1 h'
  have e := (pi_append_inj e).2
  rw [BitVec.add_right_inj] at e
  have := congrArg BitVec.toNat e
  simp only [BitVec.toNat_ofNat] at this
  omega

theorem blocks_of_prg (E : C.Ciph) {m : Nat} (hm : m = 128 * nblk m) (iv t k) :
    (Tree.pts iv (prgSet t m)).map (E.enc k) =
      (List.range (nblk m)).map fun j => ((C.withE E).prg k iv t m).extractLsb' (128 * j) 128 := by
  simp only [Tree.pts, prgSet, List.map_map]
  refine List.map_congr_left fun j hj => ?_
  have := List.mem_range.1 hj
  ext i hi
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_extractLsb', prg,
    suf_getLsbD_joinBlocks _ _ (by omega), show (128 * j + i) / 128 = j by omega, show (128 * j + i) % 128 = i by omega]
  simp [hi]

theorem prg_window {K : Type} [Enum K] {m n : Nat} (hm : m = 128 * nblk m) (h8 : nblk m ≤ 8) {T : Tab C.P.lam 128} (hT : WF T)
    {r iv t} (hf : ∀ e ∈ T, e.k = r → e.x ∉ Tree.pts iv (prgSet t m)) (hc : cnt r T + 8 ≤ n) (hn : n < 2 ^ 128)
    (key : BitVec m → K) (P : BitVec m → Prop) (hP : ∀ s s', P s → P s' → key s = key s' → s = s') :
    cexp T (fun E => ind (P ((C.withE E).prg r iv t m))) ≤ card K * (1 / (2 ^ 128 - n) ^ nblk m) := by
  classical
  let S (k : K) : BitVec m := if h : ∃ s, P s ∧ key s = k then h.choose else 0
  have hl : (Tree.pts iv (prgSet t m)).length = nblk m := by simp [Tree.pts, prgSet]
  refine Rat.le_trans (cexp_mono (g := fun E => lsum Enum.elems fun k => ind ((Tree.pts iv (prgSet t m)).map (E.enc r) =
    (List.range (nblk m)).map fun j => (S k).extractLsb' (128 * j) 128)) fun E _ _ => ?_) ?_
  · refine Rat.le_trans (ind_mono fun h => ?_) (ind_exists_le _ _)
    refine ⟨key ((C.withE E).prg r iv t m), Enum.complete _, ?_⟩
    have ex : ∃ s, P s ∧ key s = key ((C.withE E).prg r iv t m) := ⟨_, h, rfl⟩
    rw [blocks_of_prg E hm, show S _ = _ from (dite_eq_left ex).trans (hP _ _ ex.choose_spec.1 h ex.choose_spec.2)]
  · rw [cexp_lsum]
    refine lsum_le_length_mul fun k _ => ?_
    rw [← hl]
    exact cexp_window hT (pts_prg_nodup iv t h8) hf (by omega) hn _

theorem full_unique (he : C.P.em = false) (uh : BitVec (3 * C.P.lam)) {s s' : BitVec (4 * C.P.lam)}
    (h : (C.leafHash uh (s.extractLsb' 0 _) (s.extractLsb' C.P.lam _)).setWidth C.P.ncom =
      (C.leafHash uh (s'.extractLsb' 0 _) (s'.extractLsb' C.P.lam _)).setWidth C.P.ncom)
    (h0 : s.extractLsb' 0 C.P.lam = s'.extractLsb' 0 C.P.lam) : s = s' := by
  have hn : C.P.ncom = 3 * C.P.lam := by simp [Params.ncom, he]
  rw [h0] at h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases c : i < C.P.lam
  · simpa [c] using congrArg (·.getLsbD i) h0
  · have a1 : i - C.P.lam < C.P.ncom := by omega
    have a2 : i - C.P.lam < 3 * C.P.lam := by omega
    have := congrArg (·.getLsbD (i - C.P.lam)) h
    simp only [leafHash, BitVec.getLsbD_setWidth, a1, decide_true, Bool.true_and] at this
    change (_ ^^^ _ : BitVec _).getLsbD _ = (_ ^^^ _ : BitVec _).getLsbD _ at this
    simp only [BitVec.getLsbD_xor, Bool.xor_right_inj, BitVec.getLsbD_extractLsb', a2, decide_true, Bool.true_and,
      show C.P.lam + (i - C.P.lam) = i by omega] at this
    exact this

theorem commit_window (h : Good C) {T : Tab C.P.lam 128} (hT : WF T) {r iv i} (uh : BitVec (3 * C.P.lam)) (y : C.Com)
    (hf : ∀ e ∈ T, e.k = r → e.x ∉ leafIns C iv i) {n : Nat} (hc : cnt r T + 8 ≤ n) (hn : n < 2 ^ 128) :
    cexp T (fun E => ind (((C.withE E).leafCommit uh iv i r).2 = y)) ≤
      (if C.P.em then 1 else 2 ^ C.P.lam) * (1 / (2 ^ 128 - n) ^ nblk ((if C.P.em then 2 else 4) * C.P.lam)) := by
  have hl := h.lam
  unfold leafIns at hf
  cases he : C.P.em
  · simp only [he, Bool.false_eq_true, ite_false] at hf ⊢
    have := prg_window (K := C.Key) (m := 4 * C.P.lam) (by unfold nblk; omega) (by unfold nblk; omega) hT hf hc hn
      (·.extractLsb' 0 C.P.lam)
      (fun s => (C.leafHash uh (s.extractLsb' 0 _) (s.extractLsb' C.P.lam _)).setWidth C.P.ncom = y)
      fun s s' a b c => full_unique he uh (a.trans b.symm) c
    rw [card_bitVec, Rat.natCast_pow] at this
    refine Rat.le_trans (cexp_mono fun E _ _ => ind_mono fun e => ?_) this
    simp only [leafCommit, he, Bool.false_eq_true, ite_false] at e
    exact e
  · have hn' : C.P.ncom = 2 * C.P.lam := by simp [Params.ncom, he]
    simp only [he, ite_true, ← hn'] at hf ⊢
    have := prg_window (K := Unit) (m := C.P.ncom) (by unfold nblk; omega) (by unfold nblk; omega) hT hf hc hn
      (fun _ => ()) (· = y) fun s s' a b _ => a.trans b.symm
    refine Rat.le_trans (cexp_mono fun E _ _ => ind_mono fun e => ?_) this
    simp only [leafCommit, he, ite_true] at e
    exact e

theorem window (h : Good C) : Window C := fun T r uh iv i y hT hf => by
  refine ⟨fun hc => Rat.le_trans (commit_window h hT uh y hf (n := 2 ^ 127 + 8) (by omega) (by omega)) ?_,
    fun hc => Rat.le_trans (commit_window h hT uh y hf (n := 2 ^ 64 + 8) (by omega) (by omega)) ?_⟩ <;>
  · have hl := h.lam
    generalize C.P.em = b
    generalize C.P.lam = l at hl
    rcases hl with rfl | rfl | rfl <;> cases b <;> decide +kernel

end Faest.Sep
