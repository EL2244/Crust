import Refine.Serac.Statement.Honest
import Refine.Serac.Proof.Seal
/-! # The coordinator takes the seals off -/
noncomputable section
namespace Refine.Serac.Proof.Honest
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Classical
open Refine.Serac.Proof.Sealing (covered_length stepTag_length)
open Refine.NunatakCores (Pads)
open Refine.NunatakCores.Proof (mem_listed)
open Refine.SeedEngine.Batch (listed)
open Common (Bytes)

theorem covered_twice (S d i j t b) : covered S d i j t (covered S d i j t b) = b := by
  rw [covered, covered_length, covered]
  refine List.ext_getElem (by simp [xorBytes, Mldsa.read]) fun k h1 h2 => Fin.ext ?_
  have lt (x y : Fin 256) : x.val ^^^ y.val < 256 := Nat.xor_lt_two_pow (n := 8) x.2 y.2
  simp [xorBytes, Nat.mod_eq_of_lt (lt _ _)]
theorem tags_length {g : ℕ → Bytes} (h : ∀ x, (g x).length = 32) : ∀ L : List ℕ, (L.flatMap g).length = 32 * L.length
  | [] => rfl
  | a :: L => by rw [List.flatMap_cons, List.length_append, h, tags_length h L, List.length_cons]; omega
theorem tag_at {g : ℕ → Bytes} (h : ∀ x, (g x).length = 32) : ∀ (L : List ℕ) (k : ℕ) (hk : k < L.length), ((L.flatMap g).drop (32 * k)).take 32 = g L[k]
  | a :: L, 0, _ => by simp [h]
  | a :: L, k + 1, hk => by
    rw [List.flatMap_cons, show 32 * (k + 1) = (g a).length + 32 * k by rw [h]; omega, List.drop_append, List.drop_of_length_le (by omega),
      Nat.add_sub_cancel_left, List.nil_append, tag_at h L k (by simpa using hk), List.getElem_cons_succ]
theorem others_idx {sh : key.Share} {layer S d k} (hk : k < (listed S).length) (e : sh.me.val = (listed S)[k]) :
    (padsOf sh layer S d).others = (listed S).eraseIdx k := by
  rw [← (listed_nodup S).erase_getElem k hk, (listed_nodup S).erase_eq_filter, ← e]
  exact List.filter_congr fun x _ => by by_cases c : x = sh.me.val <;> simp [padsOf, c]
theorem range_erase (L : List ℕ) {k : ℕ} (hk : k < L.length) : ((List.range L.length).erase k).map (L[·]!) = L.eraseIdx k := by
  have := List.nodup_range.erase_getElem (l := List.range L.length) k (by simpa)
  rw [List.getElem_range] at this
  rw [this, ← List.eraseIdx_map]
  congr 1
  exact List.ext_getElem (by simp) fun i a b => by simp [b]

theorem unseals_holds : Unseals := by
  intro g S sh layer d i b h
  have len := h.signers.length
  have z := h.row.sizes
  unfold unsealAll
  dsimp only
  split
  swap
  · exact List.map_congr_left fun j hj => by rw [sealMessage]; exact if_neg ((h.own j (mem_listed.1 hj)).1.symm ▸ ‹_›)
  rename_i on
  have form {k : ℕ} (hk : k < (listed S).length) : let j := (listed S)[k]
      sealMessage (sh j) (layer j) S d i (b j) = covered S d i j (((listed S).eraseIdx k).flatMap fun l => stepTag (layer j)[l]! (bytes g.kid.val) d i l j) (b j) ++
        ((listed S).eraseIdx k).flatMap fun l => stepTag (layer j)[l]! (bytes g.kid.val) d i j l := by
    obtain ⟨e1, e2, -⟩ := h.own _ (mem_listed.1 (List.getElem_mem hk))
    simp only [sealMessage, e1, if_pos on, others_idx hk e2, e2]
  have tail {k : ℕ} (hk : k < (listed S).length) (j) : (((listed S).eraseIdx k).flatMap fun l => stepTag (layer j)[l]! (bytes g.kid.val) d i j l).length =
      sealBytes g.profile i := by
    rw [tags_length fun _ => stepTag_length .., List.length_eraseIdx_of_lt hk, len, sealBytes, if_pos on]
  refine List.ext_getElem (by simp) fun k h1 h2 => ?_
  have hk : k < (listed S).length := by simpa using h2
  simp only [List.getElem_mapIdx, List.getElem_map, List.length_map, getElem!_pos (listed S) k hk]
  rw [form hk, List.length_append, tail hk, Nat.add_sub_cancel, List.take_left', ← range_erase _ hk, List.flatMap_map, List.flatMap_congr, covered_twice]
  swap
  · rfl
  intro c hc
  obtain ⟨ne, hc⟩ := List.nodup_range.mem_erase_iff.1 hc
  have hc := List.mem_range.1 hc
  have at' : (if c < k then k - 1 else k) < ((listed S).eraseIdx c).length := by rw [List.length_eraseIdx_of_lt hc]; split <;> omega
  rw [getElem!_pos (List.map _ _) c (by simpa), List.getElem_map, form hc, List.length_append, tail hc, Nat.add_sub_cancel, List.drop_append,
    List.drop_of_length_le (by omega), Nat.add_sub_cancel_left, List.nil_append, tag_at (fun _ => stepTag_length ..) _ _ at', getElem!_pos (listed S) c hc]
  have : ((listed S).eraseIdx c)[if c < k then k - 1 else k] = (listed S)[k] := by
    rw [List.getElem_eraseIdx]
    by_cases u : c < k
    · simp only [if_pos u, dif_neg (show ¬ k - 1 < c by omega), show k - 1 + 1 = k by omega]
    · simp only [if_neg u, dif_pos (show k < c by omega)]
  rw [this, h.keys _ (mem_listed.1 (List.getElem_mem hc)) _ (mem_listed.1 (List.getElem_mem hk))]

end Refine.Serac.Proof.Honest
