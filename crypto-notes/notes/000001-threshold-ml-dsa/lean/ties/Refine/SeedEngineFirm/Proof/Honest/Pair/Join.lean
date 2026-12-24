import Refine.SeedEngineFirm.Proof.Honest.Pair.Steps
import Refine.SeedEngineFirm.Proof.Honest.Fit
/-! # Join passes -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Pair
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Codes
open Refine.SeedEngineFirm.Desk (naming)
variable {x : Member} {P : Plan} {D : Desk} {out : Bytes} {aes : Cipher} {k : keys.Keys}

theorem naming_pass {bad : ℕ → Prop} {next} (h : ∀ j ∈ ranks P, ¬ bad j) : naming P D bad next = next := if_neg fun ⟨j, a, b⟩ => h j a b
/-- The own element of Join, and the entry. -/
def joinSum (aes : Cipher) (k : keys.Keys) (x : Member) : Vec := (x.words aes k 0)[0]!.scale (weightsAt x.plan.terms (preparers x.plan) x.me 0)
def joinEntry (aes : Cipher) (k : keys.Keys) (x : Member) : Bytes := (List.zipWith wholeBytes [.K] [joinSum aes k x]).flatten ++ x.secret joinNo
theorem start_is {c s q held coins} (e : Member.start aes k c s q held P coins = .ok (x, out)) : let id := firmName q held
    x.me = k.me.val ∧ x.views[0]! = id ∧ x.now = .Joining ∧ x.sent = [[]] ∧ out = commitOf (tallyName id 0 joinNo) id x.me (joinEntry aes k x) ∧
      x.tally = some ⟨tallyName id 0 joinNo, id, joinEntry aes k x, none, false⟩ := by
  unfold Member.start at e
  split at e <;> cases e
  exact ⟨rfl, rfl, if_neg nofun, rfl, rfl, rfl⟩
theorem fold_k {α : Type} (l : List α) (a : α → K) (z : K) :
    (l.map fun j => [Vec.k [a j]]).foldl (fun sum e => Vec.add sum e[0]!) (.k [z]) = .k [z + (l.map a).sum] := by
  induction l generalizing z with
  | nil => simp
  | cons j l ih => rw [List.map_cons, List.foldl_cons, List.map_cons, List.sum_cons, ← add_assoc, ← ih]; rfl
theorem map_at {α : Type} [Inhabited α] (h : FirmOk P) (f : ℕ → α) {i : ℕ} (hi : i ∈ ranks P) :
    ((listed (preparers P)).map f)[i]! = f (holder P i) ∧ holder P i ∈ listed (preparers P) := by
  have lt := (mem_ranks h).1 hi
  rw [holder_eq h lt, getElem!_pos _ i (by simpa using lt), List.getElem_map]
  exact ⟨rfl, List.getElem_mem lt⟩
/-- The words of Join cancel. -/
theorem join_cancels (h : FirmOk P) {setup seed} {k : ℕ → keys.Keys} (O : OneSetup P.terms setup seed (preparers P) k) (label : Bytes) :
    let word (j : ℕ) := wordOf aes (k j) label (preparers P) [askFor .K (wordCount (deg P) .K 1) (0, 1)] 0 j
    ∑ j ∈ members (preparers P), (weightsAt P.terms (preparers P) j 0).k *
      ∑ a ∈ Finset.range (256 / deg P), gen ^ a * (word j).ks.getD (256 / deg P * 0 + a) 0 = 0 := by
  intro word
  have small : wordCount (deg P) .K 1 = 256 / deg P ∧ 256 / deg P ≤ 256 := ⟨by simp [wordCount], Nat.div_le_self ..⟩
  have cnt : (askFor .K (wordCount (deg P) .K 1) (0, 1)).count.val = 256 / deg P := (word_val (by omega)).trans small.1
  have s0 : (askFor .K (wordCount (deg P) .K 1) (0, 1)).slots.1.val = 0 := word_val (by omega)
  have s1 : askSpan (askFor .K (wordCount (deg P) .K 1) (0, 1)) = 1 := word_val (by omega)
  have := (wordsCancel aes _ setup seed _ k label (preparers P) [askFor .K (wordCount (deg P) .K 1) (0, 1)] h.terms O ⟨O.1, by
    simp only [List.map_singleton, List.sum_singleton, cnt, cap_eq]; omega, fun a ha => by
      obtain rfl := List.mem_singleton.1 ha
      have := h.toFramed.slots_bounds.1
      have := h.parties.2.2.1
      exact ⟨nofun, by omega, by omega, by omega⟩⟩ 0 (by simp)).2 (Finset.Subset.refl _) 0 (by simp [s0]) (by simp [s0, s1])
  simp only [List.getElem!_cons_zero, cnt] at this
  replace this := congrArg Vec.ks this
  simp only [Finset.mul_sum, Nat.mul_zero, Nat.zero_add]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a ha => ?_
  have e := congrArg (·.getD a 0) this
  simp only [show askRing (askFor .K (wordCount (deg P) .K 1) (0, 1)) = .Bit from rfl, combine, Vec.zero, Vec.ks] at e
  rw [List.getD_eq_getElem _ _ (by simpa using ha), List.getD_eq_getElem _ _ (by simpa using ha), List.getElem_map, List.getElem_range,
    List.getElem_replicate] at e
  simp only [mul_left_comm _ (gen ^ a)]
  rw [← Finset.mul_sum]
  exact mul_eq_zero_of_right _ e

theorem joinPasses : JoinPasses := by
  intro aes P setup seed k c s q held coins m x h O U st
  have S := fun j hj => start_is (st j hj)
  dsimp only at S
  have pl := fun j hj => (start_posted h (st j hj)).1
  have on' := fun j hj => (start_posted h (st j hj)).2.1
  generalize firmName q held = id at S ⊢
  generalize hl : tallyName id 0 joinNo = label at S
  have me (j) (hj : j ∈ U) : (x j).me = j := (S j hj).1.trans (O.2 j (listed_toFinset _ ▸ List.mem_toFinset.2 hj)).2.2.1
  let e (j : ℕ) := joinEntry aes (k j) (x j)
  have opens (j) (hj : j ∈ U) : entryOf [.K] (e j) = some [joinSum aes (k j) (x j)] := entry_opens (join_each (pl j hj ▸ h) _) (secret_length ..)
  have len (f : ℕ → Bytes) : (U.map f).length = (ranks P).length := by rw [List.length_map, ranks_length h]
  have ne : U.map m ≠ [] := List.ne_nil_of_length_pos (by have := h.parties.2.2.1; rw [List.length_map, listed_length]; omega)
  have ok : ∀ j ∈ ranks P, ¬ (commitOf label id (holder P j) (U.map e)[j]! ≠ (U.map m)[j]! ∨ entryOf [.K] (U.map e)[j]! = none) := fun j hj => by
    obtain ⟨a, mem⟩ := map_at h e hj
    rw [a, (map_at h m hj).1, (S _ mem).2.2.2.2.1, me _ mem, opens _ mem]
    simp [e]
  have pass : ∃ v ∈ (U.map e).mapM (entryOf [.K]), Cancel [.K] v := by
    refine ⟨U.map fun j => [joinSum aes (k j) (x j)], mapM_some.2 (by
      rw [List.map_map, List.map_map]; exact List.map_congr_left opens), fun i hi => ?_⟩
    obtain rfl : i = 0 := by simpa using hi
    have := join_cancels (aes := aes) h O (wordLabel id 0 id)
    dsimp only at this
    rw [← listed_toFinset, List.sum_toFinset _ (listed_nodup _)] at this
    rw [List.map_congr_left (g := fun j => [Vec.k [_]]) fun j hj => by
      rw [joinSum, join_words (pl j hj ▸ h), pl j hj, me j hj, (S j hj).2.1]; rfl]
    exact (fold_k ..).trans (by rw [this, zero_add]; rfl)
  refine ⟨rootOf label id (U.map m), ⟨⟨id, some 0, fun _ => .none⟩, [id], [[]], U.map m, none, []⟩,
    fun j => { x j with tally := some ⟨label, id, e j, some (rootOf label id (U.map m)), true⟩, sent := (x j).sent.set 0 (e j) }, e,
    fun j => ((U.map e).eraseIdx (U.idxOf j)).flatten, ⟨⟨id, some 1, fun _ => .none⟩, [id], [U.map e], U.map m, some true, []⟩, ?_, fun j hj => ?_, ?_,
    rfl, rfl, fun j hj => ?_⟩
  · simp only [coordinateFirm, blank, len, ne_eq, not_true_eq_false, Nat.not_lt_zero, or_self, if_false, if_true, Desk.join]
    rw [naming_pass fun j hj => by rw [(map_at h m hj).1, (S _ (map_at h m hj).2).2.2.2.2.1]; exact not_not.2 (Desk.digest_length ..)]
    simp [hl, Except.toBool, Function.comp_def]
  · obtain ⟨-, -, now, se, -, t⟩ := S j hj
    refine ⟨{ x j with tally := some ⟨label, id, e j, some (rootOf label id (U.map m)), false⟩ }, ?_, ?_⟩
    · rw [Member.take, if_pos ⟨on' j hj, .inl now⟩, if_pos now, Member.joining, if_pos (by rw [se]; rfl), Member.takeRoot, t]
      simp [rootOf, Desk.digest_length, Member.ends, e, Functor.map, Except.map, pure, Except.pure]
    · rw [Member.send, if_neg (not_not.2 (on' j hj)), if_neg fun c => (nomatch now.symm.trans (show (x j).now = .Locked from c.1)), if_pos (by exact now)]
      rfl
  · simp only [coordinateFirm, len, ne_eq, not_true_eq_false, Nat.not_lt_zero, or_self, if_false, if_true, Desk.join, List.cons_ne_nil, ne]
    rw [naming_pass fun j hj => by rw [(map_at h e hj).1]; exact not_not.2 (join_bytes (by rw [opens _ (map_at h e hj).2]; nofun)), hl, Desk.listed,
      naming_pass ok]
    simp only [decide_eq_true pass, Except.toBool, id_eq, Desk.others]
    refine Prod.ext (congrArg Except.ok (List.ext_getElem (by rw [List.length_map, List.length_range, List.length_map, List.length_map]) fun i a b => ?_)) (by simp)
    rw [List.getElem_map, List.getElem_map, List.getElem_range, (listed_nodup _).idxOf_getElem]
  · have C := (Safe.start_good h (st j hj)).1
    have rk : rank (x j) = U.idxOf j := by rw [rank, pl j hj, me j hj]
    have hv := (rank_mem C).1
    dsimp only
    rw [← rk]
    refine (passes_iff (x := { x j with tally := some ⟨label, id, e j, some (rootOf label id (U.map m)), true⟩, sent := (x j).sent.set 0 (e j) })
      (label := label) (view := id) (commits := U.map m) C (pl j hj ▸ len e)
      (pl j hj ▸ len m) ?_ (pl j hj ▸ ok)).2 pass
    show some _ = some (Tally.mk label id (U.map e)[rank (x j)]! _ true)
    rw [(map_at h e (pl j hj ▸ hv)).1, ← pl j hj, (rank_mem C).2, me j hj]

end Refine.SeedEngineFirm.Honest.Pair
