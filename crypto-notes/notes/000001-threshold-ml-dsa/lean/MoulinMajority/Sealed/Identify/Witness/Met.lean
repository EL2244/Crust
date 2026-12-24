import MoulinMajority.Sealed.Identify.Witness
import MoulinMajority.Sealed.Identify.Witness.ReadsAll
import MoulinMajority.Sealed.Identify.Witness.Told
import MoulinMajority.Sealed.Identify.Proof.CountOpened
import MoulinMajority.Sealed.Identify.Proof.SeekCert
import MoulinMajority.Sealed.Identify.Proof.Top
import MoulinMajority.Sealed.Witness.Controls
import MoulinMajority.Witness.Packed.KeyN
/-! # The premises are met, and a false tag leaves a pair -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority.Witness Shared.Games Moulin.Proof
open MoulinMajority.Sessions (mine drive isStart startsBatch share)

/-- Four parties, one of them corrupt, with large caps. -/
def four : Setup := ⟨4, 2 ^ 40, 1, 2 ^ 30, 1, 2 ^ 40, {⟨0, by norm_num⟩}, fun _ => 0, fun j => j.val + 1, fun _ => 3, fun _ => .c32⟩
theorem four_all : four.members 0 = univ := by ext j; simp [Setup.members, four]
theorem four_ok : four.Ok := by
  refine ⟨fun j => ⟨Nat.le_add_left .., (show j.val < 4 from j.2).trans_le (by norm_num)⟩, fun ρ => ⟨fun a _ b _ h => Nat.succ_lt_succ h,
    (card_le_card inter_subset_right).trans (by simp [four, Setup.f]), ?_⟩⟩
  by_cases h : ρ = 0
  · subst h; exact .inr ⟨le_rfl, by rw [four_all]; decide, rfl⟩
  · exact .inl (eq_empty_of_forall_notMem fun j hj => h (mem_filter.1 hj).2.symm)
/-- Calls of oracles change no state, so a list of moves leads to the same state without them. -/
theorem drive_quiet {G : Setup} {o : Oracles} {z' : GameState G} (l : List (Move G)) : ∀ z, ((), z') ∈ (fixed o ((drive l).serve Sessions.core z)).support →
    ((), z') ∈ (fixed o ((drive (l.filter (!·.isOra))).serve Sessions.core z)).support := by
  induction l with
  | nil => exact fun _ => id
  | cons x l ih =>
    intro z m
    obtain ⟨r, d, w⟩ := (PMF.mem_support_bind_iff ..).1 ((fixed_bind ..) ▸ m : _ ∈ ((fixed o (Sessions.core x z)).bind fun r => fixed o ((drive l).serve Sessions.core r.2)).support)
    by_cases e : x.isOra
    · rw [List.filter_cons_of_neg (by simp [e])]
      rcases x with _ | _ | _ | _ | y | _ | _ | _ <;> try cases e
      obtain rfl : r = (o y, z) := (PMF.mem_support_pure_iff ..).1 d
      exact ih _ w
    · rw [List.filter_cons_of_pos (by simp [e])]
      exact (fixed_bind ..).symm ▸ (PMF.mem_support_bind_iff ..).2 ⟨r, d, ih _ w⟩
theorem met_free (M : ℕ) (hM : M ≤ 2 ^ 30) : ∃ (D : Form four Unit) (dec : Reader four) (M₀ S₀ : ℕ) (o : (z : Oracle four) → Oracle.Ans four z),
    Sessions.Room D.driver 0 M₀ S₀ M ∧ Reads D dec ∧ Reported D ∧ ∃ y ∈ (fixed o (layered D).setup).support, ∃ key ∈ y.1.1, 0 < four.f key.committee ∧
      #(four.members key.committee ∩ four.corrupt) = four.f key.committee ∧
      ∀ j ∈ four.members key.committee \ four.corrupt, Admits j (y.2.1 j).1.1 (.batch (four.members key.committee) key 4) := by
  let t : Task four := .keygen 0
  have all : t.parties = univ := four_all
  have ok : t.Ok := ⟨subset_rfl, ⟨⟨0, by decide⟩, all ▸ mem_univ _⟩, by rw [all]; decide, trivial⟩
  have three : #(hon t) = 3 := by rw [hon, all]; decide
  obtain ⟨δ, hδ⟩ := exists_dith
  obtain ⟨T, hT⟩ := More.key_table four_ok t ok rfl δ
  obtain ⟨xs, n, key, w, s, hp, hk⟩ := MoulinMajority.Packed.Wit.keyN_at four_ok t rfl ok (card_pos.1 (by omega)) (by rw [three]; decide) (by decide) hδ hT
  obtain ⟨-, l₀, no₀, st₀, m₀⟩ := Sessions.driven_path four_ok hp.1 Lineage.inv_init.duty fun a m => by
    obtain ⟨b, mb, rfl⟩ := List.mem_map.1 m
    obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem mb
    have lt : k < ((hon t).sort (· ≤ ·)).length := by rw [length_sort, ← hk.count]; exact hk'
    have := hk.half.runs _ ((mem_sort _).1 (List.getElem_mem lt))
    rw [numberedC, zero_add, List.Nodup.idxOf_getElem (sort_nodup ..), List.getElem?_eq_getElem hk'] at this
    exact ⟨0, by rw [Option.some.inj this]; exact runAt_t ..⟩
  obtain ⟨l, no, st, m, quiet⟩ : ∃ l : List (Move four), l.countP startsBatch = 0 ∧ l.countP isStart + 0 ≤ w.runs.length ∧
      ((), w, s) ∈ (fixed Chain.table ((drive l).serve Sessions.core GameState.init)).support ∧ l.countP Move.isOra = 0 :=
    ⟨l₀.filter (!·.isOra), Nat.le_zero.1 (no₀ ▸ List.filter_sublist.countP_le), le_trans (Nat.add_le_add_right List.filter_sublist.countP_le _) st₀, drive_quiet _ _ m₀,
      List.countP_eq_zero.2 fun x v => by simpa using (List.mem_filter.1 v).2⟩
  have home : key.committee = 0 := hk.home
  obtain ⟨W, dec, rd⟩ := reads_all four_ok (by decide)
  let D : Form four Unit := ⟨watching key l, fun _ _ => 3, W⟩
  let o : (z : Oracle four) → Oracle.Ans four z := fun | .inl z => Chain.table z | .inr x => x.law.support_nonempty.some
  let kept := s.stored.filter fun y => decide (y.2.1 = key)
  obtain ⟨c, -, held, -⟩ := hk.line
  have mem {j} (hj : j ∈ four.members key.committee \ four.corrupt) : j ∈ hon t := by rw [hon, all]; rwa [home, four_all] at hj
  obtain ⟨j₀, h₀⟩ := hk.holds.1
  have calls (c : Move four → Bool) : Law.Calls c D.driver (3 * l.length) := Law.calls_map.2 (Law.calls_mono (telling_calls c 1 (Bool.toNat_le _) l ..)
    (by have := List.countP_le_length (p := c) (l := l); omega))
  refine ⟨D, dec, _, 3, o, ⟨Law.calls_map.2 (Law.calls_mono (telling_calls _ 0 le_rfl l ..) (by omega)),
      Law.calls_map.2 (Law.calls_mono (telling_calls _ 0 le_rfl l ..) (by omega)), calls _,
      Law.calls_map.2 (Law.calls_mono (n := l.countP isStart + 2 * 0 * l.length) (by
        convert telling_calls isStart 0 le_rfl l [] false using 2; rename_i x; cases x <;> rfl) (by have := hk.count; omega)),
      by show 3 + 4 * M ≤ 2 ^ 40; omega, hM, by show 32 * M ≤ 2 ^ 40; omega⟩, rd _ _ rfl, told_sound rfl, ((kept.map (·.2.1), ()), fun i => ((mine kept i, fun _ => 0, 0), {}), ()), ?_, key,
    List.mem_map.2 ⟨_, List.mem_filter.2 ⟨held _ (mem h₀), by simp⟩, rfl⟩, by rw [home]; decide, by rw [home, four_all, univ_inter]; rfl, fun j hj => ?_⟩
  · show _ ∈ (fixed o (_ >>= _)).support
    rw [fixed_bind, Linking.Mch.fixed_via _ Chain.table o fun _ => rfl]
    refine (PMF.mem_support_bind_iff ..).2 ⟨_, told_path m ⟨_, hk.holds.2.1 _ h₀⟩, ?_⟩
    refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
    exact (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩
  · refine ⟨⟨subset_rfl, ⟨j, (mem_sdiff.1 hj).1⟩, ?_, le_rfl, by norm_num, dvd_rfl, .inl ⟨rfl, rfl⟩⟩, rfl, (mem_sdiff.1 hj).1, ?_⟩
    · show 3 ≤ #(four.members key.committee); rw [home, four_all]; decide
    · simp only [share, State.share, Task.parties, (mem_sdiff.1 hj).1, if_true, Option.isSome_map]
      exact List.find?_isSome.2 ⟨(j, key, _), List.mem_map.2 ⟨_, List.mem_filter.2 ⟨held _ (mem hj), by simp⟩, if_pos rfl⟩, by simp⟩
theorem met_at (M : ℕ) (hM : M ≤ 2 ^ 30) : ∃ (D : Form four Unit) (dec : Reader four) (n₀ M₀ S₀ : ℕ) (o : (z : Oracle four) → Oracle.Ans four z),
    Sessions.Room D.driver n₀ M₀ S₀ M ∧ Reads D dec ∧ Reported D ∧ ∃ y ∈ (fixed o (layered D).setup).support, ∃ key ∈ y.1.1, 0 < four.f key.committee ∧
      #(four.members key.committee ∩ four.corrupt) = four.f key.committee ∧
      ∀ j ∈ four.members key.committee \ four.corrupt, Admits j (y.2.1 j).1.1 (.batch (four.members key.committee) key 4) :=
  let ⟨D, dec, M₀, S₀, o, h⟩ := met_free M hM; ⟨D, dec, 0, M₀, S₀, o, h⟩
theorem met : Met := by
  obtain ⟨D, dec, n₀, M₀, S₀, o, room, rd, rp, rest⟩ := met_at (2 ^ 22) (by decide)
  refine ⟨four, D, dec, n₀, M₀, S₀, o, four_ok, rfl, room, rd, rp, fun B h h' => ?_, rest⟩
  have a (z) := Law.calls_mono ((counted_holds _ _ D dec B 64 _ _ h h').1 z) (show _ ≤ 2 ^ 82 by decide)
  have b (z) := Law.calls_mono ((counted_holds _ _ D dec B 64 _ _ h h').2 z) (show _ ≤ 2 ^ 22 by decide)
  have a₁ (z) := Law.calls_mono ((counted_opened_holds _ _ D dec B 64 _ _ h h').1 z) (show _ ≤ 2 ^ 82 by decide)
  have b₁ (z) := Law.calls_mono ((counted_opened_holds _ _ D dec B 64 _ _ h h').2 z) (show _ ≤ 2 ^ 22 by decide)
  have drop := Seek.drops four Unit D dec B 64
  have a₂ (z) : Law.Calls Threshold.Move.isOracle (B.traced dec 64 z) (2 ^ 82) := by have := a z; rw [← drop z] at this; exact Law.calls_map.1 this
  have b₂ (z) : Law.Calls (!Threshold.Move.isOracle ·) (B.traced dec 64 z) (2 ^ 22) := by have := b z; rw [← drop z] at this; exact Law.calls_map.1 this
  exact ⟨⟨a, (tools.meets _ _ _ _ _).1 _ _ a, b⟩, ⟨a₁, (tools.meets _ _ _ _ _).1 _ _ a₁, b₁⟩, gainsGrow.1 _, (tools.meets _ _ _ _ _).1 _ _ a₂, b₂, by decide⟩
theorem pairs : Pairs := fun G o a i j keys hedge marks S mj mS h => by
  have ne : j ≠ i := (mem_erase.1 mj).1
  refine ⟨?_, by simp [sorted, ne, mS]⟩
  have find (l : List (Party G)) (m : j ∈ l) : ((l.zip (l.map fun k => decide (k ≠ j))).find? (!·.2)).elim Word.nothing (.complaint ·.1) = .complaint j := by
    induction l with
    | nil => cases m
    | cons k l ih =>
      by_cases e : k = j
      · simp [e]
      · simpa [e] using ih ((List.mem_cons.1 m).resolve_left (Ne.symm e))
  have via (l : List (Party G)) : fixed o ((l.mapM fun k => want (.expects a.th k (marks k)) : Steps G _).via (Want.real i keys hedge)) =
      .pure (l.map fun k => decide (k ≠ j)) := by
    induction l with
    | nil => rfl
    | cons k l ih =>
      rw [List.mapM_cons, Common.via_bind, fixed_bind, show fixed o ((want (.expects a.th k (marks k))).via (Want.real i keys hedge)) = .pure (decide (k ≠ j)) from
        congrArg PMF.pure (decide_eq_decide.2 (h k)), PMF.pure_bind, Common.via_bind, fixed_bind, ih, PMF.pure_bind]; rfl
  rw [Proc.handed, Common.via_bind, fixed_bind, via, PMF.pure_bind, find (others (taggers a.t a.depth) i) ((mem_sort _).2 mj)]; rfl
end MoulinMajority.Sealed.Identify
