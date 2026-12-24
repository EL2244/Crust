import Refine.SeedEngineFirm.Proof.HonestSearch.Pads
import Refine.SeedEngineFirm.Proof.HonestSearch.Parts
/-! # A true preparer at one row, under a claim on a key, and before each question -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {v : View R} {len : ℕ} {o : Own R} {log : ℕ → ℕ → Bytes} {W : Walk R}

theorem row_spared (h : Honestly C I v len o log) (all : W.asked = preparers v.P) (k : W.ask.kind = 4) (hk : W.ask.n[0]! ∈ Slots.order v.t)
    (hi : W.ask.n[1]! < (line v.P W.ask.n[0]!).count.val) {term : Prop} {before y} (hy : Among C v o W y)
    (ht : if term then before.getD (place v o) 0 = (lines C v)[W.ask.n[2]!]?.elim 0 (factor C · W.ask.n[1]!) * rowTerm C v (line v.P W.ask.n[0]!) W.ask.n[1]!
        (lanesOn C v (line v.P W.ask.n[0]!) W.ask.n[1]!) (W.factors.getD (place v o) [])
      else before.getD (place v o) 0 = formOn C v W.ask.n[0]! W.ask.n[1]! ((line v.P W.ask.n[0]!).slot.elim 0 (·.val))) :
    Spares C v o log (fun U => U = 2 ^ o.me ∧ ∃ F ∈ v.P.firm, ∃ a ∈ F.owners.val, a.1.val = W.ask.n[0]! ∧ a.2.val = o.me) (onRow C v W term before y) := by
  have me : o.me ∈ members W.asked := all ▸ h.faithful.keys.1
  have ix : (listed W.asked).idxOf o.me = place v o := all ▸ place_idx h
  have ea := hy.2 me
  simp only [answer, k, if_pos (And.intro hk hi), Option.some.injEq] at ea
  refine spares_reading (c := lanesOn C v (line v.P W.ask.n[0]!) W.ask.n[1]!) hy.1 (fun _ => ?_) fun c lc hc => ?_
  · have := takeAll_same h _ (h.faithful.values.2 _ hk _ hi)
    rwa [lanesOn, List.flatMap_map, ea, List.length_map, ← List.map_const'] at this
  replace hc := ix ▸ hc me
  have rk : ByRank v.P c := lc.trans (all ▸ hy.1)
  refine spares_naming (fun b => absurd (names_bit b).2 ?_) fun _ => ?_
  · rw [place_idx h, hc]
    split at ht <;> simp only [*, if_true, if_false, ne_eq, not_not]
    exact agree_self h _ _
  split
  · next a e =>
    obtain ⟨la, ea⟩ := List.mem_zipIdx' (List.mem_of_find?_eq_some e)
    refine spares_descend h ((column_length ..).trans rk) (congrArg some ?_)
    rw [column_at, hc, lanesOn, List.getD_eq_getElem _ _ (by simpa using la), List.getElem_map, ← ea]
  refine spares_naming (fun b => ?_) fun _ => ?_
  · cases e : (v.P.firm.elim [] (·.owners.val)).find? (·.1.val = W.ask.n[0]!) with
    | none => rw [e] at b; simp at b
    | some a =>
      rw [e, Option.elim_some, Nat.testBit_two_pow, decide_eq_true_eq] at b
      have m := List.mem_of_find?_eq_some e
      cases f : v.P.firm with
      | none => simp [f] at m
      | some F => exact ⟨by rw [Option.elim_some, b], F, rfl, a, by simpa [f] using m, by simpa using List.find?_some e, b⟩
  split
  · next p e =>
    split
    swap; · exact spares_order
    refine spares_pads ?_
    rw [List.getD_eq_getElem _ _ (by simpa using place_lt h), List.getElem_mapIdx, hc, ← getElem!_pos (listed (preparers v.P)) _ (place_lt h), place_at h]
    exact h.faithful.rows _ hk p e _ hi
  · exact spares_order
theorem sworn_spared {board q a b} {y : List Bytes} {E} (two : (members W.asked).card = 2) (hw : W.wait = .claim q a b) (tr : Truthful C v o log W) (hy : o.me ∈ members W.asked → let z := if (listed W.asked).idxOf o.me = 0 then a else b
      ∃ sig, y[(listed W.asked).idxOf o.me]! = z ++ sig ∧ sig ≠ [] ∧ Claimed board o.setup q ⟨o.me, z, sig⟩) :
    Spares C v o log E (onSworn W board o.setup q a b y) := by
  refine spares_naming (fun t => absurd ?_ (names_bit t).2) fun z => ⟨?_, nofun, nofun, nofun⟩
  swap
  · obtain ⟨i, j, e⟩ := List.length_eq_two.1 ((listed_length W.asked).trans two)
    have ne : i ≠ j := by simpa [e] using listed_nodup W.asked
    obtain ⟨-, -, a1, -⟩ := not_not.1 fun k => names_pos (j := 0) (by simp [e]) k z
    obtain ⟨-, -, b1, -⟩ := not_not.1 fun k => names_pos (j := 1) (by simp [e]) k z
    simp only [Truthful, hw] at tr
    have mem : ∀ l ∈ [i, j], l ∈ members W.asked := fun l m => mem_members.2 (mem_listed.1 (e ▸ m))
    simp only [Truthful, e, List.getElem!_cons_zero, List.getElem!_cons_succ, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at a1 b1 tr ⊢
    refine ⟨ne, ⟨a1, fun k => ?_⟩, b1, fun k => ?_⟩
    · simpa [← k] using tr (k ▸ mem i (by simp))
    · simpa [← k, ne, List.idxOf_cons] using tr (k ▸ mem j (by simp))
  have m := (names_bit t).1
  obtain ⟨sig, e, ne, cl⟩ := hy (mem_members.2 (mem_listed.1 m))
  have l := cl.2.1
  dsimp only
  rw [e, getElem!_pos (listed W.asked) _ (List.idxOf_lt_length_of_mem m), List.getElem_idxOf, List.take_left' l, List.drop_left' l]
  exact ⟨by rw [List.length_append, show _ = valueBytes q from l]; exact Nat.lt_add_of_pos_right (List.length_pos_iff.2 ne), rfl, cl⟩
theorem mapM_isSome {α β : Type} {f : α → Option β} {l : List α} (h : ∀ a ∈ l, (f a).isSome) : (l.mapM f).isSome := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨x, ex⟩ := Option.isSome_iff_exists.1 (h a (.head _))
    obtain ⟨y, ey⟩ := Option.isSome_iff_exists.1 (ih fun b m => h b (.tail _ m))
    simp [List.mapM_cons, ex, ey]
/-- A pair that holds j is j and one other. -/
theorem pair_of_two {U j : ℕ} (hU : U < 2 ^ 32) (two : (members U).card = 2) (m : j ∈ members U) : ∃ l, l ≠ j ∧ U = 2 ^ j + 2 ^ l := by
  obtain ⟨a, b, e⟩ := List.length_eq_two.1 ((listed_length U).trans two)
  have s := names_all U hU
  have nd := listed_nodup U
  have m' := mem_listed.2 (mem_members.1 m)
  rw [e] at s nd m'
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at s
  have ne : a ≠ b := by simpa using nd
  rcases List.mem_pair.1 m' with rfl | rfl
  exacts [⟨b, ne.symm, s.symm⟩, ⟨a, ne, by rw [← s, add_comm]⟩]
/-- Each question but those on keys has a true answer. -/
theorem answered (h : Honestly C I v len o log) (ok : W.Ok C v) (tr : Truthful C v o log W) (me : o.me ∈ members W.asked)
    (h1 : ∀ q a b, W.wait ≠ .claim q a b ∧ ∀ x y, W.wait ≠ .key q x y) (h2 : W.wait ≠ .over) : (answer C v o W.ask).isSome := by
  have w := ok.wait
  cases hw : W.wait <;> simp only [Truthful, hw] at tr w
  · simp [answer, tr.1]
  · simp [answer, tr.1, w.2.1]
  · rcases w with ⟨k, -, -, S, eS, lt, le⟩ | ⟨k, -, -, lt, le⟩ | ⟨k, hF, eU, two, -, lt, le⟩
    · replace eS := Option.mem_def.1 eS
      simp only [answer, k, eS, Option.bind_some, onCut, if_pos (And.intro lt le)]
      split <;> rw [Option.isSome_map] <;> refine mapM_isSome fun a m => ?_
      · rw [part_eq h eS]; rfl
      · obtain ⟨z, ez, -⟩ := h.faithful.values.1 _ _ _ S eS a (List.mem_of_mem_drop (List.mem_of_mem_take m))
        simp [Option.mem_def.1 ez]
    · simp only [answer, k, if_pos (And.intro lt le), Option.isSome_some]
    · have q : C.whole = .F ∧ ∃ l, l ≠ o.me ∧ W.ask.n[0]! = 2 ^ o.me + 2 ^ l := ⟨hF, pair_of_two (by
        rw [← eU, ← ok.ask.2.2]; exact Nat.and_le_right.trans_lt (by unfold preparers; scalar_tac)) two (eU ▸ me)⟩
      simp only [answer, k, dif_pos q, onPair, ← q.2.choose_spec.2, if_pos (And.intro lt le), Option.isSome_some]
  · simp only [answer, tr.1, if_pos (And.intro (List.mem_of_getElem? w.2.2.1) w.2.2.2), Option.isSome_some]
  · simp only [answer, tr.1, if_pos (And.intro tr.2.1 w.2.2.2.2), Option.isSome_some]
  · obtain ⟨k, pd, c, ec, hs⟩ := tr
    replace ec := Option.mem_def.1 ec
    have t : c.load.senders.testBit o.me := by rw [(carrier_facts h.facts w.2.1 ec).2.2.2.1, ← w.2.2.1]; exact (mem_members.1 me).2
    obtain ⟨_, -, hs, -⟩ := hs t
    simp only [answer, k, if_pos (And.intro pd w.2.2.2.2), onPads, ec, Option.bind_some, if_pos t, Option.isSome_map]
    refine mapM_isSome fun a m => ?_
    by_cases p : c.load.Packed
    · obtain ⟨⟨j, ej, -⟩, -⟩ := hs a (by rwa [if_pos p])
      simp [Option.mem_def.1 ej]
    · rw [entries_plain p] at m; cases m
  · have lk := h.test.parts.2.2 w.2.1
    simp only [answer, tr.1, if_neg w.2.1, onTies, Option.isSome_map]
    refine mapM_isSome fun a m => ?_
    obtain ⟨S, eS⟩ : ∃ S, sumOf C v a.1 a.2.1 a.2.2 = some S := by
      rcases List.mem_append.1 m with m | m
      · obtain ⟨b, mb, rfl⟩ := List.mem_map.1 m
        have := List.mem_product.1 (List.mem_filter.1 mb).1
        simp only [List.mem_range] at this
        simp [sumOf, this.1, this.2, lk]
      · split at m
        · next hF => obtain ⟨b, mb, rfl⟩ := List.mem_map.1 m; simp [sumOf, List.mem_range.1 mb, hF, lk]
        · cases m
    rw [eS, Option.bind_some, part_eq h eS]; rfl
  · exact absurd hw (h1 ..).1
  · next q _ _ => exact absurd hw ((h1 q [] []).2 _ _)
  · exact absurd hw h2

end Refine.SeedEngineFirm.Dispute
