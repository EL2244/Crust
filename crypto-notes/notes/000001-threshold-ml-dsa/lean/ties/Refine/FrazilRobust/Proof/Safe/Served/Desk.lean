import Refine.SeedEngineFirm.Proof.Desk.Turn
import Refine.SeedEngineFirm.Proof.Desk.Tally
import Refine.SeedEngineFirm.Proof.Honest.Pair.Codes
/-! # What a desk holds after steps that pass -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.FrazilRobust.Proof.Served
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Codes Refine.SeedEngine.Batch.Proof.Relay Vectors
open Refine.SeedEngineFirm.Desk (naming sole partAt repliesAt shownAt)
open Refine.SeedEngineFirm.Proof.Desk
variable {P : Plan} {r p : ℕ} {m out : List Bytes} {x y : Desk}

/-- The replies and messages of all rounds that have a digest. -/
structure Filled (P : Plan) (x : Desk) : Prop where
  values : ∀ u l, x.publics u ≠ .lanes l
  replies : ∀ p < P.steps.val.length, (step P p).round.val < x.views.length → ∀ u ∈ (step P p).public, (x.publics u.val).There
  log : ∀ r, 1 ≤ r → r < x.views.length → x.log[r]!.length = (ranks P).length ∧ Good P r x.log[r]!
  join : if P.run then x.next ≠ some 0 else x.next ≠ some 0 → x.log[0]!.length = (ranks P).length
  more : x.more.length ≤ 16
theorem filled_new (g : Bytes) (h : if P.run then r ≠ 0 else r = 0) : Filled P ⟨⟨g, some r, fun _ => .none⟩, [], [], [], none, []⟩ :=
  ⟨nofun, by simp, by simp, by split <;> simp_all, by simp⟩

theorem bits_decode {d c : ℕ} {v : Vec} (h : v.ks.length = c) : (decode .Bit c (encode d .Bit v)).isSome := by
  have := unpack_pack (w := 1) (l := v.ks.map fun y => (pr d y).toNat) fun a k => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 k; exact Bool.toNat_lt _
  rw [unpack, List.length_map, h, Nat.mul_one, Nat.one_mul] at this
  exact Option.isSome_map.trans (Option.isSome_iff_exists.2 ⟨_, if_pos (Option.ite_none_right_eq_some.1 this).1⟩)
theorem told_sum {d c ring} (hm : Degree d) (L : List Vec) (z : Vec) (hz : Wide.Told d ring c z) (all : ∀ x ∈ L, Wide.Told d ring c x) :
    Wide.Told d ring c (L.foldl Vec.add z) := by
  induction L generalizing z with
  | nil => exact hz
  | cons x L ih => exact ih _ (hz.add hm (all x (by simp))) fun y hy => all y (by simp [hy])
/-- Each reply to a place reads back. -/
theorem shown_decodes (h : FirmOk P) (h1 : 1 ≤ r) (h2 : r ≤ rounds P) (hp : p ∈ places P r) :
    (decode (step P p).ring (step P p).count.val (shownAt P m r p)).isSome := by
  obtain ⟨i, hi, hk⟩ := home_exists h.laid h1 h2 hp
  have mem := shown_mem (m := m) h.carried h1 h2 hi hk
  have hl := load_mem hi
  have hm := h.toFramed.degree
  have ok := (h.toFramed.sized ((h.toFramed.mem_places h1 h2).1 hp).1).ring
  unfold repliesAt at mem
  dsimp only at mem
  split at mem
  · rename_i c
    simp only [openedOf, List.mem_map, List.mem_flatMap, List.mem_filter, Prod.mk.injEq] at mem
    obtain ⟨s, -, e, ⟨he, -⟩, rfl, q⟩ := mem
    rw [← q, ← (place_facts h.carried h1 h2 hl e he).2.1]
    have pr := points_ring h.carried h1 h2 hl c
    rw [← (place_facts h.carried h1 h2 hl e he).2.1] at pr
    generalize (step P e.1).ring = ring at *
    rcases pr with (rfl | rfl | rfl) | ⟨n, rfl⟩
    · exact bits_decode (unlaid_has (.inl (.inl rfl)) ..).2
    · rw [(Honest.Pair.told_of_has (.inl rfl) (unlaid_has (.inl (.inr (.inl rfl))) ..)).reads hm]; rfl
    · rw [(Honest.Pair.told_of_has (.inr (.inr (.inr (.inl (.inl rfl))))) (unlaid_has (.inl (.inr (.inr rfl))) ..)).reads hm]; rfl
    · have b := RingOk.bits (.inl ok)
      rw [unlaid, (Honest.Pair.told_numbers b.1 b.2 (by simp)).reads hm]; rfl
  · rename_i c
    obtain ⟨s, -, -⟩ := summed_single h.carried h1 h2 hl c
    obtain ⟨rfl, q⟩ := Prod.mk.inj (List.mem_singleton.1 mem)
    rw [q, s.ring, (told_sum hm _ _ (.zero ok) fun v hv => ?_).reads hm]
    · rfl
    · obtain ⟨j, -, e⟩ := List.mem_filterMap.1 hv
      exact .of_decode ok (s.ring ▸ (if_neg c).symm.trans e)
theorem kept_values (h : FirmOk P) {L : List ℕ} (hL : ∀ p ∈ L, p < P.steps.val.length) {v : ℕ → Vec} (t : ∀ u l, v u ≠ .lanes l) :
    ∀ u l, keptOf P r m L v u ≠ .lanes l := by
  induction L generalizing v with
  | nil => exact t
  | cons p L ih =>
    refine ih (fun q hq => hL q (by simp [hq])) fun u l => ?_
    dsimp only
    cases e : decode (step P p).ring (step P p).count.val (shownAt P m r p) with
    | none => exact t u l
    | some z =>
      have := has_of_decode (h.toFramed.sized (hL p (by simp))).ring e
      cases q : (step P p).public with
      | none => exact t u l
      | some a =>
        show update v a.val z u ≠ _
        rw [update_apply]
        split
        · rintro rfl; generalize (step P p).ring = ring at this; cases ring <;> cases this.1
        · exact t u l

/-- The entries of the reveals in round r, which cancel unless the tally has failed. -/
def Revealed (P : Plan) (r : ℕ) (m : List Bytes) (b : Bool) : Prop := ∃ c, revealIn P r = some c ∧
  (∀ j ∈ ranks P, entryOf (ringsOf P c) (tailsOf P r m)[j]! ≠ none) ∧
    (b = false → ¬ ∃ v ∈ (tailsOf P r m).mapM (entryOf (ringsOf P c)), Cancel (ringsOf P c) v)
/-- What a step that passes gives. -/
structure Stepped (P : Plan) (x : Desk) (m out : List Bytes) (y : Desk) : Prop where
  filled : Filled P y
  views : x.views.length ≤ y.views.length ∧ 0 < y.views.length ∧ y.views.length ≤ rounds P + 1
  replies : out.length = (ranks P).length ∧ ∀ b ∈ out, b.length ≤ (P.steps.val.map Batch.size).sum + 2 ^ 18
  passed : ∀ b ∈ y.passed, (P.run = false ∧ y.views.length = 1 ∧ y.log = [m] ∧ m.length = (ranks P).length ∧ ∀ a ∈ m, a.length = 64) ∨
    y.log[y.views.length - 1]! = m ∧ Revealed P (y.views.length - 1) m b
theorem others_le {n : ℕ} (h : ∀ a ∈ m, a.length = n) (hm : m.length ≤ 32) : ∀ b ∈ Desk.others m, b.length ≤ 32 * n := by
  intro b hb
  obtain ⟨v, -, rfl⟩ := List.mem_map.1 hb
  rw [flatten_length fun a k => h a (List.mem_of_mem_eraseIdx k), Nat.mul_comm]
  exact Nat.mul_le_mul_right _ ((List.length_eraseIdx_le ..).trans hm)
theorem sized_all {n : ℕ} (hm : m.length = (ranks P).length) (h : ∀ j ∈ ranks P, ¬ m[j]!.length ≠ n) : ∀ a ∈ m, a.length = n := fun a k => by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem k
  simpa [hj] using h j (by simpa [ranks] using hj.trans_eq hm)
theorem replied_le (h : FirmOk P) (h1 : 1 ≤ r) (h2 : r ≤ rounds P) (v : ℕ) :
    repliedTo P r v ≤ (P.steps.val.map Batch.size).sum ∧ (tails P r).2 ≤ 2 ^ 18 - 16 := by
  constructor
  · have e : P.steps.val.map Batch.size = (List.range P.steps.val.length).map fun p => Batch.size (step P p) :=
      List.ext_getElem (by simp) fun i a b => by simp only [List.getElem_map, List.getElem_range]; rw [step_eq (by simpa using a)]
    rw [e, repliedTo, h.toFramed.rounds r h1 h2]
    refine (List.sum_le_sum fun p hp => ?_).trans ((List.filter_sublist.map fun p => Batch.size (step P p)).sum_le_sum fun _ _ => Nat.zero_le _)
    rw [replied_eq h (List.mem_range.1 (List.mem_filter.1 hp).1)]
    split <;> omega
  · unfold tails
    have := members_le (preparers P)
    split
    · rename_i k e
      obtain ⟨a, b, -⟩ := rings_facts h (revealIn_some h e).1
      have s := eachBytes_le fun z k => (a z k).ok
      dsimp only
      split
      · omega
      · exact (Nat.mul_le_mul (show _ ≤ 31 by omega) (show _ ≤ 4 * 1312 + 32 by omega)).trans (by norm_num)
    · split <;> simp
theorem stepped (h : FirmOk P) (S : Sound P x) (F : Filled P x) (e : coordinateFirm P x m = (.ok out, y)) : Stepped P x m out y := by
  by_cases t : ∀ r ∈ x.next, m.length ≠ (ranks P).length ∨ rounds P + (if P.run then 0 else 1) < r
  · rw [step_order t] at e; cases e
  obtain ⟨r, en, t⟩ : ∃ r, x.next = some r ∧ ¬ (m.length ≠ (ranks P).length ∨ rounds P + (if P.run then 0 else 1) < r) := by
    simpa only [not_forall, exists_prop, Option.mem_def] using t
  have hr : r ≤ rounds P + 1 := by have := mt Or.inr t; split at this <;> omega
  have hm : m.length = (ranks P).length := not_not.1 (mt Or.inl t)
  have m32 : m.length ≤ 32 := by rw [hm, ranks_card h]; exact members_le _
  obtain ⟨o1, o2⟩ := S.starts en hr
  have vx : x.views.length ≤ max r 1 := by have := (S.turn r en hr).1; rcases this with a | a <;> simp [a]
  have O : Filled P (opened x) ∧ (opened x).passed = none := by
    unfold opened
    split
    · rename_i c
      have l : x.log = [] := List.length_eq_zero_iff.1 (by rw [S.logs.1, c]; rfl)
      have j := F.join
      refine ⟨⟨F.values, fun p hp k => ?_, fun r a b => by simp at b; omega, ?_, F.more⟩, rfl⟩
      · have := (h.steps p hp).2.2.2.1; simp at k; omega
      · split <;> rename_i q
        · rwa [if_pos q] at j
        · rw [if_neg q, l] at j
          intro k; have a : 0 = _ := j k; have := h.toFramed.preparers_card; rw [← ranks_card h] at this; omega
    · exact ⟨⟨F.values, F.replies, F.log, F.join, F.more⟩, rfl⟩
  have zn : (opened x).next = some r := by rw [← en]; unfold opened; split <;> rfl
  have oc := (opened_same (x := x)).1
  rw [step_eq' en t, Desk.moved] at e
  generalize opened x = z at *
  obtain ⟨F, zp⟩ := O
  have j := F.join
  have V : x.views.length ≤ z.views.length ∧ 0 < z.views.length ∧ z.views.length ≤ rounds P + 1 := by omega
  by_cases c0 : r = 0
  · subst c0
    have run : P.run = false := by by_contra c; simp [zn, show P.run = true by simpa using c] at j
    simp only [if_true, Desk.join] at e
    obtain ⟨_, q⟩ | ⟨g, q⟩ := naming_cases (P := P) (x := z) (m[·]!.length ≠ 64) _ <;> rw [q] at e
    · cases e
    have g := sized_all hm g
    have one : z.views.length = 1 := o1
    split at e
    · cases e
      refine ⟨⟨F.values, F.replies, F.log, ?_, F.more⟩, V, ⟨by simpa using hm, fun b hb => ?_⟩, by simp [zp]⟩
      · rename_i c; simp [run, zp, Except.toBool, ← oc, c]
      · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hb
        rw [rootOf, digest_length]; omega
    · unfold Desk.listed at e
      obtain ⟨_, q⟩ | ⟨-, q⟩ := naming_cases (P := P) (x := { z with log := z.log.set 0 m }) _ _ <;> rw [q] at e <;> cases e
      have l : z.log.set 0 m = [m] := by obtain ⟨a, e⟩ := List.length_eq_one_iff.1 o2; rw [e]; rfl
      refine ⟨⟨F.values, F.replies, fun r a (b : r < z.views.length) => by omega, by simp [run, l, hm], F.more⟩, V,
        ⟨by simp [Desk.others, hm], fun b hb => (others_le g m32 b hb).trans (by omega)⟩, fun _ _ => .inl ⟨run, one, l, hm, g⟩⟩
  rw [if_neg c0] at e
  have keep {w : Desk} (l : w.log[0]! = z.log[0]!) (n : w.next ≠ some 0) :
      if P.run then w.next ≠ some 0 else w.next ≠ some 0 → w.log[0]!.length = (ranks P).length := by
    split <;> rename_i q
    · exact n
    · rw [if_neg q, zn] at j; exact fun _ => l ▸ j (by simpa using c0)
  by_cases c1 : r ≤ rounds P
  swap
  · rw [if_neg c1, unlock_same] at e
    have q := congrArg Prod.fst e
    unfold Desk.unlock at q
    obtain ⟨_, a⟩ | ⟨g, a⟩ := naming_cases (P := P) (x := z) (m[·]!.length ≠ 32) _ <;> rw [a] at q
    · cases q
    obtain ⟨_, a⟩ | ⟨-, a⟩ := naming_cases (P := P) (x := z) _ _ <;> rw [a] at q <;> cases q
    cases (Prod.mk.inj e).2
    exact ⟨⟨F.values, F.replies, F.log, keep rfl (by split <;> simp [c0]), F.more⟩, V,
      ⟨by simp [Desk.others, hm], fun b hb => (others_le (sized_all hm g) m32 b hb).trans (by omega)⟩, by simp [zp]⟩
  rw [if_pos c1] at e
  have h1 : 1 ≤ r := by omega
  have o1 : z.views.length = r := by omega
  have o2 : z.log.length = r := by omega
  have one := fun v hv => (oneChain P z m r out (Desk.round P z m r).2 h h1 c1 hm (Prod.ext (Prod.mk.inj e).1 rfl) v hv).1
  obtain ⟨_, q⟩ | ⟨g, more, q⟩ := round_cases (P := P) (x := z) (m := m) (r := r) <;> rw [q] at e
  · cases e
  have lt : ∀ p ∈ places P r, p < P.steps.val.length := fun q hq => ((h.toFramed.mem_places h1 c1).1 hq).1
  have last : (z.log ++ [m])[r]! = m := by simp [← o2]
  obtain ⟨_, q⟩ | ⟨_, b, q, eo⟩ := ending_cases (P := P) (x := z) (m := m) (r := r) <;> rw [q] at e <;> cases e
  have lo : out.length = (ranks P).length := by simp [eo]
  have lv : (z.views ++ [chainOf P r m z]).length = r + 1 := by simp [o1]
  refine ⟨⟨kept_values h lt F.values, fun p hp k u hu => kept_there h lt ?_, fun i a k => ?_, keep ?_ (by split <;> simp [c0]), F.more⟩,
    ⟨by simp only [after, lv]; omega, by simp only [after, lv]; omega, by simp only [after, lv]; omega⟩, ⟨lo, fun a k => ?_⟩, fun c hc => .inr ?_⟩
  · simp only [after, lv] at k
    by_cases c : (step P p).round.val = r
    · have mem := (h.toFramed.mem_places h1 c1).2 ⟨hp, c⟩
      exact .inr ⟨p, mem, shown_decodes h h1 c1 mem, u, hu, rfl⟩
    · exact .inl (F.replies p hp (by omega) u hu)
  · simp only [after, lv] at k ⊢
    by_cases c : i = r
    · rw [c, last]; exact ⟨hm, g⟩
    · rw [show (z.log ++ [m])[i]! = z.log[i]! by simp [List.getElem?_append_left (show i < z.log.length by omega)]]
      exact F.log i a (by omega)
  · show (z.log ++ [m])[0]! = _
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (show 0 < z.log.length by omega), List.getElem!_eq_getElem?_getD]
  · obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem k
    have := one v (by simpa [ranks] using hv.trans_eq lo)
    have := replied_le h h1 c1 (holder P v)
    have := F.more
    rw [getElem!_pos out v hv, repliedFirm] at *
    omega
  · simp only [after, lv, Nat.add_sub_cancel]
    refine ⟨last, ?_⟩
    unfold Desk.ending at q
    cases k : revealIn P r <;> rw [k] at q
    · have := congrArg (·.2.passed) q
      simp only [Option.elim_none, after, zp] at this
      rw [← this] at hc; cases hc
    · unfold Desk.listed at q
      simp only [Option.elim_some] at q
      obtain ⟨_, a⟩ | ⟨g, a⟩ := naming_cases (P := P) (x := after P r m z) _ _ <;> rw [a] at q <;> cases q
      cases hc
      exact ⟨_, k, fun j hj n => g j hj (.inr n), fun n => by simpa using n⟩

end Refine.FrazilRobust.Proof.Served
