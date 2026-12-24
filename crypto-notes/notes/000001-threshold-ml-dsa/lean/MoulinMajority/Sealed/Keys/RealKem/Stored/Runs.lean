import MoulinMajority.Sealed.Keys.RealKem.Stored.Control
import MoulinMajority.Sealed.Keys.RealKem.Stored.Test
import MoulinMajority.Sealed.Keys.RealKem.Witness.Signs
import MoulinMajority.Sealed.Keys.Stored.Swaps
/-! # The two controls, in the scheme with the stand-in for the KEM -/
noncomputable section
namespace MoulinMajority.Sealed.Keys.Seen
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval fixed_bind fixed_map)
open MoulinMajority.Sessions (types Memory)
open MoulinMajority.Sealed.Seen (needsAt tagsAt On sent put_at Stand)
open MoulinMajority.Witness hiding honest Keys Ready Signs Hands Stored Named
open Shared.Games Moulin.Proof

section
open Keys.Seen.Stand (Mute mute_each mute_tell stand)
variable {G : Setup} {W : Wire G}
theorem mute_toEach (s x) : Mute (toEach W s x) := mute_each fun _ => by split_ifs; exacts [mute_tell .., trivial]
theorem mute_hashed (x) : Mute (hashed W x) := ⟨rfl, fun _ => trivial⟩
theorem mute_with (f p t) : Mute (meetWith W f p t) := (mute_toEach ..).bind fun _ => Mute.bind (mute_each fun _ => ⟨rfl, fun _ => trivial⟩) fun _ =>
  (mute_hashed _).bind fun _ => (mute_hashed _).bind fun _ => (mute_toEach ..).bind fun _ => trivial
theorem mute_on (p t) : Mute (meetOn W p t) := mute_with (fun _ c => c) p t
theorem mute_reply (dec t s b x) : Mute (replyOn W dec t s b x) := Mute.bind (mute_each fun _ => by unfold openIn; split; exacts [trivial, ⟨rfl, fun _ => trivial⟩, trivial]) fun _ =>
  Mute.bind (mute_each fun _ => mute_hashed _) fun _ => (mute_hashed _).bind fun _ => trivial
theorem mute_round (dec p t b x) : Mute (roundOn W dec p t b x) := (mute_reply ..).bind fun _ => (mute_toEach ..).bind fun _ => trivial
theorem mute_rounds (dec p t n x) : Mute (roundsOn W dec p t n x) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ih.bind fun _ => mute_round ..
theorem mute_swapping (dec N f) : Mute (swapping W dec N f) :=
  ((((mute_with ..).bind fun _ => mute_rounds ..).bind fun _ => mute_round ..).bind fun _ => mute_round ..).bind fun _ => trivial
theorem mute_bent (dec δ i p t x) : Mute (bentOn W dec δ i p t x) := (mute_reply ..).bind fun _ => by
  dsimp only; split
  exacts [(mute_hashed _).bind fun _ => (mute_toEach ..).bind fun _ => trivial, (mute_toEach ..).bind fun _ => trivial]
theorem mute_bending (dec N δ i) : Mute (bending W dec N δ i) := ((((mute_on ..).bind fun _ => mute_rounds ..).bind fun _ => mute_round ..).bind fun _ => mute_round ..).bind fun _ => by
  split
  · exact ((((mute_on ..).bind fun _ => mute_rounds ..).bind fun _ => mute_bent ..).bind fun _ => mute_round ..).bind fun _ => (mute_reply ..).bind fun _ =>
      (mute_toEach ..).bind fun _ => trivial
  · trivial
theorem splits {o} {p : Prog (Threshold.Move (RealKem.real stand W)) Threshold.Move.Reply Unit} {y}
    (my : y ∈ (fixed o ((Model.static fun c => c.T - 1 : Model (RealKem.real stand W)).play G.corrupt fun _ => p)).support)
    (f : (RealKem.Caught (kept (RealKem.plain y.2)) (fun ρ => o (.inl (.inl (.a ρ)))) ∨ Unpaired (RealKem.plain y.2)) ∧ Budget (RealKem.plain y.2).log ∧ Capped (RealKem.plain y.2).log) :
    0 < RealKem.reach stand W (RealKem.split true) fun _ => p := by
  have via {α : Type} (p : Box.X α) : fixed o (p.via fun z => .ask (.inl (.inl z)) .ret) = fixed (fun z => o (.inl (.inl z))) p := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg q.bind (funext ih)
    | ask x k ih => exact ih _
  rw [RealKem.reach, Model.adv, MoulinMajority.Threshold.pr_lazy]
  refine ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 (Moulin.Base.Four.Wit.Walk.Walk.lazy (full o) (MoulinMajority.Witness.walk_of_mem_fixed o _ ?_) _ nofun))
    (PMF.apply_ne_top _ _)
  rw [fixed_map, Model.game, fixed_bind]
  refine (PMF.mem_support_map_iff ..).2 ⟨True, (PMF.mem_support_bind_iff ..).2 ⟨y, my, ?_⟩, by simp⟩
  show True ∈ (fixed o (RealKem.split true () (RealKem.plain y.2))).support
  rw [RealKem.split, fixed_bind, via, RealKem.fixed_test, PMF.pure_bind]
  exact (PMF.mem_support_pure_iff ..).2 (eq_true ⟨f.1.imp_left decide_eq_true, f.2.1, fun _ => f.2.2⟩).symm
theorem twin_kept {c : Config (layered W)} {c'} (h : Keys.Seen.Stand.Twin c c') : kept (RealKem.plain c') = kept c ∧ (Unpaired (RealKem.plain c') ↔ Unpaired c) := by
  simp only [kept, Unpaired, h.log, h.state, and_self]
end
theorem real_bends : RealKem.Bends := by
  obtain ⟨key, cy, W, dec, T, N, home, t0, c0, hW, made⟩ := made_with
  let t := th key
  let key' : KeyInfo := { key with runNo := code 1, committee := 1 }
  let M (t' : Task (trio 2)) (rid : Dig) := t' = .keygen 0 ∧ rid = 0 ∨ t' = t ∧ rid = 1
  let i₀ : Party (trio 2) := ⟨0, by decide⟩
  have h₀ : i₀ ∈ (trio 2).members 0 := by decide
  refine ⟨Keys.Seen.Stand.stand, trio 2, W, dec, Keys.Seen.Stand.zeroed (table Chain.table T 0), N, i₀, key, key', fun j => curve 1 cy ((trio 2).point j), Keys.Seen.Stand.stand_sized, Keys.Seen.Stand.stand_fail, trio_ok 2, rfl, hW, by decide, by decide, home, rfl, rfl, fun _ _ _ _ => rfl, fun δ hδ => ?_⟩
  intro p
  refine (fun (P Q : Prop) (a : Q → P) (b : Q) => And.intro (a b) b) _ _ (fun h n => ?_) fun o like nc => ?_
  · obtain ⟨y, my, bud, cap, -, f⟩ := h _ (fun _ _ => rfl) fun _ _ _ _ => rfl
    exact splits my ⟨.inl (f.2 n), bud, cap⟩
  replace like := Keys.Seen.Stand.akin_zeroed like
  obtain ⟨x₀, c₀, d, P, b, E, r₀, -, n₀⟩ := made o like M (.inl ⟨rfl, rfl⟩) fun _ c => c
  have f := akin_flat like
  have hw := akin_wide like
  have hM : M t 1 := .inr ⟨rfl, rfl⟩
  obtain ⟨x, c₅, u, q, v, r₅, n₅, last⟩ := six_bent f hW hw n₀.tidy home c0 hM (akin_name like _)
    (fun _ _ _ => (akin_streams like ..).trans (if_neg one_ne)) n₀.recs n₀.free
    (fun i r => ⟨(n₀.line i r).1, fun k m => have z : r = 0 := ((n₀.line i r).2 k m).1.elim id id; ⟨.inl z, fun e => (one_ne (e.symm.trans z)).elim⟩⟩)
    (fun j m => look_up (l := (c₀.state j).2.records) (by rw [n₀.recs, if_pos m]; simp) (by rw [n₀.recs, if_pos m]; simp)) hδ i₀
  have all : everyone t = univ := trio2_union
  have apart (j) (m : j ∈ (trio 2).members 0) : j ∉ t.receivers := by show j ∉ (trio 2).members 1; revert j; decide
  have either (j : Party (trio 2)) : j ∈ (trio 2).members 0 ∨ j ∈ (trio 2).members 1 := by revert j; decide
  obtain ⟨sum, list, hl, hsum, r₆⟩ := reply_ran (W := W) n₅.carry t false c₅
  have : Nonempty (Memory (trio 2)) := ⟨{}⟩
  have : Nonempty (Seat (trio 2)) := ⟨⟨{ t := t, source := (0, 0), nonce := 0 }, fun _ => none, 0, 0⟩⟩
  choose! a ha st pm sh ag using fun i (m : i ∈ t.receivers) => n₅.seat i (all ▸ mem_univ i) fun e => e.2.1 m
  let E' : Party (trio 2) → Finset (Party (trio 2)) := within t.receivers ∅ fun _ => t.receivers
  have inner' (i) (m : i ∈ t.receivers) : ({ t := t, source := (0, 0), nonce := 0, memory := (a i).proc.memory } : Proc (trio 2)).waits ∧ ∃ m', (∀ th',
      eval (needsAt (inner o) i (bare _ i) 1 x.1 th') (replied i t (a i).proc.memory (a i).share 1 0 (joint t (everyone t) false fun _ => {}) (handedTo t false (fun _ => {}) i)
        fun j => tagsAt (inner o) 0 x.1 (fun _ => everyone t) (fun _ => {}) j i) = ((.sent {}, tagsAt (inner o) 0 th' E' (fun _ => {}) i), m', some (key', δ))) ∧
      m'.batch.isSome := by
    obtain ⟨ev, s, k, z, k', e, sp, bd, ec, nx, z0⟩ := last i m
    rw [joint_blank]
    exact (late_inner (q' := fun _ => .send { echo := t.receivers } k') (b' := fun _ => {}) (pm i m) ev (l := 0) (fun s' k'' e' => by
      cases e.symm.trans e'
      exact ⟨by rw [sp]; rfl, bd.symm, rfl, fun _ w => ⟨ec ▸ w, rfl⟩, by rw [nx]; rfl, by rw [nx, ← z0]; rfl⟩) ⟨_, _, rfl, if_pos m, rfl⟩ slim_blank).imp_right
      fun ⟨m', a, b, _⟩ => ⟨m', a, b⟩
  choose! wt m' ev hb using inner'
  obtain ⟨y₇, c₇, a₇, z₇, r₇, t₇, -, w₇, -, s₇⟩ := answers (p := 1) (d := 5) (b' := fun _ => {}) (y' := tagsAt (inner o) 0 _ E' fun _ => {}) (z := fun _ => some (key', δ)) f hW hw n₅.tidy
    (show t.receivers = _ from rfl) (fun _ _ _ (e : th key = _) => nomatch e) hM
    (fun i m => ⟨ha i m, st i m, wt i m⟩) hl (fun i _ => hsum i (all ▸ mem_univ i)) rfl (fun i m => ⟨ev i m _, hb i m, slim_blank⟩)
    fun j m => ⟨rfl, if_neg (by rw [show E' j = ∅ from if_neg m]; exact notMem_empty _)⟩
  have run : ran o (bending W dec N δ i₀) ⟨⟨([], ()), []⟩, fun _ => ((0, 0), {}), {}⟩ = ((), c₇) := by
    refine (ran_then o r₀).trans ?_
    rw [find_one (b := key) (fun i y m => by rw [(n₀.said i).1] at m; split_ifs at m <;> cases m; rfl)
      ⟨i₀, List.mem_finRange _, (n₀.said i₀).1.trans (if_pos h₀)⟩]
    exact (ran_then o r₅).trans ((ran_then o r₆).trans ((ran_then o r₇).trans rfl))
  have recs (j) : (c₇.state j).2.records.map (fun z => (z.1, z.2.1)) = [if j ∈ (trio 2).members 0 then (key, curve 1 cy ((trio 2).point j)) else (key', δ)] := by
    have one {z : Option (Record (trio 2))} {y} (e : z.map (fun x => (x.1, x.2.1)) = some y) : z.toList.map (fun x => (x.1, x.2.1)) = [y] := by
      cases z <;> cases e; rfl
    rw [w₇.desk]
    by_cases m : j ∈ (trio 2).members 0
    · rw [if_neg (apart j m), n₅.recs, if_pos m, if_pos m]
    · have m' : j ∈ t.receivers := (either j).resolve_left m
      rw [if_pos m', List.map_append, one (s₇ j m').2.2.1, n₅.recs, if_neg m, if_neg m]; rfl
  have held (x) : x ∈ kept c₇ ↔ x.1 ∈ (trio 2).members 0 ∧ x.2 = (key, curve 1 cy ((trio 2).point x.1)) ∨ x.1 ∈ (trio 2).members 1 ∧ x.2 = (key', δ) := by
    rw [mem_kept, and_iff_right (t₇.clear.clean _), ← List.mem_map (f := fun z : Record (trio 2) => (z.1, z.2.1)), recs, List.mem_singleton]
    by_cases m : x.1 ∈ (trio 2).members 0
    · rw [if_pos m]; exact ⟨fun e => .inl ⟨m, e⟩, fun e => e.elim (·.2) fun e => (apart _ m e.1).elim⟩
    · rw [if_neg m]; exact ⟨fun e => .inr ⟨(either _).resolve_left m, e⟩, fun e => e.elim (fun e => (m e.1).elim) (·.2)⟩
  have one (P : Dig → Prop) (x) (h : ∀ y, P y → y = x) : {y | P y}.ncard ≤ 1 := (Set.ncard_le_ncard (t := {x}) h).trans (Set.ncard_singleton x).le
  have bud : Budget c₇.log := fun t' rid w => by
    have g (r) : Good c₇.log i₀ r := ⟨t₇.clear.clean _, by rw [w₇.ages, if_neg (apart i₀ h₀)]; exact (n₅.line i₀ r).1⟩
    rcases t₇.marks t' rid w with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [⟨i₀, mem_union_left _ h₀, g _⟩, ⟨i₀, mem_union_left _ h₀, g _⟩]
  have cap : Capped c₇.log := ⟨one _ 0 fun y ⟨_, w⟩ => (t₇.marks _ y w).elim (·.2) (nomatch ·.1), one _ 1 fun y ⟨_, _, _, w⟩ => (t₇.marks _ y w).elim (nomatch ·.1) (·.2)⟩
  obtain ⟨-, tw, -⟩ := Keys.Seen.Stand.twin_ran f nc (mute_bending (W := W) dec N δ i₀) Keys.Seen.Stand.twin_start
  rw [run] at tw
  refine ⟨_, Keys.Seen.Stand.play_mem rfl p, ?_⟩
  intro g
  have k : kept g = kept c₇ := (twin_kept tw).1
  rw [show g.log = c₇.log from tw.log, k]
  refine ⟨bud, cap, held, Iff.trans ?_ (torn_iff (A := fun ρ => o (.inl (.inl (.a ρ)))) home t0 c0 rfl held)⟩
  refine ((RealKem.testIsExact _ _ _ (trio_ok 2)).trans (or_iff_left fun ⟨x, mx, n, _⟩ => n (i₀, key, curve 1 cy ((trio 2).point i₀)) ((held _).2 (.inl ⟨h₀, rfl⟩)) ?_ ?_)).symm
  · rcases (held x).1 mx with ⟨-, u⟩ | ⟨-, u⟩ <;> rw [u]
  · refine lt_of_lt_of_le ?_ (card_le_card (s := (trio 2).members 0) fun j m => RealKem.mem_holders.2 ⟨home ▸ m, _, (held (j, key, curve 1 cy ((trio 2).point j))).2 (.inl ⟨m, rfl⟩)⟩)
    show (trio 2).f key.committee < _
    rw [home]; decide
theorem real_swaps : RealKem.Swaps := by
  obtain ⟨key, cy, W, dec, T, N, home, -, -, hW, made⟩ := made_with
  refine ⟨Keys.Seen.Stand.stand, trio 2, W, dec, Keys.Seen.Stand.zeroed (table Chain.table T 0), N, key, ct₀, Keys.Seen.Stand.stand_sized, Keys.Seen.Stand.stand_fail, trio_ok 2, rfl, hW, by decide, fun _ _ _ _ => rfl, fun φ => ?_⟩
  intro changed p
  refine (fun (P Q : Prop) (a : Q → P) (b : Q) => And.intro (a b) b) _ _ (fun h n => ?_) fun o like nc => ?_
  · obtain ⟨y, my, bud, cap, -, f⟩ := h _ (fun _ _ => rfl) fun _ _ _ _ => rfl
    exact splits my ⟨.inr (f.2 n), bud, cap⟩
  replace like := Keys.Seen.Stand.akin_zeroed like
  obtain ⟨x, c, d, P, b, E, r, ring, n⟩ := made o like (fun t rid => t = .keygen 0 ∧ rid = 0) ⟨rfl, rfl⟩ φ
  let i₀ : Party (trio 2) := ⟨0, by decide⟩
  have h₀ : i₀ ∈ (trio 2).members 0 := by decide
  have run : ran o (swapping W dec N φ) ⟨⟨([], ()), []⟩, fun _ => ((0, 0), {}), {}⟩ = ((), c) := (ran_then o r).trans rfl
  have bud : Budget c.log := fun t' rid w => by
    obtain ⟨rfl, -⟩ := n.tidy.marks t' rid w
    exact ⟨i₀, mem_union_left _ h₀, n.tidy.clear.clean _, (n.line i₀ rid).1⟩
  have one (P : Dig → Prop) (h : ∀ y, P y → y = 0) : {y | P y}.ncard ≤ 1 := (Set.ncard_le_ncard (t := {0}) h).trans (Set.ncard_singleton _).le
  have cap : Capped c.log := ⟨one _ fun y ⟨_, w⟩ => (n.tidy.marks _ y w).2, one _ fun y ⟨_, _, _, w⟩ => (n.tidy.marks _ y w).2⟩
  have has (i) (m : i ∈ (trio 2).members 0) : ∃ y ∈ (c.state i).2.records, (y.1, y.2.1) = (key, curve 1 cy ((trio 2).point i)) :=
    List.mem_map.1 (by rw [n.recs, if_pos m]; exact .head _)
  have only' (i y) (m : y ∈ (c.state i).2.records) : i ∈ (trio 2).members 0 ∧ y.1 = key := by
    have : (y.1, y.2.1) ∈ _ := n.recs i ▸ List.mem_map_of_mem (f := fun z : Record (trio 2) => (z.1, z.2.1)) m
    split_ifs at this with v
    · exact ⟨v, congrArg Prod.fst (List.mem_singleton.1 this)⟩
    · cases this
  have name (i j y) (m : y ∈ (c.state i).2.records) (mj : j ∈ (trio 2).members 0) (ne : j ≠ i) :
      y.2.2 j = some (if i < j then (.keygen 0, ct₀, φ i ct₀) else (.keygen 0, φ i ct₀, ct₀)) := by
    rw [(ring i).2 y m, (only' i y m).2, home]
    exact (if_pos mj).trans (if_pos ⟨mem_union_left _ (only' i y m).1, mem_erase.2 ⟨ne, mj⟩⟩)
  have pair {i j y y'} (m : y ∈ (c.state i).2.records) (m' : y' ∈ (c.state j).2.records) (ne : j ≠ i) :
      (∃ h, y.2.2 j = some h ∧ y'.2.2 i = some h) ↔ φ i ct₀ = ct₀ ∧ φ j ct₀ = ct₀ := by
    rw [name i j y m (only' j y' m').1 ne, name j i y' m' (only' i y m).1 ne.symm]
    rcases lt_or_gt_of_ne ne with l | l <;> simp [l, l.not_gt, eq_comm, and_comm]
  have event : Unpaired c ↔ changed := by
    refine ⟨fun ⟨i, _, y, m, bad⟩ => by_contra fun w => ?_, fun ⟨i, mi, e⟩ => ?_⟩
    · have same (i) (m : i ∈ (trio 2).members 0) : φ i ct₀ = ct₀ := by_contra fun e => w ⟨i, m, e⟩
      rcases bad with bad | ⟨j, ne, -, y', m', -, bad⟩
      · exact bad (by rw [(only' i y m).2, home]; exact (only' i y m).1)
      · exact bad ((pair m m' ne).2 ⟨same i (only' i y m).1, same j (only' j y' m').1⟩)
    obtain ⟨j, mj, ne⟩ := exists_mem_ne (show 1 < #((trio 2).members 0) by decide) i
    obtain ⟨y, m, -⟩ := has i mi
    obtain ⟨y', m', -⟩ := has j mj
    exact ⟨i, n.tidy.clear.clean _, y, m, .inr ⟨j, ne, n.tidy.clear.clean _, y', m', (only' j y' m').2.trans (only' i y m).2.symm, fun u => e ((pair m m' ne).1 u).1⟩⟩
  obtain ⟨-, tw, -⟩ := Keys.Seen.Stand.twin_ran (akin_flat like) nc (mute_swapping (W := W) dec N φ) Keys.Seen.Stand.twin_start
  rw [run] at tw
  refine ⟨_, Keys.Seen.Stand.play_mem rfl p, ?_⟩
  intro g
  rw [show g.log = c.log from tw.log, show kept g = kept c from (twin_kept tw).1]
  exact ⟨bud, cap, fun i m => ⟨_, mem_kept.2 ⟨n.tidy.clear.clean _, has i m⟩⟩, (twin_kept tw).2.trans event⟩
end MoulinMajority.Sealed.Keys.Seen
