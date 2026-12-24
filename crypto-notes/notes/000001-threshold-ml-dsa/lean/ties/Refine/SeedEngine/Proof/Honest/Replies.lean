import Refine.SeedEngine.Statement.HonestRun
import Refine.SeedEngine.Proof.Honest.Bundles
import Refine.SeedEngine.Proof.Honest.Forms
import Refine.SeedEngine.Proof.Honest.Pads
import Refine.SeedEngine.Proof.Honest.Round
import Refine.SeedEngine.Proof.Honest.Terms
/-! # Replies show the values of the table -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Replies
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof.Relay
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {P : Plan}

theorem evaluate_congr {y y' : ℕ → Vec} (ring : Ring) (c : ℕ) (f : Form) (hs : f.star = none) (h : ∀ w ∈ formWires f, y w = y' w) :
    evaluate y ring c f = evaluate y' ring c f := by
  rw [Terms.evaluate_plain hs, Terms.evaluate_plain hs]
  have e : (f.linear.elim (.zero ring c) fun a => y a.val) = f.linear.elim (.zero ring c) fun a => y' a.val := by
    cases e : f.linear with
    | none => rfl
    | some a => exact h _ (by simp [formWires, e])
  rw [e]
  refine List.foldl_ext _ _ _ fun sum p hp => ?_
  rw [h p.1.val (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, by simp⟩)),
    h p.2.val (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, by simp⟩))]
theorem masked_congr {y y' : ℕ → Vec} {s : Step} {a b : Vec} (hs : ∀ f ∈ s.form, f.star = none) (hd : s.dot = none)
    (hm : ∀ w ∈ s.mask, y w.val = y' w.val)
    (hf : ∀ f ∈ s.form, ∀ w ∈ formWires f, y w = y' w) (hh : s.form = none → a = b) : masked y s a = masked y' s b := by
  unfold masked
  simp only [show ∀ y, pointsAt y s = _ from fun y => funext fun _ => Terms.pointsAt_none hd]
  have e : s.form.elim a (evaluate y s.ring s.count.val) = s.form.elim b (evaluate y' s.ring s.count.val) := by
    cases e : s.form with
    | none => exact hh e
    | some f => exact evaluate_congr _ _ f (hs f e) (hf f e)
  simp only [e]
  cases e : s.mask with
  | none => rfl
  | some w => simp only [Option.elim, hm w e]

theorem sender_target (h : OnFields P) {p j : ℕ} (hp : p < P.steps.val.length) (hj : j ∈ members (step P p).senders.val) :
    j ∈ allTargets P ∧ Sends (step P p) j := by
  simp only [members, Finset.mem_filter, Finset.mem_range] at hj
  exact ⟨mem_listed.2 ⟨hj.1, by simp [Nat.testBit_or, h.sender_prepares hp hj.2]⟩, hj.2⟩

variable {aes k r g x x' m} {T : Table} (S : Sending aes P k r g x x' m) (hr : r ≤ rounds P)
include S hr
/-- What a sender has tested before its message. -/
theorem owed {j : ℕ} (hj : j ∈ allTargets P) {p : ℕ} (hp : p ∈ places P r) (hs : Sends (step P p) j) :
    (∀ f ∈ (step P p).form, ∀ w ∈ formWires f, ((x j).mem.points w).There) ∧ (x j).Owed p ∧
      ((step P p).packed = none → p ∈ (x j).mine) := by
  obtain ⟨y, e1, -⟩ := S.round hj hr
  obtain ⟨s1, s2, -⟩ := S.state j hj
  obtain ⟨a, b, -⟩ := Party.round_ok (s1 ▸ S.plain) (by rw [s1]; omega) e1
  rw [s1, s2] at a b
  rw [S.me hj] at a
  refine ⟨a p hp hs, b p hp, fun c => ?_⟩
  rw [Party.mine, s1, s2, S.me hj]
  exact List.mem_filter.2 ⟨hp, by simp [hs, c]⟩

theorem place_facts {p : ℕ} (hp : p ∈ places P r) : 1 ≤ r ∧ p < P.steps.val.length := by
  have := Bundles.round_pos S
  exact ⟨this, ((S.plain.mem_places this hr).1 hp).1⟩

/-- The points of the form less the mask share the value of the table. -/
theorem masked_shares (cov : ∀ j ∈ allTargets P, T.Covers j (x j).mem) {p : ℕ} (hp : p ∈ places P r) (hw : Weighted (step P p)) {d : ℕ}
    (hd : P.terms.f.val ≤ d)
    (wires : ∀ w ∈ (step P p).mask.toList.map (·.val) ++ (step P p).form.elim [] formWires,
      Shares P (step P p).ring (step P p).count.val (step P p).slot.val (step P p).senders.val P.terms.f.val (T.points · w) (T.values w))
    (hand : (step P p).form.elim (Shares P (step P p).ring (step P p).count.val (step P p).slot.val (step P p).senders.val d
      (fun j => (x j).mem.handed p) (T.handed p)) fun f => f.products.val ≠ [] → 2 * P.terms.f.val ≤ d) :
    Shares P (step P p).ring (step P p).count.val (step P p).slot.val (step P p).senders.val d
      (fun j => masked (x j).mem.points (step P p) ((x j).mem.handed p)) (T.shown P p) := by
  have lt := (place_facts S hr hp).2
  have F := (formShares_holds P (fun j => ⟨T.points j, T.values, T.publics, (x j).mem.handed, []⟩) T.values (step P p).slot.val
    (step P p).senders.val S.plain p lt fun a ha => wires a.val (by simp [show (step P p).mask = some a from ha])).1 d (T.handed p) hd (by
      cases e : (step P p).form with
      | none => simpa only [e, Option.elim] using hand
      | some f =>
        simp only [e, Option.elim] at hand wires ⊢
        exact ⟨hand, fun w hw => wires w (List.mem_append_right _ hw)⟩)
  have ni : ∀ i, (step P p).kind ≠ .Input i := fun i c => by
    rcases hw with e | e | ⟨t, e⟩ <;> rw [c] at e <;> cases e
  refine F.congr (fun j hj => ?_) ?_
  · obtain ⟨t, s⟩ := sender_target S.plain lt hj
    obtain ⟨o1, o2, o3⟩ := owed S hr t hp s
    refine masked_congr (fun _ => S.plain.no_star lt) (S.plain.bare lt).1 (fun a ha => ((cov j t).points _ ?_).symm) (fun f hf w hw => ((cov j t).points _ (o1 f hf w hw)).symm) fun _ => rfl
    unfold Party.Owed at o2
    rw [(S.state j t).1] at o2
    cases e : (step P p).packed with
    | some b => exact o2.1 (by simp [e]) a ha
    | none =>
      have := o2.2 (o3 e)
      split at this
      · exact absurd ‹_› (ni _)
      · exact this.1 a ha
  · unfold Table.shown
    dsimp only
    split
    · exact absurd ‹_› (ni _)
    · rfl

/-- The one sender of an input sends its values less the mask. -/
theorem input_sum (cov : ∀ j ∈ allTargets P, T.Covers j (x j).mem) {p : ℕ} (hp : p ∈ places P r) {i : Usize}
    (hk : (step P p).kind = .Input i) : partSum P x p = T.shown P p := by
  have lt := (place_facts S hr hp).2
  have ok := S.plain.stepsF p lt
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hm, ho, -, -, -, -, ok⟩ := ok
  simp only [hk] at ok
  obtain ⟨i32, hs, -, a, o, u, ea, eo, -⟩ := ok
  have mem : i.val ∈ members (step P p).senders.val := by
    simp [members, hs, i32]
  obtain ⟨t, s⟩ := sender_target S.plain lt mem
  obtain ⟨-, o2, o3⟩ := owed S hr t hp s
  have one : listed (step P p).senders.val = [i.val] := by
    refine List.perm_singleton.1 ((List.perm_ext_iff_of_nodup (listed_nodup _) (List.nodup_singleton _)).2 fun j => ?_)
    rw [mem_listed, hs, Nat.testBit_two_pow, decide_eq_true_eq, List.mem_singleton]
    exact ⟨fun c => c.2.symm, fun c => ⟨c ▸ i32, c.symm⟩⟩
  obtain ⟨s1, -, -, -, ty⟩ := S.state _ t
  unfold Party.Owed at o2
  rw [s1] at o2
  have th := o2.2 (o3 (unpacked_of_kind S.plain lt (by rw [hk]; nofun) (by rw [hk]; nofun)))
  simp only [hk, ea, eo] at th
  have t1 := th o (by simp)
  have t2 := th a (by simp)
  obtain ⟨w1, w2, w3⟩ := ho o eo
  obtain ⟨⟨v1, v2, v3⟩, -⟩ := hm a ea
  have f1 := ty.values _ w1 t1
  have f2 := ty.values _ v1 t2
  rw [w2, w3] at f1
  rw [v2, v3] at f2
  have fs := f1.sub S.plain.degree (.inl rfl) f2
  rw [partSum, one, List.foldl_cons, List.foldl_nil, Party.part, Table.shown]
  simp only [s1, hk, ea, eo, Option.elim]
  rw [fs.has.2.zero_add, (cov _ t).values _ t1, (cov _ t).values _ t2]

omit S hr in
theorem _root_.Refine.SeedEngine.Batch.Proof.repliesShow_holds : RepliesShow := by
  intro aes P k r g x x' m u T reply c S hr cov backs co i hi s hs j hj hg
  obtain ⟨reply', c', e, co', -, he, -⟩ := Honest.roundPasses_of padsCancel_holds aes P k r g x x' m u S hr
  have same : reply j = reply' j := by
    have := (Prod.mk.inj (co.symm.trans co')).1
    exact List.map_inj_left.1 (Except.ok.inj this) j hj
  have hp : (places P r)[i]! ∈ places P r := by rw [getElem!_pos (places P r) i hi]; exact List.getElem_mem hi
  have lt := (place_facts S hr hp).2
  have nc : ∀ c, s.kind ≠ .Cut c := fun c hc => by
    rcases hs with (e | e | ⟨t, e⟩) | ⟨t, e⟩ <;> rw [hc] at e <;> cases e
  rw [same, (he i hi).2 j hj hg, (he i hi).1 nc]
  congr 2
  split
  · rename_i pk
    refine bundlesOpen_holds aes P k r g x x' m (T.shown P) S hr (fun p hp => ?_) i hi pk
    intro s pk
    obtain ⟨b, eb⟩ := Option.isSome_iff_exists.1 pk
    obtain ⟨-, -, e1, e2, -, e3⟩ := (S.plain.stepsF p (place_facts S hr hp).2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b eb
    have hw : Weighted (step P p) := e3.elim .inl fun c => .inr (.inl c)
    obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 e2
    have := masked_shares S hr cov hp hw (d := 2 * P.terms.f.val) (by omega) (backs p hp hw).1 (by rw [ef]; exact fun _ => le_rfl)
    rw [e1] at this
    exact this.congr (fun j _ => masked_congr (fun _ => S.plain.no_star (place_facts S hr hp).2) (S.plain.bare (place_facts S hr hp).2).1
      (fun _ _ => rfl) (fun _ _ _ _ => rfl) fun c => by rw [ef] at c; cases c) rfl
  · rcases hs with hw | ⟨t, ht⟩
    · obtain ⟨wires, d, d1, d2, d3⟩ := backs _ hp hw
      exact termsAdd_holds P x _ d S.plain _ lt hw (fun j hj => have t := (sender_target S.plain lt hj).1; ⟨(S.state j t).1, S.me t⟩) d1
        (masked_shares S hr cov hp hw d2 wires d3)
    · exact input_sum S hr cov hp ht

end Refine.SeedEngine.Batch.Proof.Replies
