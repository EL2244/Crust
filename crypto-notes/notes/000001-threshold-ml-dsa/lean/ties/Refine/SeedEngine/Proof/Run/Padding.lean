import Refine.SeedEngine.Proof.Run.Mine
import Refine.SeedEngine.Proof.Run.PadMath
import Refine.SeedEngine.Proof.Pads
/-! # A run: the pads of a round -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Proof
variable {x : Party}
namespace Padding

theorem pad_part_spec (W : Words64) {T : ℕ → Tape} (s : Step) (these : Slice Usize) (me : Usize) (p : pads.Pads) (part : terms.Part)
    {u next b} (hc : s.count.val < cap) (h32 : ∀ l ∈ these.val, l.val < 32) (H : Holds p these.val.length T next)
    (hp : IsPart s.ring s.count.val part u)
    (e : (List.range these.val.length).foldlM (once T (fun i => (nats these.val)[i]!) me.val s) (u, next) = some b) :
    run.pad_part p these s.senders me part ⦃ p' part' => Holds p' these.val.length T b.2 ∧ IsPart s.ring s.count.val part' b.1 ⦄ := by
  unfold run.pad_part run.pad_part_loop
  refine index_loop _ (fun k (y : pads.Pads × terms.Part) => ∃ a : Vec × (ℕ → ℕ), Holds y.1 these.val.length T a.2 ∧
    IsPart s.ring s.count.val y.2 a.1 ∧ (List.range' k (these.val.length - k)).foldlM
      (once T (fun i => (nats these.val)[i]!) me.val s) a = some b) _ _ _ _ (by simp) ⟨_, H, hp, by simpa [List.range_eq_range'] using e⟩ ?_ ?_
  · rintro i it it' ⟨p, part⟩ hi e ⟨a, I1, I2, I3⟩
    have hi : i.val < these.val.length := by simpa using hi
    have hl : (nats these.val)[i.val]! = these.val[i.val].val := by simp [nats, hi]
    obtain ⟨n, hn⟩ : ∃ n, these.val.length - i.val = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
    rw [hn, List.range'_succ, List.foldlM_cons] at I3
    obtain ⟨c, e1, e2⟩ := Option.bind_eq_some_iff.1 I3
    rw [show n = these.val.length - (i.val + 1) by omega] at e2
    have := h32 _ (List.getElem_mem hi)
    simp only [run.pad_part_loop.body, e, bind_tc_ok]
    step as ⟨l, hl'⟩
    subst hl'
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    have bit := bit_one hy hz
    simp only [once, hl, Sends] at e1
    split <;> rename_i d
    · have g : s.senders.val.testBit these.val[i.val].val = true := by
        have : z.val = 1 := by rw [d]; rfl
        cases g : s.senders.val.testBit these.val[i.val].val <;> simp_all
      rw [if_pos g] at e1
      obtain ⟨π, e3, rfl⟩ := Option.map_eq_some_iff.1 e1
      obtain ⟨e3, e4⟩ := Option.filter_eq_some_iff.1 e3
      step as ⟨l, hl'⟩
      subst hl'
      step with (padsParts_holds W _ _ part _ hc I2).2 p _ T a.2 i _ π.1 π.2 I1 hi (by simpa using e4) e3 as ⟨p', part', h1, h2⟩
      exact ⟨_, rfl, _, h2, by simpa [nums] using h1, e2⟩
    · have g : ¬ s.senders.val.testBit these.val[i.val].val = true := fun g => d (UScalar.eq_of_val_eq (by simp [bit, g]))
      rw [if_neg g] at e1
      obtain rfl := Option.some.inj e1
      exact ⟨_, rfl, _, I1, I2, e2⟩
  · rintro it it' ⟨p, part⟩ e ⟨a, I1, I2, I3⟩
    simp only [run.pad_part_loop.body, e, bind_tc_ok]
    obtain rfl : a = b := by simpa using I3
    exact (spec_ok _).2 ⟨_, rfl, I1, I2⟩

theorem pad_parts_spec (W : Words64) {k : keys.Keys} (steps : Slice Step) (hs : steps.val = x.plan.steps.val) (these : Slice Usize)
    (r : Usize) (g : Array U8 64#usize) {l : List ℕ} {v w : List Vec} {m : run.Mine} (hm : Gathered x l v m)
    (hl : ∀ p ∈ l, p < x.plan.steps.val.length ∧ (step x.plan p).count.val < cap) (room : m.room.val < 2 ^ 60)
    (h4 : these.val.length ≤ 4) (me : k.me.val < 256) (h32 : ∀ j ∈ these.val, j.val < 32 ∧ j.val < k.pairs.val.length)
    (e : many (fun j => padTape k j "seed-engine/pad" (le 2 r.val ++ bytes g.val)) id k.me.val (nats these.val) (l.map (step x.plan)) v
      (fun _ => 0) = some w) : run.pad_parts k steps these r g m ⦃ m' => Gathered x l w m' ∧ m'.room = m.room ⦄ := by
  obtain ⟨l1, l2, parts⟩ := hm.parts
  have l3 : w.length = l.length := by simpa using many_length (by simpa using l2) e
  have l4 : m.places.val.length = l.length := by rw [← hm.places, nats_length]
  rw [many_places, nats_length] at e
  generalize hT : (fun i : ℕ => padTape k (nats these.val)[i]! "seed-engine/pad" (le 2 r.val ++ bytes g.val)) = T at e
  have key (p : pads.Pads) (H : Holds p these.val.length T fun _ => 0) :
      run.pad_parts_loop ⟨0#usize, m.places.len⟩ k steps these m.places m.parts p ⦃ y => y.val.length = l.length ∧
        ∀ i (h : i < y.val.length), IsPart (step x.plan l[i]!).ring (step x.plan l[i]!).count.val y.val[i] w[i]! ⦄ := by
    unfold run.pad_parts_loop
    refine index_loop _ (fun i (y : alloc.vec.Vec terms.Part × pads.Pads) => y.1.val.length = l.length ∧
      (∀ j (h : j < y.1.val.length), IsPart (step x.plan l[j]!).ring (step x.plan l[j]!).count.val y.1.val[j] (if j < i then w[j]! else v[j]!)) ∧
      ∃ next, Holds y.2 these.val.length T next ∧ many T (fun i => (nats these.val)[i]!) k.me.val (List.range these.val.length)
        ((l.map (step x.plan)).drop i) (v.drop i) next = some (w.drop i)) _ _ _ _ (by simp) ⟨l1, by simpa using parts, _, H, e⟩ ?_ ?_
    · rintro i it it' ⟨y, p⟩ hi e ⟨I1, I2, next, I3, I4⟩
      have hi : i.val < l.length := by simpa [l4] using hi
      dsimp only at I1 I2 I3
      rw [List.drop_eq_getElem_cons (by simpa using hi), List.drop_eq_getElem_cons (l := v) (l2 ▸ hi),
        List.drop_eq_getElem_cons (l := w) (l3 ▸ hi), List.getElem_map] at I4
      obtain ⟨b, more, f1, f2, f3⟩ := peel List.nodup_range I4
      obtain ⟨f4, rfl⟩ := List.cons.inj f3
      obtain ⟨q1, q2⟩ := hl _ (List.getElem_mem hi)
      simp only [run.pad_parts_loop.body, e, bind_tc_ok]
      step as ⟨a, ha⟩
      have ha : a.val = l[i.val] := by simp [← hm.places, nats, ha]
      step as ⟨s, hs'⟩
      have hs' : s = step x.plan l[i.val] := by rw [← step_eq q1, hs']; simp [hs, ha]
      subst hs'
      step as ⟨part, back, h1, h2⟩
      have I5 := I2 i.val (I1 ▸ hi)
      rw [if_neg (lt_irrefl _), getElem!_pos l _ hi, getElem!_pos v _ (l2 ▸ hi), ← h1] at I5
      step with pad_part_spec W _ these k.me p part q2 (fun j hj => (h32 j hj).1) I3 I5 f1 as ⟨p', part', h3, h4⟩
      refine ⟨_, rfl, by simp [h2, I1], fun j hj => ?_, _, h3, f2⟩
      simp only [h2, alloc.vec.Vec.set_val_eq, List.length_set] at hj ⊢
      by_cases c : j = i.val
      · subst c
        rw [List.getElem_set_self, if_pos (Nat.lt_succ_self _), getElem!_pos l _ hi, getElem!_pos w _ (l3 ▸ hi), f4]
        exact h4
      · rw [List.getElem_set_ne (Ne.symm c)]
        simpa only [Nat.lt_succ_iff_lt_or_eq, c, or_false] using I2 j hj
    · rintro it it' ⟨y, p⟩ e ⟨I1, I2, -⟩
      simp only [run.pad_parts_loop.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, I1, fun j hj => ?_⟩
      have := I2 j hj
      rwa [if_pos (by simpa [l4, ← I1] using hj)] at this
  unfold run.pad_parts
  step with (startsPads_holds W k these r m.room g h4 room).1 me (fun j hj => ⟨by have := (h32 j hj).1; omega, (h32 j hj).2⟩) as ⟨p, H⟩
  step with key p (hT ▸ H) as ⟨y, h1, h2⟩
  exact ⟨hm.places, ⟨h1, l3, h2⟩, hm.others, hm.room⟩
end Padding
open Padding

theorem pad_round_spec (W : Words64) (h : Framed x.plan) (me : x.me ∈ allTargets x.plan) {k : keys.Keys} (F : Paired k) (fit : x.On k)
    (hd : x.done < rounds x.plan) (steps : Slice Step) (hs : steps.val = x.plan.steps.val) (r : Usize) (hr : r.val = x.done + 1)
    (g : Array U8 64#usize) (hg : bytes g.val = x.g) {v v' : List Vec} {m : run.Mine} (hm : Gathered x x.mine v m)
    (e : ((listed (preparers x.plan)).erase x.me).foldlM (init := v) (fun v l =>
      Party.padded (padTape k l "seed-engine/pad" (le 2 (x.done + 1) ++ x.g)) l (x.me < l) (x.mine.map (step x.plan)) v 0) = some v') :
    run.pad_round k steps r g m ⦃ m' => Gathered x x.mine v' m' ⦄ := by
  have um := umax W
  have sub : x.mine.Sublist (places x.plan (x.done + 1)) := List.filter_sublist
  have mem (p) (hp : p ∈ x.mine) : p < x.plan.steps.val.length := ((h.mem_places (by omega) hd).1 (sub.subset hp)).1
  have hl : ∀ p ∈ x.mine, p < x.plan.steps.val.length ∧ (step x.plan p).count.val < cap := fun p hp =>
    ⟨mem p hp, (h.steps p (mem p hp)).2.2.1⟩
  have room : m.room.val < 2 ^ 60 := by
    have := h.counts_lt (by omega) hd sub
    have := hm.room
    rw [cap_eq] at *; omega
  have n := h.n_le
  have hn : k.pairs.val.length = x.plan.terms.n.val := by rw [F.pairs, fit.2.2.1]
  have hme : k.me.val < 256 := by have := h.target_lt me; have := fit.1; omega
  have prep (j) (hj : m.others.val.testBit j) : (preparers x.plan).testBit j := by
    obtain ⟨-, p, hp, hj⟩ := (hm.others j).1 hj
    exact h.sender_prepares (mem p hp) hj
  have e : many (fun j => padTape k j "seed-engine/pad" (le 2 r.val ++ bytes g.val)) id k.me.val (listed m.others.val)
      (x.mine.map (step x.plan)) v (fun _ => 0) = some v' := by
    have : listed m.others.val = ((listed (preparers x.plan)).erase x.me).filter m.others.val.testBit := by
      rw [(listed_nodup _).erase_eq_filter, listed, listed, List.filter_filter, List.filter_filter]
      refine List.filter_congr fun j _ => ?_
      cases c : m.others.val.testBit j
      · simp
      · simp [prep j c, ((hm.others j).1 c).1]
    rw [this, ← many_filter _ _ (by simpa using hm.parts.2.1), hr, hg, fit.1]
    · exact e
    · intro j hj c s hs' d
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hs'
      exact c ((hm.others j).2 ⟨((listed_nodup _).mem_erase_iff.1 hj).1, p, hp, d⟩)
  have four : lanes.LANES.val = 4 := by simp [lanes.LANES]
  unfold run.pad_round
  step as ⟨others, ho⟩
  step as ⟨c, hc⟩
  have len : others.val.length ≤ 32 := by rw [← nats_length, ho]; exact listed_le _
  have small (j) (hj : j ∈ others.val) : j.val < 32 ∧ j.val < k.pairs.val.length := by
    obtain ⟨a, b⟩ := mem_listed.1 (ho ▸ List.mem_map_of_mem (f := (·.val)) hj : j.val ∈ listed m.others.val)
    refine ⟨a, hn ▸ ?_⟩
    by_contra d
    have := Nat.testBit_lt_two_pow (h.preparers_lt.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 d)))
    simp [prep _ b] at this
  rw [four, vec_len_val] at hc
  unfold run.pad_round_loop
  refine index_loop _ (fun i (y : run.Mine) => y.room = m.room ∧ ∃ u, Gathered x x.mine u y ∧
    many (fun j => padTape k j "seed-engine/pad" (le 2 r.val ++ bytes g.val)) id k.me.val ((nats others.val).drop (4 * i))
      (x.mine.map (step x.plan)) u (fun _ => 0) = some v') _ _ _ _ (by simp) ⟨rfl, v, hm, by simpa [ho] using e⟩ ?_ ?_
  · rintro i it it' y hi e ⟨I1, u, I2, I3⟩
    rw [← List.take_append_drop 4 (List.drop _ _), many_append, List.drop_drop] at I3
    obtain ⟨w, e1, e2⟩ := Option.bind_eq_some_iff.1 I3
    simp only [run.pad_round_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    rw [four] at ha
    step as ⟨rest, h1, h2⟩
    have pick : (if rest.len < lanes.LANES then ok rest else
        core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨lanes.LANES⟩ rest : Result (Slice Usize))
          ⦃ these => these.val = rest.val.take 4 ⦄ := by
      split <;> rename_i d
      · exact (spec_ok _).2 (List.take_of_length_le (by simp [four] at d; omega)).symm
      · step as ⟨t, t1, t2⟩
        simp [t1, four]
    step with pick as ⟨these, ht⟩
    have ht' : nats these.val = ((nats others.val).drop (4 * i.val)).take 4 := by simp [ht, h1, ha, nats]
    step with pad_parts_spec W steps hs these r g I2 hl (I1 ▸ room) (by simp [ht]) hme
      (fun j hj => small j (List.mem_of_mem_drop (h1 ▸ List.mem_of_mem_take (ht ▸ hj)))) (ht' ▸ e1) as ⟨y', h3, h4⟩
    exact ⟨_, rfl, h4.trans I1, w, h3, by rwa [Nat.mul_succ]⟩
  · rintro it it' y e ⟨-, u, I2, I3⟩
    simp only [run.pad_round_loop.body, e, bind_tc_ok]
    rw [List.drop_of_length_le (by rw [nats_length]; omega)] at I3
    obtain rfl : u = v' := by simpa [many] using I3
    exact (spec_ok _).2 ⟨_, rfl, I2⟩

end Refine.SeedEngine.Batch.Proof
