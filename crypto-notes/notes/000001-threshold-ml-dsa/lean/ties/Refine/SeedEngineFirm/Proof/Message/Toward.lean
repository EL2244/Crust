import Refine.SeedEngineFirm.Proof.Message.Pad
import Refine.SeedEngineFirm.Proof.Vectors.InSlot
import Refine.SeedEngineFirm.Proof.Party.State
import Refine.SeedEngine.Proof.Run.Gather
/-! # The pads toward one holder -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Message
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Vectors
variable {all : List Load} {cnt : ℕ → ℕ} {me : ℕ} {a : Slice program.firm.Load} {v : ℕ → Vec}

theorem fields {x : program.firm.Load} {l : Load} (h : IsLoad x l) : carryOf x.carry = l.carry ∧ x.ring = l.ring ∧ x.senders.val = l.senders ∧
    x.ask.count.val = l.count ∧ x.word.map (·.val) = l.word ∧ x.ask.class = classAt l.ring := by
  refine ⟨?_, ?_, ?_, ?_, ?_, class_at h.1⟩ <;> rw [h.2]
theorem load_at (F : List.Forall₂ IsLoad a.val all) (i : Usize) (hi : i.val < all.length) :
    Slice.index_usize a i ⦃ x => IsLoad x all[i.val]! ⦄ := by
  have l := F.length_eq
  refine spec_mono (Slice.index_usize_spec a i (by simpa [l])) fun x hx => ?_
  rw [hx, getElem!_pos all _ hi]
  exact (List.forall₂_iff_get.1 F).2 _ (by omega) hi
theorem sends_spec (U : U32) (j : Usize) (hj : j.val < 32) {β : Type} {f : U32 → Result β} {post : β → Prop}
    (hf : ∀ b : U32, (b = 1#u32 ↔ U.val.testBit j.val) → (b = 0#u32 ↔ ¬ U.val.testBit j.val) → f b ⦃ post ⦄) :
    (do let x ← U >>> j; let b ← lift (x &&& 1#u32); f b) ⦃ post ⦄ := by
  step as ⟨x, hx⟩
  step as ⟨b, hb⟩
  have := bit_one hx hb
  refine hf b ?_ ?_ <;> rw [UScalar.eq_equiv, this] <;> cases U.val.testBit j.val <;> simp
theorem classNo_inj {c d : firm.pads.Class} : classNo c = classNo d ↔ c = d := by cases c <;> cases d <;> simp [classNo]
theorem shares_spec {x l} (h : IsLoad x l) (cl : firm.pads.Class) (j : Usize) (hj : j.val < 32) :
    run.firm.shares x cl j ⦃ b => (b = true ↔ classOf l.ring = classNo cl ∧ l.senders.testBit j.val) ⦄ := by
  unfold run.firm.shares
  rw [class_eq, bind_tc_ok, ← h.1, classNo_inj, ← (fields h).2.2.1]
  split <;> rename_i c
  · exact sends_spec _ j hj fun b hb _ => (spec_ok _).2 (by simpa [of_decide_eq_true c] using hb)
  · exact (spec_ok _).2 (by simpa using fun e => (c (decide_eq_true e)).elim)

/-- Vector i has a part, and the list holds the parts v. -/
def Has (all : List Load) (me i : ℕ) : Prop := all[i]!.Plain ∧ all[i]!.senders.testBit me
def Parted (all : List Load) (has : ℕ → Prop) (cnt : ℕ → ℕ) (l : List (Option terms.Part)) (v : ℕ → Vec) : Prop :=
  l.length = all.length ∧ ∀ i (h : i < l.length), if has i then ∃ u, l[i] = some u ∧ IsPart all[i]!.ring (cnt i) u (v i) else l[i] = none
theorem Parted.congr {has l} {w : ℕ → Vec} (h : Parted all has cnt l v) (e : ∀ i < all.length, has i → v i = w i) : Parted all has cnt l w :=
  ⟨h.1, fun i hi => by
    have := h.2 i hi
    split at this <;> rename_i c
    · rwa [if_pos c, ← e i (h.1 ▸ hi) c]
    · rwa [if_neg c]⟩
/-- The rules on the vectors with parts. -/
structure Paddable (all : List Load) (me : ℕ) (cnt : ℕ → ℕ) : Prop where
  each : ∀ i < all.length, Has all me i → Padded all[i]!.ring ∧ cnt i < cap ∧ 0 < all[i]!.count ∧ all[i]!.count = padCount all[i]!.ring (cnt i)
  total : ∀ c < 4, (((all.filter (classOf ·.ring = c)).filter (·.Plain)).map (·.count)).sum ≤ 2 ^ 26
/-- The pads of a class that the first k vectors take from the stream of a pair. -/
def upTo (all : List Load) (pair c k : ℕ) : ℕ :=
  (((all.take k).filter fun a => a.Plain ∧ a.senders &&& pair = pair ∧ classOf a.ring = c).map (·.count)).sum

theorem pair_or {j l : ℕ} (h : j ≠ l) : 2 ^ j + 2 ^ l = 2 ^ j ||| 2 ^ l := by
  wlog c : l < j
  · rw [Nat.add_comm, Nat.or_comm]; exact this h.symm (by omega)
  simpa using Nat.two_pow_add_eq_or_of_lt (Nat.pow_lt_pow_right (by norm_num) c) 1
theorem pair_and {U j l : ℕ} (h : j ≠ l) : U &&& (2 ^ j + 2 ^ l) = 2 ^ j + 2 ^ l ↔ U.testBit j ∧ U.testBit l := by
  rw [pair_or h]
  refine ⟨fun e => ⟨?_, ?_⟩, fun e => Nat.eq_of_testBit_eq fun i => ?_⟩
  · simpa using congrArg (·.testBit j) e
  · simpa using congrArg (·.testBit l) e
  · simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow]
    by_cases c : j = i
    · simp [← c, e.1]
    · by_cases d : l = i
      · simp [← d, e.2]
      · simp [c, d]
theorem upTo_succ {l c k : ℕ} (h : me ≠ l) (hk : k < all.length) : upTo all (2 ^ me + 2 ^ l) c (k + 1) = upTo all (2 ^ me + 2 ^ l) c k +
    if Has all me k ∧ classOf all[k]!.ring = c ∧ all[k]!.senders.testBit l then all[k]!.count else 0 := by
  rw [upTo, upTo, List.take_succ_eq_append_getElem hk, List.filter_append, List.map_append, List.sum_append, Has, getElem!_pos all k hk,
    List.filter_singleton]
  simp only [pair_and h]
  congr 1
  split <;> rename_i d
  · rw [decide_eq_true (show _ ∧ _ ∧ _ from ⟨d.1.1, ⟨d.1.2, d.2.2⟩, d.2.1⟩)]; simp
  · rw [decide_eq_false fun e : _ ∧ (_ ∧ _) ∧ _ => d ⟨⟨e.1, e.2.1.1⟩, e.2.2, e.2.1.2⟩]; simp
theorem upTo_mono (pair c : ℕ) {k k' : ℕ} (h : k ≤ k') : upTo all pair c k ≤ upTo all pair c k' :=
  (((List.take_sublist_take_left h).filter _).map _).sum_le_sum fun _ _ => Nat.zero_le _
theorem Paddable.upTo_le (h : Paddable all me cnt) (pair : ℕ) {c : ℕ} (hc : c < 4) (k : ℕ) : upTo all pair c k ≤ 2 ^ 26 := by
  refine le_trans (List.Sublist.sum_le_sum (.map _ ?_) fun _ _ => Nat.zero_le _) (h.total c hc)
  rw [List.filter_filter]
  refine ((List.take_sublist ..).filter _).trans (List.monotone_filter_right _ fun x hx => ?_)
  have := of_decide_eq_true hx
  simp [this.1, this.2.2]

theorem part_at {has l} (h : Parted all has cnt l v) {i : ℕ} (hi : i < l.length) : l[i].isSome = true ↔ has i := by
  have := h.2 i hi
  split at this <;> rename_i c
  · obtain ⟨u, e, -⟩ := this; simp [e, c]
  · simp [this, c]

theorem pad_count_spec (W : Words64) (F : List.Forall₂ IsLoad a.val all) (D : Paddable all me cnt) (parts : Slice (Option terms.Part))
    (h : Parted all (Has all me) cnt parts.val v) (cl : firm.pads.Class) (hc : classNo cl < 4) (l : Usize) (hl : l.val < 32) (ne : me ≠ l.val) :
    run.firm.pad_count a parts cl l ⦃ n => n.val = upTo all (2 ^ me + 2 ^ l.val) (classNo cl) all.length ⦄ := by
  have um := umax W
  have la := F.length_eq
  unfold run.firm.pad_count run.firm.pad_count_loop
  refine index_loop _ (fun k (n : Usize) => n.val = upTo all (2 ^ me + 2 ^ l.val) (classNo cl) k) _ _ _ _ (by simp) (by simp [upTo]) ?_ ?_
  · intro i it it' n hi e I
    have hi : i.val < all.length := by simpa [la] using hi
    have hp : i.val < parts.val.length := h.1 ▸ hi
    have le := D.upTo_le (2 ^ me + 2 ^ l.val) hc (i.val + 1)
    simp only [run.firm.pad_count_loop.body, e, bind_tc_ok]
    rw [upTo_succ ne hi] at le ⊢
    step as ⟨o, ho⟩
    have has := part_at h hp
    rw [← ho] at has
    refine Gather.ite_spec (fun c => ?_) fun c => (spec_ok _).2 ⟨_, rfl, by rw [if_neg fun d => c (has.2 d.1), I]; rfl⟩
    refine spec_bind (load_at F i hi) fun x hx => spec_bind (shares_spec hx cl l hl) fun b hb => ?_
    refine Gather.ite_spec (fun d => ?_) fun d => (spec_ok _).2 ⟨_, rfl, by rw [if_neg fun g => d (hb.2 g.2), I]; rfl⟩
    rw [if_pos ⟨has.1 c, hb.1 d⟩] at le ⊢
    refine spec_bind (load_at F i hi) fun y hy => ?_
    have := (fields hy).2.2.2.1
    step as ⟨n', hn⟩
    exact ⟨_, rfl, by omega⟩
  · intro it it' n e I
    simp only [run.firm.pad_count_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [la] using I⟩

theorem whole_wide (ring : Batch.Ring) :
    program.Ring.whole ring ⦃ b => ∀ n, (ring = .Z n → b = false) ∧ (ring = .L n → b = true) ⦄ := by
  cases ring <;> simp [program.Ring.whole]

/-- One stream toward holder l moves the parts of its class that l sends too. -/
theorem pad_toward_spec (W : Words64) (U : PadUnits) (F : List.Forall₂ IsLoad a.val all) (m : Usize) (D : Paddable all m.val cnt)
    (parts : Slice (Option terms.Part)) (h : Parted all (Has all m.val) cnt parts.val v) (cl : firm.pads.Class) (hc : classNo cl < 4) (l : Usize)
    (hl : l.val < 32) (ne : m.val ≠ l.val) (b : Slice U8) (w : Slice U32) {key x : Bytes} {most : ℕ}
    (S : Streamed cl (padValue key x cl) most b w) (fit : upTo all (2 ^ m.val + 2 ^ l.val) (classNo cl) all.length ≤ most) :
    run.firm.pad_toward a parts (cl, m, l) (b, w) ⦃ r => Parted all (Has all m.val) cnt r.val fun i =>
      if classOf all[i]!.ring = classNo cl ∧ all[i]!.senders.testBit l.val then
        (v i).move (m.val < l.val) (padOf key x all[i]!.ring (cnt i) (padAt all i (2 ^ m.val + 2 ^ l.val))) else v i ⦄ := by
  have um := umax W
  have la := F.length_eq
  generalize hv : (fun i => if classOf all[i]!.ring = classNo cl ∧ all[i]!.senders.testBit l.val then
    (v i).move (m.val < l.val) (padOf key x all[i]!.ring (cnt i) (padAt all i (2 ^ m.val + 2 ^ l.val))) else v i) = v'
  unfold run.firm.pad_toward run.firm.pad_toward_loop
  refine index_loop _ (fun k (s : Slice (Option terms.Part) × Usize) => s.2.val = upTo all (2 ^ m.val + 2 ^ l.val) (classNo cl) k ∧
    Parted all (Has all m.val) cnt s.1.val fun i => if i < k then v' i else v i) _ _ _ _ (by simp) ⟨by simp [upTo], by simpa using h⟩ ?_ ?_
  · rintro i it it' ⟨s, n⟩ hi e ⟨I1, I2⟩
    have hi : i.val < all.length := by simpa [la] using hi
    dsimp only at I1 I2
    have hp : i.val < s.val.length := I2.1 ▸ hi
    have le := (upTo_mono (all := all) (2 ^ m.val + 2 ^ l.val) (classNo cl) (show i.val + 1 ≤ all.length from hi)).trans fit
    have top := D.upTo_le (2 ^ m.val + 2 ^ l.val) hc (i.val + 1)
    have stay (c : Has all m.val i.val → v' i.val = v i.val) : Parted all (Has all m.val) cnt s.val fun j => if j < i.val + 1 then v' j else v j :=
      I2.congr fun j _ g => by
        by_cases d : j = i.val
        · subst d; simp [c g]
        · exact if_congr (by omega) rfl rfl
    simp only [run.firm.pad_toward_loop.body, e, bind_tc_ok]
    rw [upTo_succ ne hi] at le top ⊢
    refine spec_bind (load_at F i hi) fun y hy => spec_bind (shares_spec hy cl l hl) fun sh hb => ?_
    refine Gather.ite_spec (fun d => ?_) fun d => (spec_ok _).2 ⟨_, rfl, by rw [if_neg fun g => d (hb.2 g.2), I1]; rfl,
      stay fun _ => by rw [← hv]; exact if_neg fun g => d (hb.2 g)⟩
    have d := hb.1 d
    refine spec_bind (load_at F i hi) fun z hz => ?_
    step as ⟨o, back, ho, hback⟩
    have cell := I2.2 _ hp
    simp only [← ho, lt_irrefl, if_false] at cell
    obtain ⟨-, f2, -, f4, -⟩ := fields hz
    by_cases g : Has all m.val i.val
    · rw [if_pos g] at cell
      rw [if_pos ⟨g, d⟩] at le top ⊢
      obtain ⟨u, rfl, hu⟩ := cell
      obtain ⟨p1, p2, -, p4⟩ := D.each _ hi g
      have ec : classAt all[i.val]!.ring = cl := (class_at d.1.symm).symm
      simp only [run.firm.pad_load, bind_assoc_eq]
      refine spec_bind (whole_wide z.ring) fun wh hw => ?_
      refine spec_bind (add_pad_spec W U hu p1 p2 wh (f2 ▸ hw) b w n _ (key := key) (x := x) (most := most) (ec ▸ S) (by omega)) fun u' hu' => ?_
      simp only [bind_tc_ok]
      step as ⟨n', hn⟩
      refine ⟨_, rfl, by dsimp only; omega, by simp [hback, I2.1], fun j hj => ?_⟩
      simp only [hback, Slice.set_val_eq, List.length_set] at hj ⊢
      by_cases c : j = i.val
      · subst c
        rw [List.getElem_set_self, if_pos g, if_pos (Nat.lt_succ_self _), ← hv]
        refine ⟨_, rfl, ?_⟩
        dsimp only
        rw [if_pos d, padAt, d.1, ← upTo, ← I1]
        exact hu'
      · rw [List.getElem_set_ne (Ne.symm c)]
        simpa only [Nat.lt_succ_iff_lt_or_eq, c, or_false] using I2.2 j hj
    · rw [if_neg g] at cell
      rw [if_neg fun c => g c.1]
      subst cell
      simp only [run.firm.pad_load, bind_tc_ok]
      step as ⟨n', hn⟩
      refine ⟨_, rfl, by simpa [hn] using I1, ?_⟩
      have : (back none).val = s.val := by rw [hback, Slice.set_val_eq, ho, List.set_getElem_self]
      exact this ▸ stay fun c => (g c).elim
  · rintro it it' ⟨s, n⟩ e ⟨-, I⟩
    simp only [run.firm.pad_toward_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I.congr fun j hj _ => if_pos (by simpa [la] using hj)⟩

end Refine.SeedEngineFirm.Proof.Message
