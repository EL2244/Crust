import Refine.FrazilRobust.Proof.Coordinator.Course
import Refine.SeedEngine.Proof.Large.Bytes
/-! # The elements in the clear of one answer -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Bureau
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open frazil.view (Name)
open seed_engine (Abort)
open seed_engine.keys (Terms)
open seed_engine.firm.claims (Roster)
open Common (Bytes Vec)
open frazil_robust.watch (Watch Next Inquiry Kept Stored)
open frazil_robust.coordinator (Coordinator Choice Blame Job Turn)
open frazil_robust.coordinator.run (Run Signer)
open frazil_robust.coordinator.trial (Exhibit)
open Refine.SeedEngineFirm (Board)
open Refine.Frazil.Script (word vec)

variable [X : frazil_robust.Ext] {g : Group} {t : Terms} {B : Board} {R : Roster} {a : ℕ} {β : Option (Course × Got)} {C : Coordinator}
  {O : Office} {E : Tagged} {r : Run} {c : Course}

section
omit X
variable {s : Signer} {v : Voice}
/-- A signer with more elements of one kind. -/
def grown (v : Voice) (k : ℕ) (y : Both) : Voice := { v with sent := v.sent.modify k (· ++ y) }
theorem both_assoc (a b c : Both) : a ++ b ++ c = a ++ (b ++ c) := congrArg₂ Both.mk (List.append_assoc ..) (List.append_assoc ..)
theorem both_nil (a : Both) : a ++ ⟨[], []⟩ = a := congrArg₂ Both.mk (List.append_nil _) (List.append_nil _)
theorem grown_grown (v : Voice) (k : ℕ) (a b : Both) : grown (grown v k a) k b = grown v k (a ++ b) := by
  simp only [grown, List.modify_modify_eq, Function.comp_def, both_assoc]
theorem grown_nil (v : Voice) (k : ℕ) : grown v k ⟨[], []⟩ = v := by simp only [grown, both_nil]; exact congrArg (fun l => { v with sent := l }) (List.modify_id ..)
theorem grown_at (v : Voice) (k : ℕ) (y : Both) {j} (h : j < v.sent.length) :
    (grown v k y).sent[j]! = if k = j then v.sent[j]! ++ y else v.sent[j]! := by
  rw [getElem!_pos _ j (by simpa [grown] using h), getElem!_pos v.sent j h]; simp [grown, List.getElem_modify]
theorem Says.more (h : Says s v) (k : Usize) (hk : k.val < 5) {o y} (e : IsBoth o (v.sent[k.val]! ++ y)) :
    Says { s with sent := s.sent.set k o } (grown v k.val y) := by
  have l : k.val < v.sent.length := by rw [← h.sent]; simpa using hk
  rw [grown, List.modify_eq_set_get _ l, List.get_eq_getElem, ← getElem!_pos v.sent k.val l]
  exact h.put k e
theorem Says.push (h : Says s v) {k : Usize} {hk : k.val < s.sent.val.length} {o} (ho : o = s.sent.val[k.val]) {n} (hn : k.val = n) {x y} (e : IsSix x y)
    {w : alloc.vec.Vec seed_engine.large.Six} (hw : w.val = o.p.val ++ [x]) :
    Says { s with sent := s.sent.set k { o with p := w } } (grown v n ⟨[], [y]⟩) := by
  subst ho hn
  obtain ⟨a, b⟩ := h.at k.val hk
  refine h.more k (by simpa using hk) ⟨?_, fun z m => ?_⟩
  · rw [← a, ← e.2, both, hw, elsSix, List.map_append]; exact congrArg₂ Both.mk (List.append_nil _).symm rfl
  · rw [hw] at m; exact (List.mem_append.1 m).elim (b z) fun c => List.mem_singleton.1 c ▸ e.1
theorem Counts.grown {f} (h : Counts v f) {k} {y : Both} (e : if OverP k then y.k = [] else y.p = []) :
    Counts (grown v k y) fun j => f j + if k = j then y.k.length + y.p.length else 0 := by
  refine ⟨by simp [Bureau.grown, h.1], fun j hj => ?_⟩
  have a := h.k hj; have b := h.p hj
  rw [grown_at _ _ _ (h.1 ▸ hj)]
  by_cases c : k = j
  · subst c; by_cases o : OverP k <;> simp_all
  · simpa [c] using h.2 j hj
theorem Counts.congr {f f'} (h : Counts v f) (e : ∀ k < 5, f k = f' k) : Counts v f' := ⟨h.1, fun k hk => e k hk ▸ h.2 k hk⟩
/-- The place of the Masks in an answer. -/
def stopAt (g : Group) (c : Course) : ℕ := c.tagAt g + (if 0 < c.bodies then 16 else 0) + Course.each g * c.bodies
theorem heard_eq (g : Group) (c : Course) (x : Bytes) (v : Voice) : c.heard g x v =
    if c.tale.steps = [] then (if x.length = 64 then some (grown v 0 ⟨elementsIn x, []⟩) else none)
    else if x.length = stopAt g c + (c.masks * 49 + 7) / 8 then
      ((List.range (c.keepers g)).mapM fun k => unpackP 6 ((x.drop (c.keyBytes g + 37 * k)).take 37)).bind fun kept =>
      (unpackP c.masks (x.drop (stopAt g c))).bind fun masks => some (grown (grown (grown v 1 ⟨elementsIn (x.take (c.keyBytes g)), []⟩) 2 ⟨[], kept.map sixFrom⟩) 4
        ⟨[], masks.map fun a : ℕ => inSix a⟩)
    else none := by
  have e (l : List ℕ) : (l >>= fun a => pure (a : Fp)).map inSix = l.map fun a : ℕ => inSix a := by induction l <;> simp_all
  simp only [← e]; rfl
theorem elementsIn_length (b : Bytes) : (elementsIn b).length = b.length / 32 := by simp [elementsIn]
/-- What a well-formed answer leaves of a signer. -/
theorem heard_counts (hc : Waits g c) (m : v ∈ c.voices) {x w} (e : c.heard g x v = some w) :
    (w.terms, w.chain) = (v.terms, v.chain) ∧ Counts w (sentBy g.profile c.tale c.tale.steps.length) ∧ (c.tale.steps ≠ [] → stopAt g c ≤ x.length) := by
  obtain ⟨-, -, k⟩ := hc.1.voice m
  rw [heard_eq] at e
  split_ifs at e with c1 c2 c3
  · cases e
    refine ⟨rfl, (k.grown (by simp [OverP])).congr fun j hj => ?_, fun h => absurd c1 h⟩
    simp [c1, sentBy_eq, elementsIn_length, c2, eq_comm]
  · simp only [Option.bind_eq_some_iff, Option.some.injEq] at e
    obtain ⟨kept, e1, masks, e2, rfl⟩ := e
    have l1 : kept.length = c.keepers g := by simpa using (congrArg List.length (Desk.Proof.mapM_eq e1)).symm
    have l2 := Large.unpackP_length e2
    have pos : 0 < c.tale.steps.length := List.length_pos_iff.2 c1
    refine ⟨rfl, (((k.grown (by simp [OverP])).grown (by simp [OverP])).grown (by simp [OverP])).congr fun j hj => ?_, fun _ => by omega⟩
    have sz := hc.1.sizes; have lc := (last_counts c).2
    have e1 : c.masks = c.tale.steps[c.tale.steps.length - 1].masked := by
      rw [Course.masks, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl
    have e2 : c.bodies = c.tale.steps[c.tale.steps.length - 1].released := by
      rw [Course.bodies, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl
    have kb : c.keyBytes g ≤ x.length := by unfold stopAt Course.tagAt at c3; omega
    conv_rhs => rw [show c.tale.steps.length = c.tale.steps.length - 1 + 1 by omega, sentBy_succ (by omega), gain, ← e1, ← e2]
    simp only [if_pos c1, elementsIn_length, List.length_take, Nat.min_eq_left kb, List.length_map, l1, l2, List.length_nil]
    unfold Course.keyBytes Course.keepers
    split_ifs <;> omega
end

theorem take_masks_spec (W : Words64) {s v} (h : Says s v) (x : Slice U8) (n : Usize) (hn : n.val < 2 ^ 20) (hv : v.sent[4]!.p.length < 2 ^ 20) :
    Signer.take_masks s x n ⦃ b s' => match unpackP n.val (bytes x.val) with
      | some l => b = true ∧ Says s' (grown v 4 ⟨[], l.map fun a : ℕ => inSix a⟩)
      | none => b = false ⦄ := by
  unfold Signer.take_masks
  have M := usize_max W
  step with Large.takeP_spec W x n (by omega) as ⟨o, ho⟩
  rcases e : unpackP n.val (bytes x.val) with _ | l <;> rw [e] at ho
  · rw [matches_err' ho]; simp
  obtain ⟨u, rfl, hu⟩ := matches_ok' ho
  have lu : u.val.length = l.length := by simp [← hu]
  have ll := Large.unpackP_length e
  refine spec_bind (Pₘ := fun s' => Says s' (grown v 4 ⟨[], l.map fun a : ℕ => inSix a⟩)) ?_ fun s' k => (spec_ok _).2 ⟨rfl, k⟩
  unfold Signer.take_masks_loop
  refine over_loop l _ (fun k s' => Says s' (grown v 4 ⟨[], k.map fun a : ℕ => inSix a⟩)) _ _ _ (by simpa using lu) (by simpa [grown_nil] using h) ?_ ?_
  · intro i it it' s' hi e' k
    simp only [Signer.take_masks_loop.body, e', bind_tc_ok, Std.lift]
    have k4 := kinds_val.2.2.2.1
    have : (UScalar.cast .Usize story.MASK).val < s'.sent.length := by rw [k4]; simp
    step as ⟨o, back, ho, hb⟩
    have : i.val < u.val.length := by omega
    step as ⟨y, hy⟩
    have ey : y.val = l[i.val] := hy ▸ map_at hu _ _
    step with Large.embedSix_spec y (ey ▸ Large.unpackP_lt e _ (List.getElem_mem _)) as ⟨z, hz⟩
    have : o.p.val.length < Usize.max := by
      rw [ho, (k.at _ _).lengths.2, k4, grown_at _ _ _ (by rw [← h.sent]; simp), if_pos rfl, both_p]; simp only [List.length_append, List.length_map, List.length_take]; omega
    step as ⟨w, hw⟩
    have := k.push ho k4 hz hw
    rw [grown_grown] at this
    exact ⟨_, rfl, by rw [hb, List.map_append, ← ey]; exact this⟩
  · intro it it' s' e' k
    simp only [Signer.take_masks_loop.body, e', bind_tc_ok, spec_ok]
    exact ⟨_, rfl, k⟩
theorem take_keepers_spec (W : Words64) {s v} (h : Says s v) (x : Slice U8) (n : Usize) (hn : n.val < 2 ^ 20) (hv : v.sent[2]!.p.length < 2 ^ 20)
    (hx : 37 * n.val ≤ x.val.length) : Signer.take_keepers s x n ⦃ b s' => ∃ l : List (List ℕ), Says s' (grown v 2 ⟨[], l.map sixFrom⟩) ∧
      ((List.range n.val).mapM fun k => unpackP 6 (((bytes x.val).drop (37 * k)).take 37)) = if b then some l else none ⦄ := by
  unfold Signer.take_keepers Signer.take_keepers_loop
  have M := usize_max W; have hb := Large.bytesSix_val
  refine index_loop _ (fun k (y : Signer × Bool) => ∃ l : List (List ℕ), l.length ≤ k ∧ Says y.1 (grown v 2 ⟨[], l.map sixFrom⟩) ∧
      ((List.range k).mapM fun k => unpackP 6 (((bytes x.val).drop (37 * k)).take 37)) = if y.2 then some l else none) _ _ _ _ (by simp)
    ⟨[], by simp, by simpa [grown_nil] using h, by simp⟩ ?_ ?_
  · rintro i it it' ⟨s', good⟩ hi e ⟨l, h1, h2, h3⟩
    simp only [Signer.take_keepers_loop.body, e, bind_tc_ok, Std.lift]
    have : seed_engine.large.Six.BYTES.val * i.val ≤ Usize.max := by rw [hb]; omega
    step as ⟨a, ha⟩
    rw [hb] at ha
    have : a.val ≤ x.length := by simp; omega
    step as ⟨y, hy, ly⟩
    have : seed_engine.large.Six.BYTES.val ≤ y.length := by simp at ly ⊢; omega
    step as ⟨z, hz, lz⟩
    step with Large.decodeSix_spec W z as ⟨o, ho⟩
    rw [hz, hy, List.slice, List.drop_zero, bytes_take, bytes_drop, ha, hb, Nat.sub_zero] at ho
    rw [List.range_succ, List.mapM_append, h3, List.mapM_cons]
    rcases e' : unpackP 6 (((bytes x.val).drop (37 * i.val)).take 37) with _ | u <;> rw [e'] at ho
    · rw [matches_err' ho]
      exact (spec_ok _).2 ⟨_, rfl, l, by omega, h2, by cases good <;> rfl⟩
    obtain ⟨term, rfl, hu⟩ := matches_ok' ho
    have k2 := kinds_val.2.2.1
    have : (UScalar.cast .Usize story.KEEPERS).val < s'.sent.length := by rw [k2]; simp
    dsimp only at *
    step as ⟨o, back, ho, hb⟩
    have : o.p.val.length < Usize.max := by
      rw [ho, (h2.at _ _).lengths.2, k2, grown_at _ _ _ (by rw [← h.sent]; simp), if_pos rfl, both_p]; simp only [List.length_append, List.length_map, List.length_take]; omega
    step as ⟨w, hw⟩
    have := h2.push ho k2 (Large.isSix_of_nats hu (Large.unpackP_lt e')) hw
    rw [grown_grown] at this
    exact ⟨_, rfl, l ++ [u], by simp; omega, by rw [hb, List.map_append]; exact this, by cases good <;> rfl⟩
  · rintro it it' ⟨s', good⟩ e ⟨l, -, h2⟩
    simp only [Signer.take_keepers_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, l, h2⟩
omit X in
/-- The value holds the parts of the answers to the last message. -/
structure IsParts (g : Group) (c : Course) (x : coordinator.run.Parts) : Prop where
  first : x.first = true ↔ c.tale.steps = []
  keys : x.keys.val = c.keyBytes g
  keepers : x.keepers.val = c.keepers g
  masks : x.masks.val = c.masks
  tag : x.at.val = c.tagAt g
  stop : x.end.val = stopAt g c
  len : x.len.val = if c.tale.steps = [] then 64 else stopAt g c + (c.masks * 49 + 7) / 8
theorem take_answer_spec (W : Words64) {s v f x} (h : Says s v) (hx : IsParts g c x) (hf : Counts v f) (small : ∀ k < 5, f k < 2 ^ 20)
    (h0 : c.tale.steps = [] → f 0 = 0) (hc : c.keepers g < 2 ^ 20 ∧ c.masks < 2 ^ 20 ∧ c.keyBytes g < 2 ^ 20) (b : Slice U8) :
    Signer.take s b x ⦃ u s' => match c.heard g (bytes b.val) v with
      | some w => u = true ∧ Says s' w
      | none => u = false ⦄ := by
  unfold Signer.take
  have M := usize_max W
  have els (y : Slice U8) := (((sets_holds W).2 0#usize (by simp)).2.1 y).2
  obtain ⟨x1, x2, x3, x4, x5, x6, x7⟩ := hx
  obtain ⟨k0, k1, -⟩ := kinds_val
  rw [heard_eq, bytes_length]
  dsimp only
  split
  · rename_i c'
    have : b.val.length ≠ x.len.val := by scalar_tac
    rw [spec_ok]; split_ifs at x7 ⊢ <;> first | rfl | omega
  have lb : b.val.length = x.len.val := by scalar_tac
  split
  · have c1 := x1.1 ‹_›
    rw [if_pos c1] at x7 ⊢
    rw [if_pos (lb.trans x7)]
    step with els as ⟨y, hy⟩
    simp only [Std.lift, bind_tc_ok]
    have : (UScalar.cast .Usize story.COIN).val < s.sent.length := by rw [k0]; simp
    step
    step as ⟨o, back, ho, hb⟩
    step as ⟨o1, back1, ho1, hb1⟩
    have e0 : back o = s.sent := by rw [hb, ho]; exact Std.Array.ext _ _ (by simp)
    obtain ⟨a1, a2⟩ := h.at _ this
    have z := hf.k (k := 0) (by omega)
    rw [if_neg (by simp [OverP]), h0 c1, List.length_eq_zero_iff] at z
    simp only [hb1, ho1, e0]
    refine k0 ▸ h.more (o := { s.sent.val[(UScalar.cast .Usize story.COIN).val] with k := y }) _ (by omega) ⟨?_, a2⟩
    rw [both, hy]
    refine congrArg₂ Both.mk (by rw [k0, z]; rfl) (by rw [← a1, List.append_nil]; rfl)
  · have c1 := mt x1.2 ‹_›
    rw [if_neg c1] at x7 ⊢
    rw [if_pos (lb.trans x7)]
    simp only [Std.lift, bind_tc_ok]
    have : (UScalar.cast .Usize story.KEYS).val < s.sent.length := by rw [k1]; simp
    have st : c.keyBytes g + 37 * c.keepers g ≤ stopAt g c := by unfold stopAt Course.tagAt; omega
    step as ⟨o, back, ho, hb⟩
    step as ⟨y, hy, ly⟩
    step with els as ⟨u, hu⟩
    obtain ⟨a1, a2⟩ := ho ▸ h.at _ this
    have l1 := hf.k (k := 1) (by omega); have l2 := hf.p (k := 2) (by omega); have l4 := hf.p (k := 4) (by omega)
    have := small 1 (by omega); have := small 2 (by omega); have := small 4 (by omega)
    have lu : u.val.length ≤ c.keyBytes g := by
      have := congrArg List.length hu
      rw [elsK, List.length_map, elementsIn_length, bytes_length, show y.val.length = x.keys.val from ly] at this; omega
    have lo : o.k.val.length = v.sent[1]!.k.length := k1 ▸ (IsBoth.lengths ⟨a1, a2⟩).1
    step with extend_k o.k u.deref (by rw [deref_val]; split_ifs at l1 <;> omega) as ⟨w, hw⟩
    rw [hy, List.slice, List.drop_zero, bytes_take, x2, Nat.sub_zero] at hu
    have s1 : Says { s with sent := back { o with k := w } } (grown v 1 ⟨elementsIn ((bytes b.val).take (c.keyBytes g)), []⟩) := by
      rw [hb, ← k1]
      refine h.more _ (by omega) ⟨?_, a2⟩
      rw [both, hw, ← a1, ← hu, deref_val, elsK, List.map_append]
      exact congrArg₂ Both.mk rfl (List.append_nil _).symm
    have l5 : v.sent.length = 5 := hf.1
    have : x.keys.val ≤ b.length ∧ x.end.val ≤ b.length := by simp only [Slice.length]; omega
    obtain ⟨_, _⟩ := this
    step as ⟨y2, hy2, ly2⟩
    simp only [Slice.length] at ly2
    step with take_keepers_spec W s1 y2 x.keepers (by omega) (by rw [grown_at _ _ _ (by omega), if_neg (by omega)]; split_ifs at l2 <;> omega)
      (by omega) as ⟨good, s2, l, s3, hl⟩
    step as ⟨y3, hy3, ly3⟩
    step with take_masks_spec W s3 y3 x.masks (by omega) (by
      rw [grown_at _ _ _ (by simp [grown]; omega), if_neg (by omega), grown_at _ _ _ (by omega), if_neg (by omega)]; split_ifs at l4 <;> omega)
      as ⟨b1, s4, h4⟩
    simp only [hy2, bytes_drop, List.drop_drop, x2, x3] at hl
    rw [hy3, bytes_drop, x4, x6] at h4
    rw [hl]
    revert h4
    cases good <;> cases unpackP c.masks ((bytes b.val).drop (stopAt g c)) <;> simp

end Refine.FrazilRobust.Proof.Bureau
