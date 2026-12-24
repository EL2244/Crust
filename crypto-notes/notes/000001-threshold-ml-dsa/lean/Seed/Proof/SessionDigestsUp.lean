import Seed.Proof.SessionDigestsRound
/-! # From digests to objects, by the inputs hashed so far -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Session.Real
open Classical Finset Common Seed.Session.Frame
open scoped ENNReal
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col : Type} {A : Kinds} {k : ℕ} {Y α : Type}
  {w : Frame p Pr A K G Col k} {Dg : Type} [Fintype Pr]
  (c : Code w Dg) (h : In w Dg → Dg) (L : Finset (In w Dg))

/-- An input of the form f b among L that has the digest δ. -/
def pick {β : Type} (f : β → In w Dg) (δ : Dg) : Option β :=
  if hx : ∃ b, f b ∈ L ∧ h (f b) = δ then some hx.choose else none
def upRun (δ : Dg) : Option w.τ.Run := pick h L .run δ
def upHdr (s : S) (hd : F → Dg) : F → w.τ.PartD := fun j => if j ∈ p.committee s then (pick h L .part (hd j)).getD none
  else if hj : ∃ i ∈ p.committee s, c.free s i = j then
    (if pick h L .part (hd hj.choose) = none then some (c.label s (hd hj.choose)) else none) else none
def upSl (s : S) (y : F → Dg) : F → w.τ.SliceD := fun j => if j ∈ p.committee s then (pick h L .slice (y j)).getD none
  else if hj : ∃ i ∈ p.committee s, c.free s i = j then
    (if pick h L .slice (y hj.choose) = none then some (c.label' (y hj.choose)) else none) else none
def idIn (a : Dg × F × Dealing (F := F) (τ w Dg)) : In w Dg := .id a.1 a.2.1 a.2.2
def upId (s : S) (δ : Dg) : w.τ.Id :=
  (((pick h L idIn δ).bind fun a => (upRun h L a.1).bind fun r =>
    if ∀ j ∉ p.committee r.1, a.2.2.1 j = h (.part none) then some (r, a.2.1, upHdr c h L r.1 a.2.2.1, a.2.2.2)
    else none)).getD ((s, fun _ => none), 0, fun j => if j = 0 then some (c.label s δ) else none, 0)
def upB (s : S) : Body p (τ w Dg) → Body p w.τ
  | .join ek vk => .join ek vk | .deal d => .deal (upHdr c h L s d.1, d.2)
  | .state x => .state fun i => (x i).map fun y => (y.1, upId c h L s y.2)
  | .answer x => .answer x | .file x => .file x | .echo => .echo | .coin x => .coin x
  | .spread x => .spread (x.map fun y => (upSl c h L s y.1, y.2)) | .gather x => .gather x | .show _ => .echo
/-- Parses, read from the digest's table alone. -/
def Reads (s : S) : Body p (τ w Dg) → Prop
  | .deal d => ∀ j ∉ p.committee s, d.1 j = h (.part none)
  | .state x => ∀ j ∉ p.committee s, x j = none
  | .spread (some y) => ∀ j ∉ p.committee s, y.1 j = h (.slice none)
  | .show _ => False
  | _ => True
def upX (s : S) (x : Inbox p (τ w Dg)) : Inbox p w.τ :=
  fun j => ((x j).filter fun y => Reads h s y.1).map fun y => (upB c h L s y.1, y.2)
/-- The digests that a body names. -/
def names (s : S) : Body p (τ w Dg) → Finset Dg
  | .deal d => (p.committee s).image d.1
  | .state x => (p.committee s).biUnion fun i => ((x i).map (·.2)).toFinset
  | .spread (some y) => (p.committee s).image y.1
  | _ => ∅

variable (J : Finset Dg)
/-- No two inputs of L share a digest, and none has a digest of J. -/
def Clear : Prop := Set.InjOn h L ∧ ∀ a ∈ L, h a ∉ J
/-- The digest has an input in L, or was named before it had one. -/
def Known (δ : Dg) : Prop := δ ∈ J ∨ ∃ a ∈ L, h a = δ
/-- Each place of the header holds a hashed part, or the label of a known digest with no part. -/
def Shaped (s : S) (hd : F → w.τ.PartD) : Prop :=
  (∀ j ∈ p.committee s, (hd (c.free s j) = none ∧ .part (hd j) ∈ L) ∨ ∃ δ, hd j = none ∧
    hd (c.free s j) = some (c.label s δ) ∧ (δ ∈ J ∨ ∃ a ∈ L, h a = δ ∧ ∀ y, a ≠ .part y)) ∧
  ∀ j ∉ p.committee s, (∀ i ∈ p.committee s, c.free s i ≠ j) → hd j = none
/-- The digests inside a hashed post are known. -/
def IdsKnown (L' : Finset (In w Dg)) : Prop := ∀ a, idIn a ∈ L → Known h L J a.1 ∧
  ∀ r, .run r ∈ L' → h (.run r) = a.1 → ∀ j ∈ p.committee r.1, Known h L J (a.2.2.1 j)

variable {c h L J} {L' : Finset (In w Dg)} {J' : Finset Dg} {β : Type} {f : β → In w Dg} {δ : Dg} {s : S}
theorem pick_some {b : β} (e : pick h L f δ = some b) : f b ∈ L ∧ h (f b) = δ := by
  unfold pick at e
  split_ifs at e with hx
  cases e
  exact hx.choose_spec
theorem pick_none : pick h L f δ = none ↔ ∀ b, f b ∈ L → h (f b) ≠ δ := by
  unfold pick
  split_ifs with hx <;> simp_all
theorem pick_eq (hc : Set.InjOn h L) (hf : Function.Injective f) {b : β} (hb : f b ∈ L) :
    pick h L f (h (f b)) = some b := by
  cases e : pick h L f (h (f b)) with
  | none => exact absurd rfl (pick_none.1 e b hb)
  | some b' => rw [hf (hc (pick_some e).1 hb (pick_some e).2)]
theorem pick_congr {h' : In w Dg → Dg} (e : ∀ b, f b ∈ L ∧ h (f b) = δ ↔ f b ∈ L' ∧ h' (f b) = δ) :
    pick h L f δ = pick h' L' f δ := by
  unfold pick
  simp only [e]
theorem pick_stable (hc : Clear h L' J') (hL : L ⊆ L') (hJ : J ⊆ J') (hk : Known h L J δ) :
    pick h L f δ = pick h L' f δ := pick_congr fun b => ⟨fun a => ⟨hL a.1, a.2⟩, fun a => ⟨by
  rcases hk with hk | ⟨t, ht, e⟩
  · exact absurd (hJ hk) (a.2 ▸ hc.2 _ a.1)
  · exact hc.1 (hL ht) a.1 (e.trans a.2.symm) ▸ ht, a.2⟩⟩
theorem Known.mono (hL : L ⊆ L') (hJ : J ⊆ J') (hk : Known h L J δ) : Known h L' J' δ :=
  hk.imp (@hJ _) fun ⟨a, ha, e⟩ => ⟨a, hL ha, e⟩
theorem Clear.mono (hL : L ⊆ L') (hJ : J ⊆ J') (hc : Clear h L' J') : Clear h L J :=
  ⟨hc.1.mono hL, fun a ha e => hc.2 a (hL ha) (hJ e)⟩
theorem Shaped.mono {hd} (hL : L ⊆ L') (hJ : J ⊆ J') (hs : Shaped c h L J s hd) : Shaped c h L' J' s hd :=
  ⟨fun j hj => (hs.1 j hj).imp (fun a => ⟨a.1, hL a.2⟩) fun ⟨δ, a, b, e⟩ =>
    ⟨δ, a, b, e.imp (@hJ _) fun ⟨t, ht, e⟩ => ⟨t, hL ht, e⟩⟩, hs.2⟩
theorem free_choose {j : F} (hj : j ∈ p.committee s) :
    ∃ e : ∃ i ∈ p.committee s, c.free s i = c.free s j, e.choose = j :=
  ⟨⟨j, hj, rfl⟩, c.free_inj s (Exists.choose_spec (p := fun i => i ∈ p.committee s ∧ c.free s i = c.free s j) _).1 hj
    (Exists.choose_spec (p := fun i => i ∈ p.committee s ∧ c.free s i = c.free s j) _).2⟩

theorem upHdr_free {hd : F → Dg} {j : F} (hj : j ∈ p.committee s) : upHdr c h L s hd (c.free s j) =
    if pick h L .part (hd j) = none then some (c.label s (hd j)) else none := by
  obtain ⟨e, he⟩ := free_choose (c := c) hj
  rw [upHdr, if_neg (c.free_out s j hj).1, dif_pos e, he]
theorem upSl_free {y : F → Dg} {j : F} (hj : j ∈ p.committee s) : upSl c h L s y (c.free s j) =
    if pick h L .slice (y j) = none then some (c.label' (y j)) else none := by
  obtain ⟨e, he⟩ := free_choose (c := c) hj
  rw [upSl, if_neg (c.free_out s j hj).1, dif_pos e, he]
theorem dg_upHdr {hd : F → Dg} {j : F} (hj : j ∈ p.committee s) : dgHdr c h s (upHdr c h L s hd) j = hd j := by
  rw [dgHdr, if_pos hj, upHdr_free hj, upHdr, if_pos hj]
  cases e : pick h L .part (hd j) with
  | none => simp [c.read_label]
  | some y => simpa using (pick_some e).2
theorem dg_upSl {y : F → Dg} {j : F} (hj : j ∈ p.committee s) : dgSl c h s (upSl c h L s y) j = y j := by
  rw [dgSl, if_pos hj, upSl_free hj, upSl, if_pos hj]
  cases e : pick h L .slice (y j) with
  | none => simp [c.read_label']
  | some y => simpa using (pick_some e).2
theorem dg_upHdr' {hd : F → Dg} (hp : ∀ j ∉ p.committee s, hd j = h (.part none)) :
    dgHdr c h s (upHdr c h L s hd) = hd := funext fun j => by
  by_cases hj : j ∈ p.committee s
  · exact dg_upHdr hj
  · rw [dgHdr, if_neg hj, hp j hj]
theorem upHdr_zero (h0 : (0 : F) ∉ p.committee s) (hd : F → Dg) : upHdr c h L s hd 0 = none := by
  rw [upHdr, if_neg h0, dif_neg fun ⟨i, hi, e⟩ => (c.free_out s i hi).2 e]
theorem upHdr_congr {h' : In w Dg → Dg} {hd hd' : F → Dg} (e : ∀ j ∈ p.committee s, hd j = hd' j ∧
    pick h L .part (hd j) = pick h' L' .part (hd j)) : upHdr c h L s hd = upHdr c h' L' s hd' := funext fun j => by
  unfold upHdr
  split_ifs with h1 h2 h3 h4 h4
  · rw [(e j h1).2, (e j h1).1]
  · rw [(e _ h2.choose_spec.1).1]
  · exact absurd (by rw [← (e _ h2.choose_spec.1).1, ← (e _ h2.choose_spec.1).2]; exact h3) h4
  · exact absurd (by rw [(e _ h2.choose_spec.1).2, (e _ h2.choose_spec.1).1]; exact h4) h3
  · rfl
  · rfl
theorem upSl_congr {h' : In w Dg → Dg} {y : F → Dg} (e : ∀ j ∈ p.committee s,
    pick h L .slice (y j) = pick h' L' .slice (y j)) : upSl c h L s y = upSl c h' L' s y := funext fun j => by
  unfold upSl
  split_ifs with h1 h2 h3 h4 h4
  · rw [e j h1]
  · rfl
  · exact absurd (e _ h2.choose_spec.1 ▸ h3) h4
  · exact absurd (e _ h2.choose_spec.1 ▸ h4) h3
  · rfl
  · rfl
theorem dg_upId (h0 : ∀ s, (0 : F) ∉ p.committee s) : dgId c h (upId c h L s δ) = δ := by
  unfold upId
  rcases e1 : pick h L idIn δ with _ | a
  · simp [dgId, c.read_label]
  rcases e2 : upRun h L a.1 with _ | r
  · simp [dgId, c.read_label, e2]
  simp only [Option.bind_some, e2]
  split_ifs with hp
  · rw [Option.getD_some, dgId_neat (upHdr_zero (h0 _) _), inId, dgD, dg_upHdr' hp, (pick_some e2).2]
    exact (pick_some e1).2
  · simp [dgId, c.read_label]
theorem dg_upB (h0 : ∀ s, (0 : F) ∉ p.committee s) {b : Body p (τ w Dg)} (hb : Reads h s b) :
    dgB c h s (upB c h L s b) = b := by
  cases b with
  | deal d => simp only [upB, dgB, dgD, dg_upHdr' hb]
  | state x =>
    refine congrArg Body.state (funext fun i => ?_)
    split_ifs with hi
    · beta_reduce
      cases x i <;> simp [dg_upId h0]
    · exact (hb i hi).symm
  | spread y =>
    rcases y with _ | y
    · rfl
    · refine congrArg (fun t => Body.spread (some (t, y.2))) (funext fun j => ?_)
      by_cases hj : j ∈ p.committee s
      · exact dg_upSl hj
      · rw [dgSl, if_neg hj, hb j hj]
  | «show» t => exact hb.elim
  | _ => rfl

theorem shaped_up {hd : F → Dg} (hk : ∀ j ∈ p.committee s, Known h L J (hd j)) :
    Shaped c h L J s (upHdr c h L s hd) := by
  refine ⟨fun j hj => ?_, fun j hj hn => by rw [upHdr, if_neg hj, dif_neg fun ⟨i, hi, e⟩ => hn i hi e]⟩
  rw [upHdr_free hj, upHdr, if_pos hj]
  cases e : pick h L .part (hd j) with
  | none =>
    exact .inr ⟨hd j, rfl, if_pos rfl, (hk j hj).imp_right fun ⟨a, ha, e'⟩ =>
      ⟨a, ha, e', fun y ey => pick_none.1 e y (ey ▸ ha) (ey ▸ e')⟩⟩
  | some y => exact .inl ⟨by simp, (pick_some e).1⟩
theorem shaped_plain {hd : F → w.τ.PartD} (h1 : ∀ j ∉ p.committee s, hd j = none)
    (h2 : ∀ j ∈ p.committee s, .part (hd j) ∈ L) : Shaped c h L J s hd :=
  ⟨fun j hj => .inl ⟨h1 _ (c.free_out s j hj).1, h2 j hj⟩, fun j hj _ => h1 j hj⟩
theorem Shaped.known {hd} (hs : Shaped c h L J s hd) {j : F} (hj : j ∈ p.committee s) :
    Known h L J (dgHdr c h s hd j) := by
  rw [dgHdr, if_pos hj]
  rcases hs.1 j hj with ⟨a, b⟩ | ⟨δ, -, b, e⟩
  · rw [a]; exact .inr ⟨_, b, rfl⟩
  · rw [b, Option.map_some, Option.getD_some, c.read_label]
    exact e.imp_right fun ⟨t, ht, e, _⟩ => ⟨t, ht, e⟩
theorem Shaped.zero {hd} (hs : Shaped c h L J s hd) (h0 : (0 : F) ∉ p.committee s) : hd 0 = none :=
  hs.2 0 h0 fun i hi => (c.free_out s i hi).2
theorem Shaped.pick {hd} (hs : Shaped c h L J s hd) (hc : Clear h L J) {j : F} (hj : j ∈ p.committee s) :
    pick h L .part (dgHdr c h s hd j) = if hd (c.free s j) = none then some (hd j) else none := by
  rw [dgHdr, if_pos hj]
  rcases hs.1 j hj with ⟨a, b⟩ | ⟨δ, -, b, e⟩
  · rw [a, if_pos rfl]; exact pick_eq hc.1 (fun _ _ => In.part.inj) b
  · rw [b, Option.map_some, Option.getD_some, c.read_label, if_neg (by simp)]
    refine pick_none.2 fun y hy e' => ?_
    rcases e with e | ⟨t, ht, e, hn⟩
    · exact hc.2 _ hy (e' ▸ e)
    · exact hn y (hc.1 ht hy (e.trans e'.symm))
/-- A shaped header is read back from its digests. -/
theorem Shaped.up_dg {hd} (hs : Shaped c h L J s hd) (hc : Clear h L J) : upHdr c h L s (dgHdr c h s hd) = hd := by
  funext j
  by_cases hj : j ∈ p.committee s
  · rw [upHdr, if_pos hj, hs.pick hc hj]
    rcases hs.1 j hj with ⟨a, -⟩ | ⟨δ, a, b, -⟩
    · rw [if_pos a]; rfl
    · rw [b, a]; rfl
  by_cases hf : ∃ i ∈ p.committee s, c.free s i = j
  · obtain ⟨i, hi, rfl⟩ := hf
    rw [upHdr_free hi, hs.pick hc hi]
    rcases hs.1 i hi with ⟨a, -⟩ | ⟨δ, -, b, -⟩
    · simp [a]
    · simp [b, dgHdr, hi, c.read_label]
  · rw [upHdr, if_neg hj, dif_neg hf, hs.2 j hj fun i hi e => hf ⟨i, hi, e⟩]
theorem Shaped.test {hd} (hs : Shaped c h L J s hd) (hc : Clear h L J) {j : F} (hj : j ∈ p.committee s) {y}
    (hy : .part (some y) ∈ L) : h (.part (some y)) = dgHdr c h s hd j ↔ some y = hd j := by
  have := hs.pick hc hj
  refine ⟨fun e => ?_, fun e => ?_⟩
  · rw [← e, pick_eq hc.1 (fun _ _ => In.part.inj) hy] at this
    split_ifs at this
    exact Option.some.inj this
  · rcases hs.1 j hj with ⟨a, -⟩ | ⟨δ, a, -⟩
    · rw [dgHdr, if_pos hj, a, e]; rfl
    · rw [a] at e; cases e
theorem up_inId (h0 : ∀ s, (0 : F) ∉ p.committee s) (hc : Clear h L J) {r : w.τ.Run} {i : F}
    {d : Dealing (F := F) w.τ} (hr : .run r ∈ L) (hs : Shaped c h L J r.1 d.1) (hi : inId c h r i d ∈ L) :
    upId c h L s (h (inId c h r i d)) = (r, i, d) := by
  have e1 : pick h L idIn (h (inId c h r i d)) = some (h (.run r), i, dgD c h r.1 d) :=
    pick_eq (f := idIn) (b := (h (.run r), i, dgD c h r.1 d)) hc.1 (fun a b e => by
      rcases a with ⟨_, _, _⟩; rcases b with ⟨_, _, _⟩; cases e; rfl) hi
  have e2 : upRun h L (h (.run r)) = some r := pick_eq hc.1 (fun _ _ => In.run.inj) hr
  simp only [upId, e1, e2, Option.bind_some]
  rw [if_pos (show ∀ j ∉ p.committee r.1, (dgD c h r.1 d).1 j = h (.part none) from fun j hj => if_neg hj),
    Option.getD_some, dgD, hs.up_dg hc]
theorem upId_stable (hc : Clear h L' J') (hL : L ⊆ L') (hJ : J ⊆ J') (hi : IdsKnown h L J L') (hk : Known h L J δ) :
    upId c h L s δ = upId c h L' s δ := by
  unfold upId upRun
  rw [← pick_stable hc hL hJ hk]
  rcases e1 : pick h L idIn δ with _ | a
  · rfl
  obtain ⟨h1, h2⟩ := hi a (pick_some e1).1
  simp only [Option.bind_some, ← pick_stable hc hL hJ h1]
  rcases e2 : pick h L .run a.1 with _ | r
  · rfl
  simp only [Option.bind_some]
  rw [upHdr_congr (L' := L') fun j hj =>
    ⟨rfl, pick_stable hc hL hJ (h2 r (hL (pick_some e2).1) (pick_some e2).2 j hj)⟩]
theorem upB_stable (hc : Clear h L' J') (hL : L ⊆ L') (hJ : J ⊆ J') (hi : IdsKnown h L J L') {b : Body p (τ w Dg)}
    (hb : Reads h s b) (hk : ∀ δ ∈ names s b, Known h L J δ) : upB c h L s b = upB c h L' s b := by
  cases b with
  | deal d =>
    simp only [upB]
    rw [upHdr_congr (L' := L') fun j hj => ⟨rfl, pick_stable hc hL hJ (hk _ (mem_image_of_mem _ hj))⟩]
  | state x =>
    refine congrArg Body.state (funext fun i => ?_)
    rcases e : x i with _ | y
    · rfl
    have hi' : i ∈ p.committee s := by_contra fun hn => by rw [hb i hn] at e; cases e
    rw [Option.map_some, Option.map_some, upId_stable hc hL hJ hi (hk _ (mem_biUnion.2 ⟨i, hi', by simp [e]⟩))]
  | spread y =>
    rcases y with _ | y
    · rfl
    · simp only [upB, Option.map_some]
      rw [upSl_congr (L' := L') fun j hj => pick_stable hc hL hJ (hk _ (mem_image_of_mem _ hj))]
  | _ => rfl
end Seed.Session.Real
