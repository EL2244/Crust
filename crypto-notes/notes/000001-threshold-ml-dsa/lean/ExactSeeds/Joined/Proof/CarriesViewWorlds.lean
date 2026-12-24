import SeedEngine.Proof.Honest
/-! # An honest batch with carried wires: the worlds of its parties -/
noncomputable section
namespace ExactSeeds.Joined.Proof.Carry.View
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Proof SeedEngine.Proof.Game SeedEngine.Proof.Honest
open scoped ENNReal
/-- A plan for a batch that may carry wires, with their values and the points of all holders, and the number of its run. -/
structure Later (G : Setting) [G.Chosen] extends G.Plan where
  (car : G.Cars) (pts : G.H → G.Cars) (run : ℕ)
namespace Later
variable {G : Setting} [G.Chosen] (X : G.Profile) (p : Later G)
def hand (t : G.Sets → G.Stream) : G.Hand := ⟨t, fun s c => (p.prog.reads s c).map fun _ => p.car s c, p.car, p.lasting.at none⟩
def Follows (t : G.Sets → G.Stream) (a : G.Replies) (r : ℕ) : Prop :=
  let P := p.prog
  let h := p.hand t
  let e := P.inView a
  let y (j : G.H) (k : ℕ) := if k = 1 then p.first j (P.early j (Program.held j t)) else p.entry j k (P.pub (P.before k e))
  ∃ d : G.H → G.Replies, (∀ j x, ¬ (P.IsSum (.prog x) ∧ j ∈ P.senders (.prog x)) → d j x = 0) ∧ ∀ x, P.round x ≤ r →
    match P.role x with
    | .note j value => a x = value (P.own j h (p.priv j)) (P.pub (P.before (P.round x) e))
        fun x' => if P.round x' = P.round x then d j x' else 0
    | .sum S _ _ cut _ =>
      ∑ j ∈ S, d j x = ∑ j ∈ S, P.privately j (P.own j h (p.priv j)) e (y j (P.round x)) x + P.summed h e x ∧
      a x = p.rule x (P.pub (P.before (P.round x) e)) fun j => if j ∈ S then cut (d j x) else 0
    | _ => a x = P.truth h p.priv e x
/-- Carried and lasting wires are sharings of degree `f`, and nobody knows a carried value. -/
structure Fits : Prop where
  values : ∀ s c, p.car s c ∈ (G.kind s).W
  carried : ∀ s c a, p.prog.reads s c = some a → a.knows = ∅ ∧
    (G.kind s).pts.Shares ((G.kind s).slot a.slot) Set.univ G.f (fun j => p.pts j s c) (p.car s c)
  allowed : ∀ j ∈ p.prog.targets, p.prog.allowed j (p.priv j)
  needs : ∀ s l, p.prog.needs s l → (p.lasting s l).isSome
  shared : ∀ s l v y, p.lasting s l = some (v, y) →
    v ∈ (G.kind s).W ∧ (G.kind s).pts.Shares ((G.kind s).slot (G.lasSlot s l)) Set.univ G.f y v
  back : ∀ x b, p.prog.bundle x = some b → ∀ τ : G.Replies,
    p.back x b (p.prog.joined b (fun x' => (G.kind _).up (τ x')) (p.prog.maskSlot x)) = τ x
def live (ν : G.H → G.Dg) (j : G.H) (v : G.View) : G.Live :=
  ⟨⟨p.prog, ν, p.source⟩, p.priv j, fun _ _ => none, p.pts j, p.lasting.at (some j), v, 0, fun _ => none⟩
end Later
variable {G : Setting} [G.Chosen] {X : G.Profile} {N : G.Matching} {p : Later G} {hid : G.Table} {ν : G.H → G.Dg} {v : G.View}
  {a : G.Replies} {o : G.H → G.Sent}

variable (p hid) in
/-- The streams that a party reads. -/
def tab (j : G.H) : G.Table := if j ∈ G.corrupt then p.known else hid.mix p.known
variable (p hid) in
/-- The values under a name. -/
def vals (rid : G.Dg) : G.World := ⟨p.hand ((hid.mix p.known).src rid), (hid.mix p.known).side rid⟩
variable (p hid) in
/-- The entry of a party for round `k`. -/
def entryAt (rid : G.Dg) (a : G.Replies) (j : G.H) (k : ℕ) : G.Entry :=
  if k = 1 then p.first j (p.prog.early j (Program.held j ((hid.mix p.known).src rid)))
  else p.entry j k (p.prog.pub (p.prog.before k a))
variable (p hid) in
/-- The message of a target for the round after the view, with the coins `z` of its tree. -/
def msgOf (ν : G.H → G.Dg) (v : G.View) (a : G.Replies) (j : G.H) (z : ℕ → G.K.Λ) : G.Msg :=
  (p.live ν j v).message (tab p hid j) j (entryAt p hid v.rid a j (v.len + 1)) z
variable (p hid) in
/-- The view holds the replies `a` of honest code, and true replies at the places of the link and the check. -/
structure Along (v : G.View) (a : G.Replies) : Prop where
  replies : p.prog.replies v.seen = p.prog.before (v.len + 1) (p.prog.inView a)
  follows : p.Follows ((hid.mix p.known).src v.rid) a v.len
  real : ∀ y, (∀ x, y ≠ .prog x) → p.prog.when y ≠ 0 → p.prog.when y ≤ v.len →
    p.prog.reply v.seen y = actual p.prog (vals p hid v.rid) p.priv v.seen (coinsOf p.prog v.seen y) y
variable (p) in
/-- The sums of the messages for the round after the view. -/
abbrev sums (v : G.View) (a : G.Replies) (o : G.H → G.Sent) : G.Msg := p.gather (p.prog.pub (p.prog.before (v.len + 1) a)) o
variable (p) in
/-- The replies with those of the round after the view. -/
abbrev more (v : G.View) (a : G.Replies) (o : G.H → G.Sent) : G.Replies := fun x =>
  if p.prog.round x = v.len + 1 then sums p v a o (.prog x) else a x
variable (p) in
/-- The private replies of a target. -/
def gotOf (a : G.Replies) (w : G.H) : (x : G.Place) → Option (G.kind (G.sort x)).V := fun x =>
  if p.prog.target x = some w then some (a x) else none

variable (p hid) in
/-- The world of a party. -/
def world (ν : G.H → G.Dg) (v : G.View) (j : G.H) : G.World := (p.live ν j v).world (tab p hid j)
theorem tab_honest {j : G.H} (hj : j ∉ G.corrupt) : tab p hid j = hid.mix p.known := if_neg hj
theorem tab_corrupt {j : G.H} (hj : j ∈ G.corrupt) : tab p hid j = p.known := if_pos hj
theorem tab_src (ok : G.Ok) {j : G.H} {U : G.Sets} (hU : j ∉ U.1) (n : G.Dg) :
    (tab p hid j).src n U = (hid.mix p.known).src n U := by
  unfold tab
  split_ifs with hj
  exacts [(if_neg (ne_plus ok hj hU)).symm, rfl]
theorem tab_side (ok : G.Ok) {j : G.H} {U : G.Sets} (hU : j ∉ U.1) (n : G.Dg) :
    (tab p hid j).side n U = (hid.mix p.known).side n U := by
  unfold tab
  split_ifs with hj
  exacts [(if_neg (ne_plus ok hj hU)).symm, rfl]
theorem tab_blind (ok : G.Ok) {j : G.H} {U : G.Sets} (hU : j ∉ U.1) (n : G.Dg) :
    (tab p hid j).blind n U = (hid.mix p.known).blind n U := by
  unfold tab
  split_ifs with hj
  exacts [(if_neg (ne_plus ok hj hU)).symm, rfl]
theorem tab_pad (j l : G.H) (r : ZMod (2 ^ 16)) (g : G.Dg) :
    (tab p hid j).pad r g s(j, l) = (hid.mix p.known).pad r g s(j, l) := by
  unfold tab
  split_ifs with hj
  exacts [(if_neg (not_quiet hj l)).symm, rfl]
theorem tab_verdict (j l : G.H) (g : G.Dg) (w : G.H) :
    (tab p hid j).verdict g w s(j, l) = (hid.mix p.known).verdict g w s(j, l) := by
  unfold tab
  split_ifs with hj
  exacts [(if_neg (not_quiet hj l)).symm, rfl]
theorem vals_values (fits : p.Fits) (rid : G.Dg) : p.prog.Values (vals p hid rid).toHand := by
  refine ⟨fun s c => ⟨fits.values s c, rfl⟩, fun s l => ?_⟩
  · show ((p.lasting s l).map fun y => ((none : Option G.H).map y.2).getD y.1).getD 0 ∈ _
    cases e : p.lasting s l with
    | none => exact Subring.zero_mem _
    | some y => exact (fits.shared s l y.1 y.2 e).1
theorem spread (ok : G.Ok) (fits : p.Fits) (ν : G.H → G.Dg) (v : G.View) :
    Spread p.prog (vals p hid v.rid) (world p hid ν v) Set.univ :=
  ⟨vals_values fits _, fun _ _ _ hU => ⟨tab_src ok hU _, tab_side ok hU _⟩, fun j _ s c k => by
    unfold Program.knows at k
    cases e : p.prog.reads s c with
    | none => simp [e] at k
    | some a => simp [e, (fits.carried s c a e).1] at k, fun s c a h => (fits.carried s c a h).2⟩
theorem lasts (fits : p.Fits) (ν : G.H → G.Dg) (v : G.View) :
    Lasts p.prog (vals p hid v.rid) (world p hid ν v) Set.univ := by
  intro s l hl
  obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (fits.needs s l hl)
  have := (fits.shared s l y.1 y.2 e).2
  simpa only [world, vals, Later.live, Later.hand, Live.world, Store.at, e, Option.map_some, Option.getD_some, Option.map_none,
    Option.getD_none] using this
/-- The cover of a party reads one table of values of keys. -/
theorem covering_tab (v : G.View) (j : G.H) (b : G.Bundle) : covering p.prog (tab p hid j) v j (.bundle b) =
    (G.carrier b).slots.cover p.prog.preparers {B ∈ G.family | B ⊆ p.prog.preparers}
      ((hid.mix p.known).cover (v.len + 1 : ℕ) v.now · b) j := by
  refine sum_congr rfl fun B hB => congrArg (· * _) ?_
  unfold tab
  split_ifs with hj
  · simp only [Table.mix]
    simp only [mem_filter] at hB
    rw [if_neg fun d => disjoint_left.1 d hB.2 hj]
  · rfl
/-- The pads of a round cancel over the senders of a place. -/
theorem sum_padding (v : G.View) {y : G.Spot} (nb : ¬ y.IsBundle) :
    ∑ j ∈ p.prog.senders y, padding p.prog (tab p hid j) v j (fun _ => True) y = 0 := by
  simp only [Pack.padding_plain nb, filter_true, tab_pad]
  exact Pad.sum_signed _ fun a => (hid.mix p.known).pad (v.len + 1 : ℕ) v.now a y
theorem owner_prep (hP : p.prog.Shape X) {y : G.Spot} {j : G.H} (hy : p.prog.when y ≠ 0) (ho : p.prog.owner y = some j) :
    j ∈ p.prog.preparers := by
  by_cases hp : ∀ x, y ≠ .prog x
  · exact (hP.dealers j (dealer_of_when hy ho hp)).1
  · obtain ⟨x, rfl⟩ : ∃ x, y = .prog x := by simpa using hp
    have hf := (hP.places x).1
    unfold Program.Fitted at hf
    simp only [Program.owner] at ho
    cases e : p.prog.role x <;> rw [e] at hf ho <;> cases ho
    exacts [hf.2, hf.2]
theorem senders_prep (hP : p.prog.Shape X) (y : G.Spot) : p.prog.senders y ⊆ p.prog.preparers := senders_preparers hP y
theorem senders_owned {y : G.Spot} {j : G.H} (ho : p.prog.owner y = some j) : p.prog.senders y = ∅ := senders_of_owner ho
theorem pub_inView (r : ℕ) (a : G.Replies) : p.prog.pub (p.prog.before r (p.prog.inView a)) = p.prog.pub (p.prog.before r a) := by
  funext x
  cases e : p.prog.role x <;> simp only [Program.pub, Program.before, Program.inView, Program.target, e, if_true]
end ExactSeeds.Joined.Proof.Carry.View
