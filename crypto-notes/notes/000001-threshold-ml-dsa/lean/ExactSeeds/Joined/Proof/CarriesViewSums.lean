import ExactSeeds.Joined.Proof.CarriesViewWorlds
/-! # An honest batch with carried wires: the sums of honest messages -/
noncomputable section
namespace ExactSeeds.Joined.Proof.Carry.View
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Proof SeedEngine.Proof.Game SeedEngine.Proof.Honest
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {N : G.Matching} {p : Later G} {hid : G.Table} {ν : G.H → G.Dg} {v : G.View}
  {a : G.Replies} {o : G.H → G.Sent}

variable (p) in
/-- The reply at one place is that of honest code. -/
structure Obeys (t : G.Sets → G.Stream) (a : G.Replies) (d : G.H → G.Replies) (x : G.Place) : Prop where
  note : ∀ j value, p.prog.role x = .note j value → a x = value (p.prog.own j (p.hand t) (p.priv j))
    (p.prog.pub (p.prog.before (p.prog.round x) (p.prog.inView a))) fun x' => if p.prog.round x' = p.prog.round x then d j x' else 0
  sum : ∀ S term ws cut b, p.prog.role x = .sum S term ws cut b →
    ∑ j ∈ S, d j x = ∑ j ∈ S, p.prog.privately j (p.prog.own j (p.hand t) (p.priv j)) (p.prog.inView a)
      (if p.prog.round x = 1 then p.first j (p.prog.early j (Program.held j t))
        else p.entry j (p.prog.round x) (p.prog.pub (p.prog.before (p.prog.round x) (p.prog.inView a)))) x +
      p.prog.summed (p.hand t) (p.prog.inView a) x ∧
    a x = p.rule x (p.prog.pub (p.prog.before (p.prog.round x) (p.prog.inView a))) fun j => if j ∈ S then cut (d j x) else 0
  other : (∀ j value, p.prog.role x ≠ .note j value) → (∀ S term ws cut b, p.prog.role x ≠ .sum S term ws cut b) →
    a x = p.prog.truth (p.hand t) p.priv (p.prog.inView a) x
theorem follows_iff {t : G.Sets → G.Stream} {r : ℕ} : p.Follows t a r ↔ ∃ d : G.H → G.Replies,
    (∀ j x, ¬ (p.prog.IsSum (.prog x) ∧ j ∈ p.prog.senders (.prog x)) → d j x = 0) ∧ ∀ x, p.prog.round x ≤ r → Obeys p t a d x := by
  unfold Later.Follows
  refine exists_congr fun d => and_congr_right fun _ => forall_congr' fun x => imp_congr_right fun _ => ?_
  cases e : p.prog.role x with
  | note j value =>
    simp only [e]
    refine ⟨fun h => ⟨fun j' value' e' => ?_, fun _ _ _ _ _ e' => ?_, fun h' => absurd e (h' _ _)⟩, fun h => h.note _ _ e⟩ <;>
      rw [e] at e' <;> cases e'
    exact h
  | sum S term ws cut b =>
    simp only [e]
    refine ⟨fun h => ⟨fun j' value' e' => ?_, fun _ _ _ _ _ e' => ?_, fun _ h' => absurd e (h' _ _ _ _ _)⟩,
      fun h => h.sum _ _ _ _ _ e⟩ <;> rw [e] at e' <;> cases e'
    exact h
  | _ =>
    simp only [e]
    refine ⟨fun h => ⟨fun j' value' e' => ?_, fun _ _ _ _ _ e' => ?_, fun _ _ => h⟩,
      fun h => h.other (fun _ _ e' => ?_) fun _ _ _ _ _ e' => ?_⟩ <;> rw [e] at e' <;> cases e'
theorem follows_mono {t : G.Sets → G.Stream} {r r' : ℕ} (h : p.Follows t a r) (hr : r' ≤ r) : p.Follows t a r' :=
  let ⟨d, h0, hd⟩ := follows_iff.1 h
  follows_iff.2 ⟨d, h0, fun x hx => hd x (hx.trans hr)⟩
theorem when_round (hP : p.prog.Shape X) (x : G.Place) : p.prog.when (.prog x) = p.prog.round x := by
  have hf := (hP.places x).1
  unfold Program.Fitted at hf
  cases e : p.prog.role x <;> simp only [Program.when, e]
  rw [e] at hf
  exact hf.symm
theorem idle_of_zero (hP : p.prog.Shape X) {x : G.Place} (h : p.prog.round x = 0) : p.prog.role x = .idle := by
  have hf := (hP.places x).1
  unfold Program.Fitted at hf
  cases e : p.prog.role x <;> rw [e] at hf <;> first | rfl | exact absurd hf.1 (by omega)
theorem along_first (hP : p.prog.Shape X) (rid : G.Dg) : Along p hid ⟨rid, []⟩ 0 := by
  refine ⟨?_, follows_iff.2 ⟨0, fun _ _ _ => rfl, fun x hx => ?_⟩, fun y _ h1 h2 => absurd (Nat.le_zero.1 h2) h1⟩
  · funext x
    simp [Program.replies, Program.reply, Seen.step, View.seen, Program.before, Program.inView]
  · have e := idle_of_zero hP (Nat.le_zero.1 hx)
    refine ⟨fun _ _ e' => ?_, fun _ _ _ _ _ e' => ?_, fun _ _ => by simp only [Program.truth, e]; rfl⟩ <;>
      rw [e] at e' <;> cases e'
variable (p hid) in
/-- The padded terms of a party for the round after the view. -/
def paddedOf (ν : G.H → G.Dg) (v : G.View) (a : G.Replies) (j : G.H) : G.Msg :=
  (p.live ν j v).padded (tab p hid j) j (entryAt p hid v.rid a j (v.len + 1))
theorem msg_eq (j : G.H) (z : ℕ → G.K.Λ) (y : G.Spot) : msgOf p hid ν v a j z y =
    if p.prog.when y = v.len + 1 ∧ p.prog.owner y = some j then
      p.prog.listed (world p hid ν v j) (p.priv j) v.seen (p.prog.atSums (paddedOf p hid ν v a j)) z y
    else if p.prog.when y = v.len + 1 ∧ j ∈ p.prog.senders y then p.prog.cut y (paddedOf p hid ν v a j y) else 0 := rfl
theorem padded_eq (j : G.H) (y : G.Spot) : paddedOf p hid ν v a j y =
    if p.prog.when y = v.len + 1 ∧ j ∈ p.prog.senders y then
      p.prog.term (some j) (world p hid ν v j) v.seen y + padding p.prog (tab p hid j) v j (fun _ => True) y +
        match y with
        | .prog x => p.prog.privately j (p.prog.own j (world p hid ν v j).toHand (p.priv j)) (p.prog.replies v.seen)
            (entryAt p hid v.rid a j (v.len + 1)) x
        | _ => 0
    else 0 := rfl
theorem gather_plain (hP : p.prog.Shape X) {e : G.Replies} {y : G.Spot} (hy : ¬ p.prog.IsSum y) (np : ¬ p.prog.Bundled y) :
    p.gather e o y = ∑ j, (o j).msg y := by
  cases y with
  | prog x =>
    refine (if_neg hy).trans ?_
    cases k : p.prog.bundle x with
    | none => rfl
    | some b => exact absurd (Pack.bundled_of hP k).1 np
  | _ => rfl
theorem not_sum_owned {y : G.Spot} {j : G.H} (ho : p.prog.owner y = some j) : ¬ p.prog.IsSum y := by
  rintro ⟨x, S, t, w, c, b, rfl, e⟩
  simp only [Program.owner, e] at ho
  cases ho
theorem cut_plain {y : G.Spot} (hy : ¬ p.prog.IsSum y) (d : Spot.V G y) : p.prog.cut y d = d := by
  cases y with
  | prog x =>
    cases e : p.prog.role x <;> simp only [Program.cut, e]
    exact absurd ⟨x, _, _, _, _, _, rfl, e⟩ hy
  | _ => rfl
section Step
variable {z : G.H → ℕ → G.K.Λ} (ho : ∀ j, (o j).msg = if j ∈ p.prog.targets then msgOf p hid ν v a j (z j) else 0)
include ho
theorem sums_owned (hP : p.prog.Shape X) {y : G.Spot} {j : G.H} (hj : p.prog.owner y = some j) :
    sums p v a o y = (o j).msg y := by
  rw [sums, gather_plain hP (not_sum_owned hj) (Pack.not_bundled_of_owner hj)]
  refine sum_eq_single j (fun l _ ne => ?_) (by simp)
  rw [ho]
  split_ifs
  · rw [msg_eq, if_neg fun h => ne (Option.some.inj (h.2.symm.trans hj)), if_neg (by simp [senders_owned hj])]
  · rfl
theorem sums_listed (ok : G.Ok) (hP : p.prog.Shape X) (fits : p.Fits) {y : G.Spot} {j : G.H} (hy : p.prog.when y = v.len + 1)
    (hj : p.prog.owner y = some j) : sums p v a o y =
      p.prog.listed (vals p hid v.rid) (p.priv j) v.seen (p.prog.atSums (paddedOf p hid ν v a j)) (z j) y := by
  have h0 : p.prog.when y ≠ 0 := by omega
  rw [sums_owned ho hP hj, ho, if_pos (hP.preparers.1 (owner_prep hP h0 hj)), msg_eq, if_pos ⟨hy, hj⟩,
    listed_eq hP (spread ok fits ν v) (Set.mem_univ j) h0 hj]
theorem msg_free (hP : p.prog.Shape X) {y : G.Spot} (hy : p.prog.when y = v.len + 1) (hn : p.prog.owner y = none) (j : G.H) :
    (o j).msg y = if j ∈ p.prog.senders y then p.prog.cut y (paddedOf p hid ν v a j y) else 0 := by
  rw [ho]
  by_cases hj : j ∈ p.prog.targets
  · rw [if_pos hj, msg_eq, if_neg (by simp [hn])]
    simp only [hy, true_and]
  · rw [if_neg hj, if_neg fun h => hj (hP.preparers.1 (senders_prep hP y h))]
    rfl
omit ho in
theorem sum_padded (ok : G.Ok) (hP : p.prog.Shape X) (fits : p.Fits) {y : G.Spot} (hy : p.prog.when y = v.len + 1)
    (hn : p.prog.owner y = none) (nb : ¬ y.IsBundle) (np : ¬ p.prog.Bundled y) : ∑ j ∈ p.prog.senders y, paddedOf p hid ν v a j y =
      p.prog.term none (vals p hid v.rid) v.seen y + ∑ j ∈ p.prog.senders y,
        match (generalizing := false) y with
        | .prog x => p.prog.privately j (p.prog.own j (world p hid ν v j).toHand (p.priv j)) (p.prog.replies v.seen)
            (entryAt p hid v.rid a j (v.len + 1)) x
        | _ => 0 := by
  rw [sum_congr rfl fun j hj => by rw [padded_eq, if_pos ⟨hy, hj⟩], sum_add_distrib, sum_add_distrib, sum_padding v nb, add_zero,
    sum_terms ok hP (spread ok fits ν v) (by omega) hn nb np (Set.subset_univ _) fun _ => lasts fits ν v]
/-- The messages of a bundle decode to the true replies of its places. -/
theorem sums_packed (ok : G.Ok) (hP : p.prog.Shape X) (fits : p.Fits) {x : G.Place} (hy : p.prog.when (.prog x) = v.len + 1)
    (hb : p.prog.Bundled (.prog x)) : sums p v a o (.prog x) = p.prog.term none (vals p hid v.rid) v.seen (.prog x) := by
  obtain ⟨b, k⟩ : ∃ b, p.prog.bundle x = some b := by
    obtain ⟨_, ⟨⟩, -, k⟩ := hb
    exact Option.isSome_iff_exists.1 k
  have hw : p.prog.when (.bundle b) = v.len + 1 := (Pack.bundled_of hP k).2.1.symm.trans hy
  obtain ⟨g, lt, slot, pt⟩ := Pack.bundle_poly hP (spread (hid := hid) ok fits ν v) (lasts fits ν v) (b := b) (by omega) v.seen
    ((hid.mix p.known).cover (v.len + 1 : ℕ) v.now · b)
  refine (if_neg fun s => Pack.not_bundled_of_sum s hb).trans ?_
  rw [k, Option.map_some, Option.getD_some, Packing.decode_eq _ ⟨g, le_rfl, slot _, fun j hj => ?_⟩ lt]
  · exact fits.back x b k fun x' => p.prog.term none (vals p hid v.rid) v.seen (.prog x')
  · have hj' : j ∈ p.prog.senders (.bundle b) := hj
    rw [pt j trivial hj, msg_free ho hP hw rfl, if_pos hj', padded_eq, if_pos ⟨hw, hj'⟩, Pack.padding_bundle, covering_tab]
    exact (add_zero _).symm
theorem sums_free (ok : G.Ok) (hP : p.prog.Shape X) (fits : p.Fits) {y : G.Spot} (hy : p.prog.when y = v.len + 1)
    (hn : p.prog.owner y = none) (hs : ¬ p.prog.IsSum y) (nb : ¬ y.IsBundle) :
    sums p v a o y = p.prog.term none (vals p hid v.rid) v.seen y := by
  by_cases np : p.prog.Bundled y
  · obtain ⟨x, rfl, -⟩ := id np
    exact sums_packed ho ok hP fits hy np
  rw [sums, gather_plain hP hs np]
  simp only [msg_free ho hP hy hn, cut_plain hs]
  rw [sum_ite_mem, univ_inter, sum_padded ok hP fits hy hn nb np, sum_eq_zero, add_zero]
  intro j _
  cases y with
  | prog x =>
    cases e : p.prog.role x <;> simp only [Program.privately, e]
    exact absurd ⟨x, _, _, _, _, _, rfl, e⟩ hs
  | _ => rfl
end Step
end ExactSeeds.Joined.Proof.Carry.View
