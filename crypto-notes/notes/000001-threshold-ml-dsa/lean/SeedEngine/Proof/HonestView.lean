import SeedEngine.Proof.HonestWorlds
import SeedEngine.Proof.Game.Errors
/-! The sums of honest messages are true. -/
noncomputable section
namespace SeedEngine.Proof.Honest
open Common Finset Function Classical Setting Game
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {N : G.Matching} {p : G.Plan} {hid : G.Table} {ν : G.H → G.Dg} {v : G.View}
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
  unfold Plan.Follows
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

/-- A corrupt target computes its early reads from the known streams. -/
theorem held_known (ok : G.Ok) {j : G.H} (hj : j ∈ G.corrupt) (rid : G.Dg) :
    Program.held j (p.known.src rid) = Program.held j ((hid.mix p.known).src rid) := by
  funext U
  unfold Program.held
  split_ifs with hU
  · rfl
  · rw [← tab_src ok hU, tab_corrupt hj]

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

theorem sums_listed (ok : G.Ok) (hP : p.prog.Shape X) (fits : p.Fits X) {y : G.Spot} {j : G.H} (hy : p.prog.when y = v.len + 1)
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
theorem sum_padded (ok : G.Ok) (hP : p.prog.Shape X) (fits : p.Fits X) {y : G.Spot} (hy : p.prog.when y = v.len + 1)
    (hn : p.prog.owner y = none) (nb : ¬ y.IsBundle) (np : ¬ p.prog.Bundled y) : ∑ j ∈ p.prog.senders y, paddedOf p hid ν v a j y =
      p.prog.term none (vals p hid v.rid) v.seen y + ∑ j ∈ p.prog.senders y,
        match (generalizing := false) y with
        | .prog x => p.prog.privately j (p.prog.own j (world p hid ν v j).toHand (p.priv j)) (p.prog.replies v.seen)
            (entryAt p hid v.rid a j (v.len + 1)) x
        | _ => 0 := by
  rw [sum_congr rfl fun j hj => by rw [padded_eq, if_pos ⟨hy, hj⟩], sum_add_distrib, sum_add_distrib, sum_padding v nb, add_zero,
    sum_terms ok hP (spread ok fits ν v) (by omega) hn nb np (Set.subset_univ _) fun _ => lasts fits ν v]

/-- The messages of a bundle decode to the true replies of its places. -/
theorem sums_packed (ok : G.Ok) (hP : p.prog.Shape X) (fits : p.Fits X) {x : G.Place} (hy : p.prog.when (.prog x) = v.len + 1)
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

theorem sums_free (ok : G.Ok) (hP : p.prog.Shape X) (fits : p.Fits X) {y : G.Spot} (hy : p.prog.when y = v.len + 1)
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

/-- Each list stands in the reply. -/
theorem lists_stand (hP : p.prog.Shape X) {z : G.H → ℕ → G.K.Λ}
    (ho : ∀ j, (o j).msg = if j ∈ p.prog.targets then msgOf p hid ν v a j (z j) else 0) {y : G.Spot} {j : G.H}
    (hy : p.prog.when y = v.len + 1) (hj : p.prog.owner y = some j) :
    p.prog.keep (v.len + 1) (sums p v a o) y = (o j).msg y := by
  rw [← sums_owned ho hP hj]
  refine if_pos ⟨hy, by omega, fun ⟨_, e⟩ => (nomatch e ▸ hj), fun x e => ?_⟩
  subst e
  simp only [Program.owner] at hj
  cases e : p.prog.role x <;> simp only [Program.target, e]
  rw [e] at hj
  cases hj

theorem before_more {k : ℕ} (hk : k ≤ v.len + 1) :
    p.prog.before k (p.prog.inView (more p v a o)) = p.prog.before k (p.prog.inView a) :=
  before_congr fun x hx => by simp only [Program.inView, more, if_neg (show ¬ p.prog.round x = v.len + 1 by omega)]

theorem follows_step (ok : G.Ok) (hP : p.prog.Shape X) (fits : p.Fits X) (h : Along p hid v a) {z : G.H → ℕ → G.K.Λ}
    (ho : ∀ j, (o j).msg = if j ∈ p.prog.targets then msgOf p hid ν v a j (z j) else 0) :
    p.Follows ((hid.mix p.known).src v.rid) (more p v a o) (v.len + 1) := by
  obtain ⟨d, h0, hd⟩ := follows_iff.1 h.follows
  refine follows_iff.2 ⟨fun j x => if p.prog.round x = v.len + 1 then p.prog.atSums (paddedOf p hid ν v a j) x else d j x,
    fun j x hx => ?_, fun x hx => ?_⟩
  · dsimp only
    split_ifs
    · cases e : p.prog.role x <;> simp only [Program.atSums, e]
      rw [padded_eq, if_neg fun k => hx ⟨⟨x, _, _, _, _, _, rfl, e⟩, k.2⟩]
    · exact h0 j x hx
  by_cases hr : p.prog.round x = v.len + 1
  · have hw : p.prog.when (.prog x) = v.len + 1 := (when_round hP x).trans hr
    have hb : p.prog.before (p.prog.round x) (p.prog.replies v.seen) =
        p.prog.before (p.prog.round x) (p.prog.inView (more p v a o)) := by
      rw [before_more hr.le, h.replies, before_before hr.le]
    have hm : more p v a o x = sums p v a o (.prog x) := if_pos hr
    refine ⟨fun j value e => ?_, fun S term ws cut b e => ?_, fun h1 h2 => ?_⟩
    · rw [hm, sums_listed ho ok hP fits hw (j := j) (by simp only [Program.owner, e]), listed_note e, hb]
      refine congrArg _ (funext fun x' => ?_)
      rw [hr]
      split_ifs with k
      · rfl
      · cases e' : p.prog.role x' <;> simp only [Program.atSums, e']
        rw [padded_eq, if_neg fun k' => k ((when_round hP x').symm.trans k'.1)]
    · have hS : p.prog.senders (.prog x) = S := by simp only [Program.senders, e]
      have hn : p.prog.owner (.prog x) = none := by simp only [Program.owner, e]
      have hs : p.prog.IsSum (.prog x) := ⟨x, _, _, _, _, _, rfl, e⟩
      have ha (j) : p.prog.atSums (paddedOf p hid ν v a j) x = paddedOf p hid ν v a j (.prog x) := by
        simp only [Program.atSums, e]
      simp only [if_pos hr, ha]
      constructor
      · have := sum_padded (hid := hid) (ν := ν) (a := a) ok hP fits hw hn nofun (Pack.not_bundled_of_sum hs)
        rw [hS] at this
        rw [this, term_summed hs, summed_before hb, add_comm]
        refine congrArg (· + _) (sum_congr rfl fun j _ => ?_)
        show p.prog.privately j _ _ _ x = _
        rw [own_eq (spread ok fits ν v) (Set.mem_univ j), privately_before hb, before_more hr.le, pub_inView, hr]
        rfl
      · rw [before_more hr.le, pub_inView, hr]
        refine (if_pos hs).trans (congrArg _ (funext fun j => ?_))
        rw [msg_free ho hP hw hn, hS]
        simp only [Program.cut, e]
    · rw [hm, ← truth_before hb]
      have hs : ¬ p.prog.IsSum (.prog x) := fun ⟨x', S, t, w, c, b, e', e⟩ => by
        cases e'
        exact h2 _ _ _ _ _ e
      cases e : p.prog.role x with
      | idle => simp only [Program.when, e] at hw; omega
      | input j value => rw [sums_listed ho ok hP fits hw (j := j) (by simp only [Program.owner, e]), listed_input e]; rfl
      | note j value => exact absurd e (h1 _ _)
      | kept S φ =>
        rw [sums_free ho ok hP fits hw (by simp only [Program.owner, e]) hs nofun, term_truth (.inl (.inl ⟨S, φ, e⟩)) p.priv]; rfl
      | opened S φ how =>
        rw [sums_free ho ok hP fits hw (by simp only [Program.owner, e]) hs nofun,
          term_truth (.inl (.inr ⟨how, S, φ, e⟩)) p.priv]; rfl
      | loose S φ w =>
        rw [sums_free ho ok hP fits hw (by simp only [Program.owner, e]) hs nofun, term_truth (.inr ⟨S, φ, w, e⟩) p.priv]; rfl
      | sum S t w c b => exact absurd e (h2 _ _ _ _ _)
  · have hb := before_more (p := p) (a := a) (o := o) hx
    have hm : more p v a o x = a x := if_neg hr
    have k := hd x (by omega)
    refine ⟨fun j value e => ?_, fun S term ws cut b e => ?_, fun h1 h2 => ?_⟩
    · rw [hm, hb, k.note j value e]
      refine congrArg _ (funext fun x' => ?_)
      by_cases k' : p.prog.round x' = p.prog.round x
      · rw [if_pos k', if_pos k', if_neg (k' ▸ hr)]
      · rw [if_neg k', if_neg k']
    · simp only [if_neg hr, hm, hb, privately_before hb, summed_before hb]
      exact k.sum _ _ _ _ _ e
    · rw [hm, truth_before hb]
      exact k.other h1 h2

theorem keep_more (hP : p.prog.Shape X) (x : G.Place) (k : p.prog.round x = v.len + 1) :
    p.prog.keep (v.len + 1) (sums p v a o) (.prog x) = p.prog.inView (more p v a o) x := by
  simp only [Program.inView, more, if_pos k]
  refine if_congr ⟨fun h => h.2.2.2 x rfl, fun h => ⟨(when_round hP x).trans k, by omega, nofun, fun x' e => ?_⟩⟩ rfl rfl
  cases e
  exact h

theorem step_last (u : G.Seen) (s : G.Step) : Seen.step (u ++ [s]) (u.length + 1) = s := by simp [Seen.step]

theorem step_over {u : G.Seen} {r : ℕ} (h : u.length < r) : u.step r = ⟨0, 0, 0, 0⟩ := by
  unfold Seen.step
  rw [if_neg (by omega), List.getElem?_eq_none (by omega)]
  rfl

theorem seen_snoc (v : G.View) (s : G.Step) (g : G.Dg) : View.seen ⟨v.rid, v.steps ++ [(s, g)]⟩ = v.seen ++ [s] := by
  simp [View.seen]

theorem len_snoc (v : G.View) (s : G.Step × G.Dg) : View.len ⟨v.rid, v.steps ++ [s]⟩ = v.len + 1 := by simp [View.len]

theorem replies_snoc (hP : p.prog.Shape X) (h : Along p hid v a) (c : G.Coins) (ex : G.Expansion) (z' : G.H → ℕ → G.K.Λ) :
    p.prog.replies (v.seen ++ [⟨p.prog.keep (v.len + 1) (sums p v a o), c, ex, z'⟩]) =
      p.prog.before (v.len + 1 + 1) (p.prog.inView (more p v a o)) := by
  funext x
  rcases lt_trichotomy (p.prog.round x) (v.len + 1) with k | k | k
  · rw [(Agree.append v.seen _).replies_at (by rw [seen_length]; omega), h.replies, ← before_more (o := o) le_rfl]
    simp only [Program.before, if_pos k, if_pos (show p.prog.round x < v.len + 1 + 1 by omega)]
  · simp only [Program.replies, Program.reply, Program.before, Program.inView, when_round hP, k, more, if_true,
      if_pos (Nat.lt_succ_self _)]
    rw [← seen_length, step_last, seen_length]
    refine if_congr ⟨fun h => h.2.2.2 x rfl, fun h => ⟨(when_round hP x).trans k, by omega, nofun, fun x' e => ?_⟩⟩ rfl rfl
    cases e
    exact h
  · simp only [Program.replies, Program.reply, Program.before, when_round hP]
    rw [if_neg (by omega), step_over (by simp only [List.length_append, List.length_singleton, seen_length]; omega)]
    rfl

theorem along_step (ok : G.Ok) (hP : p.prog.Shape X) (fits : p.Fits X) (h : Along p hid v a) {z : G.H → ℕ → G.K.Λ}
    (ho : ∀ j, (o j).msg = if j ∈ p.prog.targets then msgOf p hid ν v a j (z j) else 0) (c : G.Coins) (ex : G.Expansion)
    {z' : G.H → ℕ → G.K.Λ} (hz : v.len + 1 = p.prog.tied + 4 → ∀ j ∈ p.prog.dealers, z' j = z j) (g : G.Dg) :
    Along p hid ⟨v.rid, v.steps ++ [(⟨p.prog.keep (v.len + 1) (sums p v a o), c, ex, z'⟩, g)]⟩ (more p v a o) := by
  refine ⟨?_, ?_, fun y hy h0 h1 => ?_⟩
  · rw [seen_snoc, len_snoc, replies_snoc hP h]
  · rw [len_snoc]
    exact follows_step ok hP fits h ho
  rw [len_snoc] at h1
  rw [seen_snoc, actual_append hP _ _ h0 (by rwa [seen_length])]
  have part {j i} (e : p.prog.when (.part j i) ≠ 0) : j ∈ p.prog.dealers ∧ p.prog.when (.part j i) = p.prog.tied + 4 := by
    simp only [Program.when] at e ⊢
    split_ifs at e ⊢ with k
    exacts [⟨k.1, rfl⟩, absurd rfl e]
  rcases h1.eq_or_lt with k | k
  · by_cases nb : y.IsBundle
    · unfold Program.reply
      rw [k, ← seen_length, step_last, seen_length]
      refine (if_neg fun a => a.2.2.1 nb).trans ?_
      obtain ⟨b, rfl⟩ := nb
      rfl
    have e : p.prog.reply (v.seen ++ [⟨p.prog.keep (v.len + 1) (sums p v a o), c, ex, z'⟩]) y = sums p v a o y := by
      unfold Program.reply
      rw [k, ← seen_length, step_last, seen_length]
      exact if_pos ⟨k, by omega, nb, fun x e => absurd e (hy x)⟩
    rw [e]
    cases hn : p.prog.owner y with
    | none => rw [actual_none hn, sums_free ho ok hP fits k hn (fun ⟨x, _, _, _, _, _, e, _⟩ => hy x e) nb]
    | some j =>
      rw [actual_some hn, sums_listed ho ok hP fits k hn, listed_no_priv hy _ (p.priv j) _ _ 0]
      by_cases hp : ∀ l i, y ≠ .part l i
      · exact listed_no_coins hp ..
      · obtain ⟨l, i, rfl⟩ : ∃ l i, y = .part l i := by simpa using hp
        cases hn
        have := part h0
        simp only [coinsOf]
        rw [← this.2, k, ← seen_length, step_last, ← hz (k.symm.trans this.2) _ this.1]
  · have ag := Agree.append v.seen [⟨p.prog.keep (v.len + 1) (sums p v a o), c, ex, z'⟩]
    rw [seen_length] at ag
    rw [ag.reply (by omega), h.real y hy h0 (by omega)]
    congr 1
    cases y with
    | part j i => exact (ag.coinsOf (by have := (part h0).2; omega) _).symm
    | _ => rfl

/-- The replies of the longer view, for any further values of its last step. -/
theorem replies_step (hP : p.prog.Shape X) (h : Along p hid v a) (c : G.Coins) (ex : G.Expansion) (z' : G.H → ℕ → G.K.Λ)
    (g : G.Dg) : p.prog.pub (p.prog.replies (View.seen ⟨v.rid, v.steps ++ [(⟨p.prog.keep (v.len + 1) (sums p v a o), c, ex, z'⟩, g)]⟩)) =
      p.prog.pub (p.prog.before (v.len + 1 + 1) (more p v a o)) := by
  rw [seen_snoc, replies_snoc hP h, pub_inView]

theorem follows_depth (hP : p.prog.Shape X) (h : Along p hid v a) (e : v.len = p.prog.last) :
    p.Follows ((hid.mix p.known).src v.rid) a p.prog.depth :=
  have _ := hP
  follows_mono h.follows (e ▸ depth_le_last _)

theorem follows_span (hP : p.prog.Shape X) (h : Along p hid v a) (e : v.len = p.prog.last) :
    p.Follows ((hid.mix p.known).src v.rid) a p.prog.span :=
  have _ := hP
  follows_mono h.follows (e ▸ p.prog.span_le_last)

end SeedEngine.Proof.Honest
