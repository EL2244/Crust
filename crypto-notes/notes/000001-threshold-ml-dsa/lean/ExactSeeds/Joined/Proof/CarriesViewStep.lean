import ExactSeeds.Joined.Proof.CarriesViewSums
/-! # An honest batch with carried wires: one more round -/
noncomputable section
namespace ExactSeeds.Joined.Proof.Carry.View
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Proof SeedEngine.Proof.Game SeedEngine.Proof.Honest
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {N : G.Matching} {p : Later G} {hid : G.Table} {ν : G.H → G.Dg} {v : G.View}
  {a : G.Replies} {o : G.H → G.Sent}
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
theorem follows_step (ok : G.Ok) (hP : p.prog.Shape X) (fits : p.Fits) (h : Along p hid v a) {z : G.H → ℕ → G.K.Λ}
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
theorem along_step (ok : G.Ok) (hP : p.prog.Shape X) (fits : p.Fits) (h : Along p hid v a) {z : G.H → ℕ → G.K.Λ}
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
theorem follows_span (hP : p.prog.Shape X) (h : Along p hid v a) (e : v.len = p.prog.last) :
    p.Follows ((hid.mix p.known).src v.rid) a p.prog.span :=
  have _ := hP
  follows_mono h.follows (e ▸ p.prog.span_le_last)
end ExactSeeds.Joined.Proof.Carry.View
