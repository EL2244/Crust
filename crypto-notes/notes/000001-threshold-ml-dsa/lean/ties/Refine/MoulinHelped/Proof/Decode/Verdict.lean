import Refine.MoulinHelped.Proof.Decode.Round
open MoulinMajority MoulinHelped
/-! # The verdict on a misfit -/
noncomputable section
namespace Refine.Helped.Plan
open Rust moulin_core moulin_majority
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset
variable {G : Setup} {ρ n t : ℕ} {σ : ℕ → Party G}

theorem Committee.sizes (R : Committee G ρ n t σ) : n ≤ 128 ∧ G.f ρ ≤ 128 := by
  have hm : n ∈ Icc 1 n := mem_Icc.2 ⟨R.pos, le_rfl⟩
  have h1 : n ≤ 128 := by have := (R.ok.1 (σ n)).2; rwa [R.point n hm] at this
  refine ⟨h1, ?_⟩
  rcases (R.ok.2 ρ).2.2 with h0 | ⟨-, h2, -⟩
  all_goals have := le_max_right (G.threshold ρ) (2 * G.f ρ + 1)
  · exact absurd (R.at_home hm) (by simp [h0])
  · have : #(G.members ρ) ≤ n := by rw [R.on]; exact card_image_le.trans (by simp)
    unfold Setup.minBatch at h2; omega
theorem saturating_spec (a b : Usize) : lift (core.num.Usize.saturating_sub a b) ⦃ r => r.val = a.val - b.val ⦄ := by
  simp only [lift, spec_ok, core.num.Usize.saturating_sub, UScalar.saturating_sub]
  rw [Nat.zero_max]; exact usize_mk_val _ (by scalar_tac)
theorem placed_eq {S : List U8} {l : List Usize} (h : ∀ p ∈ l, p.val < S.length) : placed S l = nums (l.map fun p => S[p.val]!) := by
  rw [placed, nums, nums, List.map_map]
  exact List.map_congr_left fun p hp => by simp [h p hp]
theorem nums_sub {l S : List U8} (h : (nums l).Sublist (nums S)) (hS : Rising S) : l.Nodup ∧ l ⊆ S :=
  ⟨(hS.nodup.sublist h).of_map _, fun _ hs => mem_nums.1 (h.subset (mem_nums.2 hs))⟩

structure Judging (ρ : ℕ) (σ : ℕ → Party G) (n : ℕ) (p : Selector G) (S : List U8) (x : Party G → Vals) (named new names : List U8) :
    Prop where
  both : names = named ++ new
  nodup : names.Nodup
  indexed : Indexed n names
  sub : new ⊆ S
  fuel : ∃ N, (S.filter (· ∉ names)).length ≤ N ∧ blameByDecoding ρ p (partiesOf σ S) x ((partiesOf σ S).length + 1) (partiesOf σ named) =
    blameByDecoding ρ p (partiesOf σ S) x (N + 1) (partiesOf σ names)
theorem fewer {S names o : List U8} (ho : o ≠ []) (hs : o ⊆ S) (hn : ∀ s ∈ o, s ∉ names) :
    (S.filter (· ∉ names ++ o)).length < (S.filter (· ∉ names)).length := by
  obtain ⟨s, h⟩ := List.exists_mem_of_ne_nil _ ho
  have : S.filter (· ∉ names ++ o) = (S.filter (· ∉ names)).filter (· ∉ o) := by
    rw [List.filter_filter]; exact List.filter_congr fun a _ => by simp [Bool.and_comm]
  rw [this]
  exact List.length_filter_lt_length_iff_exists.2 ⟨s, List.mem_filter.2 ⟨hs h, by simpa using hn s h⟩, by simpa using h⟩

theorem judge_spec (Φ : Fields) (m : decode.Misfit) (x : Party G → Vals) (named : Slice U8) (pairs : Slice (U8 × U8))
    (narrow : Bool) (p : Selector G) (R : Committee G ρ n t σ) (hF : Formed n (G.f ρ) m) (hR : Reads ρ σ m x)
    (hn : Indexed n named.val) (hnd : named.val.Nodup) (hp : Plain n pairs.val) (hpd : pairs.val.Nodup)
    (hm : p.matched = pairsOf σ pairs.val) :
    decode.judge m named pairs narrow ⦃ r => Judged ρ σ n p (partiesOf σ m.parties.val) x named.val narrow r ∧
      (named.val ++ r.names.val).Nodup ∧ r.names.val ⊆ m.parties.val ∧ r.suspects.val.Nodup ∧ r.suspects.val ⊆ m.parties.val ⦄ := by
  obtain ⟨hn128, hf⟩ := R.sizes
  have hd := hF.degree
  have hpl : pairs.val.length ≤ 2 ^ 16 := (hp.length_le hpd).trans ((Nat.mul_le_mul hn128 hn128).trans (by norm_num))
  have len {l : List U8} (h : Indexed n l) (h' : l.Nodup) : l.length ≤ 128 := (h.length_le h').trans hn128
  unfold decode.judge
  step as ⟨b, hb⟩
  rw [hb, if_pos (decide_eq_true ⟨hF.rising, fun c hc => (hF.whole c hc).width⟩)]
  step as ⟨names, hnames⟩
  have main : decode.judge_loop m m.parties m.degree m.values pairs narrow m.parties (alloc.vec.Vec.new U8) (alloc.vec.Vec.new U8) names
      ⦃ r => Judged ρ σ n p (partiesOf σ m.parties.val) x named.val narrow ⟨r.1, r.2.1, r.2.2⟩ ∧ (named.val ++ r.1.val).Nodup ∧
        r.1.val ⊆ m.parties.val ∧ r.2.2.val.Nodup ∧ r.2.2.val ⊆ m.parties.val ⦄ := by
    unfold decode.judge_loop
    refine loop.spec_decr_nat (fun s => (m.parties.val.filter (· ∉ s.2.val)).length)
      (fun s => Judging ρ σ n p m.parties.val x named.val s.1.val s.2.val) _ _ _ ?_ ?_
    swap
    · have e : names.val = named.val := by rw [hnames]
      exact ⟨by simp [e], e ▸ hnd, e ▸ hn, by simp, _, by simpa [partiesOf] using List.length_filter_le _ _, by rw [e, partiesOf, List.length_map]⟩
    rintro ⟨new, names⟩ ⟨e, hnd', hn', hsub, N, hN, hJ⟩
    dsimp only at e hnd' hn' hsub hN hJ
    have hnl := len hn' hnd'
    have hsn : Indexed n new.val := hF.indexed.sub hsub
    simp only [decode.judge_loop.body]
    step as ⟨places, hw, hpl'⟩
    simp only [deref_val] at hw hpl'
    have hU : placed m.parties.val places.val = nums (m.parties.val.filter (· ∉ names.val)) := by rw [placed_eq hw.2, hpl']
    step with first_misfit_spec Φ m (alloc.vec.Vec.deref places) hF.rising hF.whole (by simpa using hw) (by scalar_tac) as ⟨o, ho⟩
    simp only [deref_val, hU, hd] at ho
    rcases o with _ | k
    · have := misfit_none R hF hR List.filter_sublist.subset ho
      rw [show blameByDecoding ρ p _ x (N + 1) (partiesOf σ names.val) = (partiesOf σ names.val, none) by
        rw [blameByDecoding]; simp only [R.filter_parties hF.indexed hn', this, Option.elim_none]] at hJ
      simp only [spec_ok]
      exact ⟨⟨by rw [hJ, ← e], by rw [hJ]; rfl, by rw [hJ]; simp [partiesOf], hsn, by simp [Indexed]⟩, e ▸ hnd', hsub, by simp, by simp⟩
    obtain ⟨hk, h1, h2⟩ := ho
    obtain ⟨v, w, hv, hw'⟩ := misfit_some R hF hR List.filter_sublist.subset hk h1 h2
    dsimp only
    step as ⟨c, hc⟩
    step as ⟨X, hX⟩
    step with unpaired_spec (alloc.vec.Vec.deref m.parties) (alloc.vec.Vec.deref places) (alloc.vec.Vec.deref X) (by simpa using hw.2) as ⟨y, hy⟩
    simp only [deref_val] at hX hy
    have hXl : X.val.length ≤ 2 ^ 16 := by rw [hX]; exact (List.length_filter_le _ _).trans hpl
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i4, hi4⟩
    step with saturating_spec as ⟨need, hneed⟩
    have hyw : Within m.parties.val.length y.val := by
      rw [hy]; exact ⟨hw.1.filter _, fun q hq => hw.2 q (List.mem_of_mem_filter hq)⟩
    have hcw : Whole m.parties.val.length c := hF.whole c (hc ▸ List.getElem_mem _)
    step with column_off_spec Φ c (alloc.vec.Vec.deref m.parties) (alloc.vec.Vec.deref y) m.degree need (by simpa using hF.rising)
      (by simpa using hcw) (by simpa using hyw) as ⟨v3, hv3⟩
    step as ⟨off, hoff⟩
    step as ⟨b', hb'⟩
    simp only [deref_val] at hv3 hoff
    have hY : placed m.parties.val y.val =
        nums ((m.parties.val.filter (· ∉ names.val)).filter fun s => ¬ ∃ e ∈ X.val, e.1 = s ∨ e.2 = s) := by
      rw [placed_eq hyw.2, hy, ← hpl', List.filter_map]; rfl
    have hneed' : need.val = 2 * G.f ρ + 1 - (names.val.length + X.val.length) := by
      rw [hneed, hi1, hi, hi4, hd]; simp
    rw [hY, hneed', hd, hc] at hv3
    rw [judge_round R hF hn' hp hm hv hw' hX hv3 N, ← hoff] at hJ
    obtain ⟨hv3n, hv3s⟩ := nums_sub (l := v3.val) (by rw [hv3]; exact colOff_sublist _ _ _ _ _) hF.rising
    have hos : off.val ⊆ m.parties.val := fun s hs => hv3s (List.mem_of_mem_filter (hoff ▸ hs))
    have hon : ∀ s ∈ off.val, s ∉ names.val := fun s hs => by rw [hoff] at hs; simpa using (List.mem_filter.1 hs).2
    have hod : off.val.Nodup := hoff ▸ hv3n.filter _
    by_cases h0 : off.val = []
    · rw [if_pos h0] at hJ
      have fin (sus : alloc.vec.Vec U8) (hs : partiesOf σ sus.val = if narrow = true ∧ new.val = [] then
          ((decode ρ v (partiesOf σ m.parties.val)).map (MoulinHelped.off ρ v · (partiesOf σ m.parties.val))).getD [] else [])
          (h1 : sus.val.Nodup) (h2 : sus.val ⊆ m.parties.val) :
          Judged ρ σ n p (partiesOf σ m.parties.val) x named.val narrow ⟨new, true, sus⟩ ∧ (named.val ++ new.val).Nodup ∧
            new.val ⊆ m.parties.val ∧ sus.val.Nodup ∧ sus.val ⊆ m.parties.val :=
        ⟨⟨by rw [hJ, ← e], by rw [hJ]; rfl, by rw [hJ]; exact hs, hsn, hF.indexed.sub h2⟩, e ▸ hnd', hsub, h1, h2⟩
      rw [hb', if_pos (decide_eq_true h0)]
      split_ifs with hnar
      · step as ⟨b1, hb1⟩
        split_ifs with hnew
        · have hnew' : new.val = [] := by simpa [hb1] using hnew
          step as ⟨s13, hs13⟩
          step as ⟨all, haw, hall⟩
          simp only [deref_val] at haw hall
          step with column_off_spec Φ c (alloc.vec.Vec.deref m.parties) (alloc.vec.Vec.deref all) m.degree 0#usize
            (by simpa using hF.rising) (by simpa using hcw) (by simpa using haw) as ⟨v5, hv5⟩
          have hA : placed m.parties.val all.val = nums m.parties.val := by
            rw [placed_eq haw.2, hall, hs13]; simp [Std.Array.empty]
          simp only [deref_val, hA, hd, hc] at hv5
          obtain ⟨h5n, h5s⟩ := nums_sub (l := v5.val) (by rw [hv5]; exact colOff_sublist _ _ _ _ _) hF.rising
          refine fin v5 ?_ h5n h5s
          rw [if_pos ⟨hnar, hnew'⟩, partiesOf_nums, hv5, off_col R hF.indexed hw' (List.Subset.refl _) hF.rising.nodup,
            ← partiesOf_nums]
          cases decode ρ v (partiesOf σ m.parties.val) <;> simp
        · simp only [spec_ok]
          exact fin _ (by rw [if_neg fun h => hnew (by simp [hb1, h.2])]; rfl) (by simp) (by simp)
      · simp only [spec_ok]
        exact fin _ (by rw [if_neg fun h => hnar h.1]; rfl) (by simp) (by simp)
    · rw [if_neg h0] at hJ
      rw [hb', if_neg (by simpa using h0)]
      have hol := len (hF.indexed.sub hos) hod
      have hnew : new.val.length ≤ 128 := by have := congrArg List.length e; simp at this; omega
      step with extend8 names (alloc.vec.Vec.deref off) (by rw [deref_val]; scalar_tac) as ⟨names1, h1'⟩
      step with extend8 new (alloc.vec.Vec.deref off) (by rw [deref_val]; scalar_tac) as ⟨new1, h2'⟩
      simp only [deref_val] at h1' h2'
      have hlt := fewer h0 hos hon
      rw [h1', h2']
      refine ⟨⟨by rw [e, List.append_assoc], List.nodup_append.2 ⟨hnd', hod, fun a ha b hb e => hon b hb (e ▸ ha)⟩,
        fun s hs => (List.mem_append.1 hs).elim (hn' s) fun h => hF.indexed s (hos h),
        List.append_subset.2 ⟨hsub, hos⟩, N - 1, by omega, ?_⟩, hlt⟩
      rw [hJ, Nat.sub_add_cancel (by omega)]
  step with main as ⟨v, b1, v1, h1, h2, h3, h4, h5⟩
  exact ⟨h1, h2, h3, h4, h5⟩
/-- judge gives the game's verdict. -/
theorem judge_meets (Φ : Fields) : JudgeMeets := fun _ _ _ _ _ m x named pairs narrow p R hF hR hn hnd hp hpd hm =>
  spec_mono (judge_spec Φ m x named pairs narrow p R hF hR hn hnd hp hpd hm) fun _ h => h.1
theorem judge_refuses : JudgeRefuses := fun m named pairs narrow h => by
  unfold decode.judge
  step as ⟨b, hb⟩
  rw [hb, if_neg]
  · simp
  · rw [decide_eq_true_eq]
    rintro ⟨h1, h2⟩
    rcases h with h | ⟨c, hc, h⟩
    · exact h h1
    · obtain ⟨r, e, hr⟩ := spec_imp_exists (len_spec c)
      exact h (e.trans (congrArg _ (UScalar.eq_of_val_eq (by simp [hr, h2 c hc]))))
theorem reads_pointsOf {m : decode.Misfit} (R : Committee G ρ n t σ) (hF : Formed n (G.f ρ) m) : Reads ρ σ m (pointsOf m) := by
  refine ⟨id, strictMono_id, fun j h => ⟨0, fun s hs => ?_⟩, fun k hk => fit_isSome.2 ⟨0, fun i _ => ?_⟩⟩
  · simp [pointsOf, h, curve, R.point s (hF.indexed.icc s hs)]
  · have : m.values.val.length ≤ k := not_lt.1 fun h => hk k h rfl
    simp [pointsOf, this, curve]
end Refine.Helped.Plan
