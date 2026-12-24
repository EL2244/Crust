import Refine.ChainBoard.Proof.CarryViews
import Refine.ChainBoard.Proof.CarryAgain

/-! # The model's claims on the boards of a run, given that these show the model's boards -/

namespace Refine.ChainBoard.Proof.Carry
open Finset Spec Code Views Model Classical
open Consensus.Receipts (Stage faults quorum)

theorem names : ∃ name : Post → ℕ, Function.Injective name := by
  have : Countable Post :=
    Function.Injective.countable (f := fun p : Post => (p.step, p.size, p.digest)) fun a b h => by
      cases a
      cases b
      simp_all
  exact exists_injective_nat Post

variable {R : Rules} {w h₀ E : ℕ} {es : ℕ → List Entry} {s : ℕ → Session} {name : Post → ℕ} {label : ℕ × Dig → ℕ}
  {honest : Parties} {D : Data} {live : ℕ → Prop}

/-- The model's board after k blocks. -/
noncomputable abbrev model (R : Rules) (w : ℕ) (es : ℕ → List Entry) (name : Post → ℕ) (label : ℕ × Dig → ℕ) (k : ℕ) :=
  Consensus.Receipts.run (quorum R.n) w (blocks R name label es) k

/-- What members hold, under names. -/
noncomputable def data (R : Rules) (name : Post → ℕ) (D : Data) : Consensus.Receipts.Data R.n where
  head j n := decide (∃ p, name p = n ∧ D.head (j.val + 1) p)
  part j n i := decide (∃ p, name p = n ∧ D.part (j.val + 1) p (i.val + 1))

theorem data_head (hn : Function.Injective name) {j : Fin R.n} {p : Post} :
    (data R name D).head j (modelPost R name p).name = true ↔ D.head (j.val + 1) p := by
  simp only [data, modelPost, decide_eq_true_eq]
  exact ⟨fun ⟨_, h1, h2⟩ => hn h1 ▸ h2, fun h => ⟨p, rfl, h⟩⟩

theorem data_part (hn : Function.Injective name) {j i : Fin R.n} {p : Post} :
    (data R name D).part j (modelPost R name p).name i = true ↔ D.part (j.val + 1) p (i.val + 1) := by
  simp only [data, modelPost, decide_eq_true_eq]
  exact ⟨fun ⟨_, h1, h2⟩ => hn h1 ▸ h2, fun h => ⟨p, rfl, h⟩⟩

theorem few (r : Run R w h₀ E es s) (h : Few R honest) : #(members R honest)ᶜ ≤ faults R.n := by
  rw [card_compl, ← r.fits.2.1]
  exact h.2

/-- A count over members bounds the count over parties. -/
theorem count_le {A : Finset (Fin R.n)} {S : Parties} (h : ∀ i ∈ A, i.val + 1 ∈ S) : #A ≤ #S :=
  (card_le_card fun i hi => mem_members.2 (h i hi)).trans (card_members_le S)

theorem stands (r : Run R w h₀ E es s) (hn : Function.Injective name) {x : Consensus.Receipts.Round R.n} {i : Fin R.n}
    {a : Place} (ht : Tells R name label x i a)
    (hs : Consensus.Receipts.Stands x (members R honest) (data R name D) i) : Stands R honest D a := by
  obtain ⟨⟨p, hp, h1⟩, h2, h3⟩ := hs
  obtain rfl : p = modelPost R name a.post := Option.mem_unique hp ht.1
  rw [← r.fits.2.1] at h1 h2 h3
  rw [← ht.2.1] at h1 h2
  rw [← ht.2.2.1, card_members ht.2.2.2.2.2.2.1] at h3
  refine ⟨h1.trans_le (count_le fun j hj => ?_), card_compl a.heads ▸ h2, h3⟩
  simp only [mem_filter, mem_inter, mem_members] at hj ⊢
  exact ⟨hj.1, (data_head hn).1 hj.2⟩

variable [sim : Fact Simulates]
include sim

theorem shows (r : Run R w h₀ E es s) (name : Post → ℕ) (label : ℕ × Dig → ℕ) {k : ℕ} (hk : k ≤ E) :
    Shows R name label h₀ k (s k) (model R w es name label k) := sim.out R w h₀ E es s name label r k hk

theorem rounds_rise (r : Run R w h₀ E es s) {g k : ℕ} (hg : g ≤ k) (hk : k ≤ E) : (s g).round ≤ (s k).round := by
  rw [(shows r (fun _ => 0) (fun _ => 0) hk).1, (shows r (fun _ => 0) (fun _ => 0) (hg.trans hk)).1]
  exact round_mono hg

theorem below (r : Run R w h₀ E es s) {k : ℕ} (hk : k ≤ E) : (s k).round < 65535 :=
  (rounds_rise r hk le_rfl).trans_lt r.room

theorem truthful (r : Run R w h₀ E es s) (hn : Function.Injective name) (ht : Truthful E es s honest D) {k : ℕ}
    (hk : k ≤ E) : Consensus.Receipts.Truthful (quorum R.n) w (blocks R name label es) k (members R honest) (data R name D) := by
  intro h hh e' he'
  obtain ⟨e, he, hm⟩ := of_entries he'
  have sh := shows r name label (show h ≤ E by omega)
  have hc := ht h (by omega) e he
  cases e' with
  | heads x j H P =>
    obtain ⟨H', P', sig, rfl, rfl, rfl⟩ := model_heads hm
    intro hj _ hst
    have h0 := no_root (q := quorum R.n) (w := w) (B := blocks R name label es) (h := h) (by rw [hst]; decide)
    rw [before_zero h0] at hst ⊢
    have hl := early sh (by rw [sh.2.1, hst]; decide)
    have hc := hc (mem_members.1 hj)
    refine ⟨fun i hi p hp => ?_, fun i hi p hp => ?_⟩ <;>
      obtain ⟨a, ha, hta⟩ := placed hl (i := i) (mem_filter.2 ⟨mem_univ _, by rw [hp]; rfl⟩) <;>
      obtain rfl : p = modelPost R name a.post := Option.mem_unique hp hta.1
    · exact (data_head hn).2 (hc.1 _ (mem_members.1 hi) a ha)
    · exact (data_part hn).2 (hc.2 _ (mem_members.1 hi) a ha)
  | bundles x j S =>
    obtain ⟨S', sig, rfl, rfl⟩ := model_bundles hm
    intro hj _ hst
    have h0 := no_root (q := quorum R.n) (w := w) (B := blocks R name label es) (h := h) (by rw [hst]; decide)
    rw [before_zero h0]
    intro i hi p hp
    have hf : S' ⊆ (s h).shown := block_fits (r.passes h (by omega)) _ he
    obtain ⟨a, ha, -⟩ := (mem_those' (run_rules r h (by omega))).1 (hf (mem_members.1 hi))
    have hta := (sh.2.2.2.2.1.1 i).2 a ha
    obtain rfl : p = modelPost R name a.post := Option.mem_unique hp hta.1
    have hc := hc (mem_members.1 hj) _ (mem_members.1 hi) a ha
    exact ⟨(data_head hn).2 hc.1, fun y hy => (data_part hn).2 (hc.2 _ (mem_members.1 (hta.2.2.1 ▸ hy)))⟩
  | post => trivial
  | shows => trivial

theorem timely (r : Run R w h₀ E es s) (hw : 0 < w) (ht : Timely w h₀ E es s honest live) {k : ℕ} (hk : k ≤ E) :
    InTime (quorum R.n) w (blocks R name label es) k (members R honest) fun x => decide (live x) := by
  intro h hh hl
  by_cases h0 : (blocks R name label es).roots (h + 1) = 0
  swap
  · rw [before_root h0]
    refine ⟨fun e _ => ?_, fun x => ?_⟩
    · cases e <;> first | trivial | exact fun _ _ x => by cases x
    · simp only at x
      omega
  rw [before_zero h0] at hl ⊢
  have sh := shows r name label (show h ≤ E by omega)
  have hr := run_rules r h (by omega)
  obtain ⟨hfair, hdue⟩ := ht h (by omega) (roots_zero.1 h0) (by rw [sh.1]; exact of_decide_eq_true hl)
  refine ⟨fun e' he' => ?_, fun hs j hj ho => ?_⟩
  · obtain ⟨e, he, hm⟩ := of_entries he'
    have hf := block_fits (r.passes h (by omega)) _ he
    have hc := hfair e he
    cases e' with
    | heads x j H P =>
      obtain ⟨H', P', sig, rfl, rfl, rfl⟩ := model_heads hm
      intro hj _ hst
      have hrank : rank (s h).stage ≤ 1 := by rw [sh.2.1, hst]; decide
      have hc := hc (mem_members.1 hj)
      have e1 := senders_eq hr sh hrank
      refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun hB i hi => ?_⟩
      · exact e1 ▸ mem_members.2 (hf.2.2.2.1 (mem_members.1 hi))
      · have := mem_inter.1 (hf.2.2.2.2 (mem_members.1 hi))
        exact mem_inter.2 ⟨mem_members.2 this.1, bound_sub hr sh (mem_members.2 (bound_le _ this.2))⟩
      · rw [← e1] at hi
        exact mem_members.2 (hc.1 (mem_inter.2 ⟨mem_members.1 (mem_inter.1 hi).1, mem_members.1 (mem_inter.1 hi).2⟩))
      · rw [← (bound_of hr r.fits.2.1 sh hrank hB).1] at hi
        exact mem_members.2 (hc.2 (mem_inter.2 ⟨mem_members.1 (mem_inter.1 hi).1, mem_members.1 (mem_inter.1 hi).2⟩))
    | bundles x j S =>
      obtain ⟨S', sig, rfl, rfl⟩ := model_bundles hm
      intro hj _ hst
      have hc := hc (mem_members.1 hj)
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · obtain ⟨a, ha, hsh⟩ := (mem_those' hr).1 (hf (mem_members.1 hi))
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        rw [← ((sh.2.2.2.2.1.1 i).2 a ha).2.2.2.1]
        simpa using hsh
      · obtain ⟨hi1, hi2⟩ := mem_inter.1 hi
        have hst' := (tidy (q := quorum R.n) (w := w) (B := blocks R name label es) h).2 hi2
        obtain ⟨a, ha, hta⟩ := placed (late sh (by rw [sh.2.1, hst]; decide)) (i := i) (r.fits.2.2.1 ▸ hst')
        refine mem_members.2 (hc (mem_inter.2 ⟨mem_members.1 hi1, (mem_those' hr).2 ⟨a, ha, ?_⟩⟩))
        have := (mem_filter.1 hi2).2
        rw [← hta.2.2.2.1] at this
        simpa using this
    | post => trivial
    | shows => trivial
  · have hsince := sh.2.2.1
    simp only [model] at hsince
    obtain ⟨g, hg, e, he, hp⟩ := hdue (by omega) _ (mem_members.1 hj) fun hst => by
      have ho := mem_filter.1 (ho (sh.2.1 ▸ hst))
      obtain ⟨a, ha, hta⟩ := placed (late sh (by rw [hst]; decide)) (i := j) (r.fits.2.2.1 ▸ ho.1)
      exact (mem_those' hr).2 ⟨a, ha, fun x => ho.2 (by rw [← hta.2.2.1, x]; simp [members])⟩
    obtain ⟨e', hm, hdue'⟩ := model_due (name := name) (label := label) hp
    rw [sh.1, sh.2.1] at hdue'
    obtain ⟨g1, g2⟩ := mem_Icc.1 hg
    rcases g2.eq_or_lt with rfl | g2
    · exact .inl ⟨0, hw, e', all_entries h0 he hm, hdue'⟩
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have hb := r.passes g (by omega)
    have hup := rounds_rise r (show g + 1 ≤ h by omega) (by omega)
    by_cases hst : (s h).stage = .posts
    · rw [hst] at hp
      obtain ⟨z1, z2⟩ := (block_posted hb (below r (by omega)) he hp).resolve_left (by omega)
      have sg := shows r name label (show g + 1 ≤ E by omega)
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 z2
      exact .inr ⟨sh.2.1.symm.trans hst, _, (same_round (show g + 1 ≤ h by omega)
        (sg.1.symm.trans (z1.trans sh.1))).1.1 j _ ((sg.2.2.2.2.1.1 j).2 a ha).1⟩
    · obtain ⟨z1, z2⟩ := block_start hb he hp hst
      have sg := shows r name label (show g ≤ E by omega)
      have z3 := (same_stage (show g ≤ h by omega) (sg.1.symm.trans (z1.symm.trans sh.1))).2
        (sg.2.1.symm.trans (z2.symm.trans sh.2.1))
      have z4 := since_le (q := quorum R.n) (w := w) (B := blocks R name label es) g
      refine .inl ⟨h - g, by omega, e', ?_, hdue'⟩
      rw [show h + 1 - (h - g) = g + 1 by omega]
      rcases block_after hb (below r (by omega)) he hp with hin | hlt
      · exact mem_entries.2 ⟨e, hin, hm⟩
      · simp only at hlt
        omega

/-- The round that the block of height k closed, in the model. -/
theorem closed_round (r : Run R w h₀ E es s) (name : Post → ℕ) (label : ℕ × Dig → ℕ) {k : ℕ} (hk : k ≤ E)
    {c : ℕ → Option Place} (hc : c ∈ (s k).closed) : ∃ d ∈ (model R w es name label k).closed, d.height = k ∧
      d.round + 1 = (s k).round ∧ Lists R name label d.data (d.data.counted (quorum R.n)) c ∧
      ∃ h < k, ClosedAt (quorum R.n) w (blocks R name label es) h d := by
  obtain ⟨d, hd, h1, h2, h3⟩ := (shows r name label hk).2.2.2.2.2.2.2 c hc
  have hm := List.mem_of_mem_head? hd
  exact ⟨d, hm, h1, h2, r.fits.2.2.1 ▸ h3, (closed_at k).1 d hm⟩

theorem bound_board (r : Run R w h₀ E es s) {k : ℕ} (hk : k ≤ E) (hb : (model R w es name label k).now.Bound) :
    BoundRound E s (model R w es name label k).round := by
  by_cases hst : (model R w es name label k).stage = .posts
  · have sh := shows r name label hk
    exact ⟨k, hk, sh.1, (bound_of (run_rules r k hk) r.fits.2.1 sh (by rw [sh.2.1, hst]; decide) hb).2⟩
  · obtain ⟨g, hg, h1, h2, h3⟩ := was_heads k hst
    have sh := shows r name label (hg.trans hk)
    refine ⟨g, hg.trans hk, sh.1.trans h1,
      (bound_of (run_rules r g (hg.trans hk)) r.fits.2.1 sh (by rw [sh.2.1, h2]; decide) ?_).2⟩
    simpa only [Consensus.Receipts.Round.Bound, Consensus.Receipts.Round.boundSenders, h3] using hb

variable {h : ℕ} {d : Consensus.Receipts.Closed R.n}

theorem bound_iff (r : Run R w h₀ E es s) (c : ClosedAt (quorum R.n) w (blocks R name label es) h d) (hh : h < E) :
    BoundRound E s d.round ↔ d.data.Bound := by
  refine ⟨fun ⟨g, hg, h1, h2⟩ => ?_, fun hb => ?_⟩
  · have sh := shows r name label hg
    have hr := run_rules r g hg
    refine lt_of_lt_of_le (r.fits.2.1 ▸ many_bound hr h2) (card_le_card fun i hi => ?_)
    obtain ⟨p, hp, hkind⟩ := (mem_filter.1 (bound_sub hr sh hi)).2
    exact mem_filter.2 ⟨mem_univ _, p, c.grows (sh.1.symm.trans h1) i p hp, hkind⟩
  · rw [c.round]
    refine bound_board r hh.le ?_
    simpa only [Consensus.Receipts.Round.Bound, Consensus.Receipts.Round.boundSenders, c.posts] using hb

theorem parted (r : Run R w h₀ E es s) (c : ClosedAt (quorum R.n) w (blocks R name label es) h d)
    (hp : PartedRound R E s d.round) : d.data.HasParts := by
  obtain ⟨g, hg, h1, h2⟩ := hp
  have sh := shows r name label hg
  have hr := run_rules r g hg
  rw [← card_members (S := (s g).parted) (those_sub hr _), r.fits.2.1] at h2
  refine lt_of_lt_of_le h2 (card_le_card fun i hi => ?_)
  obtain ⟨p, hp, hkind⟩ := (mem_filter.1 (parted_sub hr sh hi)).2
  exact mem_filter.2 ⟨mem_univ _, p, c.grows (sh.1.symm.trans h1) i p hp, hkind⟩

theorem read_iff (r : Run R w h₀ E es s) (c : ClosedAt (quorum R.n) w (blocks R name label es) h d) (hh : h < E)
    (i : Fin R.n) : Read E es d.round (i.val + 1) ↔ i ∈ d.data.readers := by
  refine ⟨fun ⟨g, hg, e, he, hp⟩ => ?_, fun hi => ?_⟩
  · have hf := block_fits (r.passes g hg) _ he
    have sh := shows r name label hg.le
    have hr := run_rules r g hg.le
    cases e <;> cases hp
    rename_i H P sig
    obtain ⟨h1, h2, h3, h4, h5⟩ := hf
    have hround := sh.1.symm.trans h1.symm
    have h0 := c.no_root hround
    have hrank : rank (s g).stage ≤ 1 := by rw [h2]; decide
    refine c.reads hround h0 (read_in (H := members R H) (P := members R P) h0 (sh.2.1.symm.trans h2)
      (sh.2.2.2.1 ▸ mem_members.2 h3.2.2) (fun x hx => ?_) (fun x hx => ?_) ?_)
    · exact senders_eq hr sh hrank ▸ mem_members.2 (h4 (mem_members.1 hx))
    · have := mem_inter.1 (h5 (mem_members.1 hx))
      exact mem_inter.2 ⟨mem_members.2 this.1, bound_sub hr sh (mem_members.2 (bound_le _ this.2))⟩
    · refine all_entries h0 he ?_
      simp only [modelEntry, member_eq.2 rfl, Option.map_some, hround]
  · obtain ⟨g, hg, H, P, he⟩ := c.came hi
    obtain ⟨e, he, hm⟩ := of_entries he
    obtain ⟨H', P', sig, rfl, -, -⟩ := model_heads hm
    exact ⟨g, by omega, _, he, rfl⟩

theorem holders : Holders := by
  intro R w h₀ E es s honest D r hf ht k hk
  obtain ⟨name, hn⟩ := names
  have hm := Consensus.Receipts.holders R.n w k (blocks R name (fun _ => 0) es) _ _ r.fits.1 (few r hf) (truthful r hn ht hk)
  refine ⟨fun j a ha hst => ?_, fun c hc j a ha => ?_⟩
  · rcases hst with hst | ⟨h1, h2⟩
    · obtain ⟨i, -, hi, hta⟩ := listed (late (shows r name (fun _ => 0) hk) hst) ha
      rw [r.fits.2.2.1] at hi
      exact stands r hn hta (hm.1 i hi)
    · obtain ⟨i, -, -, hta⟩ := listed (shows r name (fun _ => 0) hk).2.2.2.2.1 ha
      refine stands r hn hta (hm.1 i (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, by rw [hta.1]; rfl⟩, ?_, ?_⟩))
      · rw [← hta.2.1, card_members hta.2.2.2.2.2.1, ← r.fits.2.2.1, ← run_rules r k hk]
        exact h1
      · rwa [← hta.2.2.1, card_members hta.2.2.2.2.2.2.1, ← r.fits.2.1]
  · obtain ⟨d, hd, -, h2, h3, h, hh, hat⟩ := closed_round r name (fun _ => 0) hk hc
    obtain ⟨i, -, hi, hta⟩ := listed h3 ha
    obtain ⟨p, hp, h4, h5⟩ := (hm.2 d hd).2 i hi
    obtain rfl : p = modelPost R name a.post := Option.mem_unique hp hta.1
    have hx : (s k).round - 1 = d.round := by omega
    refine ⟨stands r hn hta ((hm.2 d hd).1 i (mem_filter.1 hi).1), fun ho => ?_, fun hB hb j hj hread => ?_⟩
    · have := h4 (by rw [← hta.2.2.1]; exact fun x => ho ((members_empty hta.2.2.2.2.2.2.1).1 x))
      rw [← r.fits.2.1, ← hta.2.2.2.2.1, ← hta.2.2.1] at this
      refine this.trans_le (count_le fun y hy => ?_)
      simp only [mem_filter, mem_inter, mem_members] at hy ⊢
      refine ⟨hy.1, (data_head hn).1 hy.2.1, fun z hz => ?_⟩
      obtain ⟨z, rfl⟩ := of_party (hta.2.2.2.2.2.2.1 hz)
      exact (data_part hn).1 (hy.2.2 z hz)
    · rw [hx] at hB hread
      obtain ⟨j, rfl⟩ := of_party (hf.1 hj)
      have := h5 ((bound_iff r hat (by omega)).1 hB) (kind_bound.2 hb) j
        (mem_inter.2 ⟨mem_members.2 hj, (read_iff r hat (by omega) j).1 hread⟩)
      rw [← hta.2.2.1] at this
      exact this.imp (data_part hn).1 mem_members.1

theorem counts : Counts := by
  intro R w h₀ E es s honest live r hw hf h1 ht k hk
  have hm := Consensus.Receipts.counts R.n w k _ _ _ hw (few r hf) (decide_eq_true h1)
    (timely_again hw (timely (name := fun _ => 0) (label := fun _ => 0) r hw ht hk))
  rw [run_again] at hm
  have sh := shows r (fun _ => 0) (fun _ => 0) hk
  refine ⟨fun c hc x hx hl => ?_, fun j hj => ?_, fun hl => ?_⟩
  · obtain ⟨d, hd, h1, h2, h3, h, hh, hat⟩ := closed_round r (fun _ => 0) (fun _ => 0) hk hc
    obtain rfl : x = d.round := by omega
    obtain ⟨s1, s2, s3, s4⟩ := hm.1 d hd (decide_eq_true hl)
    refine ⟨fun j hj => ?_, fun hp j hj => ?_, fun g hg hr => ?_⟩
    · obtain ⟨i, rfl⟩ := of_party (hf.1 hj)
      obtain ⟨a, ha, hta⟩ := placed h3 (s1 (mem_members.2 hj))
      refine ⟨a, ha, disjoint_left.2 fun y hy hyh => ?_⟩
      obtain ⟨y, rfl⟩ := of_party (hf.1 hyh)
      exact disjoint_left.1 (s2 i (mem_members.2 hj)) (hta.2.2.1 ▸ mem_members.2 hy) (mem_members.2 hyh)
    · obtain ⟨i, rfl⟩ := of_party (hf.1 hj)
      exact (read_iff r hat (by omega) i).2 (s3 (parted r hat hp) (mem_members.2 hj))
    · have := hat.start_le ((shows r (fun _ => 0) (fun _ => 0) hg).1.symm.trans hr)
      simp only [bound_iff r hat (show h < E by omega)]
      by_cases hB : d.data.Bound <;> simp only [hB, if_true, if_false] at s4 ⊢ <;> omega
  · obtain ⟨i, rfl⟩ := of_party (hf.1 hj)
    exact mem_members.1 (sh.2.2.2.1 ▸ hm.2.1 (mem_members.2 hj))
  · have := hm.2.2 (decide_eq_true (sh.1 ▸ hl))
    have h2 := sh.2.2.1
    simp only [model] at h2
    omega

theorem supplied : Supplied := by
  intro R w h₀ E es s honest D live r hw hf h1 htr ht k hk c hc x hx hl j a ha
  obtain ⟨name, hn⟩ := names
  obtain ⟨d, hd, -, h2, h3, h, hh, hat⟩ := closed_round r name (fun _ => 0) hk hc
  obtain rfl : x = d.round := by omega
  obtain ⟨i, -, hi, hta⟩ := listed h3 ha
  obtain ⟨p, hp, h4, h5⟩ := Consensus.Receipts.supplied R.n w k _ _ _ _ r.fits.1 hw (few r hf) (decide_eq_true h1)
    (truthful_again (truthful r hn htr hk)) (timely_again hw (timely r hw ht hk)) d (by rwa [run_again])
    (decide_eq_true hl) i hi
  obtain rfl : p = modelPost R name a.post := Option.mem_unique hp hta.1
  rw [← r.fits.2.1, ← hta.2.1] at h4
  rw [← r.fits.2.1, ← hta.2.2.1, ← hta.2.2.2.2.1] at h5
  refine ⟨h4.trans_le (count_le fun y hy => ?_), fun hB hb y hy => ?_⟩
  · simp only [mem_filter, mem_inter, mem_members] at hy ⊢
    exact ⟨hy.1, (data_head hn).1 hy.2⟩
  · obtain ⟨y, rfl⟩ := of_party (hf.1 hy)
    refine (h5 ((bound_iff r hat (by omega)).1 hB) (kind_bound.2 hb) y (mem_members.2 hy)).imp (data_part hn).1
      fun z => ⟨mem_members.1 z.1, z.2.trans_le (count_le fun u hu => ?_)⟩
    simp only [mem_filter, mem_inter, mem_members] at hu ⊢
    exact ⟨hu.1, (data_part hn).1 hu.2⟩

theorem windows : Windows := by
  intro R w h₀ E es s honest live g m c r hw hf h1 ht x₀ hlive hroot hc hE x hx
  have hg : g ≤ E := by omega
  have hr : x₀ = (model R w es (fun _ => 0) (fun _ => 0) g).round := (shows r _ _ hg).1
  obtain ⟨E', hE'⟩ : ∃ E', E' = g + 2 * (m + c) * w := ⟨_, rfl⟩
  rw [← hE'] at hE ⊢
  have hm := Consensus.Receipts.windows R.n w E' g m c _ _ _ hw (few r hf) (decide_eq_true h1)
    (timely_again hw (timely (name := fun _ => 0) (label := fun _ => 0) r hw ht hE))
  simp only [model] at hr
  simp only [run_again, ← hr] at hm
  obtain ⟨d, hd, hdx⟩ := hm (fun y y1 y2 => decide_eq_true (hlive y (mem_Ico.2 ⟨y1, y2⟩))) (fun k k1 k2 k3 => by
      rw [← (shows r (fun _ => 0) (fun _ => 0) (k2.le.trans hE)).1]
      refine hroot k k1 (k2.trans_le hE) ?_
      by_contra hn
      push Not at hn
      exact k3 ((roots_zero (R := R) (name := fun _ => 0) (label := fun _ => 0)).2 fun e he =>
        Option.isSome_iff_ne_none.2 (hn e he))) (by
      refine le_trans ?_ hc
      set b := model R w es (fun _ => 0) (fun _ => 0) E' with hb
      obtain ⟨hat, hpair⟩ := closed_at (q := quorum R.n) (w := w) (B := blocks R (fun _ => 0) (fun _ => 0) es) E'
      set l := (b.closed.filter fun c => decide (x₀ ≤ c.round ∧ c.round < x₀ + m ∧ c.data.Bound)).map (·.round) with hl
      have hnd : l.Nodup := (hpair.sublist (List.filter_sublist.map _)).imp fun y => ne_of_gt y
      have hin : ∀ y ∈ l, y ∈ (Ico x₀ (x₀ + m)).filter (BoundRound E s) ∧ y < b.round := fun y hy => by
        obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hy
        obtain ⟨hd, hp⟩ := List.mem_filter.1 hd
        obtain ⟨p1, p2, p3⟩ := of_decide_eq_true hp
        obtain ⟨h, hh, hcl⟩ := hat d hd
        have := round_mono (q := quorum R.n) (w := w) (B := blocks R (fun _ => 0) (fun _ => 0) es) (show h + 1 ≤ E' by omega)
        have h2 := hcl.next
        exact ⟨mem_filter.2 ⟨mem_Ico.2 ⟨p1, p2⟩, (bound_iff r hcl (hh.trans_le hE)).2 p3⟩, by simp only [hb, model]; omega⟩
      have hlen : l.length = b.closed.countP fun c => decide (x₀ ≤ c.round ∧ c.round < x₀ + m ∧ c.data.Bound) := by
        rw [hl, List.length_map, List.countP_eq_length_filter]
      show b.boundIn x₀ m ≤ _
      unfold Consensus.Receipts.Board.boundIn
      rw [← hlen]
      split
      · rename_i hy
        have hnd' : (b.round :: l).Nodup := List.nodup_cons.2 ⟨fun z => lt_irrefl _ (hin _ z).2, hnd⟩
        rw [← List.length_cons (a := b.round), ← List.toFinset_card_of_nodup hnd']
        refine card_le_card fun y hy' => ?_
        rcases List.mem_cons.1 (List.mem_toFinset.1 hy') with rfl | hy'
        · exact mem_filter.2 ⟨mem_Ico.2 ⟨hy.1, hy.2.1⟩, bound_board r hE hy.2.2⟩
        · exact (hin y hy').1
      · rw [Nat.add_zero, ← List.toFinset_card_of_nodup hnd]
        exact card_le_card fun y hy' => (hin y (List.mem_toFinset.1 hy')).1) hE'.ge x (mem_Ico.1 hx).1 (mem_Ico.1 hx).2
  obtain ⟨h, hh, hat⟩ := (closed_at E').1 d hd
  have sh := shows r (fun _ => 0) (fun _ => 0) (show h + 1 ≤ E by omega)
  exact ⟨h + 1, by omega, sh.2.2.2.2.2.2.1.2 ⟨d, hat.mem, hat.height⟩, sh.1.trans (hdx ▸ hat.next)⟩

end Refine.ChainBoard.Proof.Carry
