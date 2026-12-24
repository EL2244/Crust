import SeedEngine.Proof.Game.MidWholePeers
/-! Views on which Verdict is complete. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {m : Mid G} {Γ : Ghost G} {pend : Option (G.H × ℕ)} {i j : G.H} {n n' : ℕ} {h h' : Past G} {B : G.Record} {T : G.Track}

open Wholes

section
variable (ok : G.Ok) (hX : X.Ok M) (hs : Inv X M m Γ pend) (hh : Γ.hist i n = some h) (hc : Complete m i h)
  (hB : m.2.1.F.records h.rid = some B) (hT : m.1.tracks h.rid = some T)
include ok hX hs hh hc hB hT

omit hc hB hT in
theorem Inv.some_peer : ∃ j ∈ h.P.preparers, j ∉ G.corrupt :=
  honest_member ok (by have := (hs.goodHere hX hh).shape.preparers.2; omega)

theorem Inv.all_joined : B.Joined := by
  obtain ⟨j, hj, hj'⟩ := hs.some_peer ok hX hh
  obtain ⟨n', x, priv, vals, car, las, sent, got, k, e, lk, -, r⟩ := (hs.peer hX hh hc hB hT hj hj').ex
  have d := (hs.goodHere hX hh).shape.depth.trans (depth_le_last h.P)
  exact r.joined (.inl (show k ≠ 0 by omega))

theorem Inv.all_allowed : ∀ j ∈ h.P.targets, j ∉ G.corrupt → h.P.allowed j (B.privs h.L.priv j) := fun j hj hj' => by
  have q := (hs.runHere hh hB hT).record.2.1
  obtain ⟨n', h', hh', e⟩ := ((hs.nameHere hB hT).started j).1.1 (hs.all_joined ok hX hh hc hB hT j (by rw [q]; exact hj) hj')
  have r := hs.runHere hh' (e ▸ hB) (e ▸ hT)
  have := r.honest.2.2.2
  rw [Past.P, ← r.record.2.1, q] at this
  simpa only [Record.privs, r.record.2.2.1, Option.getD_some] using this

omit ok in
/-- What the completion of a place on the view gives. -/
theorem Inv.completed {y : G.Spot} (hy : h.P.when y ≠ 0) (ho : h.P.owner y = none) {l : G.H}
    (hp : l ∈ h.P.preparers) (hl' : l ∉ G.corrupt) (hl : Serves h.P l y) :
    let u := h.v.upto (h.P.when y - 1)
    let τ := h.P.term none (m.2.1.world h.rid B) u.seen y
    (h.P.Recorded y → T.record y = some τ) ∧
    (Hidden h.P y → (∀ p, y = .prog p → T.spoil = none ∨ h.P.Loose p) → (∃ v z, m.2.1.log h.rid y = some (v, z, τ) ∧
      (v = u.seen ∨ ∃ p, y = .prog p ∧ h.P.Formed p))) ∧
    (h.P.IsSum y → ∑ l ∈ h.P.senders y \ G.corrupt, uncut h.P B (msg m.1 (h.P.when y) u.now l) l y =
      τ + h.P.offset T (m.1.table h.P) (fun j => if j ∈ G.corrupt then m.2.1.F.store.at (some j) else 0) u y +
        match (generalizing := false) y with
        | .prog p => ∑ l ∈ h.P.senders (.prog p) \ G.corrupt, ((B.terms p l).map Prod.fst).getD 0
        | _ => 0) := by
  have sh := (hs.goodHere hX hh).shape
  obtain ⟨n', x, priv, vals, car, las, sent, got, k, e, lk, -, r⟩ := (hs.peer hX hh hc hB hT hp hl').ex
  exact r.done hp y hy ((when_le_last sh y).trans lk) hl ⟨ho, fun a ha => hs.all_sent hX hh hc hB hT hy ha,
    fun _ => Pack.earlier_all fun a ha => hs.all_prepared hX hh hc hB hT hy ha⟩

theorem Inv.recorded_value {y : G.Spot} (hr : h.P.Recorded y) :
    T.value y = actual h.P (m.2.1.world h.rid B) (B.privs h.L.priv) h.v.seen (coinsOf h.P h.v.seen y) y := by
  have sh := (hs.goodHere hX hh).shape
  rcases ho : h.P.owner y with _ | j
  · obtain ⟨l, hp, hl', hl⟩ := honest_server ok sh hr.1 ho hr.2.1
    rw [actual_none ho, Track.value, (hs.completed hX hh hc hB hT hr.1 ho hp hl' hl).1 hr, Option.getD_some]
    exact (Agree.upto h.v _).term sh hr.1 (by have := hr.1; omega) _ _
  · obtain ⟨a, b⟩ := hs.own_list hX hh hc hB hT hr.1 ho (fun c => hr.2.2.2.1 j ho (ok.within c))
      fun p a e c => hr.2.2.1 ⟨p, e, .inl ⟨j, a, c⟩⟩
    rw [Track.value, b hr, Option.getD_some, a]

omit ok in
theorem Inv.all_stand (hj : j ∉ G.corrupt) : h.P.Stands (m.2.1.world h.rid B).toHand (B.privs h.L.priv) (h.P.replies h.v.seen) j :=
  fun p a e => by
    have hf := ((hs.goodHere hX hh).shape.places p).1
    unfold Program.Fitted at hf
    simp only [e] at hf
    have ho : h.P.owner (.prog p) = some j := by simp only [Program.owner, e]
    have := (hs.own_list hX hh hc hB hT (y := .prog p) (by simp only [Program.when, e]; omega) ho hj
      fun p' a' e' c => by cases e'; rw [e] at c; cases c).1
    rwa [actual_some ho, listed_input e] at this

theorem Inv.doom_false (hd : T.doomed) : ∃ p, h.P.Checked p ∧
    h.P.replies h.v.seen p ≠ h.P.truth (m.2.1.world h.rid B).toHand (B.privs h.L.priv) (h.P.replies h.v.seen) p := by
  obtain ⟨mu, -⟩ := hs.main_upto hX hh hc hB hT
  have q := (hs.runHere hh hB hT).record.2.1
  rcases (hs.nameHere hB hT).doom hd with ⟨j, n', h', r, hh', e, hj, -, l, ne⟩ | ⟨p, hp, l, ne⟩
  · rw [hs.view_eq hX hh hc hB hT hh' e hj, mu, upto_upto _ l] at ne
    exact absurd rfl ne
  · rw [q] at hp l ne
    have a : Agree T.main.len T.main.seen h.v.seen := by
      have := Agree.upto h.v T.main.len
      rwa [← mu] at this
    have ne := ne h.L.priv
    rw [a.replies_at l, a.truth (l.trans (Nat.le_succ _))] at ne
    refine ⟨p, ?_, ne⟩
    unfold Program.Formed at hp
    cases e : h.P.role p with
    | input j a =>
      simp only [e] at hp
      exact absurd (hs.all_stand hX hh hc hB hT (fun c => hp (ok.within c)) p a e) ne
    | kept S φ => exact .inl ⟨S, φ, e⟩
    | opened S φ how => exact .inr ⟨how, S, φ, e⟩
    | _ => simp [e] at hp

/-- The private and shown terms of honest senders. -/
theorem Inv.all_terms : ∃ y : G.H → ℕ → G.Entry, ∀ p, h.P.IsSum (.prog p) → ∀ l ∈ h.P.senders (.prog p) \ G.corrupt, ∃ d,
    B.terms p l = some (h.P.privately l (h.P.own l (m.2.1.world h.rid B).toHand (B.privs h.L.priv l)) (h.P.replies h.v.seen)
      (y l (h.P.round p)) p, d) ∧
    msg m.1 (h.P.round p) (h.v.upto (h.P.round p - 1)).now l (.prog p) = h.P.cut (.prog p) d := by
  have sh := (hs.goodHere hX hh).shape
  have d1 := sh.depth.trans (depth_le_last h.P)
  obtain ⟨j, hj, hj'⟩ := hs.some_peer ok hX hh
  obtain ⟨_, _, _, _, _, _, _, _, k₀, e₀, lk₀, -, r₀⟩ := (hs.peer hX hh hc hB hT hj hj').ex
  obtain ⟨y₀, -⟩ := Option.isSome_iff_exists.1 (r₀.entries 1 le_rfl (d1.trans lk₀))
  have : ∀ l, ∃ y : ℕ → G.Entry, ∀ p, h.P.IsSum (.prog p) → l ∈ h.P.senders (.prog p) \ G.corrupt → ∃ d,
      B.terms p l = some (h.P.privately l (h.P.own l (m.2.1.world h.rid B).toHand (B.privs h.L.priv l)) (h.P.replies h.v.seen)
        (y (h.P.round p)) p, d) ∧
      msg m.1 (h.P.round p) (h.v.upto (h.P.round p - 1)).now l (.prog p) = h.P.cut (.prog p) d := fun l => by
    by_cases c : l ∈ h.P.preparers ∧ l ∉ G.corrupt
    · obtain ⟨n', x, priv, vals, car, las, sent, got, k, e, lk, -, r⟩ := (hs.peer hX hh hc hB hT c.1 c.2).ex
      refine ⟨fun a => (e a).getD y₀, fun p hp hl => ?_⟩
      have t := r.terms c.1 p hp (mem_sdiff.1 hl).1
      rw [if_pos (show h.P.round p ≤ k from (sh.round_last p).trans lk)] at t
      obtain ⟨y, d, ey, t1, t2⟩ := t
      have ey' : e (h.P.round p) = some y := ey
      have pv : B.privs h.L.priv l = priv := by simp only [Record.privs, r.record.2.2.1, Option.getD_some]
      refine ⟨d, ?_, t2⟩
      rw [t1, pv]
      simp only [ey', Option.getD_some]
      exact congrArg (fun a => some (a, d)) ((Agree.upto h.v (h.P.round p - 1)).privately (P := h.P) (p := p) (by omega) _ _ _)
    · exact ⟨fun _ => y₀, fun p _ hl => absurd ⟨senders_sub sh _ (mem_sdiff.1 hl).1, (mem_sdiff.1 hl).2⟩ c⟩
  choose y hy using this
  exact ⟨y, fun p hp l hl => hy l p hp hl⟩

/-- At a sum place with whole terms the messages show the private terms and the wire. -/
theorem Inv.sum_shown {p : G.Place} {S a ws b} (e : h.P.role p = .sum S a ws id b) :
    m.1.sums h.P T h.v p = ∑ l ∈ S \ G.corrupt, ((B.terms p l).map Prod.fst).getD 0 +
      h.P.summed (m.2.1.world h.rid B).toHand (h.P.replies h.v.seen) p := by
  have sh := (hs.goodHere hX hh).shape
  have q := (hs.runHere hh hB hT).record.2.1
  have hf := (sh.places p).1
  unfold Program.Fitted at hf
  simp only [e] at hf
  have sum : h.P.IsSum (.prog p) := ⟨p, S, a, ws, id, b, rfl, e⟩
  have hw : h.P.when (.prog p) = h.P.round p := by simp only [Program.when, e]
  have hy : h.P.when (.prog p) ≠ 0 := by omega
  have ho : h.P.owner (.prog p) = none := by simp only [Program.owner, e]
  have hS : h.P.senders (.prog p) = S := by simp only [Program.senders, e]
  have tv : h.P.term none (m.2.1.world h.rid B) (h.v.upto (h.P.round p - 1)).seen (.prog p) =
      h.P.summed (m.2.1.world h.rid B).toHand (h.P.replies h.v.seen) p :=
    (term_summed sum _).trans ((Agree.upto h.v _).summed (by omega) _)
  have off (las : G.H → G.Lass) : h.P.offset T (m.1.table h.P) las (h.v.upto (h.P.round p - 1)) (.prog p) =
      h.P.offset T (m.1.table h.P) 0 (h.v.upto (h.P.round p - 1)) (.prog p) := by
    unfold Program.offset
    congr 1
    exact sum_congr rfl fun l _ => term_las (W := T.world (m.1.table h.P) h.rid 0 l) sh (some l) sum _ (las l)
  unfold Sim.sums
  by_cases c : ∃ l ∈ S, l ∉ G.corrupt
  · obtain ⟨l, hl, hl'⟩ := c
    have k := (hs.completed hX hh hc hB hT hy ho (hf.2.1 hl) hl' (.inl (hS ▸ hl))).2.2 sum
    simp only [hw] at k
    rw [tv, off] at k
    obtain ⟨y, ty⟩ := hs.all_terms ok hX hh hc hB hT
    have : ∑ j ∈ h.P.senders (.prog p) \ G.corrupt,
        ((m.1.sent (h.P.round p) (h.v.upto (h.P.round p - 1)).now j).map (· (.prog p))).getD 0 =
        ∑ j ∈ h.P.senders (.prog p) \ G.corrupt,
          uncut h.P B (msg m.1 (h.P.round p) (h.v.upto (h.P.round p - 1)).now j) j (.prog p) := sum_congr rfl fun j hj => by
      obtain ⟨d, t1, t2⟩ := ty p sum j hj
      simp only [uncut, if_pos sum, t1, Option.map_some, Option.getD_some]
      simp only [Program.cut, e, id] at t2
      rw [← t2, msg]
      cases m.1.sent (h.P.round p) (h.v.upto (h.P.round p - 1)).now j <;> rfl
    simp only []
    rw [this, k, hS]; abel
  · push Not at c
    have e0 : S \ G.corrupt = ∅ := sdiff_eq_empty_iff_subset.2 c
    have e1 : S ∩ G.corrupt = S := inter_eq_left.2 c
    have sp := hs.spread_plus ok hX hB hT
    rw [q] at sp
    have k := sum_terms ok sh sp hy ho (Pack.prog_not_bundle p) (Pack.not_bundled_of_sum sum)
      (by rw [hS]; exact fun l hl => ok.within (c l hl)) (fun c => absurd sum c)
      (h.v.upto (h.P.round p - 1)).seen
    simp only [Program.offset, hS, e0, e1, sum_empty, zero_sub, neg_neg, zero_add] at k ⊢
    rw [← tv, ← k]; rfl

theorem Inv.gaps_eq (hl : h.P.Linked) : T.gaps (M h.P) h.P (m.1.table h.P) h.v (m.1.sums h.P T h.v) =
    h.P.gap (m.2.1.world h.rid B).toHand (h.P.replies h.v.seen) := by
  have good := hs.goodHere hX hh
  have r := hs.runHere hh hB hT
  have q := r.record.2.1
  have nm := hs.nameHere hB hT
  unfold Track.gaps
  rcases hW : T.spoil with _ | W
  · obtain ⟨y, ty⟩ := hs.all_terms ok hX hh hc hB hT
    have val := nm.values
    rw [q] at val
    have truth (p) (hp : h.P.Checked p) : T.value (.prog p) =
        h.P.truth (m.2.1.world h.rid B).toHand (B.privs h.L.priv) (h.P.replies h.v.seen) p := by
      rw [hs.recorded_value ok hX hh hc hB hT (Errors.recorded_checked good.shape hp).1,
        actual_prog (.inr (Errors.formed_of_checked hp))]
    rw [good.gaps hl _ _ y _ val
      (fun j hj hj' => ⟨hs.all_allowed ok hX hh hc hB hT j hj hj', hs.all_stand hX hh hc hB hT hj'⟩) fun nS p hp => ?_]
    · simp only []
      congr 1
      · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 r.honest.2.1
        funext U
        simp only [Setting.known, Vault.world, Record.hand, Func.streams, Sim.table, hs.base.known.1, hk, pick, q]
        split_ifs <;> rfl
      · rw [nm.track.2, q]
        funext s c
        simp only [Program.open']
        split_ifs <;> rfl
      · funext p
        unfold Program.showsOn
        cases e : h.P.role p with
        | kept S φ => exact truth p (.inl ⟨S, φ, e⟩)
        | opened S φ how => exact truth p (.inr ⟨how, S, φ, e⟩)
        | sum S a ws cut b =>
          simp only []
          split_ifs with c
          · subst c
            rw [hs.sum_shown ok hX hh hc hB hT e]
            congr 1
            refine sum_congr rfl fun l hl => ?_
            obtain ⟨d, t1, -⟩ := ty p ⟨p, S, a, ws, id, b, rfl, e⟩ l (by simpa only [Program.senders, e] using hl)
            rw [t1]; rfl
          · rfl
        | _ => rfl
    · have sp := nm.spoil
      rw [hW, q] at sp
      have nd : ¬ T.doomed := fun c => nS (sp.2.2 c)
      obtain ⟨j, hj, hj'⟩ := hs.some_peer ok hX hh
      obtain ⟨_, _, _, _, _, _, _, _, k₀, e₀, lk₀, -, r₀⟩ := (hs.peer hX hh hc hB hT hj hj').ex
      obtain ⟨mv, ml⟩ : h.v = T.main.upto h.v.len ∧ h.v.len ≤ T.main.len := (r₀.main hj).2 nd
      have rp : h.P.round p ≤ h.v.len := (good.shape.round_last p).trans hc.1.ge
      have k := (nm.calm nd).2.2.2
      rw [q] at k
      have k := k nS p (Errors.formed_of_checked hp) (rp.trans ml)
      have a : Agree h.v.len h.v.seen T.main.seen := by
        have := Agree.upto T.main h.v.len
        rwa [← mv] at this
      rw [← truth p hp, Track.value, k, Option.getD_some, a.replies_at rp]
  · have := (hs.spoil_values ok hX hB hT hW h.L.priv (h.P.replies h.v.seen)).2.2.1
    rw [q] at this
    exact this
end

theorem Inv.whole (ok : G.Ok) (hX : X.Ok M) (hs : Inv X M m Γ pend) (hh : Γ.hist i n = some h) (hc : Complete m i h)
    (hB : m.2.1.F.records h.rid = some B) (hT : m.1.tracks h.rid = some T) :
    Whole h.P (M h.P) (m.2.1.world h.rid B) (B.privs h.L.priv) T (m.1.table h.P) h.v (m.1.sums h.P T h.v) where
  len := hc.1
  spread := by
    have := hs.spread_plus ok hX hB hT
    rwa [(hs.runHere hh hB hT).record.2.1] at this
  allowed := hs.all_allowed ok hX hh hc hB hT
  record _ hr _ := hs.recorded_value ok hX hh hc hB hT hr
  stands _ _ hy ho hj hn := (hs.own_list hX hh hc hB hT hy ho hj hn).1
  gaps := hs.gaps_eq ok hX hh hc hB hT
  doom := hs.doom_false ok hX hh hc hB hT

/-- Off the bad events, a complete view that is not sound has a tested wire that is not zero. -/
theorem Inv.caught (ok : G.Ok) (hX : X.Ok M) (hs : Inv X M m Γ pend) (hb : ¬ Bad X m.2) (hh : Γ.hist i n = some h)
    (hc : Complete m i h) (hB : m.2.1.F.records h.rid = some B) (hT : m.1.tracks h.rid = some T)
    (hn : ¬ T.Sound (M h.P) h.P (m.1.table h.P) h.v (m.1.sums h.P T h.v)) :
    ∃ c ∈ X.rings h.P, ∃ k, ∑ s, h.P.tested c none (m.2.1.world h.rid B) h.v.seen k s ≠ 0 := by
  by_contra hz
  push Not at hz
  have good := hs.goodHere hX hh
  have sh := good.shape
  have r := hs.runHere hh hB hT
  have q := r.record.2.1
  have tied : Tied h.P none (lasted (values m.2.1.streams h.P h.rid B.car) (m.2.2.las h.x)) (m.2.1.world h.rid B) := by
    refine Near.tied sh ⟨fun _ _ => by simp only [Vault.world, Record.hand, q]; rfl,
      fun _ _ _ => by simp only [Vault.world, Record.hand, q]; rfl, fun _ _ _ => rfl⟩ (fun _ s l hl => ?_)
      fun _ _ => by simp only [Vault.world, q]; rfl
    obtain ⟨y, e, -, e'⟩ := r.las s l hl
    exact (if_pos (e' ▸ (hs.base.store s l _ y e).1)).trans e'
  have has {E : G.Program → G.World → G.Seen → Prop}
      (e : E h.P (lasted (values m.2.1.streams h.P h.rid B.car) (m.2.2.las h.x)) h.v.seen) : m.2.2.Has X E := by
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 r.honest.2.1
    have c := (hs.nameHere hB hT).carries
    rw [r.record.1, q] at c
    exact ⟨_, _, _, _, _, h.v, by rw [hs.base.marked, hk]; rfl, r.name.2.2, c, r.leads, hc.1, e⟩
  refine hb ?_
  rcases lucky_of_zero ok hX.rowed good (hs.whole ok hX hh hc hB hT) hn hz with ⟨c, hc', s⟩ | ⟨j, f⟩ | ⟨b, hl, e, l⟩
  · exact .inr (.inl (has ⟨c, hc', (tied.slipped sh (.refl _ _) le_rfl c).2 s⟩))
  · exact .inr (.inr (.inl (has ⟨j, (tied.forged sh (.refl _ _) le_rfl j).2 f⟩)))
  · have hy : h.P.when (.coin b) ≠ 0 := by simp only [Program.when, if_pos hl]; cases b <;> simp
    have le : h.P.when (.coin b) ≤ h.v.len := (when_le_last sh _).trans hc.1.ge
    have ns : ¬ h.P.IsSum (.coin b) := fun ⟨_, _, _, _, _, _, c, _⟩ => by cases c
    obtain ⟨a, hp, ha', ha⟩ := honest_server ok sh hy rfl ns
    obtain ⟨v, z, lg, hv⟩ := (hs.completed hX hh hc hB hT hy rfl hp ha' ha).2.1
      ⟨hy, ns, (fun ⟨_, c, _⟩ => by cases c), (fun _ c => by cases c), nofun⟩ fun _ c => by cases c
    obtain rfl := hv.resolve_right fun ⟨_, c, _⟩ => by cases c
    obtain ⟨o, tb, eo⟩ := (step_at r.leads (Nat.one_le_iff_ne_zero.2 hy) le).1 b hl rfl
    have : CoinLucky m.2 b := by
      refine ⟨h.rid, B, _, o, hB, lg, by rw [q]; exact hl, ?_, ?_, ?_⟩
      · rw [q, seen_length, upto_len _ (by omega)]
        exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hy)
      · have e' : (h.v.seen.step (h.P.when (.coin b))).e (.coin b) = _ := e
        rw [e'] at tb
        exact tb
      · rw [q, upto_seen, ← eo]; exact l
    have kn := r.honest.2.1
    refine .inr (.inr (.inr (.inr ⟨by rw [hs.base.known.1]; simpa using kn, by rw [hs.base.known.2]; simpa using kn, ?_⟩)))
    cases b
    exacts [.inl this, .inr this]

end SeedEngine.Proof.Game
