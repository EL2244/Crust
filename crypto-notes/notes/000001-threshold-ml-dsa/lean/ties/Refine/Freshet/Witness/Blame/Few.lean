import Refine.Freshet.Statement.Prepare.Counts
import Refine.Freshet.Witness.Blame.UnnamedLive
/-! # False rows and false sums come from corrupt parties -/
noncomputable section
namespace Refine.Freshet.Prepare.Counts
open Common Rust Spec Classical Honest Blame Unnamed
open Refine.RangeKeys.Code (Lengths)
open Refine.RangeKeys (take_get!)
open Refine.RangeKeys.Honest (Curve)
open Refine.RangeKeys.Spec (Vals pack inner)
open Aeneas Aeneas.Std
open Fips204.Keccak (cshake256)
open Sharing
variable {O : Oracles} {g : Group} {C : List ℕ} {replies : List Bytes} {Does : ℕ → Prop}

theorem Mostly.one (h : Mostly g C replies Does) : ∃ l, Does l := by
  obtain ⟨l, hl⟩ := List.exists_mem_of_length_pos ((Nat.zero_le _).trans_lt h.2.2)
  exact ⟨l, (of_decide_eq_true (List.mem_filter.1 hl).2).2⟩
theorem Mostly.few (h : Mostly g C replies Does) {L : List ℕ} (nd : L.Nodup) (sub : L ⊆ C) : L.length ≤ g.s.f :=
  (List.subperm_of_subset nd sub).length_le.trans h.1
theorem Mostly.near {ρ : Round} (h : Mostly g C ρ.replies Does) (pos : 0 < ρ.count) (row : ∀ l, Does l → ρ.row l = some (ρ.right l)) :
    ρ.liars g ⊆ C ∧ ρ.Near g := by
  have nd := rising_nodup (parties_rising g.s)
  have sub : ρ.liars g ⊆ C := fun l hl => by_contra fun n =>
    not_liar ((h.2.1 l (List.mem_of_mem_filter hl) n).symm.imp (row_none · pos) (row l)) hl
  refine ⟨sub, h.2.2.trans_le (List.subperm_of_subset (nd.filter _) fun l hl => ?_).length_le, h.few (nd.filter _) sub⟩
  exact List.mem_filter.2 ⟨List.mem_of_mem_filter hl, decide_eq_true (row l (of_decide_eq_true (List.mem_filter.1 hl).2).2)⟩

theorem counts : Counts := fun O g hs hL C y out x d req replies seed => by
  refine ⟨fun k h => ?_, fun p plan h => ?_⟩
  · unfold Sixth
    intro ρ
    obtain ⟨l₀, -, r₀, -⟩ := h.one
    have ok := r₀.counted_ok hs hL
    have pos : 0 < ρ.count := by have := ok.2.2.1; have := hs.sizes; show 0 < _ + 2 * _; omega
    obtain ⟨sub, near⟩ := Mostly.near (ρ := ρ) h pos fun l ⟨e, r, s, a⟩ => e ▸ (stays O g hs hL _ _ _).2.1 _ _ _ _ seed s r a
    obtain ⟨c₀, salt₀, z₀⟩ := r₀.keeps' hs hL
    obtain ⟨j, e, -⟩ := (decodings O g hs replies seed (spareRow g d k)).1 k ok (onCurve_iff.2 z₀.spare_curve) near
    refine ⟨sub, near, j, e, fun i hi n ei hold => ?_⟩
    have parts : j.counted.dealers = k.dealers ∧ j.senders = (vectors g replies ρ.count).1 := by
      unfold Counted.spares at e
      dsimp only at e
      split at e <;> cases e
      exact ⟨rfl, rfl⟩
    have sent : ∀ l, SentSpares O g y out x d req k replies l → l ∈ j.senders ∧
        ∀ m < j.counted.dealers.length, Gave O g j m l (x l).held.high[j.counted.dealers[m]! - 1]! := fun l ⟨el, r, s, a⟩ => by
      obtain ⟨c, salt, z⟩ := r.keeps' hs hL
      have t := sent_of hs z.inv (read_of (j := j) ⟨salt, k, seed, j, [], z.len, z.count, e, rfl⟩) a
      have g₁ := t.gave
      rw [(spared_of hs z.inv z.len z.count a).1, el] at g₁
      exact ⟨el ▸ t.sender, g₁⟩
    have nd : j.senders.Nodup := parts.2 ▸ rising_nodup (vectors_facts replies _).1
    have lies (mem : i ∈ k.dealers) : falseSums O g (y i) j ⊆ C := fun l hl => by_contra fun nl => by
      obtain ⟨sl, bad⟩ := List.mem_filter.1 hl
      have sl' := sl
      rw [parts.2, vectors_eq pos] at sl'
      obtain ⟨pl, wf⟩ := List.mem_filter.1 sl'
      rcases h.2.1 l pl nl with a | a
      · have mem' : i ∈ j.counted.dealers := parts.1 ▸ mem
        have := (sent l a).2 _ (List.idxOf_lt_length_of_mem mem')
        rw [at_idxOf mem', hold mem l sl nl] at this
        exact of_decide_eq_true bad (by rwa [ei])
      · beta_reduce at wf
        rw [a, read_nil pos] at wf; cases wf
    have many (mem : i ∈ k.dealers) : (falseSums O g (y i) j).length + 2 * g.s.f < j.senders.length := by
      have := (List.subperm_of_subset (l₁ := falseSums O g (y i) j ++ g.s.parties.filter fun l => l ∉ C ∧ SentSpares O g y out x d req k replies l)
        (l₂ := j.senders) (List.nodup_append.2 ⟨nd.filter _, (rising_nodup (parties_rising g.s)).filter _, fun a ha b hb c =>
          (of_decide_eq_true (List.mem_filter.1 hb).2).1 (c ▸ lies mem ha)⟩) fun l hl => (List.mem_append.1 hl).elim List.mem_of_mem_filter
            fun hl => (sent l (of_decide_eq_true (List.mem_filter.1 hl).2).2).1).length_le
      have := h.2.2
      rw [List.length_append] at *
      omega
    refine ⟨fun mem => ⟨lies mem, many mem, fun j' es s p r e' => ?_⟩, fun apart => ?_⟩
    · exact ei ▸ ((stays O g hs hL _ _ _).2.2.2 _ _ _ _ _ _ _ _ r e').2 ⟨by rw [ei, parts.1]; exact mem, (many mem).le⟩
    · have sifted : Sifts O g (y i) d (x i) req k replies seed j :=
        ⟨by rw [ei]; exact (h.2.1 i hi n).symm.imp_right fun a => a.2.2, near, apart, fun mem => h.few (nd.filter _) (lies (ei ▸ mem))⟩
      refine ⟨sifted, fun r => ?_⟩
      have := (stays O g hs hL _ _ _).1 _ (Reached.sifts replies seed r e sifted)
      exact ⟨by rwa [ei] at this, .sifts replies seed r e sifted⟩
  · unfold Eighth
    intro ρ
    obtain ⟨l₀, -, r₀, -⟩ := h.one
    obtain ⟨ok₁, ok, curve⟩ := r₀.planned_curve hs hL replies seed
    have pos : 0 < ρ.count := by
      have : 0 < p.plan.passing.length := List.length_pos_of_mem (ok.2.2.2.1 (Laying.pick_mem (i := 0) (by rw [ok.1]; omega)))
      show 0 < 17 * (_ + _); omega
    obtain ⟨sub, near⟩ := Mostly.near (ρ := ρ) h pos fun l ⟨e, r, a⟩ => e ▸ (stays O g hs hL _ _ _).2.2.1 _ _ _ _ _ seed r a
    have all : ∀ i ∈ g.s.parties, i ∉ C → me (y i) = i → ρ.Apart g → Unlocks O g (y i) d (x i) req p plan replies seed ∧
        (Reached O g (y i) (out i) d (.planned (x i) req p plan) → i ∉ (Stage.opened (p.open O g replies seed)).names) := fun i hi n ei apart => by
      have opens : Unlocks O g (y i) d (x i) req p plan replies seed :=
        ⟨by rw [ei]; exact (h.2.1 i hi n).symm.imp_right fun a => a.2.2, near, apart⟩
      refine ⟨opens, fun r => ?_⟩
      have := (stays O g hs hL _ _ _).1 _ (Reached.opens replies seed r opens)
      rwa [ei] at this
    refine ⟨sub, near, all, fun apart mk => ?_⟩
    have t := (decodings O g hs replies seed (keyRow g d p)).2 p ok₁ ok curve near
    rcases e : p.open O g replies seed with ⟨z, N⟩ | t'
    · rw [e] at t
      obtain ⟨i, hi, rfl, -⟩ := t
      obtain ⟨a, b, c, r⟩ := mk i hi
      have := (all i a b c apart).2 r
      rw [e] at this
      exact absurd List.mem_cons_self this
    · rw [e] at t
      exact ⟨t', rfl, fun i hi => ((t.2 apart).2 i).2 (.inr (.inl hi))⟩

theorem sealed_of {y out c x} (h : Facing O g y out c x) : ∃ x₀, y.«seal» O g = .ok (x₀, out) := by
  induction h with
  | starts _ _ _ _ _ s => exact ⟨_, s⟩
  | _ => assumption
theorem gets : Gets := fun O g hs hL c y' out' x' f' => by
  have I' := inv hs hL f'
  refine ⟨fun y out x f ne front v dec => ?_, fun i hi v j front pc w z e => ?_, I'.own.2.1⟩
  · have I := inv hs hL f
    obtain ⟨x₀, s⟩ := sealed_of f
    obtain ⟨present, key⟩ := I.seat.present _ I'.mem ne.symm I'.seat.joined
    obtain ⟨-, len, named, got⟩ := Prepare.passes O g y x₀ out (me y') _ hL I.seat.drew s present dec
    have fr := (I.mine front).1
    have fits : c.Fits O g (me y) (me y') out.parcels[me y' - 1]! :=
      ⟨I.mem, I'.mem, ne, front, I'.seat.joined, by rw [I.seat.shape]; exact len, by rw [fr, key]; exact named⟩
    obtain ⟨r, hr, r₁, r₂⟩ : ∃ r, receive O g x'.session.shape x'.session.sid (me y) x'.session.me (c.fronts[me y - 1]!.take g.headerLen)
        out.parcels[me y' - 1]! x'.seeds[me y - 1]! = .ok r ∧ r.low = y.dealing.lowAt g (me y) (me y') ∧
          r.high = y.dealing.highAt g (me y) (me y') := by
      rw [I'.session, ← I'.seat.shape, ← I'.seat.sid, I.seat.shape, I.seat.sid, fr]
      exact ⟨_, got, rfl, rfl⟩
    refine ⟨_, Dealings.take_good I'.on I.mem ((I'.takes I.mem).2 ⟨v, fits⟩) hr, ?_, ?_, ?_⟩
    · exact (set_at I'.sizes.1 _ I.mem I.mem).trans (if_pos rfl)
    · exact (set_at I'.sizes.2.2.1 _ I.mem I.mem).trans ((if_pos rfl).trans r₁)
    · exact (set_at I'.sizes.2.2.2.1 _ I.mem I.mem).trans ((if_pos rfl).trans r₂)
  · obtain ⟨_, -, e⟩ := Laying.bind_ok e
    split at e
    · cases e
    have hj := not_not.1 ‹¬ j ∉ g.s.parties›
    split at e
    · cases e; exact ⟨v, rfl, rfl⟩
    rename_i first
    have ne : i ≠ j := fun c => by
      have := (not_not.1 first).1
      rw [← c, v] at this; cases this
    split at e <;> cases e
    · exact ⟨(set_at I'.sizes.1 _ hj hi).trans ((if_neg ne).trans v), (set_at I'.sizes.2.2.1 _ hj hi).trans (if_neg ne),
        (set_at I'.sizes.2.2.2.1 _ hj hi).trans (if_neg ne)⟩
    · exact ⟨(set_at I'.sizes.1 _ hj hi).trans ((if_neg ne).trans v), rfl, rfl⟩

/-! ## A run -/

theorem mostly_five {R : Run} (h : Seven R) (a : ∀ l ∈ five, Does l) : Mostly R.g [6, 7] replies Does := by
  refine ⟨by rw [h.n]; decide, fun l hl n => .inl (a l (by rw [h.parties] at hl; fin_cases hl <;> simp_all)), ?_⟩
  refine (show 2 * R.g.s.f < five.length by rw [h.n]; decide).trans_le (List.subperm_of_subset (by decide) fun l hl => ?_).length_le
  obtain ⟨-, p, n₆, n₇⟩ := h.honest hl
  exact List.mem_filter.2 ⟨p, decide_eq_true ⟨by simp [n₆, n₇], a l hl⟩⟩
section
variable {R : Run} {out : Deal}
/-- The rows of round 6, with one false value of party 6, and the replies that hold them. -/
def row (R : Run) (l : ℕ) : Vals := let r := five.flatMap (Blame.opens R · l); if l = 6 then r.set 0 (r[0]! + 1) else r
def spoiled (R : Run) : List Bytes := R.on (five ++ [6]) (fun l => pack (row R l ++ given R l)) []
theorem sends_spoiled (h : Seven R) {l : ℕ} (hl : l ∈ five) : ∃ s, Sends R.O R.g (holds R out l) (ask R) (spoiled R) s := by
  obtain ⟨s, columns, e⟩ := spares_eq h hl
  refine ⟨s, _, _, _, _, _, echo_eq h l, e, ?_⟩
  rw [(holds_parts l).1]
  exact (on_mem h.rises.2 _ _ (List.mem_append_left _ hl)).trans (by rw [row, if_neg (h.honest hl).2.2.1]; rfl)
theorem spoiled_round (h : Seven R) (F : Forged R out) (pos : 0 < R.sh.opened) {seed : Bytes} (hw : ∀ n, 0 < n → (coins R.O seed n)[0]! ≠ 0) :
    let ρ := sixth R.O (counted R out) (spoiled R) seed (spareRow R.g R.low (counted R out))
    ρ.liars R.g = [6] ∧ ρ.Near R.g ∧ ρ.Apart R.g ∧ ∃ L,
      (counted R out).spares R.O R.g (spoiled R) seed = .ok { judging R out with counted := (counted R out).noted L } := by
  intro ρ
  have f2 : R.g.s.f = 2 := by rw [h.n]; rfl
  have c := Curve.flatMap (L := five) (r := fun i l => Blame.opens R i l) fun i _ => opens_on h i
  have sh : (counted R out).dealt.shape = R.sh := (left_facts h F).2.1
  have len : ∀ l, (row R l).length = R.sh.opened * five.length := fun l => by
    unfold row
    dsimp only
    split
    · rw [List.length_set]; exact c.1 l
    · exact c.1 l
  have eL : ρ.len = R.sh.opened * five.length := by show (counted R out).dealt.shape.opened * _ = _; rw [sh]; rfl
  have p5 : 0 < ρ.len := eL ▸ Nat.mul_pos pos (by decide)
  have right : ∀ l, ρ.right l = five.flatMap (Blame.opens R · l) := spare_row h F
  have rows : ∀ l ∈ five ++ [6], ρ.row l = some (row R l) := fun l hl => by
    rw [Round.row, show ρ.replies[l - 1]! = pack (row R l ++ given R l) from on_mem h.rises.2 _ _ hl,
      readVals_pack (by rw [List.length_append, len, given_length, ← eL]; rfl), eL]
    exact congrArg some (List.take_left' (len l))
  have apart : inner (row R 6) (ρ.w.take ρ.len) ≠ inner (ρ.right 6) (ρ.w.take ρ.len) := fun a => by
    rw [row, if_pos rfl, right, inner_bump (by rw [c.1, ← eL]; exact p5), take_get! _ _ _ p5, add_eq_left] at a
    exact hw (2 * ρ.len) (by omega) a
  obtain ⟨a, b⟩ := near_of (ρ := ρ) (L := [6]) h.rises.1 ⟨List.pairwise_singleton .., fun l hl => h.rises.2.2 l (List.mem_append_right _ hl)⟩
    (by rw [f2]; decide) (by rw [f2]; decide)
    (fun l hl => by rw [rows l (List.mem_append_left _ hl), right, row, if_neg (h.honest hl).2.2.1])
    (fun l hl => by
      rw [List.mem_singleton.1 hl]
      exact ⟨_, rows 6 (by decide), fun c => apart (congrArg (inner · _) c)⟩)
    fun l hl n₁ n₂ => by
      rw [Round.row, show ρ.replies[l - 1]! = [] from (on_at _ _ hl).trans (if_neg fun m => (List.mem_append.1 m).elim n₁ n₂),
        read_nil (show 0 < ρ.count from Nat.add_pos_left p5 _)]
      rfl
  have ap : ρ.Apart R.g := fun i hi v hv => by
    rw [a, List.mem_singleton] at hi
    subst hi
    rw [← Option.some.inj ((rows 6 (by decide)).symm.trans hv)]
    exact .inl apart
  obtain ⟨_, _, z⟩ := (seen_counted h F (l := 1) (by decide)).keeps' h.ok h.std.lengths
  obtain ⟨j, e, -, -, t⟩ := (decodings R.O R.g h.ok (spoiled R) seed _).1 _ z.ok (onCurve_iff.2 z.spare_curve) b
  have seeds : j.seeds = five.flatMap (Blame.opens R · 0) := (t ap).1.trans (right 0)
  refine ⟨a, b, ap, ?_⟩
  have v : vectors R.g (spoiled R) (R.sh.opened * five.length + 2 * five.length) = _ :=
    vectors_all (R := { R with S := five ++ [6], count := 3 }) (h.fewer h.rises.2 (by decide)) (fun l => row R l ++ given R l) _ (by simp)
      fun l => by rw [List.length_append, len, given_length]; rfl
  rw [e]
  simp only [Counted.spares, sh, show (counted R out).dealers = five from rfl, v, List.map_map, Function.comp_def, List.drop_left' (len _)] at e
  split at e <;> cases e
  exact ⟨_, by rw [judging, ← seeds]⟩
end
theorem countsLive : CountsLive := fun hw => by
  obtain ⟨grp, g, M, -, l⟩ := Honest.made (G := cshake256) (n := 7#usize) hw ⟨by decide, by decide⟩ rfl expands
  obtain ⟨x, -, -, -, -, -, -, -, U, n, hs, -⟩ := id M
  have n : g.s = ⟨7⟩ := congrArg Setting.mk n
  obtain ⟨u, -, sg, hf, -, S, sh, -⟩ := fair_all U.group.setting.ok (Honest.signs g.m) (views := 1) (span := 1) (by omega) shapes_fit.1
  have h : Seven (runOf (Honest.oracles cshake256) g u) := ⟨(Honest.vouches hs hf sg l).toDeals, n, S.trans (by rw [n]; rfl), fun _ _ _ => rfl⟩
  obtain ⟨out, F⟩ := forged h
  generalize hR : runOf (Honest.oracles cshake256) g u = R at h F
  have eO : R.O = Honest.oracles cshake256 := hR ▸ rfl
  have eS : R.sh = ⟨[1], 0, 1, 1, 48, 15, 0⟩ := hR ▸ sh
  obtain rfl : R.g = g := hR ▸ rfl
  obtain ⟨good, -, dealers⟩ := results_facts h F
  obtain ⟨liars, near, apart, L, opens⟩ := spoiled_round h F (by rw [eS]; decide) (seed := .replicate 64 6) (eO ▸ coin_ne (by decide))
  generalize hj : ({ judging R out with counted := (counted R out).noted L } : Judging) = j at opens
  have same : results R.O R.g j = Blame.results R out := hj ▸ rfl
  have sums : ∀ l, falseSums R.O R.g (R.drawn l) j = falseSums R.O R.g (R.drawn l) (judging R out) := fun l => hj ▸ rfl
  have seen : ∀ l ∈ five, Seen R l (.judging (holds R out l) (ask R) (spoiled R) j j (results R.O R.g j)) := fun l hl =>
    .sifts _ _ (seen_counted h F hl) opens ⟨.inr (sends_spoiled h hl), near, apart, fun _ => by
      rw [sums, false_sums h F hl, h.n]; split <;> decide⟩
  obtain ⟨⟨p, plan⟩, e⟩ : ∃ z, j.plan R.O R.g (results R.O R.g j) (.replicate 64 7) = .ok z := by
    unfold Judging.plan
    dsimp only
    rw [same, good, dealers, if_neg (by rw [h.n]; decide)]
    exact ⟨_, rfl⟩
  have P : ∀ l ∈ five, Seen R l (.planned (holds R out l) (ask R) p plan) := fun l hl => .plans _ (seen l hl) e
  obtain ⟨last, a, b⟩ := unlocks h e (hj ▸ ⟨rfl, (left_facts h F).2.1⟩) P (s₈ := .replicate 64 0) (eO ▸ coin_ne (by decide))
  have one : 1 ∈ five := by decide
  refine ⟨_, R.O, grp, R.g, R.drawn, R.deal, holds R out, R.low, ask R, counted R out, spoiled R, .replicate 64 6, j,
    .replicate 64 7, p, plan, last, .replicate 64 0, eO ▸ Honest.hashed fun _ _ => rfl, eO ▸ M, (left_facts h F).2.1.trans eS, by simp, by decide, rfl,
    mostly_five h fun l hl => ⟨rfl, seen_counted h F hl, sends_spoiled h hl⟩, ⟨apart, liars⟩, opens,
    fun i hi => ⟨fun l hl n => ?_, seen i hi⟩, (sums 1).trans (false_sums h F one), e,
    mostly_five h fun l hl => ⟨rfl, P l hl, (a l hl).1⟩, (a 1 one).2.2.2, b⟩
  rw [(holds_parts l).2]
  exact on_mem h.rises.1 (R.high · l) [] hi

end Refine.Freshet.Prepare.Counts
