import Refine.Yedoma.Proof.Deal.BuildRun
import Refine.Yedoma.Proof.Deal.BuildOpen
/-! # Pools and lines, and the claim on the steps that build -/
namespace Refine.Yedoma.Deal
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Classical
open yedoma.deal (Late)
open Refine.SeedEngine (Words64)

theorem card_cast (U x : U32) (h : x.val = card U) : (UScalar.cast .Usize x).val = card U := by
  have := card_le U
  have := usize_big
  rw [← h]; simp
theorem parts_le (D : Dealing) (g named) : D.parts g named ≤ 32 := by
  have := card_le D.preparers
  unfold Dealing.parts; split <;> omega

theorem parts_spec {d D} (h : Is d D) (g : Usize) (named : Bool) : deal.Dealing.parts d g named ⦃ r => r.val = D.parts g.val named ⦄ := by
  unfold deal.Dealing.parts Dealing.parts
  step as ⟨x, hx⟩
  have hm := card_cast _ _ hx
  rw [← h.preparers] at hm
  simp only [lift, bind_tc_ok]
  generalize UScalar.cast .Usize x = m at hm
  have st : deal.STRETCH.val = 64 := by simp [deal.STRETCH]
  step with core.num.Usize.div_ceil_spec g deal.STRETCH (by omega) as ⟨most, hmost⟩
  have low : (if most < m then ok most else ok m : Result Usize) ⦃ r => r.val = min (upto g.val 64) (card D.preparers) ⦄ := by
    rw [← hm, upto, ← st, ← hmost]
    split <;> simp <;> scalar_tac
  by_cases pos : 0 < g.val
  · refine if_yes (by scalar_tac) ?_
    cases named
    · refine if_no (by simp) ?_
      step with dealers_spec h as ⟨k, hk⟩
      by_cases same : D.code.dealers = card D.preparers
      · exact if_yes (UScalar.eq_of_val_eq (by omega)) (spec_of_eq rfl (by simp [pos, same]))
      · exact if_no (fun e => same (by rw [← hk, e, hm])) (by simpa [same] using low)
    · exact if_yes rfl (spec_of_eq rfl (by simp [pos]))
  · exact if_no (by scalar_tac) (by simpa [pos] using low)

theorem next_turn_spec {d D} (h : IsDealing d D) (o : Option Usize) (pos : 0 < card D.preparers) :
    deal.Dealing.next_turn d o ⦃ t d' => t.val = (D.nextTurn (o.map (·.val))).1 ∧ Is d' (D.nextTurn (o.map (·.val))).2 ⦄ := by
  unfold deal.Dealing.next_turn
  step as ⟨x, hx⟩
  have hm := card_cast _ _ hx
  rw [← h.is.preparers] at hm
  simp only [lift, bind_tc_ok]
  generalize UScalar.cast .Usize x = m at hm
  cases o with
  | some t => exact spec_of_eq rfl ⟨rfl, h.is⟩
  | none =>
    simp only [Option.map_none, Dealing.nextTurn]
    step with dealers_spec h.is as ⟨k, hk⟩
    by_cases same : D.code.dealers = card D.preparers
    · rw [if_pos same]
      exact if_yes (UScalar.eq_of_val_eq (by omega)) (spec_of_eq rfl ⟨rfl, h.is⟩)
    · rw [if_neg same]
      refine if_no (fun e => same (by rw [← hk, e, hm])) ?_
      have := lanes_le
      have := h.2.2.1.1
      have ht := h.is.turn
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      step as ⟨t, hr⟩
      refine ⟨by rw [hr, hm, ht]; congr 1; omega, h.1, h.2.1, ?_⟩
      simp [ha, ht, h.is.entries, h.is.bins, h.is.preparers]
theorem nextTurn_keeps (D : Dealing) (o) : (D.nextTurn o).2.code = D.code ∧ (D.nextTurn o).2.preparers = D.preparers := by
  unfold Dealing.nextTurn
  split
  · exact ⟨rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl⟩

/-- Runs with their entries and groups. -/
def runsOf (l : List (alloc.vec.Vec Usize × Usize)) : List (List ℕ × ℕ) := l.map fun x => (nats x.1.val, x.2.val)

theorem word_of_spec (w : Words64) (l : Slice (alloc.vec.Vec Usize × Usize)) (each i : Usize) {words : ℕ} (hi : i.val < words)
    (small : each.val ≤ 25 ∧ words ≤ 4 ∧ l.val.length ≤ 2 ^ 30) (all : ∀ x ∈ runsOf l.val, x.1.length = words * each.val) :
    deal.word_of l each i ⦃ r => triples r.val = (List.range (each.val * (runsOf l.val).length)).map fun k =>
      ((runsOf l.val)[k % (runsOf l.val).length]!.1[i.val * each.val + k / (runsOf l.val).length]!, 0,
        (runsOf l.val)[k % (runsOf l.val).length]!.2) ⦄ := by
  have m := max64 w
  have len : (runsOf l.val).length = l.val.length := by simp [runsOf]
  have prod : each.val * l.val.length ≤ 25 * 2 ^ 30 := Nat.mul_le_mul small.1 small.2.2
  have p2 : (i.val + 1) * each.val ≤ words * each.val := Nat.mul_le_mul_right _ hi
  have p3 : words * each.val ≤ 4 * 25 := Nat.mul_le_mul small.2.1 small.1
  rw [Nat.add_mul, one_mul] at p2
  rw [len]
  unfold deal.word_of deal.word_of_loop
  step as ⟨n, hn⟩
  have hn : n.val = each.val * l.val.length := by simpa using hn
  refine index_loop _ (fun j x => triples x.val = (List.range j).map fun k =>
    ((runsOf l.val)[k % l.val.length]!.1[i.val * each.val + k / l.val.length]!, 0, (runsOf l.val)[k % l.val.length]!.2)) _ _ _ _
    (by simp) rfl ?_ ?_
  · intro k it it' o hk e h1
    have ho : o.val.length = k.val := by simpa [triples] using congrArg List.length h1
    have pos : 0 < l.val.length := Nat.pos_of_ne_zero fun z => by rw [z] at hn; omega
    have q : k.val / l.val.length < each.val := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    have r := Nat.mod_lt k.val pos
    simp only [deal.word_of_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have ha : a.val = k.val / l.val.length := by simpa using ha
    have hb : b.val = k.val % l.val.length := by simpa using hb
    step as ⟨v, z, hv⟩
    have here : (runsOf l.val)[k.val % l.val.length]! = (nats v.val, z.val) := by simp [runsOf, ← hb, show b.val < l.val.length by omega, ← hv]
    have lv : v.val.length = words * each.val := by
      simpa [nats] using all (nats v.val, z.val) (List.mem_map.2 ⟨_, List.getElem_mem (show b.val < l.val.length by omega), by rw [← hv]⟩)
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step as ⟨u, hu⟩
    step as ⟨v', z', hv'⟩
    obtain rfl : z' = z := by rw [← hv] at hv'; exact (Prod.mk.inj hv').2
    step as ⟨o1, ho1⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.range_succ, List.map_append, ← h1, List.map_singleton, here, ← ha, ← hx, ← hy, ho1]
    simp [triples, nats, hu, show y.val < v.val.length by omega]
  · intro it it' o e h1
    simp only [deal.word_of_loop.body, e, bind_tc_ok]
    exact spec_of_eq rfl ⟨_, rfl, hn ▸ h1⟩

variable [X : Engine]
theorem run_some {D : Dealing} {t n s s' long late b r} (run : D.run t n s s' long late b = some r) : 0 < card D.preparers := by
  obtain ⟨_, t, e0, -⟩ := run_bind.1 run
  exact (run_need.1 e0).1.1

theorem pool_spec (w : Words64) {d D} (h : IsDealing d D) (c : gates.Builder) (s : Usize) (long : Bool) (late : Late) (p : deal.Pool)
    (old : alloc.vec.Vec (alloc.vec.Vec Usize × Usize)) (ho : old.val.length < 2 ^ 30) {y b}
    (run : D.pool s.val long late (.of p) (.of c) = some (y, b)) :
    deal.Dealing.pool d c (s, long, late) p old ⦃ here d' c' v => here.val = upto p.lines.val D.code.lines ∧ here.val < lanes ∧
      IsDealing d' y.2 ∧ Builder.of c' = b ∧ runsOf v.val = runsOf old.val ++ y.1 ∧ y.1.length ≤ 32 ∧
      (∀ x ∈ y.1, x.1.length = D.code.words * D.code.lines) ∧ y.2.code = D.code ∧ y.2.preparers = D.preparers ⦄ := by
  obtain ⟨_, t, e0, run⟩ := run_bind.1 run
  obtain ⟨small, e0⟩ := run_need.1 e0
  cases e0
  have small : p.lines.val < lanes := small
  obtain ⟨s1, -⟩ := sizes h.2.1
  have m := max64 w
  unfold deal.Dealing.pool
  step with lines_spec h.is as ⟨each, he⟩
  step as ⟨here, hh⟩
  have hh : here.val = upto p.lines.val D.code.lines := by rw [hh, he]; rfl
  have low : here.val < lanes := by
    rw [hh, upto]
    exact lt_of_le_of_lt (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by
      have := Nat.le_mul_of_pos_left p.lines.val s1
      rw [Nat.mul_succ]; omega))) small
  refine spec_bind (parts_spec h.is here _) fun parts hp => ?_
  have hp : parts.val = D.parts (upto p.lines.val D.code.lines) (Pool.of p).turn.isSome := by rw [hp, hh]; simp [Pool.of]
  have most : parts.val ≤ 32 := hp ▸ parts_le ..
  have run' := run
  simp only [show (Pool.of p).lines = p.lines.val from rfl, ← hp] at run'
  rw [← hh] at run'
  have loop : deal.Dealing.pool_loop ⟨0#usize, parts⟩ d c s long late p.slot p.turn old here parts ⦃ d' c' v =>
      IsDealing d' y.2 ∧ Builder.of c' = b ∧ runsOf v.val = runsOf old.val ++ y.1 ∧ y.1.length = parts.val ∧
      (∀ x ∈ y.1, x.1.length = D.code.words * D.code.lines) ∧ y.2.code = D.code ∧ y.2.preparers = D.preparers ⦄ := by
    unfold deal.Dealing.pool_loop
    refine range_follows _ _ (fun k x y t => IsDealing x.1 y.2 ∧ Builder.of x.2.1 = t ∧ runsOf x.2.2.val = runsOf old.val ++ y.1 ∧
      y.1.length = k ∧ (∀ x ∈ y.1, x.1.length = D.code.words * D.code.lines) ∧ y.2.code = D.code ∧ y.2.preparers = D.preparers) _ _ _ rfl
      run' ⟨h, rfl, by simp, rfl, nofun, rfl, rfl⟩ ?_ ?_
    · rintro k it it' ⟨d1, c1, v⟩ ⟨y1, D1⟩ t z u hk e ⟨h1, rfl, h3, h4, h5, h6, h7⟩ run
      dsimp only at h1 h3 h4 h5 h6 h7 run
      obtain ⟨⟨es, D2⟩, t2, e1, run⟩ := run_bind.1 run
      cases run
      have lv : v.val.length = old.val.length + k.val := by simpa [runsOf, h4] using congrArg List.length h3
      have b1 : here.val * (k.val + 1) ≤ 2 ^ 24 * 32 := Nat.mul_le_mul low.le (by omega)
      have b2 : here.val * k.val ≤ here.val * (k.val + 1) := Nat.mul_le_mul_left _ (by omega)
      have b3 := Nat.div_le_div_right (c := parts.val) b2
      have keeps := nextTurn_keeps D1 (p.turn.map (·.val))
      simp only [deal.Dealing.pool_loop.body, e, bind_tc_ok]
      step as ⟨i1, g1⟩
      step as ⟨i2, g2⟩
      step as ⟨i3, g3⟩
      step as ⟨i4, g4⟩
      step as ⟨i5, g5⟩
      rw [g1] at g2
      rw [g2] at g3
      rw [g4] at g5
      step as ⟨n, gn⟩
      have gn : n.val = here.val * (k.val + 1) / parts.val - here.val * k.val / parts.val := by omega
      step with next_turn_spec h1 p.turn (keeps.2 ▸ run_some e1) as ⟨turn, d2, g6, g7⟩
      step with run_spec w g7 c1 turn n s p.slot long late (by rw [g6, gn]; exact e1) as ⟨ev, d3, c2, g8, g9, g10, g11, g12, g13⟩
      step as ⟨v1, hv1⟩
      refine ⟨_, rfl, g10, g11, ?_, by simp [h4], ?_, g12.trans (keeps.1.trans h6), g13.trans (keeps.2.trans h7)⟩
      · dsimp only at g8 ⊢
        rw [← List.append_assoc, ← h3, hv1, ← gn, ← g8]; simp [runsOf]
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact h5 x hx
        · obtain rfl := List.mem_singleton.1 hx
          rw [← h6, ← keeps.1]; exact g9
    · rintro it it' ⟨d1, c1, v⟩ e h
      simp only [deal.Dealing.pool_loop.body, e, bind_tc_ok]
      exact spec_of_eq rfl ⟨_, rfl, h⟩
  refine spec_bind loop ?_
  rintro ⟨d1, c1, v⟩ ⟨g1, g2, g3, g4, g5, g6, g7⟩
  exact spec_of_eq rfl ⟨hh, low, g1, g2, g3, g4 ▸ most, g5, g6, g7⟩

theorem lines_follow (w : Words64) {d D} (h : IsDealing d D) (c : gates.Builder) (s : Usize) (long : Bool) (pools : Slice deal.Pool)
    (late : Late) (hp : pools.val.length < lanes) {a b} (run : D.lines s.val long (pools.val.map .of) late (.of c) = some (a, b)) :
    deal.Dealing.lines d c s long pools late ⦃ l d' c' => Lines.of l = a.1 ∧ IsDealing d' a.2 ∧ IsBuilder c' b ⦄ := by
  obtain ⟨⟨rs, spans, groups, D'⟩, t, e, run⟩ := run_bind.1 run
  cases run
  have m := max64 w
  obtain ⟨-, s2, -, s4, -⟩ := sizes h.2.1
  simp only [lanes] at hp
  have first : deal.Dealing.lines_loop0 ⟨0#usize, pools.len⟩ d c s long pools late (.new _) (.new _) 0#usize ⦃ d' c' v sp g =>
      IsDealing d' D' ∧ Builder.of c' = b ∧ runsOf v.val = rs ∧ pairs sp.val = spans ∧ g.val = groups ∧ D'.code = D.code ∧
      rs.length ≤ 32 * pools.val.length ∧ ∀ x ∈ rs, x.1.length = D.code.words * D.code.lines ⦄ := by
    unfold deal.Dealing.lines_loop0
    refine list_follows _ _ _ (fun k x y t => IsDealing x.1 y.2.2.2 ∧ Builder.of x.2.1 = t ∧ runsOf x.2.2.1.val = y.1 ∧
      pairs x.2.2.2.1.val = y.2.1 ∧ x.2.2.2.2.val = y.2.2.1 ∧ y.2.2.2.code = D.code ∧ y.1.length ≤ 32 * k ∧
      (∀ x ∈ y.1, x.1.length = D.code.words * D.code.lines) ∧ y.2.1.length = k) _ _ _ _ (by simp) e
      ⟨h, rfl, rfl, rfl, rfl, rfl, by simp, nofun, rfl⟩ ?_ ?_
    · rintro i it it' ⟨d1, c1, v, sp, g⟩ ⟨y1, y2, y3, D1⟩ t z u - hi e ⟨h1, rfl, h3, h4, h5, h6, h7, h8, h9⟩ _ run
      dsimp only at h1 h3 h4 h5 h6 h7 h8 h9 run
      subst h3 h4 h5
      have hi : i.val < pools.val.length := by simpa using hi
      obtain ⟨⟨more, D2⟩, t2, e1, run⟩ := run_bind.1 run
      obtain ⟨_, t3, e2, run⟩ := run_bind.1 run
      obtain ⟨small, e2⟩ := run_need.1 e2
      cases e2; cases run
      have lv : v.val.length ≤ 32 * i.val := by simpa [runsOf] using h7
      have ls : sp.val.length = i.val := by simpa [pairs] using h9
      simp only [deal.Dealing.lines_loop0.body, e, bind_tc_ok]
      step as ⟨p, hp'⟩
      step with pool_spec w h1 c1 s long late p v (by omega) (by simpa [hp'] using e1) as ⟨here, d2, c2, v1, g1, g2, g3, g4, g5, g6, g7, g8, _⟩
      simp only [lanes] at small g2
      step as ⟨sp1, hsp⟩
      step as ⟨g', hg⟩
      rw [h6] at g1 g7
      have here' : upto ((pools.val.map Pool.of)[i.val - (0#usize : Usize).val]'‹_›).lines D.code.lines = here.val := by
        simp [g1, hp', Pool.of]
      refine ⟨_, rfl, g3, g4, g5, ?_, ?_, g8.trans h6, ?_, ?_, by simp [h9]⟩
      · rw [here']; simp [pairs, hsp]
      · rw [here']; exact hg
      · rw [List.length_append]; omega
      · intro x hx
        exact (List.mem_append.1 hx).elim (h8 x) (g7 x)
    · rintro it it' ⟨d1, c1, v, sp, g⟩ e ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩
      simp only [deal.Dealing.lines_loop0.body, e, bind_tc_ok]
      exact spec_of_eq rfl ⟨_, rfl, h1, h2, h3, h4, h5, h6, by simpa using h7, h8⟩
  unfold deal.Dealing.lines
  step with first as ⟨d1, c1, v, sp, g, h1, h2, h3, h4, h5, h6, h7, h8⟩
  step with lines_spec h1.is as ⟨each, he⟩
  step with words_spec h1.1 h1.2.1 as ⟨n, hn⟩
  rw [h6] at he hn
  subst h3
  have lv : v.val.length ≤ 2 ^ 30 := by simp only [runsOf, List.length_map] at h7; omega
  have second : deal.Dealing.lines_loop1 ⟨0#usize, n⟩ v each (.new _) ⦃ ws => ws.val.map (triples ·.val) =
      (List.range n.val).map fun i => (List.range (each.val * (runsOf v.val).length)).map fun k =>
      ((runsOf v.val)[k % (runsOf v.val).length]!.1[i * each.val + k / (runsOf v.val).length]!, 0,
        (runsOf v.val)[k % (runsOf v.val).length]!.2) ⦄ := by
    unfold deal.Dealing.lines_loop1
    refine index_loop _ (fun j x => x.val.map (triples ·.val) =
      (List.range j).map fun i => (List.range (each.val * (runsOf v.val).length)).map fun k =>
      ((runsOf v.val)[k % (runsOf v.val).length]!.1[i * each.val + k / (runsOf v.val).length]!, 0,
        (runsOf v.val)[k % (runsOf v.val).length]!.2)) _ _ _ _ (by simp) rfl ?_ ?_
    · intro i it it' o hi e g1
      have ho : o.val.length = i.val := by simpa using congrArg List.length g1
      simp only [deal.Dealing.lines_loop1.body, e, bind_tc_ok]
      step with word_of_spec w (alloc.vec.Vec.deref v) each i hi ⟨by omega, by omega, by simpa using lv⟩
        (by rw [deref_val, hn, he]; exact h8) as ⟨x, hx⟩
      step as ⟨o1, ho1⟩
      refine ⟨_, rfl, ?_⟩
      rw [deref_val] at hx
      rw [List.range_succ, List.map_append, ← g1, ho1, List.map_append, List.map_singleton, List.map_singleton, hx]
    · intro it it' o e g1
      simp only [deal.Dealing.lines_loop1.body, e, bind_tc_ok]
      exact spec_of_eq rfl ⟨_, rfl, g1⟩
  step with second as ⟨ws, hws⟩
  refine ⟨?_, h1, h2⟩
  rw [he, hn] at hws
  simp only [Lines.of, h4, h5, he]
  congr 1

omit X in
/-- **The code follows the steps that build.** -/
theorem _root_.Refine.Yedoma.Proof.dealBuilds : DealBuilds := fun w _ _ _ h c =>
  ⟨fun s long pools late hp _ _ run => lines_follow w h c s long pools late hp run, open_follows h c, words_follows h.is c⟩

end Refine.Yedoma.Deal
