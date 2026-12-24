import Refine.MoulinMajorityFull.Proof.PackedRunCoinSlots
open Common Refine.MoulinMajorityFull.Packed Moulin MoulinMajority MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ Classical
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V : Dealt} {vq : ℕ → Fq} {cov : ℕ → Fp} {γ : ℕ → Broadcast G}
  {mw ms : Prog} {c : packed.program.Packed} {b p : ℕ → ℕ → Fp} {lt : ℕ → Fp} {hot : ℕ → ℕ → Fp}

def boundsOf (t : MoulinMajority.Task G) (γ : ℕ → Broadcast G) (g s c : ℕ) : Fp := (got t γ s (2 * g + c)).1
def pickOf (t : MoulinMajority.Task G) (γ : ℕ → Broadcast G) (τ : ℕ) : Option ℕ := firstOf (boundsOf t γ (τ / t.slots) (τ % t.slots))
def coinVal (t : MoulinMajority.Task G) (V : Dealt) (γ : ℕ → Broadcast G) (τ j : ℕ) : Fp :=
  MoulinMajority.read V (got t γ (τ % t.slots) (2 * attemptGroups t + (121 * (2 * (τ / t.slots) + (pickOf t γ τ).getD 0) + j))).2
structure Picked (t : MoulinMajority.Task G) (V : Dealt) (γ : ℕ → Broadcast G) (c : program.Program) (ms : Prog) (n : ℕ) (c' : program.Program) (m : Prog)
    (good : List (Usize × program.Wires)) : Prop where
  added : Circ.Added (ptsS t V) c ms c' m (121 * n)
  same : m.wait = ms.wait ∧ m.kept = ms.kept
  attempts : good.map (·.1.val) = (List.range n).filter fun τ => τ < t.attempts ∧ (pickOf t γ τ).isSome
  coin : ∀ e ∈ good, IsW c' e.2 (wv e.2) ∧ ∃ f, m.Has (wv e.2) 121 f ∧
    (ms.follows = false → ∀ ys, ∀ j < 121, f ys j = coinVal t V γ e.1.val j)
theorem firstOf_lt {y : ℕ → Fp} {c : ℕ} (h : firstOf y = some c) : c < 2 := by
  unfold firstOf at h
  split at h
  · exact List.mem_range.1 (List.mem_of_find?_eq_some h)
  · cases h

theorem good_game (ht : Packed.Ok t) (hf : Follows t V 11 (coinsLast (attemptGroups t) b p lt hot)) :
    (Packed.Test t γ 11 ↔ ∀ g < attemptGroups t, ∀ s < t.slots, Bits (boundsOf t γ g s)) ∧ (Packed.Test t γ 11 → ∀ τ < t.attempts,
      (coinOf t γ τ).isSome = (pickOf t γ τ).isSome ∧ ((pickOf t γ τ).isSome → ∀ j < 121,
        MoulinMajority.read V ((coinOf t γ τ).getD 0 j) = coinVal t V γ τ j)) := by
  have e := ends_last ht hf γ
  have one (s) : (ends t γ s).isSome ↔ ∀ g < attemptGroups t, Bits (boundsOf t γ g s) := by
    rw [← Option.isSome_map (f := coinMap' (readAt V)), e]
    split
    · next h => exact iff_of_true rfl fun g hg c hc => h _ (by omega)
    · next h =>
      refine iff_of_false (by simp) fun a => h fun k hk => ?_
      have := a (k / 2) (by omega) (k % 2) (by omega)
      rwa [boundsOf, Nat.div_add_mod] at this
  refine ⟨test_eleven.trans ⟨fun h g hg s hs => (one s).1 (h s hs) g hg, fun h s hs => (one s).2 fun g hg => h g hg s hs⟩, fun h τ hτ => ?_⟩
  have k2 := ht.facts.k2
  have hs : τ % t.slots < t.slots := Nat.mod_lt _ (by omega)
  have hg : τ / t.slots < attemptGroups t := Nat.div_lt_of_lt_mul (hτ.trans_le ht.facts.T_k.1)
  have bits := (one _).1 (test_eleven.1 h _ hs)
  have a := e (τ % t.slots)
  rw [if_pos fun k hk => by
    have := bits (k / 2) (by omega) (k % 2) (by omega)
    rwa [boundsOf, Nat.div_add_mod] at this] at a
  have v : coinMap' (readAt V) (coinOf t γ) τ = (pickOf t γ τ).map fun c => below 121 fun j =>
      MoulinMajority.read V (got t γ (τ % t.slots) (2 * attemptGroups t + (121 * (2 * (τ / t.slots) + c) + j))).2 := by
    obtain ⟨x, hx, a⟩ := Option.map_eq_some_iff.1 a
    have := congrFun a (τ / t.slots)
    rw [coinMap', coinOf, if_pos hτ, hx, Option.bind_some]
    refine this.trans ?_
    rw [coinsOf, if_pos hg, pickOf, firstOf, if_pos (bits _ hg)]
    simp only [boundsOf, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.find?_cons, List.find?_nil, add_zero]
    by_cases c0 : (got t γ (τ % t.slots) (2 * (τ / t.slots))).1 = 1 <;> by_cases c1 : (got t γ (τ % t.slots) (2 * (τ / t.slots) + 1)).1 = 1 <;>
      simp [c0, c1]
  rw [coinMap'] at v
  refine ⟨by simpa using congrArg Option.isSome v, fun hp j hj => ?_⟩
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hp
  rw [hq] at v
  obtain ⟨x, hx, a⟩ := Option.map_eq_some_iff.1 v
  rw [hx, coinVal, hq]
  exact (congrFun a j).trans (by simp [below, hj])

theorem block_lt' {k j s n : ℕ} (hj : j < n) (hs : s < k) : k * j + s < k * n := by nlinarith
theorem slot_wires {q : program.Program} {m : Prog} (h : Prog.Is q m) {out : program.Wires} {f} (k s len : Usize) (hs : s.val < k.val)
    (hk : k.val ≤ 64) (hl : len.val = 121) (pl : (wv out).listed = 0) (has : m.Has (wv out) (k.val * 121) f) :
    packed.prepare.good_coins_loop0_loop0_loop0 ⟨0#usize, len⟩ q k s out (alloc.vec.Vec.new program.Wire) ⦃ v =>
      v.val.map (·.val) = (List.range 121).map fun j => (wv out).get m.lists (k.val * j + s.val) ⦄ := by
  unfold packed.prepare.good_coins_loop0_loop0_loop0
  refine Fips.range_loop _ 121 (fun n (v : alloc.vec.Vec U32) => v.val.map (·.val) = (List.range n).map fun j =>
    (wv out).get m.lists (k.val * j + s.val)) _ _ _ hl (by simp) (by simp) ?_ ?_
  · intro j it it' v hj en hI
    have len : v.val.length = j.val := by simpa using congrArg List.length hI
    have lt : k.val * j.val + s.val < k.val * 121 := block_lt' hj hs
    have : k.val * j.val ≤ 64 * 121 := Nat.mul_le_mul hk hj.le
    unfold packed.prepare.good_coins_loop0_loop0_loop0.body
    simp only [en, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step with at_spec h (isW_plain q rfl pl) has.made i1 (by rw [has.len]; omega) as ⟨w, hw⟩
    step as ⟨v', e⟩
    exact ⟨_, rfl, by rw [e, List.map_append, hI, List.range_succ, List.map_append]; simp [hw, hi1, hi]⟩
  · intro it v en hI
    unfold packed.prepare.good_coins_loop0_loop0_loop0.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hI⟩

theorem good_coins_spec (ht : Packed.Ok t) (h : Packed.Is c t seat keeps V vq cov γ 12 mw ms) (hl : mw.count = mw.landed)
    (hf : Follows t V 11 (coinsLast (attemptGroups t) b p lt hot)) {l : List ℕ} (hs : l.sum = placesTo t 11)
    (he : lensOf c.wide = l ++ List.replicate (attemptGroups t) 2 ++ List.replicate (2 * attemptGroups t) 121) (cs : Slice circuit.Coin)
    (hb : cs.val.length = attemptGroups t ∧ ∀ g (hg : g < cs.val.length), cs.val[g].bounds.val = placesTo t 11 + 2 * g) (tied : Slice Usize)
    (ho : tied.val.length = 2 * attemptGroups t ∧ ∀ k (hk : k < tied.val.length), ∃ e ∈ c.named.val,
      e.1.val = placesTo t 11 + (2 * attemptGroups t + 121 * k) ∧ e.2.1.kind = .Tie ∧ e.2.1.covers.val.length = 121 ∧
      outNumber e.2.2 = some tied.val[k].val) (tries : Usize) (htr : tries.val = t.attempts) (fit : ms.Fits (2 ^ 20)) :
    packed.prepare.good_coins c cs tied tries ⦃ z => z.2 = { c with summed := z.2.summed } ∧ ∃ ms',
      Circ.Added (ptsS t V) c.summed ms z.2.summed ms' (2 ^ 20) ∧ (ms'.wait = ms.wait ∧ ms'.kept = ms.kept) ∧
      if Packed.Test t γ 11 then ∃ good, z.1 = .Ok good ∧ GoodAt t V γ z.2.summed ms' good.val else z.1 = .Err (.Failed .SquareOrBit) ⦄ := by
  have T := ht.facts.T_le
  have k2 := ht.facts.k2
  have k63 := ht.facts.k63
  have hk : c.layout.k.val = t.slots := h.layout.k
  unfold packed.prepare.good_coins packed.prepare.good_coins_loop0
  refine spec_bind (Fips.range_loop _ (attemptGroups t) (fun g (z : program.Program × alloc.vec.Vec (Usize × program.Wires) × core.result.Result Unit End) =>
      (∃ m, Picked t V γ c.summed ms (t.slots * g) z.1 m z.2.1.val) ∧
      z.2.2 = if ∀ e < g, ∀ s < t.slots, Bits (boundsOf t γ e s) then .Ok () else .Err (.Failed .SquareOrBit))
    (fun z => (∃ m, Picked t V γ c.summed ms (t.slots * attemptGroups t) z.1 m z.2.1.val) ∧
      z.2.2 = if ∀ e < attemptGroups t, ∀ s < t.slots, Bits (boundsOf t γ e s) then .Ok () else .Err (.Failed .SquareOrBit)) _ _ (by simpa using hb.1) (by simp)
    ⟨⟨ms,   .refl h.summed.1 h.summed.2.1 _, ⟨rfl, rfl⟩, by simp, by simp⟩, by simp⟩ ?_ ?_) ?_
  · rintro g it it' ⟨p1, gd, ft⟩ hg en ⟨⟨m1, hP⟩, e2⟩
    dsimp only at hP e2
    have kg : t.slots * g.val ≤ 63 * 16 := Nat.mul_le_mul k63 (by omega)
    unfold packed.prepare.good_coins_loop0.body packed.prepare.good_coins_loop0_loop0 circuit.Coin.revealed_at
    simp only [en, bind_tc_ok]
    have hg' : g.val < cs.val.length := by omega
    step as ⟨x, hx⟩
    refine spec_bind (show packed.program.Packed.clear_at { c with summed := p1 } x.bounds ⦃ _ ⦄ from
      clear_bounds ht h hl hf hs he hg x.bounds (hx ▸ hb.2 _ hg')) fun s5 h5 => ?_
    refine spec_bind (slot_firsts_spec s5 c.layout.k (by omega) (y := boundsOf t γ g.val) (by rw [hk]; exact h5)) ?_
    rintro ⟨fs, fd⟩ ⟨f1, f2⟩
    dsimp only at f1 f2
    rw [hk] at f1 f2
    have flt : ∃ ft', (do let b1 ← core.result.Result.is_err fd; if b1 then ok fd else ok ft) = ok ft' ∧
        ft' = if ∀ e < g.val + 1, ∀ s < t.slots, Bits (boundsOf t γ e s) then .Ok () else .Err (.Failed .SquareOrBit) := by
      rw [f2, e2]
      simp only [Nat.forall_lt_succ_right]
      by_cases q : ∀ s < t.slots, Bits (boundsOf t γ g.val s)
      · exact ⟨_, by rw [if_pos q]; simp [core.result.Result.is_err], if_congr (and_iff_left q).symm rfl rfl⟩
      · exact ⟨_, by rw [if_neg q]; simp [core.result.Result.is_err], (if_neg fun a => q a.2).symm⟩
    obtain ⟨ft', e3, e4⟩ := flt
    simp only [Std.uncurry]
    rw [← LawfulMonad.bind_assoc, e3, bind_tc_ok]
    refine spec_bind (Fips.range_loop _ t.slots (fun s (z : program.Program × alloc.vec.Vec (Usize × program.Wires)) =>
      ∃ m, Picked t V γ c.summed ms (t.slots * g.val + s) z.1 m z.2.val) (fun z => ∃ m, Picked t V γ c.summed ms (t.slots * (g.val + 1)) z.1 m z.2.val)
      _ _ hk (by simp) ⟨m1, hP⟩ ?_ ?_) fun z hz => (spec_ok _).2 ⟨_, rfl, hz, e4⟩
    · rintro s it it' ⟨p2, g2⟩ hs en ⟨m2, hP⟩
      dsimp only at hP
      unfold packed.prepare.good_coins_loop0_loop0.body dist.CANDIDATES
      simp only [en, bind_tc_ok]
      have fl : fs.val.length = t.slots := by simpa using congrArg List.length f1
      step as ⟨o, ho1⟩
      step as ⟨i13, h13⟩
      step as ⟨i14, h14⟩
      have d1 : (t.slots * g.val + s.val) / t.slots = g.val := by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hs, add_zero]
      have d2 : (t.slots * g.val + s.val) % t.slots = s.val := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
      have pk : o.map (·.val) = pickOf t γ (t.slots * g.val + s.val) := by
        have := congrArg (·[s.val]?) f1
        simp only [List.getElem?_map, List.getElem?_eq_getElem (fl ▸ hs), List.getElem?_range hs, Option.map_some, Option.some.injEq] at this
        rw [pickOf, d1, d2, ho1, this]
      have v14 : i14.val = t.slots * g.val + s.val := by rw [h14, h13, hk]
      have skip (q : ¬ (t.slots * g.val + s.val < t.attempts ∧ (pickOf t γ (t.slots * g.val + s.val)).isSome)) :
          Picked t V γ c.summed ms (t.slots * g.val + (s.val + 1)) p2 m2 g2.val :=
        ⟨hP.added.mono (by omega), hP.same, by rw [hP.attempts, ← add_assoc, List.range_succ, List.filter_append, List.filter_cons_of_neg (by simpa using q)]; simp,
          hP.coin⟩
      cases o with
      | none => exact (spec_ok _).2 ⟨_, rfl, m2, skip fun a => by rw [← pk] at a; simp at a⟩
      | some cd =>
        dsimp only
        split
        swap
        · next q => exact (spec_ok _).2 ⟨_, rfl, m2, skip fun a => q (by scalar_tac)⟩
        next q =>
        have cd2 : cd.val < 2 := firstOf_lt pk.symm
        have t1 := ho.1
        step as ⟨i15, h15⟩
        step as ⟨i16, h16⟩
        step as ⟨i17, h17⟩
        obtain ⟨e, he, a1, a2, a3, a4⟩ := ho.2 i16.val (by omega)
        obtain ⟨o1, o2⟩ := h.outs e he _ a4
        have sh : 2 * attemptGroups t + 121 * i16.val < openedIn t 11 := by rw [shown_11]; omega
        rw [if_pos (by rw [a1, h.places.1, placesTo_succ (e := 11) (by omega)]; omega), a1, Packed.roundAt_eq (by omega) le_rfl sh, a2, a3, ← h17] at o2
        obtain ⟨⟨f0, o2⟩, o3⟩ := o2
        replace o3 := fun (a : ms.follows = false) ys y hy =>
          ((o2.val y hy).2 ys).symm.trans (((o3 (.inl (by simpa [h.summed.2.2] using a))).val y hy).2 ys)
        have o2 := o2.grows hP.added.adds.grows
        refine spec_bind (on_w_spec (c := { c with summed := p2 }) i17 (h17 ▸ o1) (by
          have := o2.len; show (outW c i17.val).len.val ≠ 0; simp only [wv] at this; rw [this]; positivity)) fun out eo => ?_
        have eo : out = outW c i17.val := eo
        rw [← eo] at o2
        step as ⟨i18, h18⟩
        step as ⟨len, hlen⟩
        have l121 : len.val = 121 := by
          have := o2.len; simp only [wv] at this
          rw [hlen, h18, this, hk, Nat.mul_div_cancel_left _ (by omega)]
        step with slot_wires hP.added.is c.layout.k s len (by omega) (by omega) l121 (eo ▸ h.plain.2 _) (hk ▸ o2) as ⟨ws, hws⟩
        step as ⟨i19, h19⟩
        step as ⟨i20, h20⟩
        rw [← deref_val] at hws
        have room := Fits.after (fit.mono (show 121 * (t.slots * g.val + s.val) + 121 ≤ 2 ^ 20 by omega)) hP.added.adds.grows
        step with list_spec hP.added.is (alloc.vec.Vec.deref ws) (by rw [hws]; simpa [PreList] using room.2) as ⟨w1, p3, is3, iw3, ex3⟩
        rw [hws] at is3 iw3
        have gl : g2.val.length ≤ t.slots * g.val + s.val := by
          have := congrArg List.length hP.attempts
          rw [List.length_map] at this
          exact this ▸ (List.length_filter_le ..).trans (by simp)
        step as ⟨g3, e3⟩
        have ad := list_adds hP.added.adds.fine ((List.range 121).map fun j => (wv out).get m2.lists (c.layout.k.val * j + s.val))
        have v20 : i20.val = t.slots * g.val + s.val := by rw [h20, h19, hk]
        refine ⟨_, rfl, _, (hP.added.trans ⟨is3, ex3, ad⟩).mono (by simp; omega), hP.same, ?_, fun z hz => ?_⟩
        · rw [e3, List.map_append, hP.attempts, ← add_assoc, List.range_succ, List.filter_append,
            List.filter_cons_of_pos (by rw [← pk]; simp; scalar_tac)]
          simp [v20]
        rw [e3] at hz
        rcases List.mem_append.1 hz with hz | hz
        · exact ⟨(hP.coin z hz).1.ext ex3, let ⟨f, a, b⟩ := (hP.coin z hz).2; ⟨f, a.grows ad.grows, b⟩⟩
        obtain rfl := List.mem_singleton.1 hz
        refine ⟨iw3.1 ▸ iw3, fun ys j => f0 ys (t.slots * j + s.val), iw3.1 ▸ list_has (by simp) fun j hj => ?_, fun a ys j hj => ?_⟩
        · rw [show ((List.range 121).map fun j => (wv out).get m2.lists (c.layout.k.val * j + s.val)).getD j 0 =
            (wv out).get m2.lists (t.slots * j + s.val) by simp [hj, hk]]
          exact o2.val _ (block_lt' hj hs)
        have lt : t.slots * j + s.val < t.slots * 121 := block_lt' hj hs
        refine (o3 a ys _ lt).trans ?_
        simp only [outsOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range lt, Option.map_some, Option.getD_some, coinVal,
          v20, d1, d2, ← pk, Nat.mul_add_mod, Nat.mod_eq_of_lt hs, Nat.mul_add_div (show t.slots > 0 by omega), Nat.div_eq_of_lt hs, add_zero,
          h16, h15, add_assoc]
    · rintro it ⟨p2, g2⟩ en hI
      unfold packed.prepare.good_coins_loop0_loop0.body
      simp only [en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hI⟩
  · rintro it ⟨p1, gd, ft⟩ en hI
    unfold packed.prepare.good_coins_loop0.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hI⟩
  rintro ⟨p1, gd, ft⟩ ⟨⟨m, hP⟩, e⟩
  dsimp only at hP e ⊢
  obtain ⟨g1, g2⟩ := good_game (γ := γ) ht hf
  have kT : t.slots * attemptGroups t ≤ 63 * 16 := Nat.mul_le_mul k63 T.2
  subst e
  by_cases q : Packed.Test t γ 11
  · rw [if_pos (g1.1 q)]
    simp only [Std.uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    refine (spec_ok _).2 ⟨rfl, m, hP.added.mono (by omega), hP.same, ?_⟩
    have mem (τ) : τ ∈ gd.val.map (·.1.val) ↔ τ < t.attempts ∧ (pickOf t γ τ).isSome := by
      have := ht.facts.T_k.1
      rw [hP.attempts, List.mem_filter, List.mem_range, decide_eq_true_iff]
      exact and_iff_right_of_imp fun a => by omega
    rw [if_pos q]
    refine ⟨gd, rfl, hP.attempts ▸ List.pairwise_lt_range.filter _, fun τ => (mem τ).trans ?_, fun e he => ⟨(hP.coin e he).1, ?_⟩⟩
    · by_cases u : τ < t.attempts
      · rw [(g2 q τ u).1]; exact and_iff_right u
      · exact iff_of_false (fun a => u a.1) (by rw [coinOf, if_neg u]; simp)
    · have := (mem _).1 (List.mem_map_of_mem he)
      obtain ⟨f, a, b⟩ := (hP.coin e he).2
      exact ⟨f, a, fun fo ys j hj => (b (hP.added.adds.grows.same.1 ▸ fo) ys j hj).trans ((g2 q _ this.1).2 this.2 j hj).symm⟩
  · rw [if_neg (mt g1.2 q)]
    simp only [Std.uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
    exact (spec_ok _).2 ⟨rfl, m, hP.added.mono (by omega), hP.same, by rw [if_neg q]⟩
end Refine.MoulinMajorityFull.PackedRun
