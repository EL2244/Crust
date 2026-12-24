import Refine.MoulinHelped.Proof.Short.Values
import Refine.MoulinHelped.Proof.Sign.Choose
open Common Refine.Moulin MoulinMajority MoulinHelped
/-! # The response, the own verdict and the challenges -/
noncomputable section
namespace Refine.Helped.Short
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority moulin_helped
open Moulin.Engine (nth)
open Refine.Helped.Tags (holds_nil)
open Refine.Helped.Sign (AttemptIs Loaded chosen liveOf rel_get)
variable {G : Setup} {X : Tables} {role : Role} {b : deposit.Ready} {H0 H : Here G} {keep o : OutputShares} {p : ReadyBatch} {pub : ℕ → ℕ → Fq}
  {ts l : List ℕ} {w : Vals} {pick : ℕ → Option Pick} {s : short.Short} {early : Bool} {skew : ℕ}

/-- The place of the own verdicts among the signers. The follower has none. -/
def placeAs (role : Role) (H : Here G) : ℕ := if role = .follower then #H.l.task.signers else (H.l.task.signers.sort (· ≤ ·)).idxOf H.l.party
/-- The loop that adds the response, read as integers, to the last 1,280 values. -/
theorem lift_loop {u : alloc.vec.Vec U64} {z : alloc.vec.Vec U32} {first n : Usize} {x : ℕ → Moulin.Fp} {y : ℕ → Fq} (hn : n.val = 1280)
    (hu : Tags.Holds fpLaws u.val (first.val + 1280) x) (hz : Tags.Holds fqLaws z.val 1280 y) :
    short.Short.fourth_loop0_loop0 ⟨0#usize, n⟩ u first z ⦃ r => Tags.Holds fpLaws (show alloc.vec.Vec U64 from r).val (first.val + 1280)
      fun k => if first.val ≤ k then x k + ((y (k - first.val)).val : Moulin.Fp) else x k ⦄ := by
  unfold short.Short.fourth_loop0_loop0
  refine index_loop _ (fun i (r : alloc.vec.Vec U64) => Tags.Holds fpLaws r.val (first.val + 1280)
    fun k => if first.val ≤ k ∧ k < first.val + i then x k + ((y (k - first.val)).val : Moulin.Fp) else x k) _ _ _ _ (by simp)
    (hu.congr fun k _ => (if_neg (by simp)).symm) ?_ ?_
  · intro i it it' r hi e J
    have := J.1; have := r.property
    simp only [short.Short.fourth_loop0_loop0.body, e, bind_tc_ok, secret_deref, secret_deref_mut, Std.lift, unc]
    step as ⟨a, ea⟩
    refine spec_bind (vec_at J a (by omega)) fun f hf => spec_bind (vec_at hz i (by omega)) fun g hg => ?_
    simp only [field.Fq.value, bind_tc_ok]
    refine spec_bind (fp_reduce_spec _) fun c hc => spec_bind (fpLaws.add f c hf.1 hc.1) fun d hd => ?_
    step as ⟨a', ea'⟩
    step as ⟨_, back, _, eb⟩
    refine ⟨_, rfl, ?_⟩
    rw [eb, alloc.vec.Vec.set_val_eq]
    refine holds_set J ⟨hd.1, ?_⟩ fun j _ c => by simp only [show j < first.val + (i.val + 1) ↔ j < first.val + i.val by omega]
    rw [hd.2, hf.2, if_neg (by omega), if_pos (by omega), ea', ea, Nat.add_sub_cancel_left, ← hg.2]
    refine congrArg _ (hc.2.trans ?_)
    rw [show (fqLaws.val g).val = g.val from ZMod.val_natCast_of_lt hg.1]; simp
  · intro it it' r e J
    simp only [short.Short.fourth_loop0_loop0.body, e, bind_tc_ok, unc]
    exact (spec_ok _).2 ⟨_, rfl, J.congr fun k hk => by simp only [hn, hk, and_true]⟩
variable (hb : Signer role b H0 keep o p) (hc : ChannelIs role early skew s.ch H) (ht : H.l.task = H0.l.task) (hs : H.l.party = H0.l.party)
include hb hc ht hs
/-- Round 4 gives the shares of the response under the helpers' cover. -/
theorem fourth_spec (hl : List.Forall₂ (LiveOne role H0.l.task keep o pub p ts w pick) s.live.val l) (h32 : l.length ≤ 32) (nd : l.Nodup)
    {v : Slice U64} {y : Vals} (hv : Tags.Holds fpLaws v.val (4 * l.length) fun k => (y k).1) : short.Short.fourth s b v ⦃ r =>
      Tags.Holds fpLaws (show alloc.vec.Vec U64 from r).val (1280 * l.length) fun k => (inRow l (1280, 0) (zShare H0.l.task l (chosen pick) y o) k).1 ⦄ := by
  unfold short.Short.fourth short.Short.fourth_loop0
  have ll : s.live.len.val = l.length := by simpa using hl.length_eq
  erw [secret_new, bind_tc_ok]
  refine index_loop _ (fun i (r : alloc.vec.Vec U64) => Tags.Holds fpLaws r.val (1280 * i)
    fun k => (inRow l (1280, 0) (zShare H0.l.task l (chosen pick) y o) k).1) _ _ _ _ (by simp) (holds_nil _) ?_ ?_
  · intro i it it' a hi e J
    have hi : i.val < l.length := by omega
    have at' : l.idxOf l[i.val] = i.val := nd.idxOf_getElem _ hi
    simp only [short.Short.fourth_loop0.body, e, bind_tc_ok, unc]
    refine spec_bind (live_at hl i hi) fun x hx => ?_
    obtain ⟨c, P, -, ey, hp, small⟩ := hx.pick
    simp only [secret_deref, bind_tc_ok, Std.lift]
    refine spec_bind row_spec fun rw' er => ?_
    step as ⟨i2, e2⟩
    let f (k : ℕ) : Moulin.Fp := (inRow l (1280, 0) (zShare H0.l.task l (chosen pick) y o) k).1 -
      if 1280 * i.val ≤ k then ((Sign.zPoint c.c l[i.val] o (.ofNat _ (k - 1280 * i.val))).val : Moulin.Fp) else 0
    have row (k) (hk : k < 1280) : (inRow l (1280, 0) (zShare H0.l.task l (chosen pick) y o) (1280 * i.val + k)).1 =
        ((Sign.zPoint c.c l[i.val] o (.ofNat _ k)).val : Moulin.Fp) + ((depositOf H0.l.task l[i.val] o (1508 + k)).1 +
          (macTimes H0.l.task l[i.val] o (MacField.element y i.val) k).1) := by
      rw [inRow_p (w := (1280, 0)) hi hk, show Fin.ofNat (5 * 256) k = ⟨k, hk⟩ from Fin.ext (Nat.mod_eq_of_lt hk)]
      simp only [zShare, at', chosen_of ey, lifted, ofP, skip, nth, dif_pos hk, Pi.add_apply, Prod.fst_add, add_assoc]; rfl
    refine spec_bind (vec_from hx.guard.term.1 i2 (by omega)) fun t1 h1 => spec_bind (vec_from hx.guard.random.1 4#usize (by simp)) fun t2 h2 =>
      spec_bind (read4 hv i (by omega)) fun g hg => spec_bind (times_p hb.wide (by simpa using h2) hg) fun t3 h3 =>
      spec_bind (add_spec (x := f) a (J.congr fun k hk => by simp only [f, if_neg (not_le.2 hk), sub_zero])
        (y := fun k => (depositOf H0.l.task l[i.val] o (1508 + k)).1) (by simpa [e2, er] using h1) (deref h3)
        (fun k hk => by simp only [f, row k hk, if_pos (Nat.le_add_right ..), Nat.add_sub_cancel_left, add_sub_cancel_left]) (by omega)) fun a1 ha =>
      spec_bind hc.is_party fun u eu => ?_
    have zp (k) := hb.zPoint c.c l[i.val] k
    split
    · have r : role ≠ .follower := by simpa [eu] using ‹u = true›
      refine spec_bind (Sign.response_spec hb.toLoaded hp hx.attempt r) fun z hz => ?_
      simp only [secret_deref_mut, Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut, unc, Steer.LEN_L_eq]
      have la : (alloc.vec.Vec.len a).val = 1280 * i.val := by simpa using J.1
      refine spec_bind (weigh_spec (b := true) (L := fqLaws) hc hb.sorted.1 (ht ▸ hb.sorted.2.1) (ht ▸ hb.sorted.2.2) (v := (show alloc.vec.Vec U32 from z).slice)
        (holds_q.2 hz)) fun z1 h1 => spec_bind (lift_loop (z := ⟨z1⟩) (by simp) (la ▸ ha) h1) fun a2 h2 => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [la] at h2
      refine h2.congr fun k hk => ?_
      simp only [f]
      split
      · have hk' : k - 1280 * i.val < 5 * 256 := by omega
        rw [zp, sort_toFinset, hs, nth, dif_pos hk', show Fin.ofNat (5 * 256) (k - 1280 * i.val) = ⟨_, hk'⟩ from Fin.ext (Nat.mod_eq_of_lt hk')]
        exact sub_add_cancel ..
      · exact sub_zero _
    · have r : role = .follower := by simpa [eu] using ‹¬ u = true›
      exact (spec_ok _).2 ⟨_, rfl, Tags.Holds.congr ha fun k _ => by simp [f, zp, weightAs, r]⟩
  · intro it it' a e J
    simp only [short.Short.fourth_loop0.body, e, bind_tc_ok, unc]
    exact (spec_ok _).2 ⟨_, rfl, ll ▸ J⟩
/-- own tells the places of the own verdicts. -/
theorem own_spec (k : Usize) : short.Short.own s b k ⦃ r => r = decide (k.val % #H0.l.task.signers = placeAs role H0) ⦄ := by
  unfold short.Short.own
  obtain ⟨n0, n1, -⟩ := hb.count
  obtain ⟨s1, s2, s3⟩ := hb.sorted
  have sub : H0.l.task.signers.sort (· ≤ ·) ⊆ partyList H0.l.task := fun _ a => List.mem_append_left _ (s2 a)
  step as ⟨i, ei⟩
  refine spec_bind (position_spec _ _ (s3 ▸ placesOf_nodup sub s1)) fun j ej => (spec_ok _).2 ?_
  have : j.val = placeAs role H0 := by
    rw [ej, s3, hc.me, placeAs, ht, hs]
    split
    · rw [List.idxOf_eq_length (size_not_mem sub)]; simp [placesOf]
    · exact idxOf_places (hs ▸ ht ▸ hc.member)
  rw [← this, ← n0, show k.val % b.signers.val.length = i.val by simpa using ei.symm]
  exact decide_eq_decide.2 ⟨fun e => e ▸ rfl, UScalar.eq_of_val_eq⟩
/-- passes is the test on the own verdict. -/
theorem passes_spec {n : ℕ} {v : Slice U32} {y full : Vals} (hv : Tags.Holds fqLaws v.val (8 * #H0.l.task.signers * n) fun k => (y k).2)
    (hf : Tags.Holds fqLaws (alloc.vec.Vec.val s.last.2) (8 * #H0.l.task.signers * n) fun k => (full k).2) :
    short.Short.passes s b v ⦃ r => r = decide (Passes H0.l.task (placeAs role H0) n y full) ⦄ := by
  unfold short.Short.passes short.Short.passes_loop
  have lv : v.len.val = 8 * #H0.l.task.signers * n := by simpa using hv.1
  refine index_loop _ (fun i (r : short.Short × Bool) => r.1 = s ∧
    (r.2 = true ↔ ∀ k < i, k % #H0.l.task.signers = placeAs role H0 → (y k).2 + (full k).2 = 0)) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨s', z⟩ hi e ⟨rfl, J⟩
    simp only [short.Short.passes_loop.body, e, bind_tc_ok, unc]
    refine spec_bind (own_spec hb hc ht hs i) fun u eu => spec_bind (Pₘ := fun r : short.Short × Bool => r.1 = s' ∧
      (r.2 = true ↔ (i.val % #H0.l.task.signers = placeAs role H0 → (y i.val).2 + (full i.val).2 = 0))) ?_ ?_
    · split
      · have : i.val % #H0.l.task.signers = placeAs role H0 := by simpa [eu] using ‹u = true›
        refine spec_bind (slice_at hv i (by omega)) fun f hf1 => ?_
        simp only [secret_deref, bind_tc_ok]
        refine spec_bind (vec_at hf i (by omega)) fun g hg => spec_bind (fqLaws.add f g hf1.1 hg.1) fun d hd =>
          spec_bind (fqLaws.eq d field.Fq.ZERO) fun c ec => (spec_ok _).2 ⟨rfl, ec.trans ?_⟩
        rw [← hf1.2, ← hg.2, ← hd.2, ← zero_q.2]
        exact ⟨fun e _ => e ▸ rfl, fun e => fqLaws.inj hd.1 zero_q.1 (e this)⟩
      · exact (spec_ok _).2 ⟨rfl, by simpa [eu] using fun a => absurd (by simpa [eu] using a) ‹¬ u = true›⟩
    · rintro ⟨_, c⟩ ⟨rfl, ec⟩
      refine (spec_ok _).2 ⟨_, rfl, rfl, ?_⟩
      rw [Bool.and_eq_true, J, ec, Nat.forall_lt_succ_right]
  · rintro it it' ⟨_, z⟩ e ⟨rfl, J⟩
    simp only [short.Short.passes_loop.body, e, bind_tc_ok, unc]
    refine (spec_ok _).2 ⟨_, rfl, Bool.eq_iff_iff.2 (J.trans ?_)⟩
    simp [Passes, Own, lv]
omit hc ht hs in
/-- pick keeps the attempts that get a challenge. -/
theorem pick_spec (hw : WaitingIs role H0.l.task keep o pub (Sign.imageIn p ts) s.waiting.val ts) (h0 : s.live.val = []) (hn : nats s.numbers.val = ts) (nd : ts.Nodup)
    (low : ∀ τ ∈ ts, τ < 32) (h32 : ts.length ≤ 32) {v : Slice U32} (hv : Tags.Holds fqLaws v.val (1536 * ts.length) fun k => (w k).2) :
    short.Short.pick (X := X.ext) s b v ⦃ r => let pick := Sign.pickAt X H0.l.task.row p.A (bytes s.mu.val) (digits p ts w)
      (∃ x y, r = { s with waiting := x, live := y }) ∧ List.Forall₂ (LiveOne role H0.l.task keep o pub p ts w pick) r.live.val (liveOf ts pick) ∧
      ∀ a ∈ r.waiting.val, a = none ⦄ := by
  unfold short.Short.pick short.Short.pick_loop
  have ll : s.waiting.len.val = ts.length := by simpa using hw.length_eq
  have ln : s.numbers.val.length = ts.length := by simpa [nats] using congrArg List.length hn
  let pick := Sign.pickAt X H0.l.task.row p.A (bytes s.mu.val) (digits p ts w)
  refine spec_bind (index_loop (post := fun r : alloc.vec.Vec (Option (sign.Attempt × deposit.Guard)) × alloc.vec.Vec short.Live =>
      List.Forall₂ (LiveOne role H0.l.task keep o pub p ts w pick) r.2.val (liveOf ts pick) ∧ ∀ a ∈ r.1.val, a = none) _
    (fun i (r : alloc.vec.Vec (Option (sign.Attempt × deposit.Guard)) × alloc.vec.Vec short.Live) => r.1.val.length = ts.length ∧
      ((∀ j, i ≤ j → r.1.val[j]? = s.waiting.val[j]?) ∧ ∀ j < i, r.1.val[j]? = some none) ∧ r.2.val.length ≤ i ∧
      List.Forall₂ (LiveOne role H0.l.task keep o pub p ts w pick) r.2.val (liveOf (ts.take i) pick)) _ _ _ (by simp)
      ⟨hw.length_eq, ⟨fun _ _ => rfl, by simp⟩, by simp [h0], by rw [h0]; exact .nil⟩ ?_ ?_) fun r hr => (spec_ok _).2 ⟨⟨_, _, rfl⟩, hr⟩
  · rintro i it it' ⟨x, y⟩ hi e ⟨J1, ⟨J2, J5⟩, J3, J4⟩
    have hi : i.val < ts.length := by omega
    obtain ⟨hi', a, g, ex, ha, hg⟩ := rel_get hw hi
    have at' : ts.idxOf ts[i.val] = i.val := nd.idxOf_getElem _ hi
    have dg : digits p ts w ts[i.val] = some (enc' 14 fun k => (w (1536 * i.val + k)).2 + Sign.imageIn p ts ts[i.val] k) := by
      rw [digits, List.idxOf?_eq_some_iff.2 ⟨hi, rfl, fun j hj c => by have := nd.getElem_inj_iff.1 c; omega⟩]; rfl
    have nx : liveOf (ts.take (i.val + 1)) pick = liveOf (ts.take i.val) pick ++ if pick ts[i.val] = none then [] else [ts[i.val]] := by
      rw [liveOf, List.take_succ_eq_append_getElem hi, List.filter_append]; cases h : pick ts[i.val] <;> simp [liveOf, chosen, h]
    have rest (z) (j) (hj : i.val + 1 ≤ j) : (x.val.set i.val z)[j]? = s.waiting.val[j]? := by rw [List.getElem?_set_ne (by omega), J2 j (by omega)]
    have gone (j) (hj : j < i.val + 1) : (x.val.set i.val none)[j]? = some none := by
      by_cases u : j = i.val
      · rw [u, List.getElem?_set_self (J1 ▸ hi)]
      · rw [List.getElem?_set_ne (Ne.symm u)]; exact J5 j (by omega)
    simp only [short.Short.pick_loop.body, e, bind_tc_ok, unc]
    step as ⟨c, back, ec, eb⟩
    have : c = some (a, g) := by
      have := J2 i.val le_rfl
      rw [List.getElem?_eq_getElem (J1 ▸ hi), List.getElem?_eq_getElem hi', ex] at this
      exact ec.trans (Option.some.inj this)
    subst this
    simp only [core.option.Option.take, Steer.LEN_K_eq, bind_tc_ok]
    step as ⟨i2, e2⟩; step as ⟨i3, e3⟩; step as ⟨i5, e5⟩
    have := hv.1
    step as ⟨u, eu⟩
    have hu : Tags.Holds fqLaws u.val 1536 fun k => (w (1536 * i.val + k)).2 := by
      rw [eu]; simpa [e2] using holds_slice hv (a := i2.val) (b := i5.val) (k := 1536) (by simp at *; omega) (by simp at *; omega)
    refine spec_bind (Sign.challenge_spec (X := X.ext) hb.toLoaded s.mu ha (holds_q.1 hu)) fun q hq => ?_
    have pk : pick ts[i.val] = Steer.steerOf H0.l.task.row X.core.H p.A (bytes s.mu.val)
        (enc' 14 fun k => (w (1536 * i.val + k)).2 + Sign.imageIn p ts ts[i.val] k) := by
      simp only [pick, Sign.pickAt, if_pos (low _ (List.getElem_mem hi)), dg, Option.elim]
    replace hq : Option.Rel _ q (pick ts[i.val]) := pk ▸ hq
    generalize ez : pick ts[i.val] = z at hq nx
    cases hq with
    | none => exact (spec_ok _).2 ⟨_, rfl, by simp [eb, J1], by simpa [eb] using rest _, by simpa [eb] using gone, Nat.le_succ_of_le J3, by simpa [nx] using J4⟩
    | @some q z hq =>
      step as ⟨num, en⟩
      have en : num.val = ts[i.val] := by
        have := congrArg (·[i.val]?) hn
        rw [nats_at (ln ▸ hi), List.getElem?_eq_getElem hi] at this
        rw [en]; exact Option.some.inj this
      refine spec_bind (Tags.to_vec_spec fqLaws.clone u) fun u' eu' => ?_
      step as ⟨y', ey'⟩
      refine ⟨_, rfl, by simp [eb, J1], by simpa [eb] using rest _, by simpa [eb] using gone, by simp [ey']; omega, ?_⟩
      rw [ey', nx, if_neg nofun]
      exact List.rel_append J4 (.cons ⟨ha, hg, ⟨z, _, dg, ez, hq, Sign.steer_small (X := X.ext) (pk ▸ ez)⟩, by rw [eu', at']; exact hu, en⟩ .nil)
  · rintro it it' ⟨x, y⟩ e ⟨J1, ⟨-, J5⟩, -, J⟩
    simp only [short.Short.pick_loop.body, e, bind_tc_ok, unc]
    refine (spec_ok _).2 ⟨_, rfl, by simpa [ll] using J, fun a m => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem m
    have := J5 j (by rw [ll, ← J1]; exact hj)
    rwa [List.getElem?_eq_getElem hj, Option.some.injEq] at this
end Refine.Helped.Short
