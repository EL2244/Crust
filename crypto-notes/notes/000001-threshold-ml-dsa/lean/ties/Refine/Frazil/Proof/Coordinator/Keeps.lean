import Refine.Frazil.Proof.Coordinator.Commits
import Refine.Frazil.Proof.Commit.Add
/-! # What the coordinator keeps of a batch -/
noncomputable section
namespace Refine.Frazil.Desk.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine.Proof Refine.Frazil.Proof Classical
open Refine.SeedEngine hiding sixFrom sixBytes unpackP IsSix
open frazil.profile (Profile)
open frazil.items (Order)
open frazil.key (Group)
open frazil.coordinator (Coordinator Schedule)
open seed_engine (Abort)
open seed_engine.relay (Relay)
open Common (Bytes Vec)
open Refine.SeedEngine.Large (P unpackP sixFrom sixBytes IsSix)
attribute [-step] Proof.late_spec Proof.signs_spec Proof.all_spec Proof.folds_spec Proof.small_spec Proof.slot_spec
attribute [-step] Proof.held_spec Proof.primes_spec Proof.modulus_spec Proof.lanes_spec Proof.stored_lanes_spec Proof.bundles_spec
attribute [-step] Proof.first_cell_spec Proof.arc_spec Proof.piece_spec Proof.panel_spec Proof.garblers_spec Proof.row_panel_spec
attribute [-step] Proof.in_slot_spec Proof.order_fits_spec Proof.sent_bytes_spec Proof.lane_weight_spec Proof.term_bytes_spec Proof.body_bytes_spec
attribute [local step] Proof.all_served Proof.folds_served Proof.small_served Proof.slot_served Proof.held_served Proof.primes_served
attribute [local step] Proof.modulus_served Proof.lanes_served Proof.bundles_served Proof.first_cell_served Proof.arc_served Proof.piece_served
attribute [local step] Proof.in_slot_served Proof.order_fits_served Proof.sent_bytes_on Proof.lane_weight_on Proof.term_bytes_on Proof.body_bytes_on
variable [X : Ext]

omit X in
theorem digits_lt (w : Moulin.Digits) (i) : (w i).val < 2 ^ 14 := ZMod.val_lt (w i)
omit X in
theorem pack_len (w : ℕ) (l : List ℕ) : (pack w l).length = (l.length * w + 7) / 8 := by simp [pack]
omit X in
theorem keep_loop_spec (w : alloc.vec.Vec U16) (hw : w.val.length < 2 ^ 32) :
    coordinator.keep_loop { start := 0#usize, «end» := w.len } w (alloc.vec.Vec.with_capacity U32 w.len) ⦃ r => nats r.val = nats w.val ⦄ := by
  unfold coordinator.keep_loop
  refine spec_mono (index_loop _ (fun k (v : alloc.vec.Vec U32) => nats v.val = (nats w.val).take k) (fun v => nats v.val = nats w.val)
    0#usize w.len _ (by simp) (by simp [nats]) ?_ ?_) fun _ h => h
  · rintro i it it' v hi e h1
    simp only [coordinator.keep_loop.body, e, bind_tc_ok]
    have hi' : i.val < w.val.length := by scalar_tac
    have vl : v.val.length = i.val := by have := congrArg List.length h1; simp [nats] at this; omega
    step as ⟨u, hu⟩
    step as ⟨c, hc⟩
    step as ⟨v', hv'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hv', nats, List.map_append, ← nats, h1, List.take_succ, List.getElem?_eq_getElem (by simp [nats]; omega)]
    simp [nats, hc, hu]
  · rintro it it' v e h1
    simp only [coordinator.keep_loop.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [h1, List.take_of_length_le (by simp [nats])]
theorem keep_spec {aes} (hX : Real X aes) (g : Group) (hg : GroupOn Served g) (x : view.Name) (τ : Usize) (hx : x.index.val < 2 ^ 32)
    (hτ : τ.val < 2 ^ 32) (sums tables : Messages) (hs : sums.val.length = g.profile.n.val) (out : alloc.vec.Vec U8)
    (ho : out.val.length < 2 ^ 50) :
    coordinator.keep g (x, τ) (sums, tables) out ⦃ r out' => Matches (fun k h => IsHeld k h ∧ TablesFit g.profile h) r
        (keptFrom g (ident x) τ.val (owned sums.val) (owned tables.val)) ∧
      (∀ h, keptFrom g (ident x) τ.val (owned sums.val) (owned tables.val) = .ok h → bytes out'.val = bytes out.val ++ shownBytes h.w) ∧
      out'.val.length < out.val.length + 2 ^ 12 ⦄ := by
  have W := hX.words
  unfold coordinator.keep
  step with commit_add_spec W g x.index sums hg hx hs as ⟨r, hr⟩
  rcases ha : addParts g x.index.val (owned sums.val) with er' | ⟨E, D⟩
  · rcases r with ⟨e, w⟩ | er <;> simp only [ha, Matches] at hr
    subst hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      bind_tc_ok, spec_ok, keptFrom, ident, ha]
    exact ⟨rfl, fun h e => by simp [Bind.bind, Except.bind] at e, by omega⟩
  · rcases r with ⟨e, w⟩ | er <;> simp only [ha, Matches] at hr
    obtain ⟨he, hw⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step with left_spec W hg.row τ x.index hτ hx tables as ⟨r1, hr1⟩
    have kf : keptFrom g (ident x) τ.val (owned sums.val) (owned tables.val) =
        ((if Three g.profile then (pure none : Except Abort (Option Garbled)) else some <$> keepParts g.profile τ.val x.index.val (owned tables.val)).map
          fun L => ({ e := E, w := D, d := attemptDigest (ident x) (shownBytes D), tables := L } : Held)) := by
      simp only [keptFrom, ident, ha]
      split <;> rcases keepParts g.profile τ.val x.index.val (owned tables.val) <;> rfl
    rw [kf]
    rcases hk : (if Three g.profile then (pure none : Except Abort (Option Garbled)) else some <$> keepParts g.profile τ.val x.index.val (owned tables.val))
      with er2 | L <;> rw [hk] at hr1
    · rcases r1 with l | er1 <;> simp only [Matches] at hr1
      subst hr1
      simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        bind_tc_ok, spec_ok]
      exact ⟨rfl, fun h e => by simp [Except.map] at e, by omega⟩
    · rcases r1 with l | er1 <;> simp only [Matches] at hr1
      obtain ⟨hl1, hl2⟩ := hr1
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      have wl : w.val.length = 1536 := by
        have := congrArg List.length hw; simp only [nats, List.length_map, List.length_ofFn] at this; omega
      step with keep_loop_spec w (by omega) as ⟨wide, hwide⟩
      have wv : ∀ y ∈ (alloc.vec.Vec.deref wide).val, y.val < 2 ^ 14 := by
        intro y hy
        have : y.val ∈ nats w.val := by rw [← hwide]; exact List.mem_map.2 ⟨y, by simpa [alloc.vec.Vec.deref] using hy, rfl⟩
        rw [hw] at this
        obtain ⟨i, hi⟩ := List.mem_ofFn.1 this
        rw [← hi]; exact digits_lt D i
      step with Refine.SeedEngine.Proof.put_values_spec W out (alloc.vec.Vec.deref wide) 14#usize (by omega)
        (by have := congrArg List.length hwide; simp [nats, alloc.vec.Vec.deref] at this ⊢; omega) (by simp) wv as ⟨out1, ho1⟩
      have sh : pack 14 (nats (alloc.vec.Vec.deref wide).val) = shownBytes D := by
        have dv : (alloc.vec.Vec.deref wide).val = wide.val := by simp [alloc.vec.Vec.deref]
        rw [dv, hwide, hw]; simp only [shownBytes]
      rw [sh] at ho1
      have ol : out1.val.length = out.val.length + 2688 := by
        have := congrArg List.length ho1
        have dl : (nats (alloc.vec.Vec.deref wide).val).length = 1536 := by
          rw [show (alloc.vec.Vec.deref wide).val = wide.val by simp [alloc.vec.Vec.deref], hwide]; simp [nats, wl]
        rw [List.length_append, ← sh, pack_len, dl] at this
        simp only [bytes, List.length_map] at this; omega
      step as ⟨s1, hs1⟩
      have sv : bytes s1.val = shownBytes D := by
        have := congrArg (List.drop out.val.length) ho1
        rw [List.drop_left' (by simp [bytes])] at this
        rw [hs1, ← this]; simp [bytes, List.map_drop]
      step as ⟨d1, hd1⟩
      refine ⟨⟨⟨he, hw, by rw [hd1, sv], hl1⟩, ?_⟩, fun h e => ?_, by omega⟩
      · unfold TablesFit; exact hl2
      · simp only [Except.map, Except.ok.injEq] at e; subst e; exact ho1
omit X in
theorem keptAt_eq (g : Group) (γ : Bytes) (o : Order) (m : List Bytes) (a : ℕ) :
    keptAt g γ o m a = keptFrom g (γ, a) o.turn.val (termsOf g.profile a m) (tablesOf' g.profile o a m) := rfl
/-- All attempts, or the first refusal. -/
def keptAll (g : Group) (γ : Bytes) (o : Order) (m : List Bytes) (k : ℕ) : Except Abort (List Held) :=
  (List.range k).mapM (keptAt g γ o m)
omit X in
theorem keptAll_succ (g : Group) (γ : Bytes) (o : Order) (m : List Bytes) (k : ℕ) :
    keptAll g γ o m (k + 1) = (do let l ← keptAll g γ o m k; let h ← keptAt g γ o m k; pure (l ++ [h])) := by
  simp [keptAll, List.range_succ, List.mapM_append]
omit X in
theorem keptAll_length {g : Group} {γ : Bytes} {o : Order} {m : List Bytes} : ∀ k l, keptAll g γ o m k = .ok l → l.length = k
  | 0, l, h => by simp [keptAll, pure, Except.pure] at h; simp [← h]
  | k + 1, l, h => by
    rw [keptAll_succ] at h
    rcases e : keptAll g γ o m k with _ | l0 <;> rw [e] at h
    · cases h
    · rcases e2 : keptAt g γ o m k with _ | h0 <;> rw [e2] at h
      · cases h
      · simp only [Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst h; simp [keptAll_length k l0 e]
theorem keep_all_spec {aes} (hX : Real X aes) (g : Group) (hg : GroupOn Served g) (γ : Digest) (o : Order) (ho : Admits g.profile o)
    (m : Messages) (out : alloc.vec.Vec U8) (hl : out.val.length < 2 ^ 40) :
    coordinator.keep_all g (γ, o) m out ⦃ r out' =>
      Matches (fun v l => List.Forall₂ (Option.Rel IsHeld) v.val (l.map some) ∧ ∀ h ∈ l, TablesFit g.profile h) r
        (if Laid g.profile o (owned m.val) then keptAll g (bytes γ.val) o (owned m.val) o.attempts.val else .error .Malformed) ∧
      ∀ l, (if Laid g.profile o (owned m.val) then keptAll g (bytes γ.val) o (owned m.val) o.attempts.val else .error .Malformed) = .ok l →
        bytes out'.val = bytes out.val ++ l.flatMap (shownBytes ·.w) ⦄ := by
  unfold coordinator.keep_all
  have W := hX.words
  have hp := hg.row
  have sz := hp.sizes
  have um := Take.usize_max W
  have hA : o.attempts.val ≤ 128 := ho.1
  step with starts_spec W hp o ho m as ⟨st, hst⟩
  rcases st with _ | at0
  · simp only at hst
    simp only [spec_ok, if_neg hst]
    exact ⟨rfl, fun l e => by cases e⟩
  · obtain ⟨lay, al, ats⟩ := hst
    simp only [if_pos lay]
    unfold coordinator.keep_all_loop
    have ml : m.val.length = g.profile.n.val := by have := lay.1; simpa [owned] using this
    let J : ℕ → alloc.vec.Vec U8 × alloc.vec.Vec (Option coordinator.Kept) × Option Abort → Prop :=
      fun k y => match y.2.2 with
        | none => ∃ l, keptAll g (bytes γ.val) o (owned m.val) k = .ok l ∧ List.Forall₂ (Option.Rel IsHeld) y.2.1.val (l.map some) ∧
            (∀ h ∈ l, TablesFit g.profile h) ∧ bytes y.1.val = bytes out.val ++ l.flatMap (shownBytes ·.w) ∧
            y.1.val.length ≤ out.val.length + k * 2 ^ 12
        | some e => keptAll g (bytes γ.val) o (owned m.val) k = .error e
    let I : ℕ → alloc.vec.Vec U8 × alloc.vec.Vec (Std.Array Usize 2#usize) × alloc.vec.Vec (Option coordinator.Kept) × Option Abort → Prop :=
      fun k x => J k (x.1, x.2.2.1, x.2.2.2) ∧ (x.2.2.2 = none → x.2.1.val.length = g.profile.n.val ∧
            ∀ j < g.profile.n.val, nats (x.2.1.val[j]!).val = [termsFrom g.profile k j, tablesFrom g.profile o k j])
    have L : loop (fun x => coordinator.keep_all_loop.body g.profile g.holders g.setup g.kid g.pk g.t g.a g.tr m γ o.attempts o.kits o.coins
        o.short o.turn x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) ({ start := 0#usize, «end» := o.attempts }, out, at0, alloc.vec.Vec.new _, none)
        ⦃ J o.attempts.val ⦄ := by
      refine index_loop _ I (J o.attempts.val) 0#usize o.attempts (out, at0, alloc.vec.Vec.new _, none) (by simp)
        ⟨⟨[], rfl, by simp, by simp, by simp, by simp⟩, fun _ => ⟨al, fun j hj => by rw [ats j hj]; simp [termsFrom, tablesFrom]⟩⟩ ?_ ?_
      · rintro i it it' ⟨o1, at1, att, rf⟩ hi e hI
        simp only [coordinator.keep_all_loop.body, e, bind_tc_ok]
        obtain ⟨hJ, hA'⟩ := hI
        rcases rf with _ | er
        · obtain ⟨l, hl1, hl2, hl3, hl4, hl5⟩ := hJ
          obtain ⟨hl6, hl7⟩ := hA' rfl
          dsimp only at hl1 hl2 hl3 hl4 hl5 hl6 hl7
          simp only [core.option.Option.is_none, Option.isNone_none, if_true, lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
          have hi' : i.val < o.attempts.val := by scalar_tac
          step with next_parts_spec W hp o ho i hi' m lay at1.slice (by simpa using hl6) (fun j hj => by simpa using hl7 j hj)
            as ⟨sums, tabs, s1, hn1, hn2, hn3, hn4⟩
          have sl : (alloc.vec.Vec.deref sums).val.length = g.profile.n.val := by
            have := congrArg List.length hn1; simp [owned, termsOf, ml, alloc.vec.Vec.deref] at this ⊢; omega
          have hτ : o.turn.val < 2 ^ 32 := by
            have := ho.2.2.2.2; split_ifs at this <;> omega
          have ka : keptAt g (bytes γ.val) o (owned m.val) i.val = keptFrom g (ident { batch := γ, index := i }) o.turn.val
              (owned (alloc.vec.Vec.deref sums).val) (owned (alloc.vec.Vec.deref tabs).val) := by
            have d1 : (alloc.vec.Vec.deref sums).val = sums.val := by simp [alloc.vec.Vec.deref]
            have d2 : (alloc.vec.Vec.deref tabs).val = tabs.val := by simp [alloc.vec.Vec.deref]
            rw [keptAt_eq, d1, d2, hn1, hn2]; rfl
          step with keep_spec hX g hg { batch := γ, index := i } o.turn (by simp; omega) hτ (alloc.vec.Vec.deref sums)
            (alloc.vec.Vec.deref tabs) sl o1 (by omega) as ⟨r, o2, hr1, hr2, hr3⟩
          rw [← ka] at hr1 hr2
          rcases hk : keptAt g (bytes γ.val) o (owned m.val) i.val with er | h <;> rw [hk] at hr1 <;>
            rcases r with kept | why <;> simp only [Matches] at hr1
          · subst hr1
            simp only [spec_ok]
            refine ⟨_, rfl, ?_, fun e => by cases e⟩
            show keptAll g (bytes γ.val) o (owned m.val) (i.val + 1) = .error why
            rw [keptAll_succ, hl1]; simp [Bind.bind, Except.bind, hk]
          · obtain ⟨hk1, hk2⟩ := hr1
            have al' : att.val.length < Usize.max := by
              have := hl2.length_eq; have := keptAll_length _ _ hl1; simp at *; rw [Take.usize_max W]; omega
            step as ⟨att', hatt'⟩
            refine ⟨_, rfl, ⟨l ++ [h], ?_, ?_, ?_, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩
            · rw [keptAll_succ, hl1, hk]; rfl
            · rw [hatt', List.map_append]; exact List.rel_append hl2 (List.Forall₂.cons (Option.Rel.some hk1) List.Forall₂.nil)
            · intro x hx; rcases List.mem_append.1 hx with hx | hx
              · exact hl3 x hx
              · simp at hx; subst hx; exact hk2
            · rw [hr2 h hk, hl4]; simp
            · dsimp only; omega
            · simpa using hn3
            · intro j hj; simpa using hn4 j hj
        · simp only [core.option.Option.is_none, spec_ok]
          refine ⟨_, rfl, ?_, fun e => by cases e⟩
          show keptAll g (bytes γ.val) o (owned m.val) (i.val + 1) = .error er
          rw [keptAll_succ, show keptAll g (bytes γ.val) o (owned m.val) i.val = .error er from hJ]; rfl
      · rintro it it' ⟨o1, at1, att, rf⟩ e hI
        simp only [coordinator.keep_all_loop.body, e, bind_tc_ok, spec_ok]
        exact ⟨_, rfl, hI.1⟩
    step with L as ⟨o1, att, rf, hJ⟩
    rcases rf with _ | er
    · obtain ⟨l, hl1, hl2, hl3, hl4, -⟩ := hJ
      simp only [spec_ok, hl1, Matches]
      exact ⟨⟨hl2, hl3⟩, fun l' e => by cases e; exact hl4⟩
    · have : keptAll g (bytes γ.val) o (owned m.val) o.attempts.val = .error er := hJ
      simp only [spec_ok, this, Matches]
      exact ⟨rfl, fun l' e => by cases e⟩

end Refine.Frazil.Desk.Proof

