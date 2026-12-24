import Refine.Frazil.Proof.Coordinator.Entries
import Refine.Frazil.Proof.Keys.Group
/-! # A new coordinator, and the calls that read or set a field -/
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
theorem three_of (c : Coordinator) : Coordinator.three c ⦃ r => (r = true ↔ Three c.group.profile) ⦄ := by
  unfold Coordinator.three; exact three_spec _
omit X in
theorem free_spec {c b} (h : At c b) : Coordinator.impl.free c ⦃ r => nats r.val = [b.attempts.length, b.kits.length, b.coins.length] ⦄ := by
  have e := congrArg (List.map List.length) h.plain.2.2.1
  have hl : c.free.val.length = 3 := c.free.property
  simp only [List.map_cons, List.map_nil, List.map_map, Function.comp_def, idents, List.length_map] at e
  unfold Coordinator.impl.free
  step*
  simp only [Array.make, nats]
  match hf : c.free.val, hl with
  | [a0, a1, a2], _ => simp_all
omit X in
theorem digests_match {c b} (h : At c b) (γ : Digest) (i : ℕ) (hi : i < c.batches.val.length) (hi' : i < b.batches.length) :
    c.batches.val[i].digest = γ ↔ b.batches[i].digest = bytes γ.val := by
  have e := (List.forall₂_iff_get.1 h.batches).2 i hi hi'
  simp only [List.get_eq_getElem] at e
  rw [← e.1]
  exact ⟨fun h => h ▸ rfl, fun h => Std.Array.ext _ _ (bytes_injective h)⟩
omit X in
theorem find_spec {c b} (h : At c b) (γ : Digest) : Coordinator.find c γ ⦃ r => r.val = b.batches.findIdx (·.digest = bytes γ.val) ⦄ := by
  have hl := h.batches.length_eq
  unfold Coordinator.find Coordinator.find_loop
  refine loop.spec_decr_nat (fun i : Usize => c.batches.val.length - i.val)
    (fun i => i.val ≤ c.batches.val.length ∧ ∀ k (hk : k < b.batches.length), k < i.val → b.batches[k].digest ≠ bytes γ.val) _ _ _ ?_
    ⟨by simp, by simp⟩
  rintro i ⟨h0, h1⟩
  simp only [Coordinator.find_loop.body]
  split
  · rename_i c1
    have hi : i.val < c.batches.val.length := by scalar_tac
    have hi' : i.val < b.batches.length := hl ▸ hi
    step as ⟨x, hx⟩
    simp only [array_ne, bind_tc_ok]
    split
    · rename_i c2
      step as ⟨j, hj⟩
      refine ⟨by scalar_tac, fun k hk hk' => ?_, by scalar_tac⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 (show k < i.val + 1 by scalar_tac) with k' | k'
      · exact h1 k hk k'
      · subst k'; rw [ne_eq, ← digests_match h γ _ hi hi', ← hx]; simpa using c2
    · rename_i c2
      simp only [spec_ok]
      have e : b.batches[i.val].digest = bytes γ.val := by rw [← digests_match h γ _ hi hi', ← hx]; simpa using c2
      symm
      rw [List.findIdx_eq hi']
      exact ⟨by simpa using e, fun k hk => by simpa using h1 k (by omega) hk⟩
  · rename_i c1
    simp only [spec_ok]
    have hi : i.val = b.batches.length := by scalar_tac
    symm
    rw [hi, List.findIdx_eq_length]
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    simpa using h1 k hk (by omega)
omit X in
theorem find?_eq_idx {α : Type} (l : List α) (p : α → Bool) : l.find? p = l[l.findIdx p]? := by
  induction l with
  | nil => rfl
  | cons x l ih => by_cases h : p x <;> simp [List.findIdx_cons, h, ih]
omit X in
theorem held_at_spec {c b} (h : At c b) (x : view.Name) : Coordinator.kept c x ⦃ r => Option.Rel IsHeld r (b.kept (ident x)) ⦄ := by
  have hl := h.batches.length_eq
  unfold Coordinator.kept Board.kept
  rw [find?_eq_idx]
  step with find_spec h x.batch as ⟨i, hi⟩
  have hi' : i.val = List.findIdx (fun s : Stored => decide (s.digest = (ident x).1)) b.batches := hi
  rw [← hi', show (ident x).2 = x.index.val from rfl]
  split
  · rename_i c1
    have i1 : i.val < c.batches.val.length := by scalar_tac
    have i2 : i.val < b.batches.length := hl ▸ i1
    have e := (List.forall₂_iff_get.1 h.batches).2 i.val i1 i2
    simp only [List.get_eq_getElem] at e
    rw [List.getElem?_eq_getElem i2, Option.bind_some]
    have el := e.2.1.length_eq
    step as ⟨s, hs⟩
    split
    · rename_i c2
      have j1 : x.index.val < (c.batches.val[i.val]).attempts.val.length := by rw [← hs]; scalar_tac
      have j2 : x.index.val < b.batches[i.val].attempts.length := el ▸ j1
      step as ⟨s1, hs1⟩
      step as ⟨o, ho⟩
      have f := (List.forall₂_iff_get.1 e.2.1).2 x.index.val j1 j2
      simp only [List.get_eq_getElem] at f
      rw [List.getElem?_eq_getElem j2, Option.join_some]
      simp only [core.option.Option.as_ref, spec_ok]
      subst ho hs1; exact f
    · rename_i c2
      have j1 : (c.batches.val[i.val]).attempts.val.length ≤ x.index.val := by rw [← hs]; scalar_tac
      simp only [spec_ok]
      rw [List.getElem?_eq_none (by omega)]
      exact Option.Rel.none
  · rename_i c1
    simp only [spec_ok]
    rw [List.getElem?_eq_none (by scalar_tac)]
    exact Option.Rel.none
omit X in
theorem kept_fits {p : Profile} {b : Board} (h : FitBoard p b) {x y} (e : b.kept x = some y) :
    if Three p then y.tables = none else ∃ L ∈ y.tables, FitTables p L := by
  unfold Board.kept at e
  obtain ⟨s, hs, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨o, ho, e⟩ := Option.bind_eq_some_iff.1 (show (s.attempts[x.2]?).bind id = some y by simpa [Option.join] using e)
  simp only [id] at e; subst e
  exact (h.batches s (List.mem_of_find?_eq_some hs)).2 _ (List.mem_of_getElem? ho)
/-- The bytes of a vector. -/
abbrev vl (o : alloc.vec.Vec U8) : List U8 := o.val
omit X in
/-- A call that changes the debts alone keeps the board. -/
theorem at_owed {c b} (h : At c b) (v : alloc.vec.Vec (alloc.vec.Vec U8)) (hv : v.val.length = b.owed.length) :
    At { c with owed := v } { b with owed := owned v.val } := by
  obtain ⟨f, ⟨p1, p2, p3, -, p5, p6, p7⟩, fm, bt, r, fit⟩ := h
  exact ⟨f, ⟨p1, p2, p3, rfl, p5, p6, p7⟩, fm, bt, r, { fit with owed := by simpa [owned] using hv.trans fit.owed }⟩
theorem owe_drop_spec (W : Words64) {c b n} (h : At c b) (hn : Room n b) (e : n ≤ 2 ^ 50) (x : view.Name) :
    Coordinator.owe_drop c x ⦃ c' => Moved c c' (b.oweAll (entry 4 (ident x) [3])) ⦄ := by
  have ho : owned c.owed.val = b.owed := h.plain.2.2.2.1.symm
  have hl : c.owed.val.length = b.owed.length := by rw [← ho]; simp [owned]
  unfold Coordinator.owe_drop Coordinator.owe_drop_loop
  step as ⟨s, hs⟩
  step as ⟨s1, hs1⟩
  step with entry_spec W view.SPEND x s1 (by simp [joined, parts, hs1, hs]) as ⟨d, hd⟩
  have e' : sent d = entry 4 (ident x) [3] := by
    rw [hd]; simp [joined, parts, hs1, hs, view.SPEND, bytes, byte]
  have hdl : d.val.length ≤ 12 := by
    have := entry_length 4 (ident x) [3]; rw [← e'] at this; simpa [sent, bytes] using this
  have L : loop (fun x => Coordinator.owe_drop_loop.body d x.1 x.2) ({ start := 0#usize, «end» := c.owed.len }, c.owed) ⦃ (v : alloc.vec.Vec (alloc.vec.Vec U8)) =>
      ∀ j : ℕ, v.val[j]?.map vl = c.owed.val[j]?.map (vl · ++ d.val) ⦄ := by
    refine spec_mono (index_loop _ (fun k (v : alloc.vec.Vec (alloc.vec.Vec U8)) =>
        ∀ j : ℕ, v.val[j]?.map vl = c.owed.val[j]?.map fun o => if j < k then vl o ++ d.val else vl o)
      (fun (v : alloc.vec.Vec (alloc.vec.Vec U8)) => ∀ j : ℕ, v.val[j]?.map vl = c.owed.val[j]?.map (vl · ++ d.val))
      0#usize _ c.owed (by simp) (fun j => by simp) ?_ ?_) fun _ h => h
    · rintro i it it' v hi e1 h2
      simp only [Coordinator.owe_drop_loop.body, e1, bind_tc_ok]
      have hi2 : i.val < c.owed.val.length := by scalar_tac
      have lv : v.val.length = c.owed.val.length := by
        have := congrArg Option.isSome (h2 c.owed.val.length); simp at this
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with k | k
        · have := congrArg Option.isSome (h2 v.val.length); simp [List.getElem?_eq_none] at this; omega
        · have := congrArg Option.isSome (h2 c.owed.val.length); simp [List.getElem?_eq_none] at this; omega
      step as ⟨w, back, hw, hb⟩
      have wv : w.val = (c.owed.val[i.val]).val := by
        have := h2 i.val
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hi2] at this
        simp only [Option.map_some, Option.some.injEq, lt_irrefl, if_false] at this
        rw [hw]; exact this
      have wl : (c.owed.val[i.val]).val.length < 2 ^ 50 := by
        have := hn.2.2.2 (bytes (c.owed.val[i.val]).val) (by rw [← ho]; exact List.mem_map.2 ⟨_, List.getElem_mem hi2, rfl⟩)
        simp [bytes] at this; omega
      have um := Take.usize_max W
      step with extend_spec w (alloc.vec.Vec.deref d) (by simp [alloc.vec.Vec.deref, wv]; omega) as ⟨w', hw'⟩
      refine ⟨_, rfl, fun j => ?_⟩
      rw [hb]
      by_cases hji : j = i.val
      · subst hji
        rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self (by omega), List.getElem?_eq_getElem hi2]
        simp [vl, hw', wv, alloc.vec.Vec.deref]
      · rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm hji), h2 j]
        congr 1; funext o; split_ifs <;> first | rfl | omega
    · intro it it' v e1 h2
      simp only [Coordinator.owe_drop_loop.body, e1, bind_tc_ok, spec_ok]
      refine ⟨v, rfl, fun j => ?_⟩
      rw [h2 j]
      rcases hc : c.owed.val[j]? with _ | o
      · rfl
      · have := (List.getElem?_eq_some_iff.1 hc).1
        simp only [Option.map_some]; rw [if_pos (by scalar_tac)]
  step with L as ⟨v, hv⟩
  have vo : owned v.val = b.owed.map (· ++ entry 4 (ident x) [3]) := by
    rw [← ho, ← e']
    apply List.ext_getElem?
    intro j
    have := hv j
    simp only [owned, List.getElem?_map] at this ⊢
    rcases hv' : v.val[j]? with _ | y <;> rcases hc : c.owed.val[j]? with _ | z <;> simp_all [sent, bytes]
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
  have lv : v.val.length = b.owed.length := by
    have := congrArg List.length vo; simpa [owned] using this
  have := at_owed h v lv
  rw [vo] at this
  exact this
omit X in
theorem empties_spec (t : Usize) : alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8) (alloc.vec.Vec.new U8) t
    ⦃ v => v.val = List.replicate t.val (alloc.vec.Vec.new U8) ⦄ := by
  refine spec_mono (alloc.vec.from_elem_spec _ _ _ ?_) fun _ h => h.1
  simp [core.clone.CloneallocvecVec, vec_clone]
omit X in
theorem schedule_fits (s : Schedule) : Schedule.fits s ⦃ r => (r = true ↔ Suits s) ⦄ := by
  unfold Schedule.fits Suits
  by_cases a : 0#usize < s.width <;> by_cases b : s.width ≤ profile.MOST_POSITIONS <;> by_cases c : s.ahead ≤ profile.MOST_POSITIONS <;>
    simp only [a, b, c, if_true, if_false, bind_tc_ok, decide_true, decide_false, Bool.false_eq_true] <;>
    (try split_ifs) <;> simp_all [profile.MOST_POSITIONS] <;> scalar_tac
omit X in
theorem counts_default : coordinator.Counts.Insts.CoreDefaultDefault.default ⦃ r => tally r = ⟨0, 0, 0, 0, 0, [0, 0, 0]⟩ ⦄ := by
  unfold coordinator.Counts.Insts.CoreDefaultDefault.default
  simp [core.default.DefaultArray.default, tally, nats, core.default.DefaultU64.default, Array.repeat]
  rfl
omit X in
theorem fresh_fit {p : Profile} {s : Schedule} (hs : Suits s) : FitBoard p (fresh s p.n.val) :=
  ⟨hs, by simp [fresh], by simp [fresh], by simp [fresh], by simp [fresh], by simp [fresh], by simp [fresh]⟩
omit X in
theorem at_fresh {c : Coordinator} (f : GroupOn Served c.group ∧ Serves c.terms c.group.profile ∧ HasTable c.table c.group ∧
    c.verifier.set = .MlDsa65 ∧ Refine.Mldsa.IsPublic c.verifier (bytes c.group.pk.val) ∧ (¬ Fixed c.group.profile → c.held.val = [])) (ss : Suits c.schedule)
    (hc : tally c.counts = ⟨0, 0, 0, 0, 0, [0, 0, 0]⟩) (hf : c.free.val.map idents = [[], [], []])
    (ho : owned c.owed.val = List.replicate c.group.profile.n.val []) (hw : c.work = none) (hu : c.turn.val = 0) (hk : c.task = none)
    (hr : c.run = none) (hb : c.batches.val = []) (hi : c.index = false) : At c (fresh c.schedule c.group.profile.n.val) := by
  refine ⟨f, ⟨rfl, hc.symm, hf.symm, ho.symm, hw.symm, hu.symm, by rw [hk]; rfl⟩, ⟨hi.symm, by simp [hr]⟩, by rw [hb]; exact List.Forall₂.nil,
    by rw [hr]; exact Option.Rel.none, fresh_fit ss⟩
theorem of_spec {aes} (hX : Real X aes) (g : Group) (t : seed_engine.keys.Terms) (sc : Schedule) (hg : GroupOn Served g) :
    Coordinator.of g t sc ⦃ r => match r with
      | .Ok c => At c (fresh sc g.profile.n.val) ∧ c.group = g ∧ c.terms = t ∧ c.without.val = 0 ∧ g.profile.firm = false
      | .Err e => e = .Order ∧ ¬ (Serves t g.profile ∧ Suits sc ∧ g.profile.firm = false) ⦄ := by
  unfold Coordinator.of
  step with Mldsa.public_expand_spec as ⟨o, ho1, ho2⟩
  have hs : o.isSome := by
    rw [ho1]
    refine ⟨by simp [hg.pk.1]; rfl, ?_⟩
    have := hg.matrix.1
    simp only [rho] at this
    simp [Fips204.pkDecode, Fips204.part, Mldsa.par, this]
  obtain ⟨v, rfl⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨vs, vp⟩ := ho2 v rfl
  simp only
  split
  · exact (spec_ok _).2 ⟨rfl, fun h => by simp_all⟩
  have plain : g.profile.firm = false := Bool.eq_false_iff.2 ‹_›
  step with Frazil.Proof.valid_spec as ⟨b0, hb0⟩
  rw [if_pos (hb0.2 hg.row.toTabled)]
  step with Refine.Frazil.Proof.fits_spec as ⟨b1, hb1⟩
  split
  · rename_i c1
    step with schedule_fits as ⟨b2, hb2⟩
    split
    · rename_i c2
      step with Refine.Frazil.Proof.group_clone_spec as ⟨g', hg'⟩
      step with offsets_spec hX g hg as ⟨ot, hot⟩
      step with counts_default as ⟨cn, hcn⟩
      step with empties_spec as ⟨ow, how⟩
      subst hg'
      have sv : Serves t g'.profile := hb1.1 c1
      have ss : Suits sc := hb2.1 c2
      refine ⟨at_fresh ⟨hg, sv, hot, vs, by simpa [alloc.vec.Vec.deref] using vp, fun _ => rfl⟩ ss hcn (by simp [idents, Array.make]) (by simp [how, owned, sv.1]) rfl rfl rfl rfl rfl rfl, ?_⟩
      simp [plain]
    · rename_i c2
      simp only [spec_ok]
      exact ⟨by simp, fun h => c2 (hb2.2 h.2.1)⟩
  · rename_i c1
    simp only [spec_ok]
    exact ⟨by simp, fun h => c1 (hb1.2 h.1)⟩
theorem new_spec {aes} (hX : Real X aes) (g : Group) (t : seed_engine.keys.Terms) (sc : Schedule) (hg : GroupOn Loose g) :
    Coordinator.new g t sc ⦃ r => match r with
      | .Ok c => At c (fresh sc g.profile.n.val) ∧ c.group = g ∧ c.terms = t ∧ c.without.val = 0 ∧ g.profile.firm = false
      | .Err e => e = .Order ∧ ¬ (Serves t g.profile ∧ Suits sc ∧ g.profile.firm = false) ⦄ := by
  unfold Coordinator.new
  rw [Refine.Frazil.Proof.fixed_loose hg.row]
  simp only [bind_tc_ok, Bool.false_eq_true, if_false]
  exact of_spec hX g t sc (hg.mono hg.row.served)
omit X in
theorem reschedule_spec {c b} (h : At c b) (sc : Schedule) :
    Coordinator.reschedule c sc ⦃ Gave id c (if Suits sc then (.ok (), { b with schedule := sc }) else (.error .Order, b)) ⦄ := by
  unfold Coordinator.reschedule
  step with schedule_fits as ⟨b1, hb1⟩
  split
  · rename_i c1
    have ss := hb1.1 c1
    simp only [spec_ok, if_pos ss]
    obtain ⟨f, ⟨p1, p2, p3, p4, p5, p6, p7⟩, fm, bt, r, fit⟩ := h
    exact ⟨by simp [Matches], ⟨f, ⟨rfl, p2, p3, p4, p5, p6, p7⟩, fm, bt, r, { fit with schedule := ss }⟩, rfl, rfl, rfl, rfl, rfl⟩
  · rename_i c1
    have ss : ¬ Suits sc := fun x => c1 (hb1.2 x)
    simp only [spec_ok, if_neg ss]
    exact ⟨by simp [Matches], Moved.refl h⟩
omit X in
theorem ahead_nil (p : Profile) : ∀ n, leading p n [] = 0
  | 0 => rfl
  | _ + 1 => by simp [leading]
theorem entry_bytes_spec (p : Profile) (k : U8) :
    coordinator.entry_bytes p k ⦃ r => r.val = if k.val = 2 then 12 + keyBytes p else if k.val = 4 then 12 else 11 ⦄ := by
  have kb := key_le p
  have big := usize_big
  unfold coordinator.entry_bytes
  split <;> rename_i c
  · have c : k.val = 2 := by simpa [view.SHOW, UScalar.eq_equiv] using c
    step with key_bytes_spec as ⟨i, hi⟩
    step as ⟨r, hr⟩
    rw [if_pos c, hr, hi]
  · have c : k.val ≠ 2 := by simpa [view.SHOW, UScalar.eq_equiv] using c
    have e : (UScalar.cast_fromBool .Usize (decide (k = view.SPEND))).val = if k.val = 4 then 1 else 0 := by
      by_cases d : k.val = 4 <;> simp [view.SPEND, UScalar.eq_equiv, d]
    generalize UScalar.cast_fromBool .Usize (decide (k = view.SPEND)) = u at e
    simp only [lift, bind_tc_ok]
    have : u.val ≤ 1 := by split at e <;> omega
    step as ⟨r, hr⟩
    rw [if_neg c, hr, e]; split <;> rfl
theorem ahead_spec (p : Profile) (x : Slice U8) :
    coordinator.ahead p x ⦃ r => r.val = min (leading p 1024 (bytes x.val)) x.val.length ⦄ := by
  have big := usize_big
  have kb := key_le p
  unfold coordinator.ahead coordinator.ahead_loop
  refine spec_bind (Pₘ := fun (k : Usize) => k.val = leading p 1024 (bytes x.val)) ?_ fun k hk => ?_
  · refine loop.spec_decr_nat (fun s => 1024 - s.2.val) (fun s => s.2.val ≤ 1024 ∧ s.1.val ≤ 76 * s.2.val ∧
      s.1.val + leading p (1024 - s.2.val) ((bytes x.val).drop s.1.val) = leading p 1024 (bytes x.val)) _ _ _ ?_ (by simp)
    rintro ⟨a, n⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have most : party.MOST_ENTRIES.val = 1024 := by simp [party.MOST_ENTRIES]
    simp only [coordinator.ahead_loop.body]
    split <;> rename_i lt
    · have lt : a.val < x.val.length := by scalar_tac
      split <;> rename_i more
      · have more : n.val < 1024 := most ▸ more
        rw [show 1024 - n.val = 1023 - n.val + 1 by omega, leading, if_neg (by simp [bytes]; omega)] at h3
        step as ⟨k, hk⟩
        have first : (((bytes x.val).drop a.val).getD 0 0).val = k.val := by simp [bytes, lt, hk]
        step with entry_bytes_spec as ⟨l, hl⟩
        simp only [first, ← hl, List.drop_drop] at h3
        have : l.val ≤ 76 := by split_ifs at hl <;> omega
        step as ⟨a', ha'⟩
        step as ⟨n', hn'⟩
        exact ⟨by omega, by omega, by rw [ha', hn', show 1024 - (n.val + 1) = 1023 - n.val by omega]; omega, by omega⟩
      · have : n.val = 1024 := by have : ¬ n.val < 1024 := most ▸ more; omega
        rw [this] at h3
        exact (spec_ok _).2 h3
    · have lt : ¬ a.val < x.val.length := by scalar_tac
      rw [List.drop_of_length_le (by simp [bytes]; omega), ahead_nil] at h3
      exact (spec_ok _).2 h3
  · rw [← hk]
    dsimp only
    split <;> rename_i lt <;> rw [spec_ok] <;> scalar_tac
omit X in
/-- The holders in T have been paid. -/
def Paid (c : Coordinator) (b : Board) (T : List ℕ) (c' : Coordinator) : Prop :=
  ∃ o, c' = { c with owed := o } ∧ owned o.val = b.owed.mapIdx fun j x => if j ∈ T then unpaid c.group.profile x else x
omit X in
theorem Paid.start {c b} (h : At c b) : Paid c b [] c :=
  ⟨c.owed, rfl, by rw [← h.plain.2.2.2.1]; exact List.ext_getElem (by simp) (by simp)⟩
omit X in
theorem split_spec {T A : Type} (I : core.clone.Clone A) (v : alloc.vec.Vec T) (n : Usize) (h : n.val ≤ v.val.length) :
    alloc.vec.Vec.split_off I v n ⦃ a r => a.val = v.val.drop n.val ∧ r.val = v.val.take n.val ⦄ := by
  rw [alloc.vec.Vec.split_off, if_pos h, spec_ok]
  exact ⟨by simp [List.take_of_length_le], by simp⟩
theorem pay_next {c b T c'} (k : Paid c b T c') (j : Usize) (hj : j.val < b.owed.length) (out : j.val ∉ T) :
    Coordinator.pay c' j ⦃ v c'' => bytes v.val = paid c.group.profile b.owed[j.val]! ∧ Paid c b (T ++ [j.val]) c'' ⦄ := by
  obtain ⟨o, rfl, ho⟩ := k
  have lo : o.val.length = b.owed.length := by simpa [owned] using congrArg List.length ho
  have old : bytes (o.val[j.val]'(by omega)).val = b.owed[j.val]! := by
    rw [getElem!_pos b.owed j.val hj]
    simpa [owned, out] using List.getElem_of_eq ho (i := j.val) (by simp [owned]; omega)
  unfold Coordinator.pay
  step as ⟨v, hv⟩
  step with ahead_spec as ⟨a, ha⟩
  step as ⟨v1, back, hv1, hback⟩
  rw [deref_val, hv, old] at ha
  step with split_spec _ v1 a (by rw [hv1, ha]; exact Nat.min_le_right ..) as ⟨rest, here, h3, h4⟩
  rw [hback]
  step as ⟨v4, back1, hv4, hback1⟩
  have len : (o.val[j.val]'(by omega)).val.length = (b.owed[j.val]!).length := by rw [← old]; simp [bytes]
  rw [hv1, ha, len] at h3 h4
  have e3 : bytes rest.val = unpaid c.group.profile b.owed[j.val]! := by
    rw [h3, bytes, List.map_drop, unpaid, ← old]; exact List.drop_eq_drop_min.symm
  have e4 : bytes here.val = paid c.group.profile b.owed[j.val]! := by
    rw [h4, bytes, List.map_take, paid, ← old]; exact List.take_eq_take_min.symm
  simp only [core.mem.replace, spec_ok, uncurry'_pair, hback1]
  refine ⟨by rw [hv4]; simpa [alloc.vec.Vec.set_val_eq] using e4, _, rfl, ?_⟩
  simp only [alloc.vec.Vec.set_val_eq, List.set_set, owned, List.map_set, e3]
  rw [show o.val.map (fun s => bytes s.val) = _ from ho]
  refine List.ext_getElem (by simp) fun i _ _ => ?_
  simp only [List.getElem_set, List.getElem_mapIdx, List.mem_append, List.mem_singleton]
  by_cases e : j.val = i
  · subst e; simp [getElem!_pos b.owed j.val hj]
  · simp [e, Ne.symm e]
omit X in
theorem Paid.moved {c b T c'} (h : At c b) (k : Paid c b T c') {l} (e : (b.owed.mapIdx fun j x => if j ∈ T then unpaid c.group.profile x else x) = l) :
    Moved c c' { b with owed := l } := by
  obtain ⟨o, rfl, ho⟩ := k
  have := at_owed h o (by simpa [owned] using congrArg List.length ho)
  rw [ho, e] at this
  exact ⟨this, rfl, rfl, rfl, rfl, rfl⟩
theorem ask_spec {c b} (h : At c b) : Coordinator.ask c ⦃ r c' => owned r.val = b.owed.map (paid c.group.profile) ∧
    Moved c c' { b with owed := b.owed.map (unpaid c.group.profile) } ⦄ := by
  have ln : c.owed.val.length = b.owed.length := by rw [h.plain.2.2.2.1]; simp [owned]
  unfold Coordinator.ask Coordinator.ask_loop
  refine index_loop _ (fun i (s : Coordinator × alloc.vec.Vec (alloc.vec.Vec U8)) => Paid c b (List.range i) s.1 ∧
    owned s.2.val = (b.owed.take i).map (paid c.group.profile)) _ _ _ _ (by simp) ⟨Paid.start h, by simp [owned]⟩ ?_ ?_
  · rintro i it it' ⟨c', out⟩ hi en ⟨h1, h2⟩
    have hi : i.val < b.owed.length := by rw [← ln]; scalar_tac
    have lo : out.val.length = i.val := by simpa [owned, hi.le] using congrArg List.length h2
    simp only [Coordinator.ask_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (pay_next h1 i hi (by simp)) ?_
    rintro ⟨v, c''⟩ ⟨hv, k⟩
    simp only [uncurry_apply_pair]
    step as ⟨out1, ho⟩
    refine ⟨_, rfl, by rwa [List.range_succ], ?_⟩
    rw [getElem!_pos b.owed i.val hi] at hv
    rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append, ← h2]
    simp [owned, ho, hv]
  · rintro it it' ⟨c', out⟩ en ⟨h1, h2⟩
    simp only [Coordinator.ask_loop.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
    have e : c.owed.len.val = b.owed.length := by rw [← ln]; simp
    rw [e] at h1 h2
    refine ⟨_, rfl, by simpa using h2, h1.moved h (List.ext_getElem (by simp) fun j a _ => ?_)⟩
    simp only [List.getElem_mapIdx, List.getElem_map, List.mem_range]
    exact if_pos (by simpa using a)
omit X in
theorem discard_spec {c b} (h : At c b) :
    Coordinator.discard c ⦃ c' => Moved c c' { fresh b.schedule b.owed.length with counts := b.counts, turn := b.turn, index := b.index } ⦄ := by
  unfold Coordinator.discard
  step with empties_spec as ⟨v, hv⟩
  have hn : b.owed.length = c.terms.n.val := by rw [h.fit.owed, h.fixed.2.1.1]
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨f, ⟨p1, p2, p3, p4, p5, p6, p7⟩, fm, bt, r, fit⟩ := h
  refine ⟨f, ⟨p1, p2, by simp [idents, Array.make, fresh], by simp [fresh, owned, hv, hn], rfl, p6, rfl⟩, ⟨fm.1, nofun⟩, by simp [fresh],
    by simp [fresh], ⟨fit.schedule, by simp [fresh], by simp [fresh, fit.owed], by simp [fresh], by simp [fresh], by simp [fresh], fit.index.1, nofun⟩⟩
omit X in
theorem sat_sub_spec (a c : Usize) : lift (core.num.Usize.saturating_sub a c) ⦃ r => r.val = a.val - c.val ⦄ := by
  simp only [lift, spec_ok, core.num.Usize.saturating_sub, UScalar.saturating_sub]
  rw [usize_mk_val _ (by have := a.hBounds; scalar_tac)]; omega
omit X in
theorem max_usize_spec (x y : Usize) : core.cmp.Ord.max.trait_default core.cmp.OrdUsize x y ⦃ r => r.val = max x.val y.val ⦄ := by
  step with core.cmp.Ord.max.trait_default_Usize.spec as ⟨r, hr⟩
  rw [hr]; simp only [core.cmp.impls.OrdUsize.max]; split <;> scalar_tac
omit X in
theorem min_usize_spec (x y : Usize) : core.cmp.Ord.min.trait_default core.cmp.OrdUsize x y ⦃ r => r.val = min x.val y.val ⦄ := by
  step*
theorem order_spec (W : Words64) {c b} (h : At c b) (hs : Small b) (attempts : Usize) (short : Bool) (ha : attempts.val < 2 ^ 32)
    (hw : b.schedule.width.val < 2 ^ 24) (hh : b.schedule.ahead.val < 2 ^ 24) :
    Coordinator.order c attempts short ⦃ o => (o.attempts.val, o.kits.val, o.coins.val) = b.usual c.group attempts.val ∧
      o.short = short ∧ o.turn.val = b.turn ⦄ := by
  unfold Coordinator.order
  have um := Take.usize_max W
  have hp := h.fixed.1.row
  have sz := hp.sizes
  have sv := h.fixed.2.1
  have es : b.schedule = c.schedule := h.plain.1
  have lt0 := hs.2.1 b.attempts (by simp); have lt1 := hs.2.1 b.kits (by simp); have lt2 := hs.2.1 b.coins (by simp)
  have suits := h.fit.schedule
  rw [es] at hw hh suits
  step with free_spec h as ⟨fr, hfr⟩
  have fl : fr.val.length = 3 := fr.property
  rcases hf : fr.val with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩ <;> simp only [hf, List.length_cons, List.length_nil] at fl <;> try omega
  simp only [hf, nats, List.map_cons, List.map_nil, List.cons.injEq] at hfr
  obtain ⟨e0, e1, e2, -⟩ := hfr
  step as ⟨i, i_post⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have tsl : c.terms.slots = c.group.profile.slots := sv.2.2
  have slp : 0 < c.group.profile.slots.val := by omega
  have hturn : b.turn = c.turn.val := h.plain.2.2.2.2.2.1
  have iv : i.val = b.attempts.length := by rw [i_post]; simp [hf, e0]
  step with sat_sub_spec as ⟨used, hu⟩
  have ul : used.val < 2 ^ 34 := by rw [hu]; omega
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  have m5 : i3.val * i4.val ≤ 2 ^ 62 := by
    have a : i3.val ≤ 2 ^ 37 := by omega
    have b' : i4.val ≤ 2 ^ 25 := by omega
    have := Nat.mul_le_mul a b'; omega
  step as ⟨i5, hi5⟩
  step with _root_.core.num.Usize.div_ceil_spec i5 8#usize (by simp) as ⟨i6, hi6⟩
  have sl := suits.2.2.2.1
  have sl2 := suits.2.2.1
  have sl3 := suits.1
  step as ⟨kits, hk⟩
  step with three_of c as ⟨th, hth⟩
  have M1 : (items.MOST.val[1]!).val = 512 := by simp [MOST_val]
  have M2 : (items.MOST.val[2]!).val = 128 := by simp [MOST_val]
  split
  · rename_i c3
    step as ⟨i7, hi7⟩
    have i7v : i7.val = b.kits.length := by rw [hi7]; simp [hf, e1]
    step with sat_sub_spec as ⟨i8, hi8⟩
    rw [tsl]
    step with _root_.core.num.Usize.div_ceil_spec _ c.group.profile.slots slp as ⟨i9, hi9⟩
    have m9 : i9.val * c.group.profile.slots.val ≤ Usize.max := by
      have q1 : i9.val * c.group.profile.slots.val ≤ i8.val + c.group.profile.slots.val - 1 := by
        rw [hi9]; exact Nat.div_mul_le_self _ _
      have q3 : i5.val ≤ 2 ^ 62 := by rw [hi5]; exact m5
      have := sz.2.2.2.2.2.2.2
      rw [um]; refine q1.trans ?_
      have b6 : i6.val ≤ 2 ^ 62 := by rw [hi6]; omega
      have b7 : kits.val ≤ 2 ^ 62 + 16 := by rw [hk]; omega
      have b8 : i8.val ≤ 2 ^ 62 + 16 := by rw [hi8]; omega
      omega
    step as ⟨k1, hk1⟩
    step as ⟨j7, hj7⟩
    step with _root_.core.num.Usize.div_ceil_spec _ 8#usize (by simp) as ⟨j8, hj8⟩
    step with max_usize_spec as ⟨j9, hj9⟩
    step as ⟨j10, hj10⟩
    have j10v : j10.val = b.coins.length := by rw [hj10]; simp [hf, e2]
    step with sat_sub_spec as ⟨coins, hco⟩
    step as ⟨j11, hj11⟩
    have j11v : j11.val = 512 := by rw [hj11]; simp [MOST_val]
    step as ⟨j12, hj12⟩
    have m13 : j12.val * c.group.profile.slots.val ≤ Usize.max := by
      have := Nat.div_mul_le_self j11.val c.group.profile.slots.val
      rw [hj12, um]; omega
    step as ⟨j13, hj13⟩
    step with min_usize_spec as ⟨j14, hj14⟩
    step as ⟨j15, hj15⟩
    step with min_usize_spec as ⟨j16, hj16⟩
    have j15v : j15.val = 128 := by rw [hj15]; simp [MOST_val]
    refine ⟨?_, hturn.symm⟩
    have t3 : Three c.group.profile := hth.1 c3
    simp only [Board.usual, if_pos t3, ceilDiv, es, Prod.mk.injEq, true_and]
    refine ⟨?_, ?_⟩
    · rw [hj14, hk1, hi9, hi8, i7v, hk, hi6, hi5, hi3, hi4, hu, hi2, hi1, iv, hj13, hj12, j11v]
    · rw [hj16, hco, hj9, hj8, hj7, j10v, j15v, hu, hi2, hi1, iv]
  · rename_i c3
    step as ⟨j7, hj7⟩
    step with _root_.core.num.Usize.div_ceil_spec _ 8#usize (by simp) as ⟨j8, hj8⟩
    step with max_usize_spec as ⟨j9, hj9⟩
    step as ⟨j10, hj10⟩
    have j10v : j10.val = b.coins.length := by rw [hj10]; simp [hf, e2]
    step with sat_sub_spec as ⟨coins, hco⟩
    rw [tsl]
    step as ⟨j11, hj11⟩
    have j11v : j11.val = 512 := by rw [hj11]; simp [MOST_val]
    step as ⟨j12, hj12⟩
    have m13 : j12.val * c.group.profile.slots.val ≤ Usize.max := by
      have := Nat.div_mul_le_self j11.val c.group.profile.slots.val
      rw [hj12, um]; omega
    step as ⟨j13, hj13⟩
    step with min_usize_spec as ⟨j14, hj14⟩
    step as ⟨j15, hj15⟩
    step with min_usize_spec as ⟨j16, hj16⟩
    have j15v : j15.val = 128 := by rw [hj15]; simp [MOST_val]
    refine ⟨?_, hturn.symm⟩
    have t3 : ¬ Three c.group.profile := fun x => c3 (hth.2 x)
    simp only [Board.usual, if_neg t3, ceilDiv, es, Prod.mk.injEq, true_and]
    refine ⟨?_, ?_⟩
    · rw [hj14]; simp
    · rw [hj16, hco, hj9, hj8, hj7, j10v, j15v, hu, hi2, hi1, iv]

end Refine.Frazil.Desk.Proof
