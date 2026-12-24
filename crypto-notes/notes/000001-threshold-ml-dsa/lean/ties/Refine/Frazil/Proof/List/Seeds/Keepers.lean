import Refine.Frazil.Proof.List.Seeds.Defs
/-! # The terms for the keys of the keepers -/
noncomputable section
namespace Refine.Frazil.Proof.Lists
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open frazil.profile (Profile)
open frazil.list (Signer Seeds Pass)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Mldsa (read Gives)
open Refine.SeedEngine.Large (P Fp Six inSix sixFrom sixBytes pBytes pointP unpackP RedP RedSix IsP IsSix resP elSix elsSix)
open _root_.MoulinCores (Chal)
open Refine.SeedEngine.Large (manyWide_cons drawSix plusSix minusSix scaleSix subP isP_of_val lagrangeP_spec encodeSix_spec sixBytes_length)
attribute [-step] Proof.late_spec Proof.signs_spec Proof.all_spec Proof.folds_spec Proof.small_spec Proof.slot_spec
attribute [-step] Proof.held_spec Proof.primes_spec Proof.modulus_spec Proof.lanes_spec Proof.stored_lanes_spec Proof.bundles_spec
attribute [-step] Proof.first_cell_spec Proof.arc_spec Proof.piece_spec Proof.panel_spec Proof.garblers_spec Proof.row_panel_spec
attribute [-step] Proof.in_slot_spec Proof.order_fits_spec
attribute [local step] Proof.all_served Proof.folds_served Proof.small_served Proof.slot_served Proof.held_served Proof.primes_served Proof.modulus_served
attribute [local step] Proof.lanes_served Proof.bundles_served Proof.first_cell_served Proof.arc_served Proof.piece_served Proof.in_slot_served Proof.order_fits_served

theorem many_split {t : Tape} {m n i l j} (e : Large.manyBelowP t (n + m) i = some (l, j)) :
    ∃ k, Large.manyBelowP t m i = some (l.take m, k) ∧ Large.manyBelowP t n k = some (l.drop m, j) := by
  induction m generalizing i l with
  | zero => exact ⟨i, rfl, e⟩
  | succ m ih =>
    obtain ⟨x, k, l', rfl, e1, e2⟩ := manyWide_cons (n := n + m) e
    obtain ⟨k', e3, e4⟩ := ih e2
    exact ⟨k', by simp [Large.manyBelowP, e1, e3], e4⟩
theorem sixFrom_take (l : List ℕ) : sixFrom (l.take 6) = sixFrom l :=
  Finset.sum_congr rfl fun i hi => by
    have := Finset.mem_range.1 hi
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_take, this]

/-- The stream a gives the values y next, six for each of k terms. -/
def Left (k : ℕ) (a : mldsa.keccak.Stream × Bool) (y : List ℕ × Bool) : Prop :=
  a.2 = y.2 ∧ ∃ t i j, Gives a.1 t i ∧ Large.manyBelowP t (6 * k) i = some (y.1, j)
def padOf (y : List ℕ × Bool) : Six := signed y.2 (sixFrom y.1)
def later (n : ℕ) (y : List ℕ × Bool) : List ℕ × Bool := (y.1.drop n, y.2)

theorem pad_six_spec {k z ys} (x : seed_engine.large.Six) (v : Slice (mldsa.keccak.Stream × Bool)) (hx : IsSix x z)
    (hv : List.Forall₂ (Left (k + 1)) v.val ys) :
    list.pad_six x v ⦃ r v' => IsSix r (z + (ys.map padOf).sum) ∧ List.Forall₂ (Left k) v'.val (ys.map (later 6)) ⦄ := by
  have hl := hv.length_eq
  unfold list.pad_six list.pad_six_loop
  refine index_loop _ (fun o (s : seed_engine.large.Six × Slice (mldsa.keccak.Stream × Bool)) => IsSix s.1 (z + ((ys.take o).map padOf).sum) ∧
    s.2.val.length = ys.length ∧ ∀ i (h : i < s.2.val.length) (h' : i < ys.length),
      if i < o then Left k s.2.val[i] (later 6 ys[i]) else Left (k + 1) s.2.val[i] ys[i]) _ _ _ _ (by simp)
    ⟨by simpa using hx, hl, fun i h h' => by simpa using List.forall₂_iff_get.1 hv |>.2 i h h'⟩ ?_ ?_
  · rintro o it it' ⟨y, q⟩ ho e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have ho : o.val < ys.length := by simpa [hl] using ho
    have hq : o.val < q.val.length := by omega
    have h4 := h3 o.val hq ho
    rw [if_neg (lt_irrefl _)] at h4
    obtain ⟨hb, t, i, j, g, m⟩ := h4
    obtain ⟨n, m1, m2⟩ := many_split (n := 6 * k) (m := 6) (by rwa [← Nat.mul_succ])
    obtain ⟨⟨pad, s1⟩, ed, hp, g1⟩ := spec_imp_exists (drawSix _ g m1)
    rw [sixFrom_take] at hp
    obtain ⟨⟨a, back⟩, ea, rfl, rfl⟩ := spec_imp_exists (Slice.index_mut_usize_spec q o hq)
    have hs : o.val < (q.set o (s1, q.val[o.val].2)).val.length := by simpa using hq
    have keep : (q.set o (s1, q.val[o.val].2)).val.length = ys.length ∧ ∀ i (h : i < (q.set o (s1, q.val[o.val].2)).val.length) (h' : i < ys.length),
        if i < o.val + 1 then Left k (q.set o (s1, q.val[o.val].2)).val[i] (later 6 ys[i])
        else Left (k + 1) (q.set o (s1, q.val[o.val].2)).val[i] ys[i] := by
      refine ⟨by simpa using h2, fun a h h' => ?_⟩
      simp only [Slice.set_val_eq, List.getElem_set]
      by_cases c : o.val = a
      · subst c
        rw [if_pos (by omega), if_pos rfl]
        exact ⟨hb, t, n, j, g1, m2⟩
      · rw [if_neg c]
        have := h3 a (by omega) h'
        by_cases c' : a < o.val
        · rw [if_pos c'] at this; rwa [if_pos (by omega)]
        · rw [if_neg c'] at this; rwa [if_neg (by omega)]
    have sum : z + ((ys.take (o.val + 1)).map padOf).sum = z + ((ys.take o.val).map padOf).sum + padOf ys[o.val] := by
      rw [List.take_succ_eq_append_getElem ho, List.map_append, List.sum_append, add_assoc]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have es : Slice.index_usize (q.set o (s1, q.val[o.val].2)) o = ok (s1, q.val[o.val].2) := by
      rw [Shelf.slice_index_eq _ _ hs]; simp
    obtain ⟨⟨s0, b0⟩, e0⟩ : ∃ a, q.val[o.val] = a := ⟨_, rfl⟩
    rw [e0] at ea ed es keep hb
    simp only [list.pad_six_loop.body, e, bind_tc_ok, uncurry_apply_pair, ea, ed, es]
    dsimp only at hb
    split
    · rename_i c
      refine spec_bind (plusSix y pad h1 hp) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_, keep⟩
      rwa [sum, padOf, ← hb, c]
    · rename_i c
      refine spec_bind (minusSix y pad h1 hp) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_, keep⟩
      rw [sum, padOf, ← hb, Bool.eq_false_iff.2 c, signed]
      simpa [sub_eq_add_neg] using hr
  · rintro it it' ⟨y, q⟩ e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    simp only [list.pad_six_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, by rwa [List.take_of_length_le (by simp [hl])] at h1, List.forall₂_iff_get.2 ⟨by simpa using h2, fun i h h' => ?_⟩⟩
    have h'' : i < ys.length := by simpa using h'
    have := h3 i h h''
    rw [if_pos (by simp [hl, h''])] at this
    simpa using this

variable [X : Ext]
/-- The term of keeper g before its weight and pads. -/
def guardOf (o : Opened) (w : Waiting) (l : List Waiting) (g : ℕ) : Six :=
  w.σ.pointSix (keeperKeyAt w.index g) (2 ^ g) + (l.zipIdx.map fun x =>
    x.1.σ.pointSix (keeperBlindAt x.1.index g) 0 * inSix ((o.numbers[o.accept.length + x.2]! : Fp) - x.1.told)).sum

theorem guarded_spec {p j S w ws} (l : list.List) (seeds : Slice Seeds) (told : Slice U64) (g keepers : Usize) (hp : Served p)
    (hS : Signs p j S) (h : AreSeeds p j S seeds.val (w :: ws)) (ht : nats told.val = (w :: ws).map (·.told))
    (hP : RedP told.val) (hn : RedP l.numbers.val) (hl : l.accept.val.length + told.val.length ≤ l.numbers.val.length)
    (hk : keepers.val = late p + 1) (hg : g.val < late p + 1) :
    list.List.guarded l seeds told g keepers ⦃ r => IsSix r (guardOf (opened l) w (w :: ws) ((rising S).take (late p + 1))[g.val]!) ⦄ := by
  have hG := keepers_length hp hS
  have hr := wide_sizes hp
  have hu := @usize_big
  have hc : told.val.length = (w :: ws).length := by simpa using congrArg List.length ht
  have h0 : 0 < seeds.val.length := by rw [h.1]; simp
  have first := h.2 0 h0 (by simp)
  set G := (rising S).take (late p + 1) with eG
  have hgG : g.val < G.length := by omega
  have len (n) (a : n < seeds.val.length) : late p + 1 ≤ seeds.val[n].blinds.val.length ∧
      (n = 0 → seeds.val[n].blinds.val.length = 2 * (late p + 1)) := by
    have := congrArg List.length (h.2 n a (h.1 ▸ a)).blinds.2
    simp only [elsSix, List.length_map, List.length_append, ← eG, hG] at this
    refine ⟨by omega, fun c => ?_⟩
    rw [if_pos c, List.length_map, hG] at this
    omega
  rw [getElem!_pos G _ hgG]
  unfold list.List.guarded list.List.guarded_loop
  simp only [Shelf.slice_index_eq seeds 0#usize h0, bind_tc_ok, uncurry_apply_pair]
  step as ⟨i, hi⟩
  have hi' : i.val < seeds.val[0].blinds.val.length := by rw [(len 0 h0).2 rfl]; omega
  have start : IsSix (seeds.val[0].blinds.val[i.val]) (w.σ.pointSix (keeperKeyAt w.index G[g.val]) (2 ^ G[g.val])) := by
    refine isSix_at first.blinds.1 first.blinds.2 hi' ?_
    rw [if_pos rfl, List.getElem?_append_right (by simp only [List.length_map, ← eG]; omega)]
    simp only [List.length_map, ← eG, List.getElem?_map, show i.val - G.length = g.val by omega, List.getElem?_eq_getElem hgG]
    rfl
  erw [Shelf.index_eq' _ i hi']
  simp only [bind_tc_ok, uncurry_apply_pair]
  let f (x : Waiting × ℕ) : Six := x.1.σ.pointSix (keeperBlindAt x.1.index G[g.val]) 0 *
    inSix (((opened l).numbers[(opened l).accept.length + x.2]! : Fp) - x.1.told)
  refine index_loop _ (fun n (x : seed_engine.large.Six) => IsSix x (w.σ.pointSix (keeperKeyAt w.index G[g.val]) (2 ^ G[g.val]) +
    ((((w :: ws).zipIdx).take n).map f).sum)) _ _ _ _ (by simp) (by simpa using start) ?_ ?_
  · intro n it it' x hn' e hx
    have hn' : n.val < told.val.length := by simpa using hn'
    have hs : n.val < seeds.val.length := by rw [h.1]; omega
    have hw : n.val < (w :: ws).length := by omega
    have hz : n.val < (w :: ws).zipIdx.length := by simpa using hw
    have hb : g.val < seeds.val[n.val].blinds.val.length := by have := (len _ hs).1; omega
    have hv := l.numbers.property
    simp only [list.List.guarded_loop.body, e, bind_tc_ok, uncurry_apply_pair, Shelf.slice_index_eq _ _ hn', Shelf.slice_index_eq _ _ hs, Shelf.index_eq _ _ hb]
    step as ⟨a, ha⟩
    have ha : a.val = l.accept.val.length + n.val := by simpa using ha
    have ha' : a.val < l.numbers.val.length := by omega
    simp only [Shelf.index_eq' _ _ ha', bind_tc_ok, uncurry_apply_pair]
    have e1 : IsP l.numbers.val[a.val] ((opened l).numbers[(opened l).accept.length + n.val]! : ℕ) :=
      isP_of_val (by simp [opened, nats, ← ha, ha']) (by
        have := hn _ (List.getElem_mem ha'); simpa [opened, nats, ← ha, ha'] using this)
    have et : told.val[n.val].val = (w :: ws)[n.val].told := by
      have := congrArg (·[n.val]?) ht
      simpa only [nats, List.getElem?_map, List.getElem?_eq_getElem hn', List.getElem?_eq_getElem hw, Option.map_some, Option.some.injEq] using this
    have e2 : IsP told.val[n.val] ((w :: ws)[n.val].told : ℕ) := isP_of_val et (et ▸ hP _ (List.getElem_mem hn'))
    refine spec_bind (subP _ _ e1 e2) fun gap hgap => ?_
    have e3 : IsSix seeds.val[n.val].blinds.val[g.val] ((w :: ws)[n.val].σ.pointSix (keeperBlindAt (w :: ws)[n.val].index G[g.val]) 0) := by
      have b := (h.2 _ hs hw).blinds
      refine isSix_at b.1 b.2 hb ?_
      rw [List.getElem?_append_left (by simp only [List.length_map, ← eG]; omega)]
      simp only [← eG, List.getElem?_map, List.getElem?_eq_getElem hgG]
      rfl
    refine spec_bind (scaleSix _ _ e3 hgap) fun y hy => spec_bind (plusSix _ _ hx hy) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem hz, List.map_append, List.sum_append, ← add_assoc]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.getElem_zipIdx, zero_add, f]
    exact hr
  · intro it it' x e hx
    simp only [list.List.guarded_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rwa [List.take_of_length_le (by simp [hc])] at hx

theorem padSix_left {pads n f} {v : List (mldsa.keccak.Stream × Bool)} (hv : Reading v pads 0) (e : padSix pads n = some f) :
    ∃ ys, List.Forall₂ (Left n) v ys ∧ ∀ g, f g = ((ys.map (later (6 * g))).map padOf).sum := by
  obtain ⟨ys, e', rfl⟩ := Option.map_eq_some_iff.1 e
  clear e
  rename' e' => e
  refine ⟨ys, ?_, fun g => by simp [List.map_map, padOf, later, Function.comp_def]⟩
  induction hv generalizing ys with
  | nil => simp at e; subst e; exact .nil
  | cons h _ ih =>
    rw [List.mapM_cons] at e
    obtain ⟨y, e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨ys', e2, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨⟨a, b⟩, e3, rfl⟩ := Option.map_eq_some_iff.1 e1
    obtain rfl := Option.some.inj e
    exact .cons ⟨h.2, _, _, _, h.1, e3⟩ (ih _ e2)

omit X in
theorem keepers_eq (s : Signer) (o : Opened) (w : Waiting) (l : List Waiting) : let G := (rising o.signers).take (late s.share.group.profile + 1)
    o.keepers s w l = (padSix (o.pads s 2 o.accept.length) G.length).map fun f => .ok
      (if s.share.me.val ∈ G then { o with chain := chainKept o.chain (sixBytes (w.σ.ownSix (keeperKeyAt w.index s.share.me.val) (2 ^ s.share.me.val))) }
        else o, G.zipIdx.flatMap fun g => sixBytes (guardOf o w l g.1 * inSix (o.weightP s) + f g.2)) := by
  unfold Opened.keepers drawn guardOf
  dsimp only
  generalize padSix _ _ = y
  cases y <;> rfl

theorem keepers_spec (W : Words64) (s : Signer) (hs : ServedSigner s) (l : list.List) (seeds : Slice Seeds) (told : Slice U64)
    (out : alloc.vec.Vec U8) {w ws x} (hS : Signs s.share.group.profile s.share.me.val l.signers.val)
    (h : AreSeeds s.share.group.profile s.share.me.val l.signers.val seeds.val (w :: ws)) (ht : nats told.val = (w :: ws).map (·.told))
    (hP : RedP told.val) (hn : RedP l.numbers.val) (hl : l.accept.val.length + told.val.length ≤ l.numbers.val.length)
    (h16 : l.numbers.val.length ≤ 16) (ho : out.val.length < 2 ^ 50) (e : (opened l).keepers s w (w :: ws) = some x) :
    list.List.keepers l s seeds told out ⦃ l' r => ∃ y, x = .ok y ∧ opened l' = y.1 ∧ l' = { l with chain := l'.chain } ∧
      bytes r.val = bytes out.val ++ y.2 ∧ y.2.length = 37 * (late s.share.group.profile + 1) ⦄ := by
  have hp := hs.share.group.row
  have hG := keepers_length hp hS
  have hr := wide_sizes hp
  have hme := hs.share.me
  have hu := umax W
  have h0 : 0 < seeds.val.length := by rw [h.1]; simp
  set G := (rising l.signers.val).take (late s.share.group.profile + 1) with eG
  rw [keepers_eq, show (opened l).accept.length = l.accept.val.length by simp [opened], show (opened l).signers = l.signers.val from rfl,
    ← eG] at e
  obtain ⟨f, ef, rfl⟩ := Option.map_eq_some_iff.1 e
  clear e
  unfold list.List.keepers list.List.keepers_loop
  have lw := lateWord_val s.share.group.profile
  rw [late_run, bind_tc_ok]
  refine spec_bind (lagrangeP_spec _ _ (by omega)) fun weight hw => spec_bind (pads_spec W s hs l _ _ hS) fun pads hpads => ?_
  have hpads : Reading pads.val ((opened l).pads s 2 l.accept.val.length) 0 := by simpa [list.KEEPERS] using hpads
  obtain ⟨ys, hy, hf⟩ := padSix_left hpads ef
  step as ⟨n, hn'⟩
  let item (g : ℕ × ℕ) : Bytes := sixBytes (guardOf (opened l) w (w :: ws) g.1 * inSix ((opened l).weightP s) + f g.2)
  have len (k) : ((G.zipIdx.take k).flatMap item).length = 37 * (G.zipIdx.take k).length := by
    induction G.zipIdx.take k with
    | nil => rfl
    | cons a b ih => simp only [List.flatMap_cons, List.length_append, ih, item, sixBytes_length, List.length_cons]; omega
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec U8 => bytes r.val = bytes out.val ++ G.zipIdx.flatMap item) ?_ fun r hr' => ?_
  · refine index_loop _ (fun g (z : alloc.vec.Vec U8 × alloc.vec.Vec (mldsa.keccak.Stream × Bool)) =>
      bytes z.1.val = bytes out.val ++ (G.zipIdx.take g).flatMap item ∧
        List.Forall₂ (Left (G.length - g)) z.2.val (ys.map (later (6 * g)))) _ _ _ _ (by simp)
      ⟨by simp, by simpa [later] using hy⟩ ?_ ?_
    · rintro g it it' ⟨o, q⟩ hg e ⟨h1, h2⟩
      dsimp only at h1 h2
      have hg : g.val < G.length := by omega
      have hz : g.val < G.zipIdx.length := by simpa using hg
      simp only [list.List.keepers_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      step as ⟨k, hk⟩
      refine spec_bind (guarded_spec l seeds told g k hp hS h ht hP hn hl (by omega) (by omega)) fun a ha =>
        spec_bind (scaleSix _ _ ha hw) fun b hb => ?_
      simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
      rw [show G.length - g.val = G.length - (g.val + 1) + 1 by omega] at h2
      refine spec_bind (pad_six_spec b q.slice hb h2) fun ⟨c, q'⟩ ⟨hc, hq⟩ => ?_
      simp only [uncurry_apply_pair]
      have lo : o.val.length < 2 ^ 60 := by
        have := congrArg List.length h1
        simp only [bytes, List.length_map, List.length_append, len, List.length_take] at this
        omega
      refine spec_bind (encodeSix_spec W c o lo hc.1) fun o' ho' => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
      · dsimp only
        rw [ho', h1, hc.2, List.take_succ_eq_append_getElem hz, List.flatMap_append, List.append_assoc, ← hf, ← eG, getElem!_pos G _ hg]
        simp [item, Opened.weightP, opened]
      · simpa [later, List.map_map, Function.comp_def, mul_add, add_comm] using hq
    · rintro it it' ⟨o, q⟩ e ⟨h1, -⟩
      simp only [list.List.keepers_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp; omega)] at h1⟩
  · have total : (G.zipIdx.flatMap item).length = 37 * (late s.share.group.profile + 1) := by
      have := len G.zipIdx.length
      rwa [List.take_length, List.length_zipIdx, hG] at this
    refine spec_bind (rank_spec s hs l.signers hS) fun k hk => ?_
    have mem : s.share.me.val ∈ G ↔ k.val ≤ late s.share.group.profile := by
      obtain ⟨hk1, hk2⟩ := List.getElem?_eq_some_iff.1 hk
      rw [eG, List.mem_take_iff_getElem]
      refine ⟨fun ⟨i, hi, e⟩ => ?_, fun c => ⟨k.val, by omega, hk2⟩⟩
      have := (List.Nodup.getElem_inj_iff (rising_nodup l.signers.val)).1 (e.trans hk2.symm)
      omega
    split
    · rename_i c
      have c : s.share.me.val ∈ G := mem.2 (by scalar_tac)
      have key := (h.2 0 h0 (by simp)).key rfl c
      simp only [zeroize.Zeroizing.new, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Shelf.slice_index_eq seeds 0#usize h0]
      obtain ⟨i3, e3⟩ : ∃ i3, rule.KEEPER_KEY = ok i3 := by
        refine (spec_imp_exists (P := fun _ => True) ?_).imp fun _ h => h.1
        unfold rule.KEEPER_KEY; step*
      obtain ⟨b, eb, rfl⟩ := spec_imp_exists (holds_spec s i3)
      obtain ⟨v, ev, hv⟩ := spec_imp_exists (encodeSix_spec W seeds.val[0].own_key (alloc.vec.Vec.with_capacity U8 64#usize) (by simp) key.1)
      simp only [e3, eb, bind_tc_ok, uncurry_apply_pair, if_true]
      erw [ev]
      simp only [bind_tc_ok, uncurry_apply_pair]
      refine spec_bind (kept_spec _ _) fun a ha => (spec_ok _).2 ⟨_, rfl, ?_, rfl, hr', total⟩
      rw [if_pos c]
      simp only [opened, ha, deref_val, hv, key.2]
      simp
    · rename_i c
      have c : s.share.me.val ∉ G := fun m => c (by have := mem.1 m; scalar_tac)
      exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg c], rfl, hr', total⟩

end Refine.Frazil.Proof.Lists
