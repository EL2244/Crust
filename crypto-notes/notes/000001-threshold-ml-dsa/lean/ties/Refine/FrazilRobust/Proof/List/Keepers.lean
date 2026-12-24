import Refine.FrazilRobust.Proof.List.Picks
/-! # The terms for the keepers, the masked terms and the point of the response -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Lists
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.sources (Want Expanded)
open frazil_robust.holder (Holder)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Mldsa (read Gives)
open Refine.SeedEngine.Large (P)
open Refine.Frazil.Proof.Lists (mem_rising rising_sorted rising_nodup umax shl_one grown push_at deref_mut_spec mapM_take nats_at copy_eq
  try_inj bind_some pure_some pure_ok)
open Refine.Frazil.Shelf (index_eq index_eq' index_mut_eq index_mut_eq' slice_index_eq vec_ext bytes_eq ident_inj)
set_option linter.unusedSectionVars false

open frazil_robust.list (Seeds Pass)
open Refine.Frazil.Proof.Lists (Spot spot kSpots pSpots flat_split flat_length kSpots_length pSpots_length nats_take_succ kitAt_lt seedAt_spec
  keeperKeyAt_spec keeperBlindAt_spec bit_spec slice_mid own_pair isSix_at elK_at)

theorem rank_keeper {S j k f : ℕ} (hk : (rising S)[k]? = some j) : j ∈ (rising S).take (f + 1) ↔ k ≤ f := by
  obtain ⟨hk1, hk2⟩ := List.getElem?_eq_some_iff.1 hk
  rw [List.mem_take_iff_getElem]
  refine ⟨fun ⟨i, hi, e⟩ => ?_, fun c => ⟨k, by omega, hk2⟩⟩
  have := (List.Nodup.getElem_inj_iff (rising_nodup S)).1 (e.trans hk2.symm)
  omega
theorem drawn_mapM {α β : Type} (f : α → Option β) (l : List α) : l.mapM (fun a => drawn (f a)) = drawn (l.mapM f) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, List.mapM_cons, ih]; rcases f a with _ | _ <;> rcases l.mapM f with _ | _ <;> rfl
/-- The term of keeper g before its weight and pads. -/
def guardOf (aes : Cipher) (h : Holder) (o : Opened) (g : ℕ) : Six := let y := o.tale; let a := o.bodies.length
  y.keeperKey aes h.keys a g + ((List.range' a (y.numbers.length - a)).map fun i => y.keeperBlind aes h.keys i g * inSix ((o.numbers[i]! : Fp) - y.numbers[i]!)).sum
theorem isP_at {l : List U64} (h : Large.RedP l) {i : ℕ} (hi : i < l.length) : IsP l[i] ((nats l)[i]! : ℕ) :=
  Large.isP_of_val (nats_at l hi).symm (by rw [nats_at l hi]; exact h _ (List.getElem_mem hi))

variable [X : Ext]
theorem guarded_spec {aes} {h : Holder} (hh : FitHolder h) (l : list.List) (seeds : Slice Seeds) (g keepers : Usize) (m : Mid h.share.group h.keys.me.val l)
    (hs : Seeded' aes h (tale l.story) l.bodies.val.length seeds.val) (h0 : 0 < seeds.val.length)
    (hn : l.story.numbers.val.length = l.bodies.val.length + seeds.val.length) (hl : l.story.numbers.val.length ≤ l.numbers.val.length)
    (hk : keepers.val = h.share.group.profile.f.val + 1) (hg : g.val < h.share.group.profile.f.val + 1) : list.List.guarded l seeds g keepers ⦃ r =>
      IsSix r (guardOf aes h (raw l) ((rising l.story.signers.val).take (h.share.group.profile.f.val + 1))[g.val]!) ⦄ := by
  have hG := keepers_length hh.sizes m.signers
  have := hh.sizes.f; have hu := @usize_big; have := m.seats; have := m.numbers.1; have := m.picks.1
  have first := hs 0 h0
  set G := (rising l.story.signers.val).take (h.share.group.profile.f.val + 1) with eG
  have eG' : (rising (tale l.story).signers).take (h.share.group.profile.f.val + 1) = G := rfl
  have hgG : g.val < G.length := by omega
  have len (n) (a : n < seeds.val.length) : h.share.group.profile.f.val + 1 ≤ seeds.val[n].blinds.val.length ∧
      (n = 0 → seeds.val[n].blinds.val.length = 2 * (h.share.group.profile.f.val + 1)) := by
    have := congrArg List.length (hs n a).blinds.2
    simp only [elsSix, List.length_map, List.length_append, eG', hG] at this
    refine ⟨by omega, fun c => ?_⟩
    rw [if_pos c, List.length_map, hG] at this
    omega
  have seats : (tale l.story).seats.length = l.story.positions.val.length := by simp [tale]
  rw [getElem!_pos G _ hgG]
  unfold list.List.guarded list.List.guarded_loop
  simp only [slice_index_eq seeds 0#usize h0, bind_tc_ok, uncurry_apply_pair]
  step as ⟨i, hi⟩
  have hi' : i.val < seeds.val[0].blinds.val.length := by rw [(len 0 h0).2 rfl]; omega
  have start : IsSix (seeds.val[0].blinds.val[i.val]) ((tale l.story).keeperKey aes h.keys l.bodies.val.length G[g.val]) := by
    refine isSix_at first.blinds.1 first.blinds.2 hi' ?_
    rw [if_pos rfl, List.getElem?_append_right (by simp only [List.length_map, eG']; omega), Tale.keeperKey, wishSix, onSource_kept m.stocked (by omega)]
    simp only [List.length_map, eG', List.getElem?_map, show i.val - G.length = g.val by omega, List.getElem?_eq_getElem hgG]
    rfl
  erw [index_eq' _ i hi']
  simp only [bind_tc_ok, uncurry_apply_pair]
  let f (i : ℕ) : Six := (tale l.story).keeperBlind aes h.keys i G[g.val] * inSix (((nats l.numbers.val)[i]! : Fp) - (nats l.story.numbers.val)[i]!)
  refine index_loop _ (fun n (x : seed_engine.large.Six) => IsSix x ((tale l.story).keeperKey aes h.keys l.bodies.val.length G[g.val] +
    ((List.range' l.bodies.val.length n).map f).sum)) _ _ _ _ (by simp) (by simpa using start) ?_ ?_
  · intro n it it' x hn' e hx
    have hn' : n.val < seeds.val.length := by simpa using hn'
    have hb : g.val < seeds.val[n.val].blinds.val.length := by have := (len _ hn').1; omega
    simp only [list.List.guarded_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_index_eq _ _ hn', index_eq _ _ hb]
    step as ⟨a, ha⟩
    have ha : a.val = l.bodies.val.length + n.val := by simpa using ha
    simp only [index_eq' l.numbers a (by omega), bind_tc_ok]
    step as ⟨a', ha'⟩
    obtain rfl : a = a' := UScalar.eq_of_val_eq (by simpa [ha] using ha'.symm)
    simp only [index_eq' l.story.numbers a (by omega), bind_tc_ok]
    refine spec_bind (Large.subP _ _ (isP_at m.numbers.2 _) (isP_at m.told _)) fun gap hgap => ?_
    have e3 : IsSix seeds.val[n.val].blinds.val[g.val] ((tale l.story).keeperBlind aes h.keys a.val G[g.val]) := by
      have b := (hs _ hn').blinds
      refine isSix_at b.1 b.2 hb ?_
      rw [List.getElem?_append_left (by simp only [List.length_map, eG']; omega), Tale.keeperBlind, wishSix, onSource_kept m.stocked (by omega), ha]
      simp only [eG', List.getElem?_map, List.getElem?_eq_getElem hgG]
      rfl
    refine spec_bind (Large.scaleSix _ _ e3 hgap) fun y hy => spec_bind (Large.plusSix _ _ hx hy) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.range'_1_concat, List.map_append, List.sum_append, ← add_assoc, ← ha]
    simpa [f] using hr
  · intro it it' x e hx
    simp only [list.List.guarded_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    simpa [guardOf, raw, tale, hn, f] using hx

theorem keepers_spec {aes} (W : Words64) {h : Holder} (hh : FitHolder h) (l : list.List) (seeds : Slice Seeds) (out : alloc.vec.Vec U8) {x}
    (m : Mid h.share.group h.keys.me.val l) (hs : Seeded' aes h (tale l.story) l.bodies.val.length seeds.val) (h0 : 0 < seeds.val.length)
    (hn : l.story.numbers.val.length = l.bodies.val.length + seeds.val.length) (hl : l.story.numbers.val.length ≤ l.numbers.val.length)
    (ho : out.val.length < 2 ^ 50) (hp : ∀ x ∈ (raw l).sent[2]?, x.p.length < 2 ^ 30) (e : (raw l).keepers aes h = some x) :
    list.List.keepers l h seeds out ⦃ l' r => ∃ y b, x = .ok (y, b ++ tagOf (raw l).tale.d l.bodies.val.length h.keys.me.val 2 y.chain) ∧ raw l' = y ∧
      l' = { l with chain := l'.chain, sent := l'.sent } ∧ Reduced l' ∧ bytes r.val = bytes out.val ++ b ∧ b.length ≤ 37 * 9 ⦄ := by
  have hG := keepers_length hh.sizes m.signers
  have := hh.sizes.f; have hu := umax W; have := m.seats; have := m.numbers.1; have := m.picks.1
  set G := (rising l.story.signers.val).take (h.share.group.profile.f.val + 1) with eG
  obtain ⟨z, ez, e⟩ := drawn_bind e
  have lb : (raw l).bodies.length = l.bodies.val.length := by simp [raw]
  change (raw l).padded h 2 _ ⟨[], G.map fun g => guardOf aes h (raw l) g * inSix ((raw l).weightP h)⟩ = _ at ez
  rw [lb] at ez e
  unfold list.List.keepers list.List.keepers_loop0 list.List.keepers_loop1
  simp only [group_eq, me_eq, bind_tc_ok]
  refine spec_bind (Large.lagrangeP_spec _ _ hh.terms.2.2.2.1) fun weight hw => ?_
  refine spec_bind (Usize.add_spec (by simp; omega)) fun n0 _ => spec_bind (Usize.add_spec (by simp; omega)) fun n hn' => ?_
  have hn' : n.val = h.share.group.profile.f.val + 1 := hn'
  refine spec_bind (index_loop _ (fun k (v : alloc.vec.Vec seed_engine.large.Six) => RedSix v.val ∧ elsSix v.val = (G.take k).map fun g =>
    guardOf aes h (raw l) g * inSix ((raw l).weightP h)) (fun v => RedSix v.val ∧ elsSix v.val = G.map fun g =>
    guardOf aes h (raw l) g * inSix ((raw l).weightP h)) _ _ _ (by simp) ⟨nofun, rfl⟩ ?_ ?_) fun terms ⟨t1, t2⟩ => ?_
  · rintro g it it' v hg e ⟨h1, h2⟩
    have hg' : g.val < G.length := by omega
    have lv : v.val.length ≤ 9 := by have := congrArg List.length h2; simp [elsSix] at this; omega
    simp only [list.List.keepers_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (Usize.add_spec (by simp; omega)) fun k hk => ?_
    refine spec_bind (guarded_spec hh l seeds g k m hs h0 hn hl hk (by omega)) fun a ha => spec_bind (Large.scaleSix _ _ ha hw) fun b hb =>
      spec_bind (push_at W _ _ (by omega)) fun w ew => (spec_ok _).2 ⟨_, rfl, fun x hx => ?_, ?_⟩
    · exact (List.mem_append.1 (ew ▸ hx)).elim (h1 x) fun q => List.mem_singleton.1 q ▸ hb.1
    · rw [ew, elsSix, List.map_append, ← elsSix, h2, List.take_succ_eq_append_getElem hg', List.map_append, List.map_singleton, hb.2, ← eG, getElem!_pos G _ hg']
      rfl
  · rintro it it' v e q
    simp only [list.List.keepers_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by omega)] at q⟩
  have lt : terms.val.length = G.length := by simpa [elsSix] using congrArg List.length t2
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair, ct.open_slice]
  refine spec_bind (pad_p_spec W hh l m.signers story.KEEPERS l.bodies.len terms.slice (by simp [story.KEEPERS, OverP]) t1 (y := z)
    (by erw [t2]; simpa [story.KEEPERS] using ez)) fun s ⟨s1, s2, s3⟩ => ?_
  have ls : s.val.length ≤ 9 := by rw [s1]; show terms.val.length ≤ 9; omega
  refine spec_bind (index_loop _ (fun k (r : alloc.vec.Vec U8) => r.val.length = out.val.length + 37 * k ∧
    bytes r.val = bytes out.val ++ (elsSix (s.val.take k)).flatMap sixBytes) (fun r => bytes r.val = bytes out.val ++ (elsSix s.val).flatMap sixBytes)
    _ _ _ (by simp) ⟨rfl, by simp [elsSix]⟩ ?_ ?_) fun r hr => ?_
  · rintro j it it' r hj e ⟨h1, h2⟩
    have hj : j.val < s.val.length := by simpa using hj
    simp only [list.List.keepers_loop1.body, e, bind_tc_ok, uncurry_apply_pair, index_eq (⟨s⟩ : alloc.vec.Vec _) j hj]
    refine spec_bind (Large.encodeSix_spec W _ r (by omega) (s2 _ (List.getElem_mem hj))) fun y hy =>
      (spec_ok _).2 ⟨_, rfl, by rw [grown hy, Large.sixBytes_length]; omega, ?_⟩
    rw [hy, h2, List.take_succ_eq_append_getElem hj]; simp [elsSix, -List.map_take, -List.take_append_getElem]
  · rintro it it' r e ⟨-, h2⟩
    simp only [list.List.keepers_loop1.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa using h2⟩
  have hi : (UScalar.cast .Usize story.KEEPERS).val = 2 := by simp [story.KEEPERS]
  generalize UScalar.cast .Usize story.KEEPERS = i at hi
  have li : i.val < l.sent.val.length := by simp [hi]
  have lp : l.sent.val[i.val].p.val.length < 2 ^ 30 := by
    simpa [both, elsSix] using hp (both l.sent.val[i.val]) (by simp [raw, ← hi, List.getElem?_eq_getElem li])
  simp only [array_mut (n := 5#usize) _ i (by simp [hi]), bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (extend_spec' _ (fun _ => rfl) _ _ (by simp; omega)) fun v ev => ?_
  have sent : (l.sent.set i { l.sent.val[i.val] with p := v }).val.map both = (raw l).sent.modify 2 (· ++ z) := by
    rw [← hi]; refine sent_set _ i (by omega) _ _ ?_
    show Both.mk _ _ = Both.mk _ _
    simp [s3, ev, both, elsSix]
  have red : ∀ x ∈ (l.sent.set i { l.sent.val[i.val] with p := v }).val, RedSix x.p.val := red_set m.red.2.1 i fun x hx =>
    (List.mem_append.1 (ev ▸ hx)).elim (m.red.2.1 _ (List.getElem_mem li) x) fun q => s2 x (by simpa using q)
  have bz : z.bytes = (elsSix s.val).flatMap sixBytes ∧ z.bytes.length ≤ 37 * 9 := by
    rw [s3]; simp only [Both.bytes, List.flatMap_nil, List.nil_append, flatSix_length, elsSix, List.length_map, true_and]; omega
  refine spec_bind (rank_spec h hh _ m.signers.2.2) fun k hk => ?_
  have mem := rank_keeper (f := h.share.group.profile.f.val) hk
  cases pure_some.1 e
  split <;> rename_i c
  · have c : h.keys.me.val ∈ G := mem.2 (by scalar_tac)
    have key := (hs 0 h0).key rfl c
    obtain ⟨ru, er⟩ := shift_ok 27#i32 (by simp)
    simp only [zeroize.Zeroizing.new, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, rule.KEEPER_KEY, er, holds_eq,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, slice_index_eq seeds 0#usize h0, if_true, bind_assoc]
    refine spec_bind (Large.encodeSix_spec W _ _ (by simp) key.1) fun v hv => spec_bind (Frazil.Proof.kept_spec _ _) fun a ha =>
      (spec_ok _).2 ⟨_, _, rfl, ?_, rfl, ⟨red, m.red.2.2⟩, bz.1 ▸ hr, bz.2⟩
    erw [if_pos c, onSource_kept m.stocked (by simp [tale]; omega)]
    simp only [raw, sent, ha, deref_val]
    erw [hv, key.2]; rfl
  · have c : h.keys.me.val ∉ G := fun q => c (by have := mem.1 q; scalar_tac)
    refine (spec_ok _).2 ⟨_, _, rfl, ?_, rfl, ⟨red, m.red.2.2⟩, bz.1 ▸ hr, bz.2⟩
    erw [if_neg c]
    simp only [raw, sent]; rfl

theorem mask_spec (W : Words64) {h : Holder} (hh : FitHolder h) (l : list.List) (w : U64) (i : Usize) (m : Mid h.share.group h.keys.me.val l)
    (hw : IsP w ((raw l).weightP h)) (hi : i.val < l.numbers.val.length) {y}
    (e : (raw l).padded h 4 i.val ⟨[], [inSix ((raw l).weightP h * ((raw l).numbers[i.val]! : ℕ))]⟩ = some y) :
    list.List.mask l h w i ⦃ r => r.val < P ∧ y.p = [inSix (resP r)] ⦄ := by
  obtain ⟨v, rfl⟩ := padded_const e
  unfold list.List.mask
  rw [index_eq _ i hi, bind_tc_ok]
  refine spec_bind (Large.mulP _ _ hw (isP_at m.numbers.2 hi)) fun a ha => spec_bind (Large.embedSix_spec a ha.1) fun s hs => ?_
  simp only [lift, bind_tc_ok, Array.to_slice_mut, uncurry_apply_pair]
  refine spec_bind (pad_p_spec W hh l m.signers story.MASK i _ (by simp [story.MASK, OverP]) (by simpa [RedSix] using hs.1) (y := ⟨[], [inSix v]⟩)
    (by rw [← e]; simp [story.MASK, elsSix, hs.2, ha.2, raw])) fun t ⟨t1, t2, t3⟩ => ?_
  obtain ⟨u, eu⟩ := List.length_eq_one_iff.1 (show t.val.length = 1 by simpa using t1)
  have := coeff_of (a := u) (v := v) ⟨t2 u (by simp [eu]), by simpa [eu, elsSix] using t3.symm⟩
  refine spec_bind (Array.index_usize_spec _ _ (by simp)) fun u' eu' => spec_bind (Array.index_usize_spec _ _ (by simp)) fun r er => (spec_ok _).2 ?_
  obtain rfl : u' = u := by rw [eu']; simp [Array.from_slice, eu]
  exact er ▸ ⟨this.1, by rw [← this.2]; rfl⟩

theorem masks_spec (W : Words64) {h : Holder} (hh : FitHolder h) (st : stock.Stock) (l : list.List) (a : Usize) (c : ℕ) (out : alloc.vec.Vec U8) {x}
    (m : Mid h.share.group h.keys.me.val l) (hc : l.picks.val.length = a.val + c) (ho : out.val.length < 2 ^ 50)
    (hp : ∀ x ∈ (raw l).sent[4]?, x.p.length < 2 ^ 30) (e : (raw l).masks h a.val c = some x) : list.List.masks l h st a out ⦃ l' st' r =>
      ∃ y, x = .ok y ∧ raw l' = y.1 ∧ l'.held = false ∧ Reduced l' ∧ st'.val = (raw l).marked st.val a.val c ∧ bytes r.val = bytes out.val ++ y.2 ⦄ := by
  have := m.seats; have := m.numbers.1; have := m.picks.1; have := umax W
  obtain ⟨all, ea, rfl⟩ : ∃ all, (List.range' a.val c).mapM (fun n => (raw l).padded h 4 n ⟨[], [inSix ((raw l).weightP h * ((raw l).numbers[n]! : ℕ))]⟩) =
      some all ∧ x = .ok (((raw l).show' 4 ⟨[], all.flatMap (·.p)⟩).1, pack 49 ((all.flatMap (·.p)).map fun y => (sixCoeffs y)[0]!)) := by
    rw [Opened.masks, drawn_mapM] at e
    obtain ⟨all, ea, e⟩ := drawn_bind e
    exact ⟨all, ea, pure_some.1 e⟩
  obtain ⟨la, get⟩ := mapM_take ea
  rw [List.length_range'] at la
  unfold list.List.masks list.List.masks_loop
  simp only [me_eq, bind_tc_ok]
  refine spec_bind (Large.lagrangeP_spec _ _ hh.terms.2.2.2.1) fun w hw => spec_bind (Usize.sub_spec (by simp; omega)) fun n hn => ?_
  have hi : (UScalar.cast .Usize story.MASK).val = 4 := by simp [story.MASK]
  let I (k : ℕ) (x : Array story.Open 5#usize × stock.Stock × alloc.vec.Vec U64) : Prop := x.2.1.val = (raw l).marked st.val a.val k ∧
    Large.RedP x.2.2.val ∧ (x.2.2.val.map fun v => inSix (resP v)) = (all.take k).flatMap (·.p) ∧ x.2.2.val.length = k ∧ (∀ y ∈ x.1.val, RedSix y.p.val) ∧
    x.1.val.map both = (raw l).sent.modify 4 (· ++ ⟨[], (all.take k).flatMap (·.p)⟩)
  refine spec_bind (index_loop _ (fun k x => a.val ≤ k ∧ I (k - a.val) x) (I c) _ _ _ (by simp; omega)
    ⟨le_rfl, by simp [Opened.marked], nofun, by simp, by simp, m.red.2.1, ?_⟩ ?_ ?_) ?_
  · rw [Nat.sub_self, show (fun x : Both => x ++ ⟨[], (all.take 0).flatMap (·.p)⟩) = id from funext fun ⟨_, _⟩ => by show Both.mk _ _ = _; simp,
      List.modify_id]; rfl
  · rintro i it it' ⟨s, t, v⟩ hi' e ⟨h0, h1, h2, h3, h4, h5, h6⟩
    have hi' : i.val < l.picks.val.length := by simpa using hi'
    dsimp only at h1 h2 h3 h4 h5 h6
    obtain ⟨b, hb, eb⟩ := get (i.val - a.val) (by simp; omega)
    rw [List.getElem_range', one_mul, Nat.add_sub_cancel' h0] at hb
    simp only [list.List.masks_loop.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ i (show i.val < l.positions.val.length by omega), lift]
    refine spec_bind (((stocks_holds.2.2.2.2.2 t).2.1 _).2.2.2 _).2 fun t' et => spec_bind (mask_spec W hh { l with sent := s } w i
      ⟨⟨m.red.1, h5, m.red.2.2⟩, m.signers, m.stocked, m.seats, m.points, m.picks, m.numbers, m.shown, m.told⟩ hw (by dsimp only; omega) hb)
      fun z ⟨z1, z2⟩ => spec_bind (push_at W _ _ (by omega)) fun v' ev => ?_
    generalize UScalar.cast .Usize story.MASK = j at hi
    have lj : j.val < s.val.length := by simp [hi]
    have lp : s.val[j.val].p.val.length < 2 ^ 31 := by
      have := congrArg (·[4]?) h6
      simp only [List.getElem?_modify_eq, ← hi, List.getElem?_map, List.getElem?_eq_getElem lj, Option.map_some, Option.map_eq_map] at this
      obtain ⟨u, eu, e⟩ := Option.map_eq_some_iff.1 this.symm
      have := hp u (hi ▸ eu)
      have := congrArg (·.p.length) e
      simp only [append_p, List.length_append, ← h3, List.length_map, both, elsSix] at this
      omega
    simp only [array_mut (n := 5#usize) _ j (by simp [hi]), bind_tc_ok, uncurry_apply_pair]
    have step : i.val + 1 - a.val = i.val - a.val + 1 := by omega
    have more : (all.take (i.val - a.val + 1)).flatMap (·.p) = (all.take (i.val - a.val)).flatMap (·.p) ++ [inSix (resP z)] := by
      rw [List.take_add_one, eb, List.flatMap_append, ← z2]; simp
    refine spec_bind (Large.embedSix_spec z z1) fun u hu => spec_bind (push_at W _ _ (by omega)) fun q eq =>
      (spec_ok _).2 ⟨_, rfl, by omega, ?_, ?_, by rw [step, more, ev, List.map_append, h3]; rfl, by simp [ev, h4, step], red_set h5 j fun x hx => ?_, ?_⟩
    · rw [et, h1, step, Opened.marked, Opened.marked, List.take_succ_eq_append_getElem (by simp [raw, Desk.pairs]; omega), List.foldl_append]
      simp [raw, Desk.pairs, Nat.add_sub_cancel' h0]
    · exact ev ▸ fun x hx => (List.mem_append.1 hx).elim (h2 x) fun hx => List.mem_singleton.1 hx ▸ z1
    · exact (List.mem_append.1 (eq ▸ hx)).elim (h5 _ (List.getElem_mem lj) x) fun q => List.mem_singleton.1 q ▸ hu.1
    · rw [sent_set s j (by omega) _ ⟨[], [inSix (resP z)]⟩ (by show Both.mk _ _ = Both.mk _ _; simp [eq, both, elsSix, hu.2]), h6, hi,
        List.modify_modify_eq, step, more]
      congr 1; funext ⟨_, _⟩; show Both.mk _ _ = Both.mk _ _; simp
  · rintro it it' ⟨s, t, v⟩ e ⟨-, q⟩
    simp only [list.List.masks_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [show l.picks.len.val - a.val = c by simp; omega] at q⟩
  · rintro ⟨s, t, v⟩ ⟨h1, h2, h3, h4, h5, h6⟩
    rw [List.take_of_length_le la.le] at h3 h6
    dsimp only at h1 h2 h3 h4 h5 h6
    refine spec_bind (Large.putP_spec W out v.deref (by omega) (by simp; omega) (by simpa using h2)) fun r hr =>
      (spec_ok _).2 ⟨_, rfl, by simp only [raw, h6]; rfl, m.red.1, ⟨h5, m.red.2.2⟩, h1, ?_⟩
    rw [hr, ← h3, deref_val, List.map_map, nats]
    congr 2
    refine List.map_congr_left fun x hx => ?_
    have : sixCoeffs (inSix (resP x)) = [x.val, 0, 0, 0, 0, 0] := by
      rw [← Large.sixCoeffs_sixFrom (l := [x.val, 0, 0, 0, 0, 0]) rfl (by simpa [Large.P_pos] using h2 x hx)]
      simp [sixFrom, Finset.sum_range_succ, Large.inSix_resP]
    simp [this]

end Refine.FrazilRobust.Proof.Lists
