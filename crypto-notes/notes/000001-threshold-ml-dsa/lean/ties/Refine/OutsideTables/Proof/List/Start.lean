import Refine.OutsideTables.Proof.List.Pads
/-! # List, Seeds and Show -/
noncomputable section
namespace Refine.OutsideTables.Proof.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.forms (Both)
open outside_tables.list (Lasting Attempt Step)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Large (P Fp)
open Refine.Frazil (signed residues chunk Chosen Try must drawn Sized)

/-! ## The monad of steps -/
section
variable {α β : Type}
theorem run_must (e) (x : Option α) (f : α → Try β) : (must e x >>= f).run = x.elim (some (.error e)) fun a => (f a).run := by cases x <;> rfl
theorem run_drawn (x : Option α) (f : α → Try β) : (drawn x >>= f).run = x.bind fun a => (f a).run := by cases x <;> rfl
theorem run_need (c e) (f : Unit → Try β) : (liftM (need c e) >>= f : Try β).run = if c then (f ()).run else some (.error e) := by
  unfold need; split <;> rfl
theorem run_pure (a : β) : (pure a : Try β).run = some (.ok a) := rfl
theorem forall₂_at {R : α → β → Prop} {l m} (h : List.Forall₂ R l m) {i : ℕ} {y} (e : m[i]? = some y) : ∃ hi : i < l.length, R l[i] y := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 e
  exact ⟨h.length_eq ▸ hi, (List.forall₂_iff_get.1 h).2 i _ hi⟩
theorem forall₂_set {R : α → β → Prop} {l m} (h : List.Forall₂ R l m) (i : ℕ) {a b} (r : R a b) : List.Forall₂ R (l.set i a) (m.set i b) := by
  induction h generalizing i with
  | nil => simp
  | cons x _ ih => cases i with
    | zero => exact .cons r ‹_›
    | succ i => exact .cons x (ih i)
theorem two (a : Array α 2#usize) : ∃ u v, a.val = [u, v] ∧ a.index_usize 0#usize = ok u ∧ a.index_usize 1#usize = ok v := by
  have := a.property
  match h : a.val, this with
  | [u, v], _ => exact ⟨u, v, rfl, by simp [Array.index_usize, h], by simp [Array.index_usize, h]⟩
theorem set_same (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) : v.set i v.val[i.val] = v := alloc.vec.Vec.ext _ _ (by simp)
end
theorem same_bytes {N : Usize} (a : Array U8 N) (b : Slice U8) :
    Array.Insts.CoreCmpPartialEqSlice.eq core.cmp.PartialEqU8 a b = ok (decide (bytes a.val = bytes b.val)) := by
  unfold Array.Insts.CoreCmpPartialEqSlice.eq
  simp only [bytes_inj, core.cmp.sameList, core.cmp.listEq_lawful core.cmp.PartialEqU8 fun x y => by simp [core.cmp.impls.PartialEqU8.eq]]
  split
  · rfl
  · rw [decide_eq_false fun e => by simp_all]

theorem fit_put {p o i x} (h : FitList p o) (hx : FitPlace p x) : FitList p (o.put i x) :=
  ⟨h.coin, by simpa [Opened.put] using h.places.1, by simpa [Opened.put] using h.places.2.1, fun y hy =>
    (List.mem_or_eq_of_mem_set hy).elim (h.places.2.2 y) fun e => e ▸ hx⟩
theorem is_put {s l o} (h : IsList s l o) (i : Usize) {a x} (r : IsPlace s a x) :
    IsList s { l with positions := l.positions.set i a } (o.put i.val x) :=
  ⟨h.coin, h.view, h.key, by simpa [Opened.put] using forall₂_set h.places i.val r⟩
/-- What the code reads at a position. -/
theorem place_at {s a x} (h : IsPlace s a x) : ∃ n₀ n₁ t₀ t₁, a.names.index_usize 0#usize = ok n₀ ∧ a.names.index_usize 1#usize = ok n₁ ∧
    a.turns.index_usize 0#usize = ok t₀ ∧ a.turns.index_usize 1#usize = ok t₁ ∧ item n₀ = x.attempt ∧ item n₁ = x.kit ∧
    t₀.val = x.turns.1 ∧ t₁.val = x.turns.2 := by
  obtain ⟨n₀, n₁, e, a0, a1⟩ := two a.names
  obtain ⟨t₀, t₁, e', b0, b1⟩ := two a.turns
  have := h.names
  simp only [e, e', List.map_cons, List.map_nil, nats, List.cons.injEq, and_true] at this
  exact ⟨n₀, n₁, t₀, t₁, a0, a1, b0, b1, this.1.1, this.1.2, this.2.1, this.2.2⟩

variable (W : Words64) {s : Lasting} (hs : FitLasting s)
include W hs
theorem keepers_call (t i : Usize) (ht : t.val < s.record.profile.m.val) (hi : i.val < 512) :
    Profile.keepers_of s.record.profile t i ⦃ r => nats r.val = keepersOf s.record.profile t.val i.val ∧ r.val.length = keepers s.record.profile ∧
      ∀ k (h : k < r.val.length), r.val[k].val = (keepersOf s.record.profile t.val i.val)[k]! ∧ r.val[k].val < s.record.profile.m.val ⦄ := by
  have z := sizes hs.record.row
  refine spec_mono (keepers_of_spec W hs.record.row t i (by omega) (by omega)) fun r e => ⟨e, ?_, fun k h => ⟨nats_at e h, ?_⟩⟩
  · rw [← nats_length, e, keepersOf, arc_length]
  · have : r.val[k].val ∈ nats r.val := List.mem_map_of_mem (List.getElem_mem h)
    exact arc_lt (by omega) (e ▸ this : r.val[k].val ∈ keepersOf ..)

variable {l : list.List} {o : Opened} (hl : IsList s l o) (fit : FitList s.record.profile o)
include hl fit
theorem start_spec (out : alloc.vec.Vec U8) (ho : out.val.length < 2 ^ 40) {y} (e : o.listed s = some y) :
    list.List.start l s out ⦃ r => bytes r.val = bytes out.val ++ y ⦄ := by
  have z := sizes hs.record.row
  obtain ⟨c1, c2, c3⟩ := hl.coin
  have ei : l.coin.index.val = o.coin.index := congrArg Item.index c1
  have f := fit.coin
  unfold list.List.start
  refine spec_bind (keepers_call W hs _ _ (by omega) (by omega)) fun K ⟨_, lK, hK⟩ => ?_
  rw [c2, ei] at hK
  have n : (alloc.vec.Vec.len K).val = keepers s.record.profile := by simp [lK]
  refine spec_bind (zeros_spec W (l := (0, keepers s.record.profile)) (by simp) (by dsimp only; omega) _ (n ▸ lens_make _ _)) fun x hx => ?_
  generalize hg : (fun k : ℕ => drawK (stream (layerAt s)[(o.coinKeepers s)[k]!]! (.hand o.coin) 10 (o.coinKeepers s)[k]! s.me.val) 0 0) = g
  refine spec_bind (Pₘ := fun r => Has (0, keepers s.record.profile) r (0, g)) ?_ fun x1 h1 => ?_
  · unfold list.List.start_loop
    refine index_loop _ (fun k (r : Both) => Has (0, keepers s.record.profile) r (0, fun c => if c < k then g c else 0)) _ _ _ _ (by simp)
      (has_congr hx (by simp) (by simp)) ?_ ?_
    · intro k it it' r hk e h
      have hk : k.val < K.val.length := by simpa using hk
      have lr : r.k.val.length = keepers s.record.profile := has_k h
      simp only [list.List.start_loop.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
      step as ⟨a, ha⟩
      obtain ⟨k1, k2⟩ := ha ▸ hK k.val hk
      refine spec_bind (key_at _ a (by rw [hs.layer]; omega)) fun key hkey => ?_
      step as ⟨b, hb⟩
      refine spec_bind (stream_spec W ..) fun t ht => ?_
      step as ⟨k', hk'⟩
      refine spec_bind (lend_range _ k k' (by omega) (by omega)) fun ⟨u, back⟩ ⟨eu, bu⟩ => spec_bind (mix_k_spec W ht u) fun ⟨_, w⟩ ⟨hw, _⟩ => ?_
      have h2 : elsK r.k.val = (List.range (keepers s.record.profile)).map fun c => if c < k.val then g c else 0 := h.2
      have eu : elsK u.val = [0] := by
        rw [eu, elsK, List.map_take, List.map_drop, ← elsK, h2, hk', Nat.add_sub_cancel_left, window _ (by omega)]; simp
      have hw : elsK w.val = (List.range 1).map fun _ => g k.val := by
        rw [hw, eu, hkey, show b = a by rw [ha, hb], k1, ← hg, show streams.SEED.val = 10 by simp [streams.SEED]]
        simp [home, c1, layerAt, Opened.coinKeepers]
      refine (spec_ok _).2 ⟨_, rfl, h.1, ?_⟩
      show elsK (back w).val = _
      rw [bu _ (by simpa [elsK, hk'] using congrArg List.length hw), elsK, List.map_append, List.map_append, List.map_take, List.map_drop,
        ← elsK, ← elsK, hw, h2, hk', splice _ _ (by omega)]
      refine List.map_congr_left fun j _ => ?_
      by_cases c : j = k.val
      · simp [c]
      · rw [if_neg (by omega)]; exact if_congr (by omega) rfl rfl
    · intro it it' r e h
      simp only [list.List.start_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, has_congr h (by simp) fun i hi => if_pos (n ▸ hi)⟩
  refine spec_bind (lift_spec _) fun ⟨e0, b0⟩ q => ?_
  obtain rfl : e0 = (Array.to_slice_mut (Std.Array.empty U32)).1 := congrArg Prod.fst q
  refine spec_bind (pad_alone W hs l hl.view.1 _ _ _ x1 h1 (y := y) ?_) fun ⟨x2, _⟩ ⟨w, h2, ew⟩ => ?_
  · rw [hl.view.2.2.1, ← hg, show view.LIST.val = 0 by simp [view.LIST]]; exact e
  · exact ew ▸ put_spec W (by simp) (by dsimp only; omega) out h2 (by omega)

theorem seeds_spec (out) (told : Slice U8) (hb : told.val.length = 32 * keepers s.record.profile) {y} (e : (o.seeded s (bytes told.val)).run = some y) :
    list.List.impl.seeds l s told ⦃ r l' => Stepped s l out r l' out (y.map (·, [])) ⦄ := by
  have z := sizes hs.record.row
  obtain ⟨c1, c2, c3⟩ := hl.coin
  have ei : l.coin.index.val = o.coin.index := congrArg Item.index c1
  have f := fit.coin; have big := usize_big
  have lc : l.commitments.val.length = 64 * keepers s.record.profile := by rw [← bytes_length, c3, f.2.2]
  have sd := hl.view.2.2.2
  simp only [Opened.seeded, run_need, run_pure] at e
  unfold list.List.impl.seeds
  refine spec_bind (keepers_call W hs _ _ (by omega) (by omega)) fun K ⟨_, lK, hK⟩ => ?_
  rw [c2, ei] at hK
  cases es : l.seeds with
  | some _ =>
    rw [if_neg (by rw [← sd, es]; simp)] at e; cases e
    exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
  | none =>
  rw [if_pos (by rw [← sd, es]; rfl)] at e
  simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, if_false, lasting_holds, passed_eq, bind_tc_ok, if_true]
  refine spec_bind (Pₘ := fun r => r = true ↔ ∀ k < keepers s.record.profile,
    commitTo (kidAt s) o.coin (o.coinKeepers s)[k]! (chunk 32 (bytes told.val) k) = chunk 64 o.sealed k) ?_ fun good hg => ?_
  · unfold list.List.impl.seeds_loop
    refine spec_mono (all_loop _ (fun k => commitTo (kidAt s) o.coin (o.coinKeepers s)[k]! (chunk 32 (bytes told.val) k) = chunk 64 o.sealed k)
      _ _ _ (by simp) ?_ ?_) fun r h => by simpa [lK] using h
    · intro k it it' x _ hk e
      have hk : k.val < K.val.length := by simpa using hk
      simp only [list.List.impl.seeds_loop.body, e, bind_tc_ok, same_bytes]
      step as ⟨a, ha⟩
      step as ⟨i4, h4⟩
      step as ⟨i5, h5⟩
      step as ⟨i6, h6⟩
      refine spec_bind (slice_range told i4 i6 (len := 32) (by omega) (by omega)) fun u ⟨hu, _⟩ => spec_bind (commit_spec W ..) fun want hw => ?_
      step as ⟨i7, h7⟩
      step as ⟨i8, h8⟩
      step as ⟨i9, h9⟩
      refine spec_bind (vec_range _ i7 i9 (len := 64) (by omega) (by omega)) fun v ⟨hv, _⟩ => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [hw, hu, hv, c3, ha, (hK _ hk).1, h4, h7, show item ⟨l.coin.rid, l.coin.kind, l.coin.index⟩ = o.coin from c1]
      simp [chunk, kidAt, Opened.coinKeepers]
    · intro it it' x e
      simp only [list.List.impl.seeds_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 rfl
  cases good with
  | true =>
    rw [if_pos (hg.1 rfl)] at e; cases e
    simp only [Bool.true_or, if_true, bind_assoc_eq]
    refine spec_bind (coin_spec W _ _ told (by omega)) fun v hv => ?_
    rw [bind_tc_ok]
    refine (spec_ok _).2 ⟨rfl, ?_, ⟨fit.coin, fit.places⟩, by simp⟩
    exact ⟨hl.coin, ⟨hl.view.1, hl.view.2.1, hl.view.2.2.1, by simp [hv, c1, kidAt]⟩, hl.key, hl.places⟩
  | false =>
    rw [if_neg fun c => nomatch hg.2 c] at e; cases e
    simp only [Bool.false_or, not_true, decide_false, Bool.false_eq_true, if_false, bind_tc_ok, uncurry_apply_pair, ← es]
    exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩

theorem show_step (out) (told : Slice U8) (hb : told.val.length = 1 + 32 * keepers s.record.profile) (i : Usize) {x y} (ex : o.places[i.val]? = some x)
    (e : (o.shows s i.val x (bytes told.val)).run = some y) :
    list.List.show l s i told ⦃ r l' => Stepped s l out r l' out (y.map (·, [])) ⦄ := by
  have z := sizes hs.record.row
  obtain ⟨hi, hp⟩ := forall₂_at hl.places ex
  have fp := fit.places.2.2 x (List.mem_of_getElem? ex)
  obtain ⟨n₀, n₁, t₀, t₁, a0, -, b0, -, e0, -, et, -⟩ := place_at hp
  obtain ⟨s1, s2, s3, -⟩ := hp.same
  have small := fp.small; have big := usize_big
  have ei : n₀.index.val = x.attempt.index := congrArg Item.index e0
  simp only [Opened.shows, run_need, run_pure] at e
  unfold list.List.show
  step as ⟨a, back, ha, hback⟩
  subst ha hback
  step as ⟨c, hc⟩
  have ec : ((bytes told.val).getD 0 0).val = c.val := by rw [bytes_getD (by omega), hc]
  have same := set_same l.positions i hi
  simp only [lift, bind_tc_ok, step_ne, same, ec] at e ⊢
  have cast : (UScalar.cast .Usize c).val = c.val := by scalar_tac
  split
  · rw [if_neg fun h => by simp_all] at e; cases e; exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
  split
  · rename_i c
    rw [if_neg fun h => by rw [← s3, Option.map_eq_none_iff] at h; simp [h.2.1] at c] at e; cases e; exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
  split
  · rw [if_neg fun h => by scalar_tac] at e; cases e; exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
  have c1 : c.val ≤ 1 := by scalar_tac
  rw [if_pos ⟨by simp_all, by rw [← s3]; simp_all, c1⟩] at e
  rw [b0, a0, bind_tc_ok, bind_tc_ok]
  refine spec_bind (keepers_call W hs _ _ (by omega) (by omega)) fun K ⟨_, lK, hK⟩ => ?_
  rw [et, ei] at hK
  step as ⟨u, hu, lu⟩
  have n : (alloc.vec.Vec.len K).val = keepers s.record.profile := by simp [lK]
  refine spec_bind (take_spec W (l := (0, keepers s.record.profile)) (by simp) (by dsimp only; omega) u _ (n ▸ lens_make _ _)) fun r hr => ?_
  have eu : bytes u.val = (bytes told.val).tail := by rw [hu, bytes_drop]; simp
  rw [eu, readVals, if_pos (by simp [valLen]; omega)] at hr
  simp only [Nat.zero_mul, Nat.zero_add, Nat.reduceDiv, List.take_zero, show Large.unpackP 0 [] = some [] by simp [Large.unpackP, unpack, split, number]] at hr
  obtain ⟨v, rfl⟩ : ∃ v, r = .Ok v := by cases r; exacts [⟨_, rfl⟩, hr.elim]
  have hv : elsK v.k.val = (List.range (keepers s.record.profile)).map fun k => kOf (chunk 32 (bytes told.val).tail k) := hr.2
  have lv : v.k.val.length = keepers s.record.profile := has_k hr
  have ls : (l.positions.val[i.val]).attempt.shown.val.length = 64 * keepers s.record.profile := s1 ▸ fp.took.2
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  refine spec_bind (Pₘ := fun r => r.1 = (l.positions.val[i.val]).attempt ∧ (r.2 = true ↔ ∀ k < keepers s.record.profile,
    showing (kidAt s) x.attempt (keepersAt s x)[k]! c.val (kOf (chunk 32 (bytes told.val).tail k)) =
      chunk 32 (bytes x.took.shown.val) (2 * k + c.val))) ?_ fun ⟨t, good⟩ ⟨q, hg⟩ => ?_
  · unfold list.List.show_loop
    refine index_loop _ (fun n (g : Bool) => g = true ↔ ∀ k < n, showing (kidAt s) x.attempt (keepersAt s x)[k]! c.val
      (kOf (chunk 32 (bytes told.val).tail k)) = chunk 32 (bytes x.took.shown.val) (2 * k + c.val)) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro k it it' g hk e h
      have hk : k.val < K.val.length := by simpa using hk
      simp only [list.List.show_loop.body, e, bind_tc_ok, a0, lift]
      step as ⟨a, ha⟩
      step as ⟨κ, hκ⟩
      refine spec_bind (show_spec W _ _ _ _ _ (by omega)) fun want hw => ?_
      step as ⟨i1, h1⟩
      step as ⟨i2, h2⟩
      refine spec_bind (add_ok _ _ (by omega)) fun i3 h3 => spec_bind (vec_from _ i3 (by omega)) fun w1 hw1 => ?_
      have : 32 ≤ w1.val.length := by rw [hw1, List.length_drop]; omega
      step as ⟨w2, hw2, lw2⟩
      step as ⟨b, hb⟩
      refine ⟨_, rfl, ?_⟩
      have eκ : elK κ = kOf (chunk 32 (bytes told.val).tail k.val) := by
        have := congrArg (·[k.val]?) hv
        simpa [elsK, hκ, show k.val < v.k.val.length by omega, show k.val < keepers s.record.profile by omega] using this
      rw [Bool.and_eq_true, h, hb, ← bytes_inj, Array.val_to_slice, hw, hw2, hw1, e0, ha, (hK _ hk).1, cast, eκ, List.slice, List.drop_zero, bytes_take, bytes_drop, s1,
        Nat.forall_lt_succ_right, show i3.val = 32 * (2 * k.val + c.val) by omega]
      rfl
    · intro it it' g e h
      simp only [list.List.show_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, n ▸ h⟩
  dsimp only at q hg
  subst q
  cases good with
  | true =>
    rw [if_pos (hg.1 rfl)] at e; cases e
    refine (spec_ok _).2 ⟨rfl, is_put hl i ⟨hp.names, ⟨s1, s2, ?_, hp.same.2.2.2⟩, hp.pick, hp.kit⟩, fit_put fit ⟨fp.small, fp.took, fp.pick⟩, by simp⟩
    simp only [Option.map_some, Option.some.injEq]; scalar_tac
  | false =>
    rw [if_neg fun c => nomatch hg.2 c] at e; cases e
    simp only [showing_eq, lasting_holds, bind_tc_ok, uncurry_apply_pair, Bool.false_eq_true, if_false, if_true, same]
    exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩

end Refine.OutsideTables.Proof.Sign
