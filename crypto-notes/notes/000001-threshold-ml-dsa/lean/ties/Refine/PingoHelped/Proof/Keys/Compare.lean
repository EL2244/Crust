import Refine.PingoHelped.Proof.Keys.Setup
/-! # Rounds 2 and 4 -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped
open pingo (Abort)
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read AllRed Red)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Refine.Pingo (P take num done need orElse ends many within lex hashed putBits getBits Record image' matrix Words64 Res Left IsRow IsSeeds Counts word Digest slice)
open List (ofFn range)
open Refine.Pingo (Crypto Obeys xor enrolled didOf context tagOf Reading Doing formed)
open pingo (Keys)
open ControlFlow
namespace Kg
open Refine.Pingo.Kg
open Refine.Pingo (run_bind run_need run_done run_pure run_orElse branch_ok branch_err residual_err)
variable {k : keygen.KeyGen} {s : Run}
theorem unpad_spec (h : Fixed k s) (hw : Words64) (j : Usize) (sealed : Slice U8) (pad f) (hp : Gives pad f 0)
    (hl : sealed.val.length = 32 * (s.k.held.filter (s.k.x.dealer · = j.val)).length) :
    keygen.unpad k.dealers.deref j sealed pad k.seeds.val.slice ⦃ _ v => let mine := s.k.held.filter (s.k.x.dealer · = j.val)
      bytes v.val = s.k.held.flatMap fun H => if H ∈ mine then slice (padded f (bytes sealed.val)) 32 (mine.idxOf H) else s.k.seed H ⦄ := by
  obtain ⟨l1, l2, l3, l4⟩ := h.lens
  have := hw.max
  let c (n : ℕ) := ((s.k.held.take n).filter (s.k.x.dealer · = j.val)).length
  let I (n : ℕ) (v : Slice U8) (t : ℕ) := v.val.length = 32 * s.k.held.length ∧ ∀ m < s.k.held.length, ∀ b < 32, (bytes v.val)[32 * m + b]? =
    if (m < n ∨ m = n ∧ b < t) ∧ s.k.x.dealer s.k.held[m]! = j.val then (padded f (bytes sealed.val))[32 * c m + b]? else (s.k.seed s.k.held[m]!)[b]?
  unfold keygen.unpad keygen.unpad_loop0
  refine index_loop _ (fun n (x : mldsa.keccak.Stream × Slice U8 × Usize) => Gives x.1 f (32 * c n) ∧ x.2.2.val = 32 * c n ∧ I n x.2.1 0) _ _ _ _ (by simp)
    ⟨by simpa [c] using hp, by simp [c], l3, fun m hm b hb => by
      rw [if_neg (by simp), show k.seeds.val.slice.val = k.seeds.val.val from rfl, h.seeds.1, flat_get _ _ h.seeds.2 _ _ hm hb]⟩ ?_ ?_
  · rintro m it it' ⟨p, v, a⟩ hm e ⟨q1, q2, q3⟩
    have hm : m.val < s.k.held.length := by simpa [l2] using hm
    have nx : c (m.val + 1) = c m.val + if s.k.x.dealer s.k.held[m.val]! = j.val then 1 else 0 := by
      simp only [c]; rw [take_filter _ _ _ hm, List.length_append]; simp only [decide_eq_true_eq]; split <;> rfl
    simp only [keygen.unpad_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨d, hd⟩
    have ed : d.val = s.k.x.dealer s.k.held[m.val]! := by
      simp only [deref_val] at hd
      rw [hd, nats_get h.held.2, getElem!_pos _ m.val (by simpa using hm), List.getElem_map, getElem!_pos s.k.held m.val hm]
    split
    swap
    · rename_i g
      have g : s.k.x.dealer s.k.held[m.val]! ≠ j.val := fun e => g (by rw [UScalar.eq_equiv, ed, e])
      rw [if_neg g, add_zero] at nx
      refine (spec_ok _).2 ⟨_, rfl, nx ▸ q1, nx ▸ q2, q3.1, fun n hn b hb => (q3.2 n hn b hb).trans (if_congr ?_ rfl rfl)⟩
      exact ⟨fun x => ⟨by omega, x.2⟩, fun x => ⟨by by_contra; exact g ((show n = m.val by omega) ▸ x.2), x.2⟩⟩
    rename_i g
    have g : s.k.x.dealer s.k.held[m.val]! = j.val := by rw [← ed, g]
    rw [if_pos g] at nx
    have cl : c (m.val + 1) ≤ (s.k.held.filter (s.k.x.dealer · = j.val)).length := ((List.take_sublist ..).filter _).length_le
    have cm : c (m.val + 1) ≤ 2 ^ 25 := cl.trans ((List.length_filter_le ..).trans l4)
    dsimp only at q1 q2 q3
    have inner : keygen.unpad_loop0_loop0 ⟨0#usize, 32#usize⟩ sealed p v a m ⦃ p' v' => Gives p' f (32 * c m.val + 32) ∧ I m.val v' 32 ⦄ := by
      unfold keygen.unpad_loop0_loop0
      refine index_loop _ (fun b (x : mldsa.keccak.Stream × Slice U8) => Gives x.1 f (32 * c m.val + b) ∧ I m.val x.2 b) _ _ _ _ (by simp) ⟨q1, q3⟩ ?_ ?_
      · rintro b it it' ⟨p, v⟩ hb e ⟨r1, r2, r3⟩
        have hb : b.val < 32 := hb
        dsimp only at r1 r2 r3
        simp only [keygen.unpad_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
        step as ⟨i, hi⟩
        step as ⟨x, hx⟩
        step with Mldsa.byte_spec p r1 as ⟨y, p', y1, y2⟩
        step as ⟨u, hu⟩
        step as ⟨w, ew⟩
        step as ⟨v', hv⟩
        refine ⟨_, rfl, y2, by simp [hv, r2], fun n hn t ht => ?_⟩
        simp only [hv, bytes, Slice.set_val_eq, List.map_set] at r3 ⊢
        by_cases g2 : n = m.val ∧ t = b.val
        · rw [if_pos ⟨by omega, g2.1 ▸ g⟩, g2.1, g2.2, ← hu, ← ew, List.getElem?_set_self (by simp; omega), padded_get _ _ _ (by simp; omega), byte_xor, y1, hx]
          simp [hi, q2]; rfl
        · rw [List.getElem?_set_ne (by omega), r3 n hn t ht]
          exact if_congr (and_congr_left' (by omega)) rfl rfl
      · rintro it it' ⟨p, v⟩ e q
        simp only [keygen.unpad_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
        exact ⟨_, rfl, q⟩
    step with inner as ⟨p', v', r1, r2, r3⟩
    step as ⟨a', ha⟩
    exact ⟨_, rfl, by rw [nx]; exact r1, by rw [nx, ha, q2]; simp [mul_add], r2, fun n hn b hb => (r3 n hn b hb).trans (if_congr (and_congr_left' (by omega)) rfl rfl)⟩
  · rintro it it' ⟨p, v, a⟩ e ⟨-, -, q1, q2⟩
    simp only [keygen.unpad_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, flat_ext _ _ (fun H m => ?_) _ (by simpa using q1) fun m hm b hb => ?_⟩
    · split
      · have := List.idxOf_lt_length_iff.2 ‹_›
        simp [slice, padded_length, hl]; omega
      · exact h.seeds.2 H m
    · have mm : s.k.held[m]! ∈ s.k.held := by rw [getElem!_pos s.k.held m hm]; exact List.getElem_mem _
      rw [q2 m hm b hb]
      by_cases g : s.k.x.dealer s.k.held[m]! = j.val
      · rw [if_pos ⟨.inl (by simpa [l2] using hm), g⟩, if_pos (List.mem_filter.2 ⟨mm, by simpa using g⟩), filter_idx _ h.nodup _ _ hm (by simpa using g),
          slice, List.getElem?_take_of_lt hb, List.getElem?_drop]
      · rw [if_neg fun x => g x.2, if_neg fun x => g (by simpa using (List.mem_filter.1 x).2)]

/-- A call on a run and a reader computes p. -/
def Taking {α β : Type} (R : α → keygen.KeyGen → β → Prop) (x : Result (core.result.Result α Abort × keygen.KeyGen × pingo.wire.Reader)) (p : P β) (m : Bytes) : Prop :=
  Runs x (p m).run fun a y => match a.1, y with
    | .Ok u, .ok v => R u a.2.1 v.1 ∧ Left a.2.2 v.2
    | .Err e, .error e' => e = e'
    | _, _ => False
theorem Taking.bind {α β γ δ : Type} {R : α → keygen.KeyGen → β → Prop} {x p m} (h : Taking R x p m) {f : _ → Result γ}
    {g : Except Abort (β × Bytes) → Option δ} {Q : γ → δ → Prop}
    (ok : ∀ u k r v m', R u k v → Left r m' → Runs (f (.Ok u, k, r)) (g (.ok (v, m'))) Q)
    (err : ∀ e k r, Runs (f (.Err e, k, r)) (g (.error e)) Q) : Runs (x >>= f) ((p m).run >>= g) Q := by
  refine Runs.bind h ?_
  rintro ⟨u | e, k, r⟩ (e' | ⟨v, m'⟩) - q
  · exact q.elim
  · exact ok _ _ _ _ _ q.1 q.2
  · cases (show e = e' from q); exact err ..
  · exact q.elim
def listing (s : Run) : P Bytes := do
  let l ← take (64 * s.N)
  need (slice l 64 s.k.i = s.own) .Refused
  pure l
theorem list_takes (h : Fixed k s) (ho : bytes k.own.val = s.own) {r m} (hr : Left r m) :
    Taking (fun _ k' l => ∃ v, k' = { k with listed := v } ∧ bytes v.val = l ∧ l.length = 64 * s.N) (keygen.KeyGen.list k r) (listing s) m := by
  have := h.n; have := h.i
  unfold Taking keygen.KeyGen.list listing
  refine Runs.step ?_; step as ⟨n, hn⟩
  rw [run_bind]
  refine (take_at hr n _ (by omega)).bind (fun a r1 a' s1 _ ha h1 _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  obtain ⟨rfl, la⟩ := ha
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_bind, run_need, Option.bind_eq_bind, Option.bind_some]
  rw [bytes_length] at la
  refine Runs.step ?_; step as ⟨v, hv⟩
  refine Runs.step ?_; step as ⟨b, hb⟩
  refine Runs.step ?_; step as ⟨c, hc⟩
  refine Runs.step ?_; step as ⟨d, hd⟩
  refine Runs.step ?_; step as ⟨t, ht, _⟩
  rw [Slice.Insts.CoreCmpPartialEqArray.eq, same_list, bind_tc_ok, ht, cut_slice _ 64 s.k.i _ _ (by omega) (by omega), hv, ho]
  simp only [decide_eq_true_eq]
  split
  · exact Runs.ok ⟨⟨v, rfl, by rw [hv], by simpa using la⟩, h1⟩
  · exact Runs.ok rfl
theorem list_then {δ : Type} (g : Bytes → P δ) :
    (take (64 * s.N) >>= fun l => need (slice l 64 s.k.i = s.own) .Refused >>= fun _ => g l) = listing s >>= g := by simp [listing]
theorem entry_cut (l : List U8) (n j a b c : ℕ) (hn : 64 ≤ n) (ha : a = n * j) (hb : b = a + 64) (hc : c = a + n) :
    bytes (l.slice a b) = (slice (bytes l) n j).take 64 ∧ bytes (l.slice b c) = (slice (bytes l) n j).drop 64 := by
  subst hb hc
  refine ⟨?_, ?_⟩
  · simp [List.slice, slice, bytes_take, bytes_drop, ha, List.take_take, hn]
  · simp only [List.slice, slice, bytes_take, bytes_drop, ← ha, List.drop_take, List.drop_drop]
    congr 1; omega
theorem open_runs (h : Fixed k s) (ho : bytes k.own.val = s.own) (hp : bytes k.part.val.val = s.part ∧ bytes k.sd.val.val = s.sd) (x : Slice U8) :
    Runs (keygen.KeyGen.open k x) (s.open (bytes x.val)).run fun r y => Res (fun o y => bytes o.val = y.1.2 ∧ ∃ v, r.2 = { k with listed := v } ∧
      y.1.1 = { s with listed := bytes v.val } ∧ v.val.length = (64 + s.k.x.part) * s.N) r.1 y := by
  have := h.n; have := h.i
  unfold keygen.KeyGen.open keygen.KeyGen.entries Run.open
  simp only [bind_assoc]
  refine Runs.step ?_; step with Refine.Pingo.reader_new_spec x as ⟨r, _, hr⟩
  refine Runs.step ?_; step with part_spec h.setup.1 as ⟨pt, hpt, _⟩
  refine Runs.step ?_; step as ⟨en, hen⟩
  rw [hpt] at hen
  have b1 : en.val * k.s.n.val ≤ 8000 * 25 := Nat.mul_le_mul (by omega) (by omega)
  have b2 : en.val * k.i.val + en.val ≤ en.val * s.N := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
  refine Runs.step ?_; step as ⟨n, hn⟩
  rw [h.n.1] at hn
  rw [run_bind, ← hen]
  refine (take_at hr n _ hn).bind (fun a r1 a' s1 _ ha h1 _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  obtain ⟨rfl, la⟩ := ha
  rw [bytes_length] at la
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, bind_assoc, Refine.Pingo.Mem.copy_eq]
  refine Runs.step ?_; step as ⟨v, hv⟩
  refine Runs.step ?_; step with Refine.Pingo.done_spec h1 as ⟨d, hd⟩
  rw [hd, run_bind, run_done, Option.bind_eq_bind, Option.bind_some]
  split
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [branch_ok, bind_tc_ok, bind_assoc]
  rw [run_bind, run_need, Option.bind_eq_bind, Option.bind_some]
  have lv : v.val.length = en.val * s.N := by rw [hv]; exact la
  refine Runs.step ?_; step as ⟨b, hb⟩
  refine Runs.step ?_; step as ⟨c, hc⟩
  refine Runs.step ?_; step as ⟨t, ht, _⟩
  obtain ⟨e1, e2⟩ := entry_cut v.val en.val s.k.i b.val (b.val + 64) (b.val + en.val) (by omega) (by rw [hb, h.i.1]) rfl rfl
  have lo : s.own.length = 64 := by rw [← ho]; simp
  have iff : slice (bytes a.val) en.val s.k.i = s.own ++ s.part ↔ (slice (bytes v.val) en.val s.k.i).take 64 = s.own ∧ (slice (bytes v.val) en.val s.k.i).drop 64 = s.part := by
    rw [hv]
    exact ⟨fun e => by rw [e]; exact ⟨List.take_left' lo, List.drop_left' lo⟩, fun e => by rw [← e.1, ← e.2, List.take_append_drop]⟩
  rw [Slice.Insts.CoreCmpPartialEqArray.eq, same_list, bind_tc_ok, ht, hc, e1, ho]
  simp only [decide_eq_true_eq]
  split
  swap
  · rename_i g
    rw [if_neg fun c => g (iff.1 c).1]; simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  rename_i g
  simp only [bind_assoc, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, vec_full, bind_tc_ok]
  refine Runs.step ?_; step as ⟨c2, hc2⟩
  refine Runs.step ?_; step as ⟨c3, hc3⟩
  refine Runs.step ?_; step as ⟨u, hu, _⟩
  rw [slice_eq, bind_tc_ok]
  have iff2 : u.val = k.part.val.deref.val ↔ (slice (bytes v.val) en.val s.k.i).drop 64 = s.part := by
    rw [← bytes_inj, deref_val, hp.1, hu, hc2, hc3, e2]
  by_cases g2 : u.val = k.part.val.deref.val
  swap
  · rw [if_neg (by simpa using g2), if_neg fun c => g2 (iff2.2 (iff.1 c).2)]; simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  rw [if_pos (by simpa using g2), if_pos (iff.2 ⟨g, iff2.1 g2⟩)]
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift]
  refine Runs.step ?_; step as ⟨o, eo⟩
  exact Runs.ok ⟨by rw [eo, to_slice_val]; exact hp.2, v, rfl, by rw [hv], lv⟩

section
variable [Keys] {C : Crypto} (hC : Obeys C) (hw : Words64)
include hC hw
def unsealed (C : Crypto) (s : Run) (listed : Bytes) (y : (ℕ → Bytes) × List (Bytes × Bytes)) (j : ℕ) : P ((ℕ → Bytes) × List (Bytes × Bytes)) := do
  let mine := s.k.held.filter (s.k.x.dealer · = j)
  let ct ← take 1568
  let sealed ← take (32 * mine.length)
  let ss ← orElse .Malformed (C.decaps (hashed "pingo/enrol-kem" s.lasting 64) ct)
  let x := Refine.Pingo.Run.keyed s.did j s.k.i (slice listed 64 j) (ct, ss)
  need ((← take 32) = hashed "pingo/key-tag" (x ++ sealed) 32) .Test
  let plain := xor sealed (hashed "pingo/key-pad" x sealed.length)
  pure (fun H => if H ∈ mine then slice plain 32 (mine.idxOf H) else y.1 H, y.2 ++ [(ct, ss)])
def withSeed (s : Run) (f : ℕ → Bytes) : Run := { s with k := { s.k with seed := f } }
theorem unseal_takes {f got} (h : Fixed k (withSeed s f)) (ll : k.listed.val.length = 64 * s.N) (j : Usize) (hj : j.val < s.N) (kem : Digest)
    (hk : bytes kem.val = hashed "pingo/enrol-kem" s.lasting 64) {r m} (hr : Left r m) :
    Taking (fun u k' y => (∃ z, k' = { k with seeds := z }) ∧ Fixed k' (withSeed s y.1) ∧ y.2 = got ++ links [u])
      (keygen.KeyGen.unseal k r j kem) (unsealed C s (bytes k.listed.val) (f, got) j.val) m := by
  have err {δ : Type} (e : Abort) (k r) : Runs (ok ((.Err e : core.result.Result (alloc.vec.Vec U8 × zeroize.Zeroizing (Std.Array U8 32#usize)) Abort), k, r))
      (some (.error e : Except Abort (δ × Bytes))) fun (a : _ × keygen.KeyGen × pingo.wire.Reader) y => a.1 = .Err e ∧ y = .error e := Runs.ok ⟨rfl, rfl⟩
  have := h.n; have := hw.max
  unfold Taking keygen.KeyGen.unseal unsealed pingo.ext.KEM
  rw [run_bind]
  refine (take_at hr _ 1568 (by simp)).bind (fun a r1 a' s1 _ ha h1 _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  obtain rfl := ha.1
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, Refine.Pingo.Nm.full_index, alloc.vec.Vec.deref_mut]
  refine Runs.step ?_; step as ⟨ct, hct⟩
  refine Runs.step ?_; step with parcel_spec h.setup.1 j hj h.setup.2 k.i (h.i.1 ▸ h.i.2) as ⟨n, hn, _⟩
  rw [h.i.1] at *
  have eh : dealtTo (withSeed s f).k.x j.val (withSeed s f).k.i = _ := dealtTo_held s.k j.val
  refine Runs.step ?_; step as ⟨n1, e1⟩
  refine Runs.step ?_; step as ⟨n2, e2⟩
  rw [run_bind]
  refine (take_at h1 n2 _ (by omega)).bind (fun b r2 b' s2 _ hb h2 _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  obtain ⟨rfl, lb⟩ := hb
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, Refine.Pingo.Mem.copy_eq, bind_assoc]
  refine Runs.step ?_; step as ⟨sealed, hs⟩
  refine Runs.step ?_; step as ⟨u, hu⟩
  refine Runs.step ?_; step as ⟨v, hv⟩
  refine Runs.step ?_; step as ⟨w, ew⟩
  refine Runs.step ?_; step as ⟨t, ht, _⟩
  refine Runs.step ?_; step as ⟨cm, hcm⟩
  refine Runs.step (spec_mono (hC.decaps kem ct.deref) fun o ho => ?_)
  rw [hk, deref_val, hct] at ho
  simp only [run_bind, run_orElse, ← ho, Option.bind_eq_bind, Option.bind_some]
  rcases o with _ | ss
  · simp only [core.option.Option.ok_or, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [core.option.Option.ok_or, branch_ok, bind_tc_ok, Option.map_some, Option.elim]
  have ek {l x} (hx : Hx x l (Refine.Pingo.Run.keyed (bytes k.s.did.val) j.val k.i.val (bytes cm.deref.val) (bytes ct.deref.val, bytes ss.val.val))) :
      Hx x l (Refine.Pingo.Run.keyed s.did j.val s.k.i (slice (bytes k.listed.val) 64 j.val) (bytes a.val, bytes ss.val.val)) := by
    rwa [h.setup.1.did, h.i.1, deref_val, deref_val, hcm, ht, cut_slice _ 64 j.val _ _ hu (by omega), hct] at hx
  refine Runs.step (spec_mono (keyed_spec "pingo/key-tag" _ (by decide +kernel) (by decide) (by decide) ..) fun x hx => ?_)
  refine Runs.step ?_; step with with_spec (ek hx) sealed.deref as ⟨x1, hx1⟩
  refine Runs.step ?_; step with secret_spec hx1 32#usize as ⟨z, hz⟩
  refine (take_at h2 _ 32 (by simp)).bind (fun c r3 c' s3 _ hc h3 _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  obtain ⟨rfl, lc⟩ := hc
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_need, Option.bind_some]
  refine Runs.step ?_; step with same_spec z.val.to_slice c (by simpa using lc.symm) as ⟨e, he⟩
  rw [to_slice_val, hz, deref_val, hs, eq_comm (b := bytes c.val)] at he
  by_cases g : e = true
  swap
  · rw [if_neg g, if_neg (mt he.2 g)]; exact Runs.ok rfl
  rw [if_pos g, if_pos (he.1 g)]
  refine Runs.step (spec_mono (keyed_spec "pingo/key-pad" _ (by decide +kernel) (by decide) (by decide) ..) fun y hy => ?_)
  refine Runs.step ?_; step with finish_spec (ek hy) as ⟨pad, hp⟩
  refine Runs.step (spec_mono (unpad_spec h hw j sealed.deref pad _ hp (by rw [deref_val, hs]; exact (bytes_length _).symm.trans lb)) ?_)
  rintro ⟨_, sd⟩ q
  rw [deref_val, hs] at q
  refine Runs.ok (And.intro ⟨_, rfl⟩ ⟨⟨h.setup, h.i, h.lasting, h.held, q, fun H m => ?_⟩, by simp [links, hct], h3⟩)
  show (if _ then _ else _ : Bytes).length = 32
  split
  · have := List.idxOf_lt_length_iff.2 ‹_›
    simp [slice, Refine.Pingo.xor, hashed_length] at lb ⊢; omega
  · exact h.seeds.2 H m
theorem unseal_all_takes (h : Fixed k s) (ll : k.listed.val.length = 64 * s.N) (others : Slice Usize) (e1 : nats others.val = s.others)
    (e3 : ∀ j ∈ others.val, j.val < s.N) (kem : Digest) (hk : bytes kem.val = hashed "pingo/enrol-kem" s.lasting 64) {r m} (hr : Left r m) :
    Taking (fun u k' y => (∃ z, k' = { k with seeds := z }) ∧ Fixed k' (withSeed s y.1) ∧ y.2 = links u.val ∧ u.val.length = s.others.length)
      (keygen.KeyGen.unseal_all k r others kem) (s.others.foldlM (unsealed C s (bytes k.listed.val)) (s.k.seed, [])) m := by
  have l : others.val.length = s.others.length := by simpa [nats] using congrArg List.length e1
  unfold Taking keygen.KeyGen.unseal_all keygen.KeyGen.unseal_all_loop
  have key : ∀ n (it : Span) k' r (got : alloc.vec.Vec _) f m, it.end = others.len → it.start.val + n = others.val.length → Left r m →
      (∃ z, k' = { k with seeds := z }) → Fixed k' (withSeed s f) → got.val.length = it.start.val →
      Taking (fun u k' y => (∃ z, k' = { k with seeds := z }) ∧ Fixed k' (withSeed s y.1) ∧ y.2 = links u.val ∧ u.val.length = s.others.length)
        (loop (fun (x : Span × keygen.KeyGen × pingo.wire.Reader × alloc.vec.Vec _) => keygen.KeyGen.unseal_all_loop.body others kem x.1 x.2.1 x.2.2.1 x.2.2.2) (it, k', r, got))
        ((s.others.drop it.start.val).foldlM (unsealed C s (bytes k.listed.val)) (f, links got.val)) m := by
    intro n
    induction n with
    | zero =>
      intro it k' r got f m h1 h2 hr hz hf lg
      obtain ⟨⟨o, it'⟩, e, e', -⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
      rw [h1, if_neg (by simp; omega)] at e'
      obtain ⟨rfl, -⟩ := e'
      unfold Taking
      rw [Refine.Glaze.loop_turn, List.drop_eq_nil_of_le (by omega), List.foldlM_nil, run_pure]
      simp only [keygen.KeyGen.unseal_all_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      exact Runs.ok ⟨⟨hz, hf, rfl, by omega⟩, hr⟩
    | succ n ih =>
      rintro it _ r got f m h1 h2 hr ⟨z, rfl⟩ hf lg
      obtain ⟨⟨o, it'⟩, e, e', e2'⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
      rw [h1, if_pos (by simp; omega)] at e'
      obtain ⟨rfl, e'⟩ := e'
      have hi : it.start.val < others.val.length := by omega
      unfold Taking
      rw [Refine.Glaze.loop_turn, List.drop_eq_getElem_cons (by omega), List.foldlM_cons, run_bind]
      generalize loop (fun (x : Span × keygen.KeyGen × pingo.wire.Reader × alloc.vec.Vec _) => keygen.KeyGen.unseal_all_loop.body others kem x.1 x.2.1 x.2.2.1 x.2.2.2) = F at ih ⊢
      simp only [keygen.KeyGen.unseal_all_loop.body, e, bind_tc_ok, uncurry_apply_pair, bind_assoc]
      refine Runs.step ?_; step as ⟨j, hj⟩
      rw [← getElem!_pos s.others it.start.val (by omega), ← nats_get e1 _ hi, ← hj]
      refine (unseal_takes hC hw (got := links got.val) hf ll j (e3 j (hj ▸ List.getElem_mem _)) kem hk hr).bind (fun u k2 r2 y m2 q h2' => ?_) fun e _ _ => by
        simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
      obtain ⟨⟨z2, rfl⟩, q2, q3⟩ := q
      simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, bind_assoc]
      refine Runs.step ?_; step as ⟨g1, eg⟩
      have := ih it' _ r2 g1 y.1 m2 (e2'.trans h1) (by omega) h2' ⟨z2, rfl⟩ q2 (by simp [eg]; omega)
      rw [e', show links g1.val = y.2 by rw [q3, eg]; simp [links]] at this
      simpa only [Taking, and_assoc] using this
  exact key _ ⟨0#usize, others.len⟩ k r _ s.k.seed m rfl (by simp; rfl) hr ⟨_, rfl⟩ h rfl
end
theorem compare_runs [Keys] {C : Crypto} (hC : Obeys C) (hw : Words64) (h : Fixed k s) (ho : bytes k.own.val = s.own) (x : Slice U8) :
    Runs (keygen.KeyGen.compare k x) (s.compare C (bytes x.val)).run fun r y => Res (fun o y => bytes o.val = y.1.2 ∧ Fixed r.2 y.1.1 ∧
      ∃ v z a f, r.2 = { k with listed := v, seeds := z, sid := a } ∧ v.val.length = 64 * s.N ∧
        y.1.1 = { s with listed := bytes v.val, k := { s.k with seed := f, sid := bytes a.val } }) r.1 y := by
  have := hw.max
  unfold keygen.KeyGen.compare Run.compare
  refine Runs.step ?_; step with Refine.Pingo.reader_new_spec x as ⟨r, _, hr⟩
  refine Runs.step (spec_mono h.others fun others ⟨o1, o2, o3, o4⟩ => ?_)
  rw [list_then, run_bind]
  refine (list_takes h ho hr).bind (fun _ k' r' l m q hm => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  obtain ⟨v, rfl, rfl, lv⟩ := q
  rw [bytes_length] at lv
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Refine.Pingo.Nm.full_index]
  refine Runs.step (spec_mono (hash_spec "pingo/enrol-kem" _ (by decide +kernel) (by decide) (by decide) _) fun y hy => ?_)
  refine Runs.step ?_; step with secret_spec hy 64#usize as ⟨kem, hk⟩
  have h1 : Fixed { k with listed := v } s := ⟨h.setup, h.i, h.lasting, h.held, h.seeds⟩
  rw [run_bind]
  refine (unseal_all_takes hC hw h1 lv others.deref (by rwa [deref_val]) (fun j c => (o4 j (by rwa [deref_val] at c)).1) kem.val
    (by rw [hk]; simp [h.lasting.1]) hm).bind (fun got k2 r2 ⟨f, g⟩ m2 q h2 => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  obtain ⟨⟨z, rfl⟩, q2, rfl, q4⟩ := q
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_bind, run_done, Option.bind_eq_bind, Option.bind_some]
  refine Runs.step ?_; step with Refine.Pingo.done_spec h2 as ⟨d, hd⟩
  rw [hd]
  split
  swap
  · simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [branch_ok, bind_tc_ok]
  refine Runs.some ?_
  refine spec_bind (hash_spec "pingo/key-view" _ (by decide +kernel) (by decide) (by decide) _) fun w hw' => ?_
  step with digest64_spec hw' as ⟨a, ha⟩
  have ea : bytes a.val = hashed "pingo/key-view" (s.did ++ bytes v.val) 64 := by rw [ha]; simp [h.setup.1.did]
  let s' : Run := { s with listed := bytes v.val, k := { s.k with seed := f, sid := bytes a.val } }
  have h3 : Fixed { k with listed := v, seeds := z, sid := a } s' := ⟨q2.setup, q2.i, q2.lasting, q2.held, q2.seeds⟩
  step with h3.draw 64#usize 0#u8 0#usize as ⟨c, hc⟩
  step as ⟨out, eo⟩
  have lp : keygen.KeyGen.compare_loop ⟨0#usize, others.len⟩ k.s.plan k.s.n k.s.did k.s.keys k.s.seeds k.s.counts k.i k.round k.lasting k.run k.held k.dealers z
      k.sent k.own v a k.salt k.rho k.part k.sd k.i others got out ⦃ o =>
      bytes o.val = bytes out.val ++ (s.others.zip (links got.val)).flatMap fun y => s'.same s.k.i y.1 y.1 y.2 ⦄ := by
    unfold keygen.KeyGen.compare_loop
    refine index_loop _ (fun n (o : alloc.vec.Vec U8) => o.val.length = 64 + 32 * n ∧
      bytes o.val = bytes out.val ++ ((s.others.zip (links got.val)).take n).flatMap fun y => s'.same s.k.i y.1 y.1 y.2) _ _ _ _ (by simp) (by simp [eo]) ?_ ?_
    · rintro n it it' o hn e ⟨p1, p2⟩
      have hn : n.val < others.val.length := by simpa using hn
      simp only [keygen.KeyGen.compare_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
      step as ⟨j, hj⟩
      step as ⟨j', hj'⟩
      step as ⟨p, hp⟩
      obtain rfl : j = j' := hj.trans hj'.symm
      step with h3.same_of rfl k.i j j (o4 j (hj ▸ List.getElem_mem _)).1 p as ⟨u, hu⟩
      step with digest32_spec hu as ⟨t, ht⟩
      refine spec_bind (extend_spec _ _ (by simp; omega)) fun o' ho' => (spec_ok _).2 ⟨_, rfl, by simp [ho', p1]; omega, ?_⟩
      rw [ho', bytes_append, p2, to_slice_val, ht, List.take_add_one, List.getElem?_eq_getElem (by simp [links]; omega), List.flatMap_append, h.i.1]
      simp [Run.same, links, hp, hj, ← o1, nats]; rfl
    · rintro it it' o e ⟨-, p⟩
      simp only [keygen.KeyGen.compare_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp; omega)] at p⟩
  step with lp as ⟨o, eo'⟩
  rw [← ea]
  exact ⟨by rw [eo', eo, to_slice_val, hc]; rfl, h3, v, z, a, f, rfl, lv, rfl⟩


end Kg

end Refine.PingoHelped
