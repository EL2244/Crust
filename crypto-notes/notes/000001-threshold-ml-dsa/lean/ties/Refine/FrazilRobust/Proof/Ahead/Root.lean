import Refine.FrazilRobust.Proof.Ahead.Form
import Refine.Mldsa.Proof.Keccak
/-! # Commits, leaves and the root -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result frazil_robust Refine.SeedEngine Refine.Frazil Classical
open Rust hiding vec
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open seed_engine.run (Run)
open seed_engine.run.firm (Phase)
open Common (Bytes)
open Refine.SeedEngine.Large (P)
open frazil_robust.holder (Holder)
open frazil_robust.ahead (Ahead Nonce)
open frazil_robust.batch (Layout Opening)
open Refine.Frazil.Script (word vec)
open frazil_robust.commit (At)
open Refine.Mldsa (read)
open Refine.Frazil.Proof (cast8 cast16)

theorem pr_lt {m} (hm : Degree m) (z : GR m 17) : prG m 17 z < 2 ^ 17 := by
  have s := SeedEngine.Proof.coordsOn_spec (SeedEngine.Proof.monic_G hm 17) (SeedEngine.Proof.degree_G hm (by omega : 1 ≤ 17)) z
  rw [prG, coordsG, genG, getElem!_pos (coordsOn _ m 17 _) 0 (by rw [s.1]; rcases hm with e | e | e <;> omega)]
  exact s.2.1 _ (List.getElem_mem _)
theorem centres_bounded {p} (hm : Degree (deg p)) (a : Site) {part} (h : part < 2) (j count y) :
    Bounded count (2 ^ (17 - part)) (a.centres p part j count y) := by
  refine ⟨by simp [Site.centres], fun x hx => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (by omega)]
  exact pr_lt hm _
theorem size_le {p t} (R : Row p t) (a : Site) (j) : a.size p j ≤ 2 ^ 13 := by
  have := R.digits
  have : a.sent 0 j ≤ 1280 := by unfold Site.sent; split <;> simp [places]
  unfold Site.size; omega
/-- The salt of a leaf. -/
def saltOf (coins : Array U8 64#usize) (a : Site) (j : ℕ) : Bytes :=
  read (oracle "frazil-robust/salt" (bytes coins.val ++ a.rid ++ le 2 a.index ++ le 1 j)) 0 32

variable [X : Ext] [L : Laws]
theorem part_spec (W : Words64) {p t} (R : Row p t) {a} (F : (siteIn a).Fits p) (part j : Usize) (hp : part.val < 2) (hj : j.val < p.n.val)
    (x : Slice U64) (hx : x.val.length = deg p * 2816) : At.part a p part j x ⦃ r =>
      nats r.val.val = (siteIn a).centres p part.val j.val ((siteIn a).sent part.val j.val) (partAt _ x.val part.val) ∧
      Sized ((siteIn a).sent part.val j.val) (2 ^ (17 - part.val)) r.val.val ⦄ :=
  spec_mono ((L.centres W p a part j x R.robust F hp hj).2 hx) fun _ h => ⟨h, sized_of (h ▸ centres_bounded R.degree _ hp ..)⟩

theorem commit_to_spec {aes} (E : Sound aes) {g t} (G : FirmGroup g) (R : Row g.profile t) {a} (F : (siteIn a).Fits g.profile) (j : Usize)
    (hj : j.val < g.profile.n.val) (M : (siteIn a).members.testBit j.val) (n : Nonce) (hx : n.x.val.val.length = deg g.profile * 2816)
    (hμ : Sized 1280 q n.drawn.mask.val) (hk : n.keys.val.val.length = g.profile.t.val) (coins) (leaves : alloc.vec.Vec Digest) (ll : leaves.val.length < 2 ^ 31)
    {message} (hm : let c (part) := (siteIn a).centres g.profile part j.val ((siteIn a).sent part j.val) (partAt _ n.x.val.val part)
      (siteIn a).commit g j.val (c 0) (c 1) (nats n.drawn.mask.val) (elsK n.keys.val.val) = some message) :
    ahead.commit_to (some n) (g, a, j) coins leaves ⦃ o l => o = some { n with message := ⟨bytesOf message⟩, salt := ⟨salted (saltOf coins (siteIn a) j.val)⟩ } ∧
      (∃ d, l.val = leaves.val ++ [d] ∧ bytes d.val = (siteIn a).leaf j.val (saltOf coins (siteIn a) j.val) message) ∧
      (bytesOf message).val.length = (siteIn a).size g.profile j.val ⦄ := by
  have W := E.words
  have := R.n
  unfold ahead.commit_to
  simp only [uncurry_apply_pair, sends_eq W R.robust F (show j.val < 32 by omega), M, bind_tc_ok, if_true, unwrap_eq, rewrap_eq, lift_eq, whole_eq, whole_mut]
  refine spec_bind (part_spec W R F 0#usize j (by simp) hj _ (by simpa using hx)) fun u ⟨hu, su⟩ => ?_
  refine spec_bind (part_spec W R F 1#usize j (by simp) hj _ (by simpa using hx)) fun v ⟨hv, sv⟩ => ?_
  have s1 : (siteIn a).sent 1 j.val = 1536 := by simp [Site.sent, Site.panel, M, places]
  refine spec_bind ((L.commits aes E).2.2 g a j u.val.deref v.val.deref n.drawn.mask.deref n.keys.val.deref message G F M (by omega) (by simpa using su)
    (by simpa [s1] using sv) (by simpa using hμ) (by simpa using hk) (by simp only [deref_val] at *; rw [hu, hv]; exact hm)) fun z ⟨hz, lz⟩ => ?_
  refine spec_bind (SeedEngine.Proof.oracle_spec _ _ (by unfold Label; decide +kernel)) fun s hs => ?_
  refine spec_bind (Mldsa.squeeze_spec s _ hs) fun ⟨_, y⟩ ⟨ly, hy, _⟩ => ?_
  have ly : y.val.length = 32 := by simpa using ly
  have ey : bytes (n.salt.val.from_slice y).val = saltOf coins (siteIn a) j.val := by
    rw [Array.from_slice_val _ _ (by simpa using ly), hy]
    simp [saltOf, joined, parts, siteIn, cast8, cast16]
  refine spec_bind ((L.commits aes E).1 a j _ _) fun d hd => ?_
  rw [push_eq leaves d ll, bind_tc_ok]
  refine (spec_ok _).2 ⟨by rw [bytesOf_of hz, salted_of ey], ⟨d, toVec_val (by simp; omega), ?_⟩, by rw [bytesOf_of hz, ← lz, ← hz, bytes_length]⟩
  rw [hd, deref_val, hz, ← ey, to_slice_val]

omit X L in
theorem all_some {α : Type} {l : List (Option α)} (h : ∀ x ∈ l, x.isSome) : l = l.reduceOption.map some := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨x, rfl⟩ := Option.isSome_iff_exists.1 (h x List.mem_cons_self)
    rw [List.reduceOption_cons_of_some, List.map_cons, ← ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
omit X L in
theorem held_at {A : Ahead} {l : List Nonce} (h : A.nonces.val = l.map some) (y) : heldNonce A y = l[y]? := by
  rw [heldNonce, h, List.getElem?_map]; cases l[y]? <;> rfl
omit X L in
theorem holder_coins {γ β : Type} {code : Result γ} {Q} {f : Array U8 64#usize → Acts Bench β} {b : Bench}
    (k : ∀ a s, seed_engine.firm.claims.Signer.impl.coins b.holder.signer = ok (a, s) → Follows code Q (f a) { b with holder.signer := s }) :
    Follows code Q (onHolder nextCoins >>= f) b :=
  .bind (fun _ _ e => by
    obtain ⟨_, u, w⟩ := thenMap_ok e
    obtain ⟨⟨a, s⟩, v, rfl⟩ := thenMap_ok u
    cases w; exact k a s v) fun _ _ e => by
    obtain ⟨_, u, w⟩ := thenMap_ok e
    obtain ⟨_, _, rfl⟩ := thenMap_ok u
    cases w

/-- **The pass of the last tally.** -/
theorem rooted_spec {aes} (E : Sound aes) {b : Bench} (H : FitHolder b.holder) (C : Core b) (m : Usize) (hm : m.val = b.degree) (r : Run) {Y}
    (S : Shaped b.work.source Y) (all : ∀ x ∈ b.work.nonces.val, x.isSome) (some' : b.work.nonces.val ≠ []) (x) (e : (rooted r Y).run b = ok x) :
    ∃ A, Ahead.form (off b).work m r Y = ok (.Ok (), A) ∧ Ahead.root A b.holder ⦃ root A' h => x.1 = .ok (bytes root.val) ∧ A' = (off x.2).work ∧
      h = x.2.holder ∧ x.2 = { b with work.nonces := A'.nonces, holder.signer := h.signer } ∧ Core x.2 ∧ x.2.AllFormed ∧ ∀ y ∈ A'.nonces.val, y.isSome ⦄ := by
  have W := E.words
  have R := holder_row H
  have I : IsSource b.group b.work.source := C.source.1
  have N := counts_of W R.robust I
  have me := holder_me H
  have := N.attempts; have := R.n
  have hl := all_some all
  generalize el : b.work.nonces.val.reduceOption = l at hl
  have ll : l.length = b.work.source.order.attempts.val := by simpa [off, hl] using C.nonces.1.resolve_left some'
  have D : Lifts r Y b.work.source m.val := by
    obtain ⟨_, _, u, -⟩ | ⟨_, _, u, e⟩ := acts_ok e <;> cases ok_inj (acts_get b ▸ u)
    obtain ⟨_, _, u, -⟩ | ⟨_, _, u, -⟩ := acts_ok e <;> obtain ⟨_, v, -⟩ := inside_ok u <;> exact hm ▸ (demand_ok v).1
  obtain ⟨⟨_, A⟩, form, rfl, rfl, full⟩ := spec_imp_exists (form_spec W (A := (off b).work) R I m (hm.trans R.deg) r S D hl ll)
  refine ⟨_, form, (?_ : Follows _ (fun (y : Digest × Ahead × Holder) x => x.1 = .ok (bytes y.1.val) ∧ y.2.1 = (off x.2).work ∧ y.2.2 = x.2.holder ∧
    x.2 = { b with work.nonces := y.2.1.nonces, holder.signer := y.2.2.signer } ∧ Core x.2 ∧ x.2.AllFormed ∧ ∀ z ∈ y.2.1.nonces.val, z.isSome) _ b) x e⟩
  generalize ed : (l.zipIdx.map fun x => describedAs r Y b.work.source m.val x.1 x.2) = d
  have ld : d.length = l.length := by simp [← ed]
  have ev : (vec (l.zipIdx.map fun x => some (describedAs r Y (off b).work.source m.val x.1 x.2))).val = d.map some := by
    rw [toVec_val (by simp; omega), ← ed, List.map_map]; rfl
  unfold rooted Ahead.root Ahead.root_loop
  refine .get (.demand fun _ => holder_coins fun coins s ec => ?_)
  simp only [ec, bind_tc_ok, uncurry_apply_pair, wrap_eq, group_eq, me_eq, unwrap_eq, open_eq, el, mapM_eq_foldlM]
  refine .both (P := fun (y : alloc.vec.Vec (Option Nonce) × zeroize.Zeroizing (alloc.vec.Vec Digest)) (x : Except Abort (List (Nonce × List Bytes)) × Bench) => x.2 = { b with holder.signer := s } ∧ ∃ out, x.1 = .ok out ∧ out.length = l.length ∧ y.1.val = out.map (some ·.1) ∧
    y.2.val.val.map (bytes ·.val) = out.flatMap (·.2) ∧ y.2.val.val.length ≤ 128 ∧ ∀ z ∈ out.zipIdx, b.Drew z.2 z.1.1 ∧ b.Formed z.2 z.1.1)
    (.fold _ _ _ (fun k y x => x.2 = { b with holder.signer := s } ∧ ∃ out, x.1 = .ok out ∧ out.length = k ∧ y.1.val = out.map (some ·.1) ++ (d.drop k).map some ∧
      y.2.val.val.map (bytes ·.val) = out.flatMap (·.2) ∧ y.2.val.val.length ≤ k ∧ ∀ z ∈ out.zipIdx, b.Drew z.2 z.1.1 ∧ b.Formed z.2 z.1.1) _ _ _
      (by simp [ev, ld]) ⟨rfl, [], rfl, rfl, by simpa using ev, by simp, by simp, by simp⟩ ?_ (by rintro _ _ _ _ _ _ _ _ ⟨-, _, ⟨⟩, -⟩) ?_) ?_
      (by rintro _ _ _ ⟨-, _, ⟨⟩, -⟩)
  · rintro i it it' ⟨v, leaves⟩ out _ hi en ⟨rfl, _, ⟨⟩, lo, hv, hs, ls, good⟩
    have hi : i.val < l.length := by simpa using hi
    dsimp only at hv hs ls
    have at' : v.val[i.val]? = some (some (describedAs r Y b.work.source m.val l[i.val] i.val)) := by
      rw [hv, List.getElem?_append_right (by simp [lo])]; simp [lo, ← ed, hi]
    obtain ⟨lv, at'⟩ := List.getElem?_eq_some_iff.1 at'
    have drew : b.Drew i.val l[i.val] := C.nonces.2 _ _ ((held_at (A := (off b).work) hl _).trans (List.getElem?_eq_getElem hi))
    have full : Full m.val (describedAs r Y b.work.source m.val l[i.val] i.val) := full (_, i.val) (List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hi))
    have next (n : Nonce) (e : List Bytes) : (v.set i (some n)).val = (out ++ [(n, e)]).map (some ·.1) ++ (d.drop (i.val + 1)).map some := by
      rw [alloc.vec.Vec.set_val_eq, hv, List.set_append_right _ _ (by simp [lo]), List.drop_eq_getElem_cons (show i.val < d.length by omega), List.map_cons,
        List.length_map, lo, Nat.sub_self, List.set_cons_zero]; simp
    have more (n : Nonce) (e : List Bytes) (h : b.Drew i.val n ∧ b.Formed i.val n) : ∀ z ∈ (out ++ [(n, e)]).zipIdx, b.Drew z.2 z.1.1 ∧ b.Formed z.2 z.1.1 := by
      simp only [List.zipIdx_append, List.mem_append, List.zipIdx_singleton, List.mem_singleton, lo, Nat.zero_add]
      rintro z (c | rfl); exacts [good z c, h]
    simp only [Ahead.root_loop.body, en, bind_tc_ok, uncurry_apply_pair, at_mut v i lv, at', unwrap_eq, rewrap_eq, List.getElem_zipIdx, Nat.zero_add]
    refine .step (site_spec W R.robust I i (by omega)) fun a ⟨ea, F⟩ => .map ?_
    by_cases M : b.Member i.val
    · rw [if_pos M]
      refine .assoc (.rich fun message hc => .value (.pure ?_))
      refine spec_bind (commit_to_spec E H.holds.share.group R F _ me (ea ▸ M) _ (full.1.1.trans (by rw [hm]; exact congrArg (· * 2816) R.deg)) drew.1
        (drew.2.2.2.2.trans (if_pos M)) coins leaves.val (by omega) (message := message) (by rw [ea, hm]; exact hc)) ?_
      rintro ⟨_, l'⟩ ⟨rfl, ⟨u, h1, h2⟩, h3⟩
      rw [ea, hm] at *
      exact (spec_ok _).2 ⟨_, rfl, rfl, _, rfl, by simp [lo], next _ _, by
        simp only [h1, List.map_append, hs, List.map_singleton, h2, List.flatMap_append, List.flatMap_singleton]; rfl, by simp [h1]; omega,
        more _ _ (by exact ⟨drew, full.1, full.2, fun _ => h3⟩)⟩
    · rw [if_neg M]
      refine .value (.pure ?_)
      have M' : (siteIn a).members.testBit b.holder.keys.me.val = false := by rw [ea]; exact Bool.eq_false_iff.2 M
      simp only [ahead.commit_to, uncurry_apply_pair, sends_eq W R.robust F (show b.holder.keys.me.val < 32 by omega), M', bind_tc_ok, Bool.false_eq_true, if_false]
      rw [hm] at *
      exact (spec_ok _).2 ⟨_, rfl, trivial, _, rfl, by simp [lo], next _ _, by simp [hs], by dsimp only; omega, more _ _ (by exact ⟨drew, full.1, full.2, (absurd · M)⟩)⟩
  · rintro it it' ⟨v, leaves⟩ _ en ⟨e, out, e', lo, hv, hs, ls, good⟩
    simp only [Ahead.root_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    rw [List.length_zipIdx] at lo hv ls
    exact (spec_ok _).2 ⟨_, rfl, e, out, e', lo, by simpa [← ld] using hv, hs, by omega, good⟩
  · rintro ⟨v, leaves⟩ out _ ⟨rfl, _, ⟨⟩, lo, hv, hs, ls, good⟩
    dsimp only at hv hs ls
    refine .modify (.pure (spec_bind ((L.commits aes E).2.1 _ _ _ (by simp; omega)) fun root hr => (spec_ok _).2 ?_))
    rw [← toVec_of hv]
    have hv' : v.val = (out.map (·.1)).map some := by simp [hv]
    have held (y n) (h : (out.map (·.1))[y]? = some n) : b.Drew y n ∧ b.Formed y n := by
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map ▸ h)
      exact good (z, y) (List.mk_mem_zipIdx_iff_getElem?.2 hz)
    refine ⟨by rw [hr, deref_val, hs]; rfl, rfl, rfl, rfl, ⟨C.shelf, ⟨I, ?_⟩, ⟨.inr (by simp [off, hv, lo, ll]), fun y n hn => ?_⟩, C.kits, C.audited, trivial⟩,
      fun y hy => ?_, fun z hz => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 (hv' ▸ hz); rfl⟩
    · rintro _ ⟨⟩
      refine ⟨by simp [off, hv]; omega, fun n hn => .inr ?_⟩
      obtain ⟨y, hy⟩ := List.mem_iff_getElem?.1 (show n ∈ out.map (·.1) by simpa [off, hv'] using hn)
      exact ⟨(held y n hy).2.2.1, (held y n hy).2.1.1⟩
    · exact (held y n ((held_at hv' y).symm.trans hn)).1
    · have hy : y < (out.map (·.1)).length := by simpa [lo, ll] using hy
      exact ⟨_, (held_at hv' y).trans (List.getElem?_eq_getElem hy), (held y _ (List.getElem?_eq_getElem hy)).2⟩

end Refine.FrazilRobust.Proof.Ahead
