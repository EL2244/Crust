import Refine.FrazilRobust.Proof.Watch.Done
import Refine.SeedEngine.Proof.Relay.Codes
/-! # The part of a member at its pass -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Watcher
open Aeneas Aeneas.Std Aeneas.Std.WP Result frazil_robust Refine.SeedEngine Refine.Frazil Classical
open Rust hiding vec
open frazil.profile (Profile)
open frazil.key (Group)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open frazil_robust.watch (Watch Next Kept Members Reading)
open Refine.FrazilRobust.Proof.Ahead
open Refine.FrazilRobust.Proof.Bureau hiding mem_rising rising_lt has_spec deref_val
open Refine.FrazilRobust.Proof.Lists (vec_tail slice_part)
open Refine.Frazil.Batch (at_vec at_slice take_next)
open Watching

/-- An opening, or the terms of a Commit. -/
abbrev Item := Shown ⊕ List ℕ × List ℕ
/-- Up to k members are read, and their terms have the sizes of a Commit. -/
structure Holds (p : Profile) (k : ℕ) (M : Members) : Prop where
  len : M.terms.val.length ≤ k ∧ M.opened.val.length ≤ k
  sized : ∀ t ∈ M.terms.val, (Sized 0 q (t.val[0]!).val ∨ Sized 1280 q (t.val[0]!).val) ∧ Sized 1536 (2 ^ p.digits.val) (t.val[1]!).val
theorem Holds.next {p k M} (h : Holds p k M) : Holds p (k + 1) M := ⟨⟨h.len.1.trans k.le_succ, h.len.2.trans k.le_succ⟩, h.sized⟩
/-- The terms and the openings are those of these items. -/
def Has (M : Members) (i : List Item) : Prop := M.terms.val.map bothIn = i.filterMap Sum.getRight? ∧ M.opened.val.map shownIn = i.filterMap Sum.getLeft?
/-- What a member's part x adds. -/
def Took (p : Profile) (k : ℕ) (M : Members) (leaves : alloc.vec.Vec Digest) (x : Option (Bytes × Item)) (r : Bool × Members × alloc.vec.Vec Digest) : Prop :=
  (r.1 = true ↔ x ≠ none) ∧ Holds p (k + 1) r.2.1 ∧ r.2.2.val.length ≤ leaves.val.length + 1 ∧
    ∀ z ∈ x, r.2.2.val.map (bytes ·.val) = leaves.val.map (bytes ·.val) ++ [z.1] ∧ ∀ i, Has M i → Has r.2.1 (i ++ [z.2])
theorem shown_fits {p a j b o} (h : shownOf p a j b = some o) : o.Fits p a j := by
  unfold shownOf at h
  split at h <;> cases h
  rename_i c; exact c.choose_spec.1
theorem read_sized {p} {a : Site} {j b x} (h : a.read p j b = some x) : (Bounded 0 q x.1 ∨ Bounded 1280 q x.1) ∧ Bounded 1536 (2 ^ p.digits.val) x.2 := by
  unfold Site.read at h
  dsimp only at h
  split at h
  swap; · cases h
  obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨-, a1, a2, -⟩ := SeedEngine.Batch.Proof.Codes.unpackQ_some hu
  obtain ⟨-, b1, b2, -⟩ := SeedEngine.Batch.Proof.Codes.unpack_some hv
  refine ⟨?_, b1, b2⟩
  unfold Site.sent at a1
  split at a1
  exacts [.inr ⟨a1, a2⟩, .inl ⟨a1, a2⟩]
theorem shown_of (o : audit.Opening) : epsilon (shownIn · = shownIn o) = o := by
  have h := epsilon_spec (p := (shownIn · = shownIn o)) ⟨o, rfl⟩
  generalize epsilon (shownIn · = shownIn o) = u at h
  obtain ⟨a, b, c, d⟩ := u
  obtain ⟨a', b', c', d'⟩ := o
  obtain ⟨h1, h2, h3, h4, h5⟩ := Shown.mk.inj h
  dsimp only at h1 h2 h3 h4 h5
  have two {c : Array (alloc.vec.Vec U64) 2#usize} : c.val = [c.val[0]!, c.val[1]!] := by
    obtain ⟨x, y, e⟩ := List.length_eq_two.1 c.property
    simp [e]
  rw [Std.Array.ext _ _ (bytes_inj.1 h1), vec_nats h5, Std.Array.ext c c' (by rw [two, vec_nats h3, vec_nats h4, ← two]),
    alloc.vec.Vec.ext b b' (by rw [← map_asK b.val, h2, map_asK])]

variable [X : Ext] [L : Laws] {aes : Cipher} {g : Group} {k : ℕ} {M : Members}
theorem opening_spec (E : Sound aes) (G : FirmGroup g) {a} (F : (siteIn a).Fits g.profile) (j : Usize) (hj : j.val < 32) (m : (siteIn a).members.testBit j.val)
    (b : Slice U8) (leaves : alloc.vec.Vec Digest) (ll : leaves.val.length < 2 ^ 31) (H : Holds g.profile k M) (hk : k < 32) {x}
    (h : ((shownOf g.profile (siteIn a) j.val (bytes b.val)).elim (pure none) fun o => (fun c => some ((siteIn a).leaf j.val o.salt c, .inl o)) <$>
      rich ((siteIn a).commit g j.val o.first o.second o.mask o.keys)).run = ok (.ok x)) :
    Members.opening M (g, a, j) b leaves ⦃ Took g.profile k M leaves x ⦄ := by
  have := H.len
  unfold Members.opening
  refine spec_bind ((L.openings E.words _ a j G.row hj).2.1 b) fun r hr => ?_
  rcases e : shownOf g.profile (siteIn a) j.val (bytes b.val) with _ | o <;> rw [e] at hr h
  · cases ok_inj h
    rw [matches_err' hr]
    exact (spec_ok _).2 ⟨by simp, H.next, by simp, nofun⟩
  obtain ⟨u, rfl, rfl⟩ := matches_ok' hr
  obtain ⟨_, h, e'⟩ := run_map_ok h
  obtain ⟨c, hc, rfl⟩ := rich_ok h
  cases e'
  obtain ⟨⟨-, f1⟩, f2, f3, f4⟩ := shown_fits e
  simp only [SeedEngine.Proof.Gr.aget u.centres 0#usize (by simp), SeedEngine.Proof.Gr.aget u.centres 1#usize (by simp), bind_tc_ok, lift_eq, unwrap_eq]
  refine spec_bind ((L.commits aes E).2.2 g a j _ _ _ _ c G F m hj (by rw [deref_val]; exact sized_of f2) (by rw [deref_val]; exact sized_of f3)
    (by rw [deref_val]; exact sized_of f4) (by simpa [shownIn, elsK] using f1) (by simp only [deref_val]; exact hc)) fun z ⟨hz, _⟩ => ?_
  refine spec_bind ((L.commits aes E).1 a j _ _) fun d hd => ?_
  simp only [push_eq leaves d ll, push_eq M.opened u (by omega), bind_tc_ok]
  have v1 : (vec (leaves.val ++ [d])).val = _ := toVec_val (by simp; omega)
  have v2 : (vec (M.opened.val ++ [u])).val = _ := toVec_val (by simp; omega)
  refine (spec_ok _).2 ⟨by simp, ⟨⟨H.next.len.1, by simp [v2]; omega⟩, H.sized⟩, by simp [v1], ?_⟩
  rintro _ ⟨⟩
  exact ⟨by rw [v1, List.map_append, List.map_singleton, hd, deref_val, hz, to_slice_val]; rfl, fun i h => ⟨by simpa [List.filterMap_cons] using h.1, by simpa [v2] using h.2⟩⟩

theorem commit_spec (E : Sound aes) (G : FirmGroup g) (a) (j : Usize) (hj : j.val < 32) (b : Slice U8) (lb : 32 ≤ b.val.length)
    (leaves : alloc.vec.Vec Digest) (ll : leaves.val.length < 2 ^ 31) (H : Holds g.profile k M) (hk : k < 32) :
    Members.commit M (g, a, j) b leaves ⦃ Took g.profile k M leaves (((siteIn a).read g.profile j.val ((bytes b.val).drop 32)).map fun x =>
      ((siteIn a).leaf j.val ((bytes b.val).take 32) ((bytes b.val).drop 32), .inr x)) ⦄ := by
  have := H.len
  unfold Members.commit
  simp only [uncurry_apply_pair]
  step as ⟨s, t, _, _, hs, ht⟩
  refine spec_bind ((L.commits aes E).1 a j _ _) fun d hd => ?_
  rw [push_eq leaves d ll, bind_tc_ok]
  have v1 : (vec (leaves.val ++ [d])).val = _ := toVec_val (by simp; omega)
  refine spec_bind ((L.adds aes E g G).1 a j t hj) fun r hr => ?_
  rw [ht, bytes_drop] at hr
  rw [hs, ht, bytes_take, bytes_drop] at hd
  rcases e : (siteIn a).read g.profile j.val ((bytes b.val).drop 32) with _ | o <;> rw [e] at hr
  · rw [matches_err' hr]
    exact (spec_ok _).2 ⟨by simp, H.next, by simp [v1], nofun⟩
  obtain ⟨u, rfl, rfl⟩ := matches_ok' hr
  have v2 : (vec (M.terms.val ++ [u])).val = _ := toVec_val (by simp; omega)
  simp only [push_eq M.terms u (by omega), bind_tc_ok]
  refine (spec_ok _).2 ⟨by simp, ⟨⟨by simp [v2]; omega, H.next.len.2⟩, ?_⟩, by simp [v1], ?_⟩
  · rw [v2]; exact List.forall_mem_append.2 ⟨H.sized, List.forall_mem_singleton.2 ⟨(read_sized e).1.imp sized_of sized_of, sized_of (read_sized e).2⟩⟩
  rintro _ ⟨⟩
  exact ⟨by rw [v1, List.map_append, List.map_singleton, hd], fun i h => ⟨by simpa [v2] using h.1, by simpa [List.filterMap_cons] using h.2⟩⟩

omit X L in
theorem share_le {w} (K : Kept' g w) (j y) : share g w j y ≤ 2 ^ 14 := by
  have := opening_le K.row (site g w y) j; have := size_le K.row (site g w y) j
  unfold share; split_ifs <;> omega
omit X L in
theorem start_succ (w j y) : start g w j (y + 1) = start g w j y + share g w j y := by simp [start, List.range_succ]
omit X L in
theorem start_le {w} (K : Kept' g w) (j y) : start g w j y ≤ 2 ^ 14 * y := by
  induction y with
  | zero => simp [start]
  | succ y ih => have := share_le K j y; rw [start_succ]; omega

theorem read_spec (E : Sound aes) (G : FirmGroup g) {w} (K : Kept' g w) {a y} (hy : y < 128) (ea : siteIn a = site g w y) (F : (siteIn a).Fits g.profile) (j : Usize)
    (hj : j.val < 32) (m : (siteIn a).members.testBit j.val) (b : Slice U8) (i n : Usize) (hi : i.val = start g w j.val y) (hn : n.val = share g w j.val y)
    (c : Bool) (hc : c = true ↔ y ∈ audited w) (leaves : alloc.vec.Vec Digest) (ll : leaves.val.length < 2 ^ 31) (H : Holds g.profile k M) (hk : k < 32) {x}
    (h : (partIn g w j.val y (bytes b.val)).run = ok (.ok x)) : Members.read M (g, a, j) (b, i, n) c leaves ⦃ Took g.profile k M leaves x ⦄ := by
  have := share_le K j.val y; have := start_le K j.val y; have := usize_big
  obtain ⟨u, eu, hu⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := n) (by omega))
  unfold partIn at h
  unfold Members.read
  simp only [uncurry_apply_pair, eu, bind_tc_ok]
  simp only [← hi, ← hn, ← ea, ← hc, bytes_length, ← bytes_drop, ← bytes_take] at h
  split <;> rename_i d
  · rw [if_pos (by scalar_tac)] at h
    cases ok_inj h
    exact (spec_ok _).2 ⟨by simp, H.next, by simp, nofun⟩
  rw [if_neg (by scalar_tac)] at h
  have cut := slice_part b i u (by omega) (by scalar_tac)
  rw [show u.val - i.val = n.val by omega] at cut
  cases c <;> refine spec_bind cut fun s hs => ?_ <;> rw [← hs] at h
  · rw [if_neg (by simp)] at h
    cases ok_inj h
    rw [bytes_drop, bytes_take]
    refine commit_spec E G a j hj s ?_ leaves ll H hk
    rw [share, ← ea, if_pos m, if_neg (by simp [← hc])] at hn
    rw [hs, List.length_take, List.length_drop]; scalar_tac
  · exact opening_spec E G F j hj m s leaves ll H hk h

end Refine.FrazilRobust.Proof.Watcher
