import Refine.FrazilRobust.Proof.Held.Base
/-! # Open elements and sketches -/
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

def sumOf (z : List Sheaf) (kind : ℕ) : ℕ := ((z.filter (·.kind = kind)).map (·.count)).sum
theorem ofKind_eq (z : List Sheaf) (k : ℕ) : ofKind z k = if OverP k then (0, sumOf z k) else (sumOf z k, 0) := by
  induction z with
  | nil => simp [ofKind, countsOf, sumOf]
  | cons b z ih =>
    rw [← List.singleton_append, ofKind_append, ih]
    by_cases e : b.kind = k <;> by_cases o : OverP k <;> simp [ofKind, countsOf, sumOf, e, o]
theorem ofKind_eq_snd {z : List Sheaf} {k : ℕ} (o : OverP k) : (ofKind z k).2 = sumOf z k := by rw [ofKind_eq, if_pos o]
theorem sumOf_take {z : List Sheaf} {i : ℕ} (hi : i < z.length) (k : ℕ) : sumOf (z.take (i + 1)) k = sumOf (z.take i) k + if z[i].kind = k then z[i].count else 0 := by
  rw [List.take_succ_eq_append_getElem hi]; by_cases e : z[i].kind = k <;> simp [sumOf, e, -List.take_append_getElem]
theorem sumOf_le (z : List Sheaf) (i k : ℕ) : sumOf (z.take i) k ≤ sumOf z k := by
  conv_rhs => rw [← List.take_append_drop i z]
  simp [sumOf, -List.take_append_drop]
theorem join_parts (l : List Both) (a : Both) : l.foldl (· ++ ·) a = ⟨a.k ++ l.flatMap (·.k), a.p ++ l.flatMap (·.p)⟩ := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih => simp [ih]
theorem padsOn_length {layer kid z j k y} (e : padsOn layer kid z j k = some y) : (y.k.length, y.p.length) = countsOf z := by
  obtain ⟨l, el, rfl⟩ := Option.map_eq_some_iff.1 e
  clear e
  rw [join_parts]
  induction z generalizing l with
  | nil => cases el; rfl
  | cons b z ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at el
    obtain ⟨a, ea, r, er, rfl⟩ := el
    have := drawnAs_length ea; have := ih r er
    rw [← List.singleton_append (x := b), countsOf_append]
    by_cases o : OverP b.kind <;> simp_all [countsOf]
theorem weights_length {x : Feud} {n w} (e : x.weights n = some w) : (w.k.length, w.p.length) = n := by
  obtain ⟨l, el, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 el
  simp [elementsIn_read]
/-- The counts of open elements are small. -/
theorem sheaves_small {g j o} (hg : Sizes g.profile) (f : FitList g j o) (n : ℕ) : let z := o.tale.sheaves g.profile n
    z.length ≤ 97 ∧ (∀ k, sumOf z k ≤ 300) ∧ (z.map (·.count + 1)).sum < 2 ^ 20 ∧ (countsOf z).1 + (countsOf z).2 < 2 ^ 20 := by
  intro z
  obtain ⟨k0, k1, -, -, k2, k3, k4, len, each⟩ := kinds o.tale g.profile n
  obtain ⟨c0, c1, c2⟩ := small_counts f.tale.1.toSized
  have := hg.f; have := hg.t
  have := Nat.mul_le_mul c2 (show g.profile.f.val + 1 ≤ 9 by omega)
  have := Nat.mul_le_mul (show min o.tale.released n ≤ 16 by omega) (show g.profile.t.val ≤ 17 by omega)
  simp only [ofKind_eq, OverP] at k0 k1 k2 k3 k4
  have all (k) : sumOf z k ≤ 300 := by
    by_cases c : k < 5
    · interval_cases k <;> simp only [z] <;> simp at * <;> first | omega | (split at k1 <;> omega)
    · rw [sumOf, List.filter_eq_nil_iff.2 fun b hb => by have := (each b hb).1; simp; omega]; simp
  have one (b) (hb : b ∈ z) : b.count ≤ 300 := (List.single_le_sum (by simp) _ (List.mem_map_of_mem (List.mem_filter.2 ⟨hb, by simp⟩))).trans (all b.kind)
  have total : (z.map (·.count + 1)).sum ≤ 97 * 301 := (List.sum_le_card_nsmul _ 301 fun x hx => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx; exact Nat.succ_le_succ (one b hb)).trans (by simp only [List.length_map, smul_eq_mul, z]; omega)
  refine ⟨by simp only [z]; omega, all, by omega, ?_⟩
  have : (countsOf z).1 + (countsOf z).2 ≤ (z.map (·.count + 1)).sum := by
    generalize z = l
    induction l with
    | nil => simp [countsOf]
    | cons b l ih => rw [← List.singleton_append, countsOf_append]; by_cases o : OverP b.kind <;> simp [countsOf, o] at ih ⊢ <;> omega
  omega
theorem others_length {h : Holder} {o : Opened} (hj : h.keys.me.val < 32) (f : FitList h.share.group h.keys.me.val o) :
    (o.others h).length = h.share.group.profile.t.val - 1 := by
  rw [Opened.others, List.length_erase_of_mem (mem_rising.2 ⟨hj, f.tale.2.1⟩)]; exact congrArg (· - 1) f.tale.1.signers.1

variable [X : Ext]
theorem sketches_length {aes} {h : Holder} {o : Opened} {x ψ} (e : o.sketches aes h x = some ψ) : ψ.k.length = (o.others h).length ∧
    ψ.p.length = if 0 < (countsOf (o.tale.sheaves h.share.group.profile x.height)).2 then (o.others h).length else 0 := by
  simp only [Opened.sketches, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨w, -, all, ea, rfl⟩ := e
  have := (mapM_take ea).1
  split <;> simp [this]
theorem bunches_spec (W : Words64) {g j l} (hg : Robust g.profile) (f : FitList g j (kept l)) (n : Usize) :
    story.Story.bunches l.story g n ⦃ r => r.val.map sheaf = (tale l.story).sheaves g.profile n.val ⦄ := by
  have := small_counts f.tale.1.toSized
  exact (((tales_holds W).2.2 l.story).2.2.1 (by change (tale _).released ≤ (tale _).masked ∧ (tale _).masked ≤ _ ∧ (tale _).steps.length ≤ _ at this; omega) n).2 g hg

theorem open_spec (W : Words64) {h : Holder} (hh : FitHolder h) {l} (hr : Reduced l) (f : FitList h.share.group h.keys.me.val (kept l)) (n : Usize) :
    list.List.open l h n ⦃ r => IsBoth r ((kept l).elements h n.val) ∧ r.k.val.length + r.p.val.length < 2 ^ 20 ⦄ := by
  have := umax W
  have hp := hh.sizes
  have := hp.t; have := hp.f
  obtain ⟨len, small, -⟩ := sheaves_small hp f n.val
  obtain ⟨-, -, k2, -, -, -, k4, -, each⟩ := kinds (kept l).tale h.share.group.profile n.val
  have small0 : ∀ k, sumOf ((kept l).tale.sheaves h.share.group.profile 0) k ≤ 300 := (sheaves_small hp f 0).2.1
  have k4' := (kinds (kept l).tale h.share.group.profile 0).2.2.2.2.2.2.1
  unfold list.List.open list.List.open_loop Opened.elements
  simp only [group_eq, bind_tc_ok, story.Open.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default]
  refine spec_bind (bunches_spec W hh.holds.share.group.row f n) fun v ev => ?_
  change _ = (kept l).tale.sheaves _ _ at ev
  generalize (kept l).tale.sheaves h.share.group.profile n.val = z at *
  have lv : v.val.length = z.length := by simp [← ev]
  generalize hP : List.mapIdx _ z = parts
  have lP : parts.length = z.length := by simp [← hP]
  refine index_loop _ (fun k (s : story.Open × Array Usize 5#usize) => IsBoth s.1 ((parts.take k).foldl (· ++ ·) ⟨[], []⟩) ∧
    s.1.k.val.length + s.1.p.val.length ≤ 600 * k ∧ ∀ c (hc : c < 5), (s.2.val[c]'(by simpa using hc)).val = sumOf (z.take k) c) _ _ _ _ (by simp)
    ⟨⟨rfl, by simp [RedSix]⟩, by simp, fun c hc => by interval_cases c <;> rfl⟩ ?_ ?_
  · rintro i it it' ⟨out, at'⟩ hi e ⟨h1, h2, h3⟩
    have hi : i.val < v.val.length := by simpa using hi
    dsimp only at h1 h2 h3
    have eb : z[i.val] = sheaf v.val[i.val] := by simp [← ev]
    obtain ⟨b1, b2, -⟩ := each _ (List.getElem_mem (lv ▸ hi))
    have part : parts[i.val] = if z[i.val].kind = 3 then ⟨(kept l).bodies[z[i.val].position]!.terms, []⟩ else ⟨(kept l).sent[z[i.val].kind]!.k,
        ((kept l).sent[z[i.val].kind]!.p.drop (sumOf (z.take i.val) z[i.val].kind)).take z[i.val].count⟩ := by simp [← hP, sumOf]
    have next := sumOf_take (lv ▸ hi) z[i.val].kind
    have le := (sumOf_le z (i.val + 1) z[i.val].kind).trans (small _)
    have le' := sumOf_le z (i.val + 1) z[i.val].kind
    have step := fun c => sumOf_take (lv ▸ hi) c
    rw [if_pos rfl] at next
    rw [eb] at b1 b2 part next le le' step
    generalize eb' : v.val[i.val] = b at *
    have hk : (UScalar.cast .Usize b.kind).val = b.kind.val := by scalar_tac
    simp only [list.List.open_loop.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ i hi, eb', lift, list.List.open_bunch]
    generalize UScalar.cast .Usize b.kind = c at hk
    simp only [sheaf, ← hk] at b1 b2 part next le le' step
    simp only [array_at (n := 5#usize) _ c b1, bind_tc_ok]
    refine spec_bind (Pₘ := fun r => IsBoth r (both out ++ parts[i.val]) ∧ r.k.val.length + r.p.val.length ≤ 600 * i.val + 600) ?_ fun r ⟨r1, r2⟩ =>
      spec_bind (Usize.add_spec (by rw [h3 _ b1]; omega)) fun s es => spec_bind (Array.update_spec _ _ _ (by simpa using b1)) fun a ea =>
      (spec_ok _).2 ⟨_, rfl, by rwa [List.take_succ_eq_append_getElem (by omega), List.foldl_append, ← h1.1], by dsimp only; omega, fun k hk' => ?_⟩
    · rw [part]
      split <;> rename_i q
      · have q : c.val = 3 := by rw [hk, q]; simp [story.BODY]
        have lt : b.position.val < l.bodies.val.length := by have := (b2 q).1; have := f.bodies.1; simp [kept, raw] at *; omega
        have := (f.bodies.2 (sealedOf l.bodies.val[b.position.val]) (List.mem_map_of_mem (List.getElem_mem lt))).1
        simp only [sealedOf, elsK, List.length_map] at this
        rw [index_eq _ _ lt, bind_tc_ok, if_pos q]
        refine spec_bind (extend_spec' _ (fun _ => rfl) _ _ (by simp; omega)) fun u eu => (spec_ok _).2 ⟨⟨?_, h1.2⟩, by simp [eu]; omega⟩
        show Both.mk _ _ = Both.mk _ _
        simp [eu, both, elsK, kept, raw, lt, sealedOf]
      · have q : c.val ≠ 3 := by rw [hk]; simpa [story.BODY, UScalar.eq_equiv] using q
        obtain ⟨x, ex, lx⟩ := sent_kind f b1
        have ex' : both (l.sent.val[c.val]'(by simpa using b1)) = x := by simpa [kept, raw, List.getElem?_eq_getElem (show c.val < l.sent.val.length by simpa using b1)] using ex
        have s0 := small0 c.val
        rw [if_neg q, show (kept l).sent[c.val]! = x by simp [ex]]
        have lo := congrArg (fun y : Both => y.k.length + y.p.length) h1.1
        simp only [both, elsK, elsSix, List.length_map] at lo
        rw [ofKind_eq] at lx
        have lx' : x.k.length ≤ 300 ∧ x.p.length ≤ 300 := by split at lx <;> simp only [Prod.mk.injEq] at lx <;> omega
        refine spec_mono ((((opens_holds W).2.2.2.1 out _ ⟨rfl, h1.2⟩ (by simp [both, elsK, elsSix]; omega)).2 _ x ⟨ex', hr.1 _ (List.getElem_mem _)⟩
          (by omega)).2 b _ fun o => ?_) fun r hr => ?_
        · rw [← hk] at o
          rw [if_pos o, ← ofKind_eq_snd o] at lx
          have : ofKind z c.val = ofKind ((kept l).tale.sheaves h.share.group.profile 0) c.val := by rcases o with o | o <;> rw [o]; exacts [k2, k4.trans k4'.symm]
          rw [← this, ofKind_eq_snd o] at lx
          rw [h3 _ b1]; simp at lx; omega
        · rw [← hk, h3 _ b1] at hr
          have e : (if OverP c.val then (⟨[], (x.p.drop (sumOf (z.take i.val) c.val)).take b.count.val⟩ : Both) else ⟨x.k, []⟩) =
              ⟨x.k, (x.p.drop (sumOf (z.take i.val) c.val)).take b.count.val⟩ := by split <;> simp_all
          refine ⟨e ▸ hr, ?_⟩
          have := congrArg (fun y : Both => y.k.length + y.p.length) (e ▸ hr).1
          simp only [both, elsK, elsSix, List.length_map, append_k, append_p, List.length_append, List.length_take] at this
          omega
    · simp only [ea, Array.set_val_eq, List.getElem_set, step]
      split <;> rename_i q
      · subst q; rw [es, h3 _ b1]
      · rw [h3 k hk', add_zero]
  · rintro it it' ⟨out, at'⟩ e ⟨h1, h2, -⟩
    simp only [list.List.open_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp; omega)] at h1, by simp at h2; omega⟩

theorem sketches_spec {aes} (hX : Sound aes) {h : Holder} (hh : FitHolder h) {l} (f : FitList h.share.group h.keys.me.val (kept l)) (x : story.Quarrel) {ψ}
    (e : (kept l).sketches aes h (feud x) = some ψ) : list.List.sketches l h x ⦃ r => IsBoth r ψ ⦄ := by
  have W := hX.words
  have := umax W
  have hp := hh.sizes
  have := hp.t; have := hp.f; have := hp.n; have := hp.slots
  have lo := others_length hh.terms.2.2.2.1 f
  have hS := signing_of f.tale.1.toSized f.tale.2.1
  obtain ⟨-, -, s1, s2⟩ := sheaves_small hp f x.height.val
  simp only [Opened.sketches, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨w, ew, all, ea, rfl⟩ := e
  obtain ⟨la, get⟩ := mapM_take ea
  unfold list.List.sketches list.List.sketches_loop0 list.List.sketches_loop1
  simp only [group_eq, me_eq, bind_tc_ok]
  refine spec_bind (bunches_spec W hh.holds.share.group.row f _) fun v ev => others_spec _ _ hh.terms.2.2.2.1 (k := fun _ => _) fun _ others _ ho => ?_
  change _ = (kept l).tale.sheaves _ (feud x).height at ev
  change nats others.val = (kept l).others h at ho
  change (((kept l).tale.sheaves _ (feud x).height).map _).sum < _ at s1
  change (countsOf ((kept l).tale.sheaves _ (feud x).height)).1 + (countsOf ((kept l).tale.sheaves _ (feud x).height)).2 < _ at s2
  generalize (kept l).tale.sheaves h.share.group.profile (feud x).height = z at *
  obtain ⟨c1, c2⟩ := (opens_holds W).2.1 v.deref (by rw [deref_val, ev]; omega)
  rw [deref_val, ev] at c1 c2
  have lt (k) (hk : k < others.val.length) : others.val[k].val < h.share.group.profile.n.val :=
    hS.lt (List.mem_of_mem_erase (show _ ∈ (kept l).others h from ho ▸ List.mem_map_of_mem (List.getElem_mem hk)))
  have lo' : others.val.length = ((kept l).others h).length := by rw [← ho, nats_length]
  let wants (r k : ℕ) := ((nats others.val).take k).map fun u => maskWish h.keys.me.val u r
  refine spec_bind c1 fun counts ec => spec_bind (index_loop _ (fun k (s : alloc.vec.Vec Want × alloc.vec.Vec Want) => s.1.val.map wish = wants 0 k ∧
    s.2.val.map wish = wants 1 k) (fun s => s.1.val.map wish = wants 0 others.val.length ∧ s.2.val.map wish = wants 1 others.val.length) _ _ _ (by simp)
    ⟨rfl, rfl⟩ ?_ ?_) fun ⟨a, b⟩ ⟨ea', eb'⟩ => ?_
  · rintro k it it' ⟨a, b⟩ hk n ⟨q1, q2⟩
    have hk : k.val < others.val.length := by simpa using hk
    have := lt _ hk
    have l1 := congrArg List.length q1; have l2 := congrArg List.length q2
    simp only [wants, List.length_map, List.length_take] at l1 l2
    simp only [list.List.sketches_loop0.body, n, bind_tc_ok, uncurry_apply_pair, index_eq _ k hk]
    refine spec_bind ((tags_holds W x.d x.d 0#usize _ _ 0#usize 0#u8).2.2.2.1 hh.terms.2.2.2.1 (by omega) (by simp)) fun u eu =>
      spec_bind (push_at W _ _ (by omega)) fun a' e1 => spec_bind ((tags_holds W x.d x.d 0#usize _ _ 1#usize 0#u8).2.2.2.1 hh.terms.2.2.2.1 (by omega) (by simp))
      fun u' eu' => spec_bind (push_at W _ _ (by omega)) fun b' e2 => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩ <;>
      simp only [wants, Frazil.Proof.Lists.nats_take_succ hk, List.map_append, e1, e2, List.map_singleton, eu, eu'] at q1 q2 ⊢
    · rw [q1]; rfl
    · rw [q2]; rfl
  · rintro it it' ⟨a, b⟩ n q
    simp only [list.List.sketches_loop0.body, n, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa using q⟩
  simp only [wants, List.take_of_length_le (nats_length others.val).le] at ea' eb'
  have placed {c : alloc.vec.Vec Want} {r} (hr : r < 2) (q : c.val.map wish = (nats others.val).map fun u => maskWish h.keys.me.val u r) :
      Placed c.deref.val ∧ (∀ u ∈ c.deref.val, u.slot.val < h.share.group.profile.slots.val) ∧ c.val.length = others.val.length := by
    have lc : c.val.length = others.val.length := by simpa using congrArg List.length q
    have each (u) (hu : u ∈ c.val) : u.block.val < 2 ^ 55 ∧ u.slot.val = 0 := by
      obtain ⟨k, hk, e⟩ := List.mem_map.1 (q ▸ List.mem_map_of_mem (f := wish) hu)
      have := hS.lt (List.mem_of_mem_erase (show _ ∈ (kept l).others h from ho ▸ hk)); have := hh.terms.2.2.2.1
      simp only [maskWish, wish, Prod.mk.injEq] at e
      omega
    rw [deref_val]; exact ⟨⟨by omega, fun u hu => (each u hu).1⟩, fun u hu => by rw [(each u hu).2]; omega, lc⟩
  obtain ⟨p1, p2, p3⟩ := placed (by omega) ea'
  obtain ⟨p4, -, p5⟩ := placed (by omega) eb'
  simp only [uncurry_apply_pair]
  refine spec_bind ((tags_holds W x.d x.d 0#usize 0#usize 0#usize 0#usize 0#u8).2.2.2.2 x).1 fun rid er => spec_bind (expand_spec hX hh rid _ _ p1 p4 p2)
    fun masks ⟨_, m1, _, m2⟩ => spec_bind ((opens_holds W).2.2.1 x counts _ _ w ec (by omega) ew) fun wv hw => ?_
  rw [er, deref_val] at m1 m2
  have lw := weights_length ew
  have pos : 0 < (counts.val[1]'(by simp)).val ↔ 0 < (countsOf z).2 := by
    have := List.getElem_of_eq ec (i := 1) (by simp); simp only [nats, List.getElem_map] at this; rw [this]; rfl
  refine spec_bind (index_loop _ (fun k (s : alloc.vec.Vec seed_engine.k.K × alloc.vec.Vec seed_engine.large.Six) =>
    IsBoth ⟨s.1, s.2⟩ ⟨(all.take k).map (·.1), if 0 < (countsOf z).2 then (all.take k).map (·.2) else []⟩)
    (fun s => IsBoth ⟨s.1, s.2⟩ ⟨all.map (·.1), if 0 < (countsOf z).2 then all.map (·.2) else []⟩) _ _ _ (by simp) ⟨by simp [both, elsK, elsSix], nofun⟩ ?_ ?_)
    fun ⟨a, b⟩ q => (spec_ok _).2 q
  · rintro k it it' ⟨u, u'⟩ hk n ⟨q1, q2⟩
    have hk : k.val < others.val.length := by simpa using hk
    simp only [both, Both.mk.injEq] at q1
    obtain ⟨y, ey, ey'⟩ := get k.val (by omega)
    obtain ⟨π, eπ, rfl⟩ := Option.map_eq_some_iff.1 ey
    rw [nats_get ho hk] at eπ ey'
    obtain ⟨ll, el⟩ := layer_at hh (lt _ hk)
    have lπ := padsOn_length eπ
    have l1 : u.val.length ≤ k.val := by have := congrArg List.length q1.1; simp [elsK] at this; omega
    have l2 : u'.val.length ≤ k.val := by have := congrArg List.length q1.2; split at this <;> simp only [elsSix, List.length_map, List.length_take, List.length_nil] at this <;> omega
    have lk : k.val < masks.own_k.val.length := by have := congrArg List.length m1; simp [elsK] at this; omega
    have lp : k.val < masks.own_p.val.length := by have := congrArg List.length m2.2; simp [elsSix] at this; omega
    have o1 := List.getElem_of_eq m1 (i := k.val) (by simpa [elsK] using lk)
    have o2 := List.getElem_of_eq m2.2 (i := k.val) (by simpa [elsSix] using lp)
    have w1 := List.getElem_of_eq ea' (i := k.val) (by simpa [p3] using hk)
    have w2 := List.getElem_of_eq eb' (i := k.val) (by simpa [p5] using hk)
    simp only [elsK, elsSix, List.getElem_map, nats] at o1 o2 w1 w2
    have lw1 : w.k.length = _ := congrArg Prod.fst lw
    have lw2 : w.p.length = _ := congrArg Prod.snd lw
    have lπ1 : π.k.length = _ := congrArg Prod.fst lπ
    have lπ2 : π.p.length = _ := congrArg Prod.snd lπ
    simp only [list.List.sketches_loop1.body, n, bind_tc_ok, uncurry_apply_pair, index_eq _ k hk, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      index_eq _ _ ll, group_eq, index_eq _ k lk, index_eq _ k lp, ct.open, array_at (n := 2#usize) counts 1#usize (by simp)]
    refine spec_bind (c2 _ _ _ _ π (el ▸ eπ)) fun pv hπ => spec_bind ((((opens_holds W).2.2.2.1 pv π hπ (by omega)).2 wv w hw (by omega)).1 (by omega) (by omega))
      fun ⟨k1, p1⟩ ⟨u1, u2⟩ => spec_bind (SeedEngine.Proof.plusK_spec _ _) fun k3 e3 => spec_bind (push_at W _ _ (by omega)) fun v3 f3 => ?_
    have a1 : elsK v3.val = (all.take (k.val + 1)).map (·.1) := by
      rw [List.take_add_one, ey', List.map_append, ← q1.1, f3, ← w1]; simp [elsK, e3, u1, o1, wish]
    split <;> rename_i c
    · have c : 0 < (countsOf z).2 := pos.1 c
      rw [if_pos c] at q1
      refine spec_bind (Large.minusSix _ _ u2 ⟨m2.1 _ (List.getElem_mem lp), o2⟩) fun s4 e4 => spec_bind (push_at W _ _ (by omega)) fun v4 f4 =>
        (spec_ok _).2 ⟨_, rfl, ?_, fun y hy => (List.mem_append.1 (f4 ▸ hy)).elim (q2 y) fun q => List.mem_singleton.1 q ▸ e4.1⟩
      rw [both, a1, if_pos c, List.take_add_one, ey', List.map_append (f := fun x : K × Six => x.2), ← q1.2, f4, ← w2]; simp [elsSix, e4.2, wish]
    · have c : ¬ 0 < (countsOf z).2 := mt pos.2 c
      rw [if_neg c] at q1
      exact (spec_ok _).2 ⟨_, rfl, by rw [both, a1, if_neg c, q1.2], q2⟩
  · rintro it it' ⟨a, b⟩ n q
    simp only [list.List.sketches_loop1.body, n, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp; omega)] at q⟩

end Refine.FrazilRobust.Proof.Lists
