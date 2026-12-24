import Refine.GlazeJoined.Proof.Pool.Held
import Refine.MoulinUnaided.Proof.DealKeys
/-! # The pads of src/listing.rs, and the keys of src/pool.rs by place -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeJoined.Pooled.Sn
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust moulin_mpc glaze_joined
open Refine.MoulinUnaided.Wire (Wide asks ok_bind err_bind check_eq same_spec vec_at vec_clone Ends)
open Refine.Glaze (F Four cshake stream digest two eight four fp fourOf strs text Runs Canon Holds drawF draws)
open Refine.Mldsa (read Gives)
attribute [local irreducible] Glaze.Runs

/-- The shares of G quartets, in the order of the draws: four of E and four of mu for each quartet. -/
def Laid (G : ℕ) (e : List glaze_proof.field.Fp) (mu : List Fours) (u : ℕ → F) : Prop := e.length = 4 * G ∧ mu.length = G ∧
  (∀ k < 4 * G, Canon e[k]! ∧ fp e[k]! = u (8 * (k / 4) + k % 4)) ∧ ∀ g < G, ∀ j < 4, Canon (mu[g]!).val[j]! ∧ fp (mu[g]!).val[j]! = u (8 * g + 4 + j)
theorem Laid.congr {G e mu u u'} (h : Laid G e mu u) (hu : ∀ n < 8 * G, u n = u' n) : Laid G e mu u' :=
  ⟨h.1, h.2.1, fun k hk => by rw [← hu _ (by omega)]; exact h.2.2.1 k hk, fun g hg j hj => by rw [← hu _ (by omega)]; exact h.2.2.2 g hg j hj⟩
theorem bang_set {α : Type} [Inhabited α] (l : List α) (i k : ℕ) (a : α) (hi : i < l.length) : (l.set i a)[k]! = if k = i then a else l[k]! := by
  split_ifs with h
  · subst h; rw [getElem!_pos _ _ (by simpa), List.getElem_set_self]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]
theorem getD_snoc (xs : List F) (y : F) (n : ℕ) : (xs ++ [y]).getD n 0 = if n = xs.length then y else xs.getD n 0 := by
  split_ifs with h
  · subst h; simp
  · rcases lt_or_gt_of_ne h with c | c
    · rw [List.getD_append _ _ _ _ c]
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ c.le]
/-- The values u, with s times the draws xs added from place n on. -/
def plus (u : ℕ → F) (s : F) (n : ℕ) (xs : List F) (i : ℕ) : F := u i + if n ≤ i then s * xs.getD (i - n) 0 else 0
variable [X : glaze_joined.Ext] (w : Wide) {G : ℕ} (hG : G ≤ 2 ^ 22) {s : glaze_proof.field.Fp} (hs : Canon s) {g : Usize} (hg : g.val < G)
include w hG hs
section
include hg
theorem first_four {f j mu u} (v d) (hd : Gives d f j) (h : Laid G v.val mu u) : Runs (listing.pad_loop0_loop0_loop0 ⟨0#usize, 4#usize⟩ v d s g)
    (draws (oneF f) 4 j) fun r y => Gives r.2 f y.2 ∧ Laid G r.1.val mu (plus u (fp s) (8 * g.val) y.1) := by
  unfold Wide at w
  unfold listing.pad_loop0_loop0_loop0
  refine Runs.draws_loop _ _ (fun xs j (r : alloc.vec.Vec _ × _) => Gives r.2 f j ∧ Laid G r.1.val mu (plus u (fp s) (8 * g.val) xs)) _
    4#usize _ j ⟨hd, h.congr fun n _ => by simp [plus]⟩ ?_ ?_
  · rintro k it it' ⟨v, d⟩ xs j hk e hx ⟨h1, h2⟩
    have hk : k.val < 4 := hk
    have : v.val.length = 4 * G := h2.1
    simp only [listing.pad_loop0_loop0_loop0.body, e, bind_tc_ok]
    refine Runs.step ?_; step as ⟨i, hi⟩
    refine Runs.step ?_; step as ⟨i1, hi1⟩
    refine Runs.step ?_; step as ⟨b, hb, hback⟩
    rw [← Option.bind_fun_some (oneF f j)]
    refine one_runs d h1 _ _ _ fun x d1 j1 c q => ?_
    have old := h2.2.2.1 i1.val (by omega)
    rw [getElem!_pos v.val _ (by omega), ← hb] at old
    refine Runs.step (spec_mono (Glaze.mul_spec _ _ hs c) fun y hy => Runs.step (spec_mono (Glaze.add_assign_spec _ _ old.1 hy.1) fun z hz => ?_))
    refine Runs.ok ⟨_, rfl, q, by simp [hback, this], h2.2.1, fun n hn => ?_, fun a ha t ht => ?_⟩
    · simp only [hback, alloc.vec.Vec.set_val_eq]
      rw [bang_set _ _ _ _ (by omega)]
      split_ifs with c'
      · refine ⟨hz.1, ?_⟩
        rw [hz.2, hy.2, old.2, c', plus, plus, if_pos (by omega), if_pos (by omega), getD_snoc, if_pos (by omega), List.getD_eq_default _ _ (by omega)]; ring
      · refine ⟨(h2.2.2.1 n hn).1, (h2.2.2.1 n hn).2.trans ?_⟩
        rw [plus, plus, getD_snoc]; split_ifs <;> first | rfl | omega
    · refine ⟨(h2.2.2.2 a ha t ht).1, (h2.2.2.2 a ha t ht).2.trans ?_⟩
      rw [plus, plus, getD_snoc]; split_ifs <;> first | rfl | omega
  · rintro it it' ⟨v, d⟩ xs j e hx h
    simp only [listing.pad_loop0_loop0_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩
theorem next_four {f j e u} (v d) (hd : Gives d f j) (h : Laid G e v.val u) : Runs (listing.pad_loop0_loop0_loop1 ⟨0#usize, 4#usize⟩ v d s g)
    (draws (oneF f) 4 j) fun r y => Gives r.2 f y.2 ∧ Laid G e r.1.val (plus u (fp s) (8 * g.val + 4) y.1) := by
  unfold listing.pad_loop0_loop0_loop1
  refine Runs.draws_loop _ _ (fun xs j (r : alloc.vec.Vec Fours × _) => Gives r.2 f j ∧ Laid G e r.1.val (plus u (fp s) (8 * g.val + 4) xs)) _
    4#usize _ j ⟨hd, h.congr fun n _ => by simp [plus]⟩ ?_ ?_
  · rintro k it it' ⟨v, d⟩ xs j hk e' hx ⟨h1, h2⟩
    have hk : k.val < 4 := hk
    have : v.val.length = G := h2.2.1
    simp only [listing.pad_loop0_loop0_loop1.body, e', bind_tc_ok]
    refine Runs.step ?_; step as ⟨a, ha, hback⟩
    refine Runs.step ?_; step as ⟨b, hb, hback1⟩
    rw [← Option.bind_fun_some (oneF f j)]
    refine one_runs d h1 _ _ _ fun x d1 j1 c q => ?_
    have old := h2.2.2.2 g.val hg k.val hk
    rw [getElem!_pos v.val _ (by omega), ← ha, getElem!_pos a.1.val _ (by simpa), ← hb] at old
    refine Runs.step (spec_mono (Glaze.mul_spec _ _ hs c) fun y hy => Runs.step (spec_mono (Glaze.add_assign_spec _ _ old.1 hy.1) fun z hz => ?_))
    refine Runs.ok ⟨_, rfl, q, h2.1, by simp [hback, this], fun n hn => ?_, fun t ht i hi => ?_⟩
    · refine ⟨(h2.2.2.1 n hn).1, (h2.2.2.1 n hn).2.trans ?_⟩
      rw [plus, plus, getD_snoc]; split_ifs <;> first | rfl | omega
    · simp only [hback, hback1, alloc.vec.Vec.set_val_eq]
      rw [bang_set _ _ _ _ (by omega)]
      have keep := h2.2.2.2 t ht i hi
      split_ifs with c'
      · rw [Array.set_val_eq, bang_set _ _ _ _ (by simpa)]
        split_ifs with c''
        · refine ⟨hz.1, ?_⟩
          rw [hz.2, hy.2, old.2, c', c'', plus, plus, if_pos (by omega), if_pos (by omega), getD_snoc, if_pos (by omega),
            List.getD_eq_default _ _ (by omega)]; ring
        · rw [c', getElem!_pos v.val _ (by omega), ← ha] at keep
          refine ⟨keep.1, keep.2.trans ?_⟩
          rw [c', plus, plus, getD_snoc]; split_ifs <;> first | rfl | omega
      · refine ⟨keep.1, keep.2.trans ?_⟩
        rw [plus, plus, getD_snoc]; split_ifs <;> first | rfl | omega
  · rintro it it' ⟨v, d⟩ xs j e hx h
    simp only [listing.pad_loop0_loop0_loop1.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩
end
theorem pair_runs {f u} (v v1 d) (n : Usize) (hn : n.val = G) (hd : Gives d f 0) (h : Laid G v.val v1.val u) :
    Runs (listing.pad_loop0_loop0 ⟨0#usize, n⟩ v v1 d s) (drawF f (8 * G) 0) fun r y => Laid G r.1.val r.2.val fun i => u i + fp s * y.1.getD i 0 := by
  rw [drawF_eq, draws_mul, ← hn, ← bind_pure (listing.pad_loop0_loop0 ..)]
  refine Runs.map (Q := fun r y => Laid n.val r.1.val r.2.val fun i => u i + fp s * y.1.flatten.getD i 0) ?_ fun _ _ _ h => (spec_ok _).2 h
  subst hn
  unfold listing.pad_loop0_loop0
  refine Runs.draws_loop _ _ (fun xs j (r : alloc.vec.Vec _ × alloc.vec.Vec Fours × _) => Gives r.2.2 f j ∧ xs.flatten.length = 8 * xs.length ∧
    Laid n.val r.1.val r.2.1.val fun i => u i + fp s * xs.flatten.getD i 0) _ n _ 0 ⟨hd, rfl, h.congr fun _ _ => by simp⟩ ?_ ?_
  · rintro k it it' ⟨v, v1, d⟩ xs j hk e hx ⟨h1, h2, h3⟩
    simp only [listing.pad_loop0_loop0.body, e, bind_tc_ok]
    rw [show 8 = 4 + 4 from rfl, draws_add]
    refine Runs.bind (first_four w hG hs hk v d h1 h3) ?_
    rintro ⟨v2, d1⟩ y ey ⟨g1, l1⟩
    refine Runs.map (next_four w hG hs hk v1 d1 g1 l1) ?_
    rintro ⟨v3, d2⟩ z ez ⟨g2, l2⟩
    have ly := Glaze.draws_length ey; have lz := Glaze.draws_length ez
    refine (spec_ok _).2 ⟨_, rfl, g2, by simp [h2, ly, lz]; omega, l2.congr fun i _ => ?_⟩
    simp only [plus, List.flatten_append, List.flatten_singleton]
    rcases lt_or_ge i (8 * k.val) with c | c
    · rw [if_neg (by omega), if_neg (by omega), List.getD_append _ _ _ _ (by omega)]; ring
    · rw [List.getD_eq_default xs.flatten _ (by omega), List.getD_append_right _ _ _ _ (by omega), h2, hx, if_pos c]
      split_ifs with c'
      · rw [List.getD_eq_default y.1 _ (by omega), List.getD_append_right _ _ _ _ (by omega), ly, show i - 8 * k.val - 4 = i - (8 * k.val + 4) by omega]; ring
      · rw [List.getD_append _ _ _ _ (by omega)]; ring
  · rintro it it' ⟨v, v1, d⟩ xs j e hx h
    simp only [listing.pad_loop0_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, h.2.2⟩
omit w hG hs X
theorem fold_skip {M : Type} [AddCommMonoid M] (G : ℕ → Option M) (own : ℕ) : ∀ (l : List ℕ) (u : M),
    l.foldlM (fun t i => if i = own then some t else (G i).map (t + ·)) u = ((l.filter (· ≠ own)).mapM G).map (u + ·.sum)
  | [], u => by simp
  | i :: l, u => by
    rw [List.foldlM_cons]
    by_cases c : i = own
    · rw [if_pos c, List.filter_cons_of_neg (by simpa)]; exact fold_skip G own l u
    · rw [if_neg c, List.filter_cons_of_pos (by simpa), List.mapM_cons]
      cases G i with
      | none => rfl
      | some x =>
        refine (fold_skip G own l (u + x)).trans ?_
        cases (l.filter (· ≠ own)).mapM G <;> simp [add_assoc]
theorem erase_at {l : List ℕ} (nd : l.Nodup) {own} (ho : own < l.length) :
    l.erase l[own]! = ((List.range' 0 l.length).filter (· ≠ own)).map (l[·]!) := by
  have e : l = (List.range' 0 l.length).map (l[·]!) := List.ext_getElem (by simp) fun i h _ => by simp [h]
  rw [nd.erase_eq_filter]
  conv_lhs => rw [e, List.filter_map]
  refine congrArg _ (List.filter_congr fun i hi => ?_)
  have hi : i < l.length := by simpa using hi
  rw [← e]
  simp [hi, ho, nd.getElem_inj_iff, bne, beq_eq_decide]
/-- The keys of the other members, by place. -/
def ByPlace (set : List ℕ) (own : ℕ) (pairs : List Bytes) (keys : Bytes) : Prop :=
  keys.length = 32 * set.length ∧ ∀ p < set.length, p ≠ own → (keys.drop (32 * p)).take 32 = pairs[set[p]!]!
variable [X : glaze_joined.Ext]
include w hG
theorem pad_runs {u} (x : listing.Shares) (h : Laid G x.e.val x.mu.val u) {keys : Slice U8} {own : Usize} {set : Slice Usize} {pairs : List Bytes}
    (nd : (nats set.val).Nodup) (few : set.length ≤ 128) (ho : own.val < set.length) (hk : ByPlace (nats set.val) own.val pairs (bytes keys.val)) (sid) :
    let i := (nats set.val)[own.val]!
    Runs (listing.pad x keys own set sid) (((nats set.val).erase i).mapM fun j => (drawF (stream cshake "glaze-joined/pads"
      [pairs[j]!, bytes sid.val, two (min i j), two (max i j)]) (8 * G) 0).map fun y (n : ℕ) => if i < j then y.1.getD n 0 else -y.1.getD n 0)
      fun v y => Laid G v.e.val v.mu.val (u + y.sum) := by
  intro i
  have big := usize_big
  have ln : (nats set.val).length = set.len.val := by simp [nats]
  have lk : keys.length = 32 * set.length := by have := hk.1; rw [bytes_length, ln] at this; simpa using this
  let D (k : ℕ) := (drawF (stream cshake "glaze-joined/pads" [pairs[(nats set.val)[k]!]!, bytes sid.val, two (min i (nats set.val)[k]!),
    two (max i (nats set.val)[k]!)]) (8 * G) 0).map fun y (n : ℕ) => if i < (nats set.val)[k]! then y.1.getD n 0 else -y.1.getD n 0
  have main : Runs (listing.pad x keys own set sid) ((List.range' (0#usize).val (set.len.val - (0#usize).val)).foldlM
      (fun t k => if k = own.val then some t else (D k).map (t + ·)) u) fun v t => Laid G v.e.val v.mu.val t := by
    unfold listing.pad listing.pad_loop0
    refine Runs.index_loop _ _ (fun _ (v : listing.Shares) t => Laid G v.e.val v.mu.val t) _ _ _ _ _ (by simp) h ?_ ?_
    · intro k it it' v t _ lt e h
      have lt : k.val < set.val.length := by simpa using lt
      simp only [listing.pad_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      by_cases c : k = own
      · rw [if_pos c, if_pos (by rw [c])]; exact Runs.ok ⟨_, rfl, h⟩
      rw [if_neg c, if_neg fun z => c (UScalar.eq_of_val_eq z)]
      refine Runs.step ?_; step as ⟨me, hme⟩
      refine Runs.step ?_; step as ⟨other, hother⟩
      have e1 : i = me.val := by simp [i, nats, hme, show own.val < set.val.length from ho]
      have e2 : (nats set.val)[k.val]! = other.val := by simp [nats, hother, lt]
      refine Runs.step (spec_mono (P₀ := fun y : Usize × Usize => y.1.val = min me.val other.val ∧ y.2.val = max me.val other.val)
        (by split <;> exact (spec_ok _).2 (by scalar_tac)) fun ⟨lo, hi⟩ ⟨hlo, hhi⟩ => ?_)
      simp only [Std.lift, bind_tc_ok, Std.uncurry_apply_pair]
      refine Runs.step ?_; step as ⟨a, ha⟩
      refine Runs.step ?_; step as ⟨j, hj⟩
      refine Runs.step ?_; step as ⟨b, hb⟩
      refine Runs.step (spec_mono (piece (y := keys) (i := a) (j := b) (by simp only [Slice.length] at lk ⊢; omega)) fun y ⟨hy, ly⟩ => ?_)
      rw [show b.val - a.val = 32 by omega] at hy ly
      rw [ha, hk.2 k (by simpa [nats]) fun z => c (UScalar.eq_of_val_eq z), e2] at hy
      refine Runs.step (spec_mono (Glaze.draw_new_spec (named _ (by simp)) _ (by simp [ly])) fun d hd => ?_)
      simp only [parts, to_slice_val, Array.make, List.map_cons, List.map_nil, Array.from_val, Glaze.two_bytes, hy] at hd
      refine Runs.step (spec_mono (P₀ := fun z => Canon z ∧ fp z = if me.val < other.val then 1 else -1) ?_ fun z hz => ?_)
      · split
        · exact (spec_ok _).2 ⟨Glaze.one_canon, by rw [if_pos (by scalar_tac), Glaze.one_fp]⟩
        · exact spec_mono (Glaze.neg_spec _ Glaze.one_canon) fun _ q => ⟨q.1, by rw [if_neg (by scalar_tac), q.2, Glaze.one_fp]⟩
      dsimp only at hlo hhi
      simp only [D, e2, e1, ← hlo, ← hhi, Option.map_map]
      refine Runs.map (pair_runs w hG hz.1 v.e v.mu d _ (by simp [h.2.1]) hd h) fun ⟨r1, r2⟩ y _ hr => (spec_ok _).2 ⟨_, rfl, hr.congr fun n _ => ?_⟩
      simp only [hz.2, Function.comp, Pi.add_apply]; split_ifs <;> ring
    · intro it it' v t e h
      simp only [listing.pad_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  rw [fold_skip] at main
  rw [erase_at nd (by simpa [nats] using ho), List.mapM_map, ln]
  change Runs _ (List.mapM D _) _
  simp only [show (0#usize).val = 0 from rfl, Nat.sub_zero] at main
  generalize List.mapM D _ = o at main ⊢
  unfold Glaze.Runs at main ⊢
  cases o <;> exact main

end Refine.GlazeJoined.Pooled.Sn
