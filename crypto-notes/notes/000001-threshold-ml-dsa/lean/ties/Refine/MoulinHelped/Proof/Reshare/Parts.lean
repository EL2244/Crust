import Refine.MoulinHelped.Core.Proof.Field.Words
import Refine.MoulinHelped.Proof.Reshare.Base
open Common Refine.Moulin MoulinMajority MoulinHelped
/-! # The calls of reshare.rs -/
set_option maxRecDepth 4000
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Helped.Reshare
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open moulin_helped.reshare (Reshare)
variable {G : Setup} {X : Tables} {role : Role} {p : Fixed G} {early : Bool} {s : Reshare} {H : Here G}
  {F : Type} {I : field.Scalar F} {h : Bool} [Fact (modulus h).Prime] {L : Laws I (modulus h)}

theorem residual_eq {T : Type} (a : Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
    (core.convert.FromSame Abort) (.Err a) = ok (.Err a) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem empty_label : (show Slice U8 from Rust.toStr "").val = [] := by
  exact bytes_injective ((toStr_bytes "" (by simp)).trans (by simp))
theorem word_eq {m : Result Usize} {c : Usize} (h : m ⦃ r => r.val = c.val ⦄) : m = ok c := by
  obtain ⟨r, e, h⟩ := spec_imp_exists h
  rw [e]; exact congrArg ok (UScalar.eq_of_val_eq h)
theorem d_eq : suite.D = 8#usize := by unfold suite.D; rfl
theorem dq_eq : suite.DQ = 16#usize := by unfold suite.DQ; rfl
theorem held_eq : moulin_helped.tags.HELD = ok (Array.make 2#usize [5912#usize, 2608#usize]) := by
  unfold moulin_helped.tags.HELD
  simp only [d_eq, dq_eq, show committee.SHARE = 2944#usize by unfold committee.SHARE; rfl, show fips.LEN_L = ok 1280#usize from
    word_eq (by unfold fips.LEN_L fips.L fips.N; step*), bind_tc_ok, show 2#usize * 2944#usize = ok 5888#usize from word_eq (by step*),
    show 3#usize * 8#usize = ok 24#usize from word_eq (by step*), show 5888#usize + 24#usize = ok 5912#usize from word_eq (by step*),
    show 2#usize * 1280#usize = ok 2560#usize from word_eq (by step*), show 3#usize * 16#usize = ok 48#usize from word_eq (by step*),
    show 2560#usize + 48#usize = ok 2608#usize from word_eq (by step*)]
theorem held0 : Array.index_usize (Array.make 2#usize [5912#usize, 2608#usize]) 0#usize = ok 5912#usize := rfl
theorem held1 : Array.index_usize (Array.make 2#usize [5912#usize, 2608#usize]) 1#usize = ok 2608#usize := rfl
def theDeal : deal.Deal := ⟨true, Array.make 2#usize [5976#usize, 2736#usize]⟩
theorem deal_eq : moulin_helped.reshare.DEAL = ok theDeal := by
  unfold moulin_helped.reshare.DEAL
  simp only [held_eq, held0, held1, d_eq, dq_eq, bind_tc_ok, show 8#usize * 8#usize = ok 64#usize from word_eq (by step*),
    show 5912#usize + 64#usize = ok 5976#usize from word_eq (by step*), show 8#usize * 16#usize = ok 128#usize from word_eq (by step*),
    show 2608#usize + 128#usize = ok 2736#usize from word_eq (by step*)]
  rfl
theorem extend_any {T : Type} (W : zeroize.DefaultIsZeroes T) (hc : ∀ a, W.coremarkerCopyInst.cloneInst.clone a = ok a) (v : alloc.vec.Vec T) (y : Slice T)
    (hl : v.val.length + y.val.length ≤ Usize.max) : secret.SecretVec.extend_from_slice W v y ⦃ r => alloc.vec.Vec.val r = v.val ++ y.val ⦄ := by
  unfold secret.SecretVec.extend_from_slice secret.SecretVec.room
  simp only [bind_tc_ok]
  exact spec_bind (extend_spec' _ hc v y hl) fun r e => (spec_ok _).2 e
/-- Two vectors, one after the other. -/
theorem join_spec {a c : ℕ} {z : Vals} (ha : a < 2 ^ 20) (hc : c < 2 ^ 20) {e f : alloc.vec.Vec U8} (he : bytes e.val = MoulinHelped.pack [(false, a)] z)
    (hf : bytes f.val = MoulinHelped.pack [(true, c)] z) : secret.SecretVec.extend_from_slice moulin_majority.U8.Insts.ZeroizeDefaultIsZeroes e f.deref ⦃ r =>
      bytes (show alloc.vec.Vec U8 from r).val = MoulinHelped.pack [(false, a), (true, c)] z ⦄ := by
  have l1 : e.val.length = Form.size [(false, a)] := by simpa [Byte.pack_length _ _] using congrArg List.length he
  have l2 : f.val.length = Form.size [(true, c)] := by simpa [Byte.pack_length _ _] using congrArg List.length hf
  have big := usize_big
  refine spec_mono (extend_any _ (fun _ => rfl) e f.deref (by rw [deref_val, l1, l2]; simp [Form.size, width]; omega)) fun r er => ?_
  rw [show (show alloc.vec.Vec U8 from r).val = _ from er, deref_val, bytes_append, he, hf, pack_pair]
theorem all_spec {t : MoulinHelped.Task G} {g : group.Group} (hg : GroupIs g t) {i : Usize} (hi : i.val = (partyList t).length) :
    group.span 0#usize i ⦃ r => nats r.val = placesOf t (partyList t) ⦄ :=
  spec_mono (span_spec _ _ (by simp)) fun r e => by rw [e, hg.sound.places_all, hi]; simp [List.range_eq_range']
theorem no_forms : List.Forall₂ FormIs (Std.Array.empty pack.Vector).to_slice.val [] := by simp [Std.Array.empty]
theorem skip_holds {l : List F} {m : ℕ × ℕ} {n : ℕ} {z : Vals}
    (e : HoldsIn L h l (side h m + n) z) : HoldsIn L h (l.take (side h m)) (side h m) (cut m z) ∧ HoldsIn L h (l.drop (side h m)) n (skip m z) := by
  obtain ⟨a, b⟩ := holdsIn_iff.1 e
  refine ⟨holdsIn_iff.2 ⟨fun x hx => a x (List.mem_of_mem_take hx), ?_⟩, holdsIn_iff.2 ⟨fun x hx => a x (List.mem_of_mem_drop hx), ?_⟩⟩
  · rw [List.map_take, b, ← List.map_take, List.take_range, min_eq_left (by omega)]
    exact List.map_congr_left fun k hk => (half_cut h m z k ▸ if_pos (List.mem_range.1 hk)).symm
  · rw [List.map_drop, b, List.range_add, List.map_append, List.drop_left' (by simp), List.map_map]
    exact List.map_congr_left fun k _ => (half_skip h m z k).symm
theorem val_at {l : List F} {n : ℕ} {z : Vals} (e : HoldsIn L h l n z) {k : ℕ} (hk : k < l.length) : L.good l[k] ∧ L.val l[k] = half h (z k) := by
  obtain ⟨a, b⟩ := holdsIn_iff.1 e
  refine ⟨a _ (List.getElem_mem _), ?_⟩
  rw [← List.getElem_map L.val (h := by rwa [List.length_map])]; simp only [b, List.getElem_map, List.getElem_range]
theorem holds_push {l : List F} {n : ℕ} {z : Vals} (e : HoldsIn L h l n z) {y : F} (g : L.good y) (v : L.val y = half h (z n)) :
    HoldsIn L h (l ++ [y]) (n + 1) z := by
  obtain ⟨a, b⟩ := holdsIn_iff.1 e
  exact holdsIn_iff.2 ⟨List.forall_mem_append.2 ⟨a, by simpa using g⟩, by rw [List.map_append, b, List.range_succ, List.map_append]; simp [v]⟩
/-- The masks plus the sums, the values past the masks, and all dealt values but the last d. -/
theorem parts_spec (dealt sums : Slice F) (d : Usize) {m : ℕ × ℕ} {k : ℕ} {a b : Vals} (ha : HoldsIn L h dealt.val (side h m + k + d.val) a)
    (hb : HoldsIn L h sums.val (side h m) b) : moulin_helped.reshare.parts I dealt sums d ⦃ r =>
      HoldsIn L h (show alloc.vec.Vec F from r.1).val (side h m) (a + b) ∧ HoldsIn L h (show alloc.vec.Vec F from r.2.1).val (k + d.val) (skip m a) ∧
        HoldsIn L h (show alloc.vec.Vec F from r.2.2).val (side h m + k) a ⦄ := by
  have l1 := ha.length; have l2 := hb.length; have := dealt.property
  unfold moulin_helped.reshare.parts moulin_helped.reshare.parts_loop
  simp only [secret_new, bind_tc_ok]
  refine spec_bind (Pₘ := fun out : alloc.vec.Vec F => HoldsIn L h out.val (side h m) (a + b)) ?_ fun u hu => ?_
  · refine index_loop _ (fun k (out : alloc.vec.Vec F) => HoldsIn L h out.val k (a + b)) _ _ _ _ (by simp) ⟨by simp, rfl⟩ ?_ ?_
    · intro k it it' out hk en I0
      have l3 := I0.length
      have hk : k.val < sums.val.length := by simpa using hk
      simp only [moulin_helped.reshare.parts_loop.body, en, bind_tc_ok]
      step as ⟨x, ex⟩
      step as ⟨y, ey⟩
      obtain ⟨x1, x2⟩ := val_at ha (k := k.val) (by omega); obtain ⟨y1, y2⟩ := val_at hb hk
      refine spec_bind (L.add x y (ex ▸ x1) (ey ▸ y1)) fun z ⟨gz, ez⟩ => spec_bind (PointsSym.secret_push' _ out z (by omega)) fun r er =>
        (spec_ok _).2 ⟨_, rfl, er ▸ holds_push I0 gz (by rw [ez, ex, ey, x2, y2]; simp)⟩
    · intro it it' out en I0
      simp only [moulin_helped.reshare.parts_loop.body, en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [l2] using I0⟩
  step as ⟨t, et⟩
  refine spec_bind (to_vec_any _ L.clone t) fun v ev => ?_
  step as ⟨i, ei⟩
  step as ⟨t', et'⟩
  refine spec_bind (to_vec_any _ L.clone t') fun v' ev' => (spec_ok _).2 ⟨hu, ?_, ?_⟩
  · show HoldsIn L h v.val _ _
    rw [ev, et, show sums.len.val = side h m by simpa using l2]; exact (skip_holds (Nat.add_assoc .. ▸ ha)).2
  · show HoldsIn L h v'.val _ _
    obtain ⟨a1, a2⟩ := holdsIn_iff.1 ha
    rw [ev', et', List.slice, List.drop_zero, Nat.sub_zero, show i.val = side h m + k by scalar_tac]
    exact holdsIn_iff.2 ⟨fun x hx => a1 x (List.mem_of_mem_take hx), by rw [List.map_take, a2, ← List.map_take, List.take_range, min_eq_left (by omega)]⟩
/-- An old party's term: its weight times its share, less its part of the masks, under a pad. -/
theorem old_term_spec (S : Side L h) (b : Base X role p early s H) (N : H.Named X) (ho : H.l.party ∈ H.l.task.parties) (hn : H.l.n ≠ 0) (held own : Slice F)
    {x v : Vals} (hx : HoldsIn L h held.val (side h (5912, 2608)) x) (hv : HoldsIn L h own.val (side h (dealings H.l.task true)) v) :
    moulin_helped.reshare.old_term (X := X.ext) I s.ch held own ⦃ r => bytes (show alloc.vec.Vec U8 from r).val = MoulinHelped.pack [(h, side h (5912, 2608))]
      (weightIn H.l.task.parties H.l.party • x - H.l.task.plan.outputs H.l.task true [H.l.party] (fun _ => v) + padOver H.l.party H.l.task.parties H.own.streams .online) ⦄ := by
  have lv := b.live_of_old ho
  have hr : role ≠ .follower := by simp [lv]
  obtain ⟨a1, a2, -, -, a5⟩ := olds_facts b.sound
  have c : H.l.task.plan.count H.l.task true = (5976, 2736) := by rw [b.t]; rfl
  have sm : side h (5912, 2608) ≤ side h (5976, 2736) ∧ side h (5912, 2608) ≤ 5912 := by cases h <;> simp [side]
  unfold moulin_helped.reshare.old_term
  refine spec_bind b.ch.group.olds_spec fun o eo => ?_
  simp only [deal_eq, bind_tc_ok]
  refine spec_bind (deal_part_spec b.ch hr (b.deal (d := theDeal) rfl rfl) S own hv) fun part hpart => ?_
  rw [c] at hpart
  simp only [secret_new, bind_tc_ok]
  refine spec_bind (b.ch.group.weight_spec L a1 (.inl fun _ u => u) (ps := o.deref) (by rwa [deref_val]) b.ch.member (b.ch.me_eq hr)) fun w ⟨w1, w2⟩ => ?_
  rw [a5] at w2
  generalize H.l.task.plan.outputs H.l.task true [H.l.party] (fun _ => v) = z at *
  generalize side h (5912, 2608) = n at *
  have l1 := hx.length; have l2 := hpart.length; have big := usize_big
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec F => HoldsIn L h r.val n (weightIn H.l.task.parties H.l.party • x - z)) ?_ fun r hr' => ?_
  · unfold moulin_helped.reshare.old_term_loop
    refine index_loop _ (fun k (r : alloc.vec.Vec F) => HoldsIn L h r.val k (weightIn H.l.task.parties H.l.party • x - z)) _ _ _ _ (by simp) ⟨by simp, rfl⟩ ?_ ?_
    · intro k it it' r hk en I0
      have hk : k.val < held.val.length := by simpa using hk
      have l3 := I0.length
      simp only [moulin_helped.reshare.old_term_loop.body, en, bind_tc_ok, secret_deref]
      step as ⟨y, ey⟩
      obtain ⟨y1, y2⟩ := val_at hx hk; obtain ⟨u1, u2⟩ := val_at hpart (k := k.val) (by omega)
      refine spec_bind (L.mul w y w1 (ey ▸ y1)) fun a ⟨ga, ea⟩ => ?_
      step as ⟨u, eu⟩
      refine spec_bind (L.sub a u ga (eu ▸ u1)) fun q ⟨gq, eq⟩ => spec_bind (PointsSym.secret_push' _ r q (by omega)) fun r' er =>
        (spec_ok _).2 ⟨_, rfl, er ▸ holds_push I0 gq (by rw [eq, ea, w2, ey, eu, y2, u2]; simp)⟩
    · intro it it' r en I0
      simp only [moulin_helped.reshare.old_term_loop.body, en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [l1] using I0⟩
  simp only [secret_deref, secret_deref_mut, bind_tc_ok, Std.lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  refine spec_bind (b.ch.pad_holds (X := X) hr N S (.late empty_label h) (s := H.l.task.parties) (Subset.refl _) ho
    (by rw [if_pos rfl]; exact ⟨lv, hn, b.keyed lv hn⟩) (by rwa [deref_val]) (values := r.slice) hr' (by omega)) fun q hq => ?_
  exact entry_spec S (by rw [deref_val]; exact hq) (by omega)
theorem weigh_spec {g : group.Group} {t : MoulinHelped.Task G} (hg : GroupIs g t) {ps : Slice Usize} {ls : List (Party G)} (hn : ls.Nodup)
    (hs : ls ⊆ t.partyList ∨ ls ⊆ t.receiverList) (e : nats ps.val = placesOf t ls) {j : Party G} {q : Usize} (hj : j ∈ partyList t) (ep : q.val = placeOf t j)
    {v : Slice F} {n : ℕ} {z : Vals} (hv : HoldsIn L h v.val n z) :
    moulin_helped.deposit.weigh I g ps q v ⦃ r => HoldsIn L h r.val n (weightIn ls.toFinset j • z) ⦄ := by
  unfold moulin_helped.deposit.weigh moulin_helped.deposit.weigh_loop
  refine spec_bind (hg.weight_spec L hn hs e hj ep) fun w ⟨w1, w2⟩ => ?_
  have l1 := hv.length
  refine index_loop _ (fun k (r : Slice F) => HoldsIn L h r.val n fun e => if e < k then (weightIn ls.toFinset j • z) e else z e)
    _ _ _ _ (by simp) (by simpa using hv) ?_ ?_
  · intro k it it' r hk en I0
    have l2 := I0.length
    have hk : k.val < r.val.length := by scalar_tac
    obtain ⟨i1, i2⟩ := holdsIn_iff.1 I0; obtain ⟨y1, y2⟩ := val_at I0 hk
    simp only [moulin_helped.deposit.weigh_loop.body, en, bind_tc_ok]
    step as ⟨y, ey⟩
    refine spec_bind (L.mul w y w1 (ey ▸ y1)) fun a ⟨ga, ea⟩ => ?_
    step as ⟨r', er⟩
    refine ⟨_, rfl, holdsIn_iff.2 ⟨fun e he => ?_, ?_⟩⟩
    · rw [er] at he; exact (List.mem_or_eq_of_mem_set (by simpa using he)).elim (i1 e) (· ▸ ga)
    · rw [er, Slice.set_val_eq, List.map_set, i2]
      refine List.ext_getElem (by simp) fun e h1 h2 => ?_
      by_cases c : k.val = e
      · subst c; simp [ea, w2, ey, y2]
      · simp only [List.getElem_set_ne c, List.getElem_map, List.getElem_range, show e < k.val + 1 ↔ e < k.val by omega]
  · intro it it' r en I0
    simp only [moulin_helped.deposit.weigh_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I0.congr fun e he => by rw [if_pos (by scalar_tac)]⟩
/-- A new party's term: its weight times the triples, under a pad. -/
theorem new_term_spec (S : Side L h) (b : Base X .live p early s H) (N : H.Named X) (hi : H.l.party ∈ H.l.task.receivers) (hn : H.l.n ≠ 0) (D : Usize)
    (test : Slice F) {z : Vals} {n : ℕ} (hz : moulin_helped.tags.triples D I test ⦃ r => HoldsIn L h (show alloc.vec.Vec F from r).val n z ⦄) (hs : n ≤ 32) :
    moulin_helped.reshare.new_term (X := X.ext) D I s.ch test ⦃ r => bytes (show alloc.vec.Vec U8 from r).val = MoulinHelped.pack [(h, n)]
      (weightIn (first H.l.task p.ρ) H.l.party • z + padOver H.l.party H.l.task.receivers H.own.streams .online) ⦄ := by
  have g := b.ch.group; have big := usize_big
  have nf : s.ch.group.new_f.val = G.f p.ρ := (b.t ▸ g : GroupIs s.ch.group p.t).newF
  have n128 := b.sound.news_le
  have room : 2 * G.f p.ρ + 1 ≤ H.l.task.receiverList.length := by
    have := roster_bounds b.sound.setup (ρ := p.ρ) ⟨_, by have := hi; rwa [b.t] at this⟩
    rw [b.t, Task.receiverList, length_sort]; show _ ≤ #(G.members p.ρ); omega
  unfold moulin_helped.reshare.new_term
  refine spec_bind g.news_spec fun nw en => spec_bind hz fun out ho => ?_
  have ln : nw.val.length = H.l.task.receiverList.length := by simpa [nats, placesOf] using congrArg List.length en
  step as ⟨i, ei⟩
  step as ⟨i1, e1⟩
  step as ⟨u, eu⟩
  simp only [secret_deref, secret_deref_mut, bind_tc_ok, Std.lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  refine spec_bind (weigh_spec g (ls := H.l.task.receiverList.take (2 * G.f p.ρ + 1)) ((sort_nodup _ _).sublist (List.take_sublist ..))
    (.inr (List.take_subset _ _)) (by rw [eu, e1, ei, nf, placesOf, List.map_take, ← placesOf, ← en]; simp [nats, List.slice, List.map_take])
    b.ch.member (b.ch.me_eq (by simp)) (v := out.slice) ho) fun y hy => ?_
  refine spec_bind (b.ch.pad_holds_side (X := X) (by simp) N S (.late empty_label h) (s := H.l.task.receivers) (.inr (Subset.refl _)) hi
    (by rw [if_pos rfl]; exact ⟨rfl, hn, b.keyed rfl hn⟩) (by rwa [deref_val]) hy (by omega)) fun q hq => ?_
  exact entry_spec S (by rw [deref_val]; exact hq) (by omega)
/-- forget changes the pair keys alone. A new party and the follower go on with the keys of the new parties. -/
theorem forget_spec (b : Base X role p early s H) : Reshare.forget s ⦃ r => (∃ k, r = { s with ch := { s.ch with pair_keys := k } }) ∧
    (H.l.party ∈ H.l.task.receivers → Base X role p early r (forgot H)) ⦄ := by
  have g := b.ch.group; have ol := g.old_length; have kv := key_val; have sz := b.sound.size_le; have big := usize_big
  have sl : (partyList H.l.task).length = H.l.task.partyList.length + H.l.task.receiverList.length := List.length_append
  have K := b.ch.keys
  unfold Reshare.forget
  refine spec_bind (Pₘ := fun q : Usize => q.val ≤ (partyList H.l.task).length ∧ (H.l.party ∈ H.l.task.receivers → q.val = H.l.task.partyList.length)) ?_ fun q ⟨q1, q2⟩ => ?_
  · split
    · refine spec_mono g.size_spec fun q e => ⟨e.le, fun a => ?_⟩
      have me := b.ch.me; have := mt (b.sound.place_old b.ch.member).1 fun c => b.apart c a
      have lt : s.ch.me.val < H.l.task.partyList.length := by scalar_tac
      exfalso; split at me <;> omega
    · exact (spec_ok _).2 ⟨by scalar_tac, fun _ => by scalar_tac⟩
  refine spec_bind b.ch.is_party fun u hu => ?_
  refine spec_bind (Pₘ := fun i : Usize => i.val = if role = .live then 64 * q.val else 0) ?_ fun i ei => ?_
  · rcases b.who with a | a
    · rw [if_pos (by simp [hu, a])]; step as ⟨i, e⟩; simp [a, e, kv]
    · rw [if_neg (by simp [hu, a.1])]; simp [a.1]
  refine spec_bind (Pₘ := fun k : alloc.vec.Vec U8 => k.val = List.replicate i.val 0#u8 ++ s.ch.pair_keys.val.drop i.val) ?_ fun k ek => ?_
  · have li : i.val ≤ s.ch.pair_keys.val.length := by split_ifs at K ei <;> omega
    unfold Reshare.forget_loop
    refine index_loop _ (fun m (k : alloc.vec.Vec U8) => k.val = List.replicate m 0#u8 ++ s.ch.pair_keys.val.drop m) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro m it it' k hm en I0
      have : m.val < k.val.length := by rw [I0]; simp; omega
      simp only [Reshare.forget_loop.body, en, bind_tc_ok, secret_deref_mut, uncurry_apply_pair]
      step as ⟨_, back, _, eb⟩
      refine ⟨_, rfl, ?_⟩
      rw [eb, alloc.vec.Vec.set_val_eq, I0, List.set_append_right _ _ (by simp), List.length_replicate, Nat.sub_self,
        List.drop_eq_getElem_cons (by omega : m.val < s.ch.pair_keys.val.length), List.set_cons_zero, List.replicate_succ', List.append_assoc]
      rfl
    · intro it it' k en I0
      simp only [Reshare.forget_loop.body, en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, I0⟩
  refine (spec_ok _).2 ⟨⟨k, rfl⟩, fun hi => ?_⟩
  have no : H.l.party ∉ H.l.task.parties := fun c => b.apart c hi
  have late (lv : role = .live) {j} (hj : j ∈ partyList H.l.task) : blockAt 64 (placeOf H.l.task j) (bytes k.val) =
      if j ∈ H.l.task.parties then List.replicate 64 0 else blockAt 64 (placeOf H.l.task j) (bytes s.ch.pair_keys.val) := by
    have pl := b.sound.place_old hj
    rw [if_pos lv, q2 hi] at ei
    rw [ek, bytes_append, ei, show bytes (List.replicate (64 * H.l.task.partyList.length) 0#u8) = List.replicate (64 * H.l.task.partyList.length) 0 by rw [bytes, List.map_replicate]; rfl, bytes_drop, blockAt]
    split
    · have := pl.2 ‹_›
      rw [List.drop_append_of_le_length (by simp; omega), List.take_append_of_le_length (by simp; omega), List.drop_replicate, List.take_replicate,
        min_eq_left (by omega)]
    · have := mt pl.1 ‹_›
      rw [List.drop_append, List.drop_eq_nil_of_le (by simp; omega), List.nil_append, List.drop_drop, List.length_replicate, blockAt]; congr 2; omega
  have c := b.ch
  refine ⟨b.t, ⟨c.group, c.member, c.me, c.session, c.view, c.round, c.small, ?_, fun a e => ?_, c.runs, c.erased, c.tail⟩, b.task, b.plain, b.next, b.who,
    fun a j hj ne u => ?_, fun a _ => (if_neg no).trans (b.own a hi), b.long⟩
  · split_ifs at K ei ⊢ with lv
    · refine ⟨by show k.val.length = 64 * (partyList H.l.task).length; rw [ek]; simp; omega, fun j hj ne e => (late lv hj).trans ?_⟩
      show _ = ite _ _ _
      split
      · rfl
      · exact K.2 j hj ne (by rwa [show (forgot H).keys j = H.keys j from if_neg ‹_›] at e)
    · show k.val = []; rw [ek, ei, K]; rfl
  · exact (late a c.member).trans ((if_neg no).trans (c.own a (b.own a hi)))
  · show (ite _ _ _ : Bytes).length = 64
    split
    exacts [List.length_replicate, b.keys a j hj ne u]
end Refine.Helped.Reshare
