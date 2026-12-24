import Refine.FrazilLarge.Proof.List.Steps
import Refine.FrazilLarge.Proof.List.Put
import Refine.FrazilLarge.Proof.List.Respond
/-! # Bodies -/
noncomputable section
namespace Refine.FrazilLarge.Lists
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_large Refine.SeedEngine Refine.SeedEngine.Proof Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.list (Signer Position)
open frazil_large.stock (Attempt Kit Load)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (read Gives)
open Refine.Frazil (Ident Chosen challengeBytes under)

/-- A list after Release, with k bodies sent. -/
def Told (s : Signer) (k : ℕ) (o : Opened) : Prop :=
  FitList s.share.group.profile s.share.me.val o ∧ o.picks ≠ [] ∧ o.told.length = 8 * o.positions.length ∧ o.keys.length = k
/-- A result of the code against a value of the specification. -/
def Same (out : alloc.vec.Vec U8) (P : Opened × Bytes → Prop) (y : Except Abort (Opened × Bytes)) (e : core.result.Result Unit Abort)
    (l : list.List) (v : alloc.vec.Vec U8) : Prop := match e, y with
  | .Ok (), .ok y => opened l = y.1 ∧ bytes v.val = bytes out.val ++ y.2 ∧ P y
  | .Err e, .error e' => e = e'
  | _, _ => False
theorem firstCell_lt (d : ℕ) : firstCell d < 128 := Nat.mod_lt _ (by omega)

variable [G : Given]
theorem body_spec (s : Signer) (hs : FitSigner s) (l : list.List) (i : Usize) (out : alloc.vec.Vec U8) {y} (hl : Told s i.val (opened l))
    (hi : i.val < l.positions.val.length) (ho : out.val.length < 2 ^ 41) (e : (opened l).body s = some y) :
    list.List.body l s i out ⦃ r l' v => Same out (fun y => y.2.length ≤ 8000 ∧ Told s (i.val + 1) y.1 ∧ y.1.positions = l.positions.val) y r l' v ⦄ := by
  have := umax
  have sz := hs.sizes
  obtain ⟨fit, picked, told, keys⟩ := hl
  obtain ⟨rk, -, len, -⟩ := rank_lt fit
  obtain ⟨n1, n16, pos⟩ : 1 ≤ l.positions.val.length ∧ l.positions.val.length ≤ 16 ∧ ∀ x ∈ l.positions.val, FitPosition _ x := fit.positions
  have lp : l.picks.val.length = l.positions.val.length := by simpa [opened] using fit.picks.1.resolve_left picked
  have lt : l.told.val.length = 8 * l.positions.val.length := by simpa [opened] using told
  have lk : l.keys.val.length = i.val := by simpa [opened, keyList] using keys
  have px := pos _ (List.getElem_mem hi)
  unfold Opened.body at e
  simp only [keys, show (opened l).positions[i.val]? = some l.positions.val[i.val] from List.getElem?_eq_getElem hi, must_some] at e
  unfold list.List.body
  simp only [index_eq _ i hi, index_eq _ i (lp ▸ hi), bind_tc_ok, lift, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
    full_slice]
  refine spec_bind (load_spec s _ (by simp)) fun o ho => ?_
  rw [to_slice_val] at ho
  rw [← ho] at e
  cases o with
  | none => obtain rfl := try_inj.1 e; exact (spec_ok _).2 rfl
  | some j =>
  have lj : j.val < s.loads.val.length := (List.findIdx?_eq_some_iff_findIdx_eq.1 ho.symm).1
  rw [Option.map_some, Option.bind_some, List.getElem?_eq_getElem lj, must_some] at e
  obtain rfl := pure_some.1 e
  clear e
  obtain ⟨c, rest, ec, hc⟩ := as_chunks_spec 8#usize (by simp) l.told.deref
  have lc : c.val.length = l.positions.val.length := by simpa [lt] using congrArg List.length hc
  have ei := List.getElem_of_eq hc (i := i.val) (by simp; omega)
  simp only [List.getElem_map, List.getElem_range, deref_val] at ei
  simp only [ec, bind_tc_ok, uncurry_apply_pair, slice_index_eq c i (lc ▸ hi), index_eq _ j lj]
  refine spec_bind ((G.parts G.words).2.1 _) fun cell hcell => ?_
  rw [u64_from_le, ei, bytes_take, bytes_drop] at hcell
  refine spec_bind ((G.items G.words).2.2.2.1 _ cell (hcell ▸ firstCell_lt _)) fun bit hb => spec_bind (plusK_spec bit _) fun more hm => ?_
  rw [hcell] at hb
  rw [elK_one, add_comm] at hm
  rw [show verdict _ (firstCell (number (((opened l).told.drop (8 * i.val)).take 8))) = elK bit from hb.symm, ← hm]
  have t2 := terms_length s (opened l) 2 i.val (elK more) hi pos
  have t3 := terms_length s (opened l) 3 i.val (elK bit) hi pos
  refine spec_bind (blinded_spec s hs l view.RELEASE i more out fit.signers.1 rk hi pos (by omega)) ?_
  rintro ⟨key, out1⟩ ⟨k1, k2⟩
  rw [show view.RELEASE.val = 2 by unfold view.RELEASE; rfl] at k1 k2
  have l1 := grown k2
  refine spec_bind (Pₘ := fun x => if s.share.group.profile.chain then (∃ z, x.1 = some z ∧ bytes z.val.val = (opened l).key s 3 i.val) ∧
    bytes x.2.val = bytes out1.val ++ (opened l).terms s 3 i.val (elK bit) else x = (none, out1)) ?_ ?_
  · unfold list.List.onward
    split
    · refine spec_bind (blinded_spec s hs l view.NEXT i bit out1 fit.signers.1 rk hi pos (by omega)) ?_
      rintro ⟨z, out2⟩ ⟨z1, z2⟩
      rw [show view.NEXT.val = 3 by unfold view.NEXT; rfl] at z1 z2
      exact (spec_ok _).2 ⟨⟨z, rfl, z1⟩, z2⟩
    · exact (spec_ok _).2 rfl
  rintro ⟨next, out2⟩ hn
  obtain ⟨T, lT, e2, eT⟩ : ∃ T : Bytes, T.length ≤ 64 * 67 ∧ bytes out2.val = bytes out.val ++ T ∧ T = (opened l).terms s 2 i.val (elK more) ++
      if s.share.group.profile.chain then (opened l).terms s 3 i.val (elK bit) else [] := by
    refine ⟨_, ?_, ?_, rfl⟩ <;> split at hn <;> rename_i c
    · simp [c, t2, t3]; omega
    · simp [c, t2]; omega
    · rw [hn.2, k2, if_pos c, List.append_assoc]
    · rw [if_neg c, List.append_nil, ← k2, (Prod.mk.inj hn).2]
  have l2 := grown e2
  have small := (fit_small (fit.picks.2.1 _ (List.mem_map_of_mem (List.getElem_mem (lp ▸ hi))))).1
  refine spec_bind (response_spec _ _ _ out2 px.1 (hs.loads.2 _ (List.getElem_mem lj)) small (by omega)) fun out3 e3 => ?_
  rw [show ((opened l).picks[i.val]?.map (·.c)).getD [] = ints l.picks.val[i.val].pick.c.val by simp [opened, lp ▸ hi, taken]]
  generalize eZ : pack 23 _ = Z at e3 ⊢
  have lZ : Z.length ≤ 3680 := by
    obtain ⟨k, -, h, -⟩ := px.1.mu
    have := Nat.div_le_self 1280 (2 ^ k)
    rw [← eZ, pack_length, respond, List.length_map, List.length_range]; omega
  have l3 := grown e3
  obtain ⟨a1, a2⟩ := tail_split (a := out2.val.length) e3 (by simp)
  refine spec_bind (alloc.vec.Vec.index_mut_RangeFrom_spec out3 ⟨out2.len⟩ (by simp; omega)) ?_
  rintro ⟨u, back⟩ ⟨f1, -, f2⟩
  refine spec_bind ((G.digests G.words).2.2.2.2.2 l.d l.d i s.share.me key.val.to_slice u).2.2.2.2.1 fun z hz => ?_
  rw [to_slice_val, k1, f1, alloc.vec.Vec.len_val, a1] at hz
  have lz : z.val.length = Z.length := by simpa [locked] using congrArg List.length hz
  have e4 : bytes (back z).val = bytes out.val ++ (T ++ bytes z.val) := by rw [f2, alloc.vec.Vec.len_val, a2 _ lz, e2, List.append_assoc]
  have l4 := grown e4
  obtain ⟨b1, b2⟩ := tail_split (a := out.val.length) e4 (by simp)
  refine spec_bind (alloc.vec.Vec.index_mut_RangeFrom_spec (back z) ⟨out.len⟩ (by simp; omega)) ?_
  rintro ⟨w, back'⟩ ⟨g1, -, g2⟩
  rw [alloc.vec.Vec.len_val] at g1 g2
  rw [← g1, hz] at b1
  have fits (ch : Bytes) : Told s (i.val + 1) { opened l with keys := (opened l).keys ++ [(opened l).key s 2 i.val], chain := ch } :=
    ⟨⟨fit.signers, fit.positions, fit.picks, .inr ⟨picked, told, by simp [keys]; exact hi⟩⟩, picked, told, by simp [keys]⟩
  have lb : (T ++ bytes z.val).length ≤ 8000 := by simp; omega
  unfold list.List.cover
  split at hn <;> rename_i chain
  · obtain ⟨⟨nk, rfl, n1⟩, -⟩ := hn
    simp only [rules, holds_eq, bind_tc_ok, lift, times_one, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, uncurry_apply_pair, bind_assoc]
    refine spec_bind ((G.digests G.words).2.2.2.2.2 l.d l.chain i s.share.me w w).2.2.2.2.2 fun h hh => ?_
    have lh : h.val.length = (T ++ bytes z.val).length := by rw [← bytes_length, hh, hidden, under_length, b1, hz]
    refine spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨32#usize⟩ nk.val.to_slice (by simp)) fun all ⟨ea, _⟩ => ?_
    refine spec_bind ((G.digests G.words).2.2.2.2.2 l.d l.chain i s.share.me all w).2.2.1 fun ch hch => ?_
    rw [show all.val = nk.val.val by rw [ea, to_slice_val, slice_all _ (by simp)], n1] at hch
    refine spec_bind (push_at _ _ (by omega)) fun ks ek => (spec_ok _).2 ?_
    rw [if_pos chain] at eT ⊢
    refine ⟨?_, ?_, ?_, fits _, rfl⟩
    · simp only [opened, keyList, ek, List.map_append, List.map_singleton, k1, hch]
    · rw [g2, b2 _ lh, hh, b1, eT]; rfl
    · simpa [hidden, locked, hz, eT] using lb
  · obtain ⟨rfl, -⟩ := Prod.mk.inj hn
    simp only [bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (push_at _ _ (by omega)) fun ks ek => (spec_ok _).2 ?_
    rw [if_neg chain] at eT ⊢
    rw [List.append_nil] at eT
    refine ⟨?_, ?_, ?_, fits _, rfl⟩
    · simp only [opened, keyList, ek, List.map_append, List.map_singleton, k1]
    · rw [g2, b2 _ (by rw [← bytes_length, b1, hz]), b1, eT]; rfl
    · simpa [locked, hz, eT] using lb

theorem bodies_loop (s : Signer) (hs : FitSigner s) (l : list.List) (a b : Usize) (c : ℕ) (out : alloc.vec.Vec U8) {z : Except Abort (Opened × Bytes)}
    (hl : Told s a.val (opened l))
    (hb : b.val = a.val + c) (le : b.val ≤ l.positions.val.length) (ho : out.val.length < 2 ^ 40)
    (e : (List.range c).foldlM (m := Try) (init := (opened l, ([] : Bytes))) (fun x _ => do let y ← x.1.body s; pure (y.1, x.2 ++ y.2)) = some z) :
    let g := s.share.group
    list.List.bodies_loop0 ⟨a, b⟩ l g.profile g.setup g.kid g.pk g.t g.a g.tr s.share.me s.share.own s.share.vectors s.share.keys
      s.keys s.layer s.table s.readers s.loads s.without out (.Ok ())
      ⦃ r l' v => Same out (fun y => y.2.length < 2 ^ 20 ∧ FitList s.share.group.profile s.share.me.val y.1) z r l' v ⦄ := by
  have n16 : l.positions.val.length ≤ 16 := hl.1.positions.2.1
  generalize eF : (fun (x : Opened × Bytes) (_ : ℕ) => (_ : Try (Opened × Bytes))) = F at e
  unfold list.List.bodies_loop0
  refine index_loop _ (fun k (x : list.List × alloc.vec.Vec U8 × core.result.Result Unit Abort) => a.val ≤ k ∧ match x.2.2 with
    | .Ok () => ∃ y, (List.range (k - a.val)).foldlM F (opened l, []) = some (.ok y) ∧ opened x.1 = y.1 ∧ bytes x.2.1.val = bytes out.val ++ y.2 ∧
      y.2.length ≤ 8000 * (k - a.val) ∧ Told s k y.1 ∧ y.1.positions = l.positions.val
    | .Err e => z = .error e) _ _ _ _ (by omega) ⟨le_rfl, (opened l, []), by simp; rfl, rfl, by simp, by simp, hl, rfl⟩ ?_ ?_
  · rintro i it it' ⟨x, v, r⟩ hi n ⟨lo, h⟩
    simp only [list.List.bodies_loop0.body, n, bind_tc_ok, uncurry_apply_pair]
    rcases r with ⟨⟨⟩⟩ | e' <;> simp only [core.result.Result.is_ok, bind_tc_ok, if_true, Bool.false_eq_true, if_false]
    swap
    · exact (spec_ok _).2 ⟨_, rfl, by omega, h⟩
    obtain ⟨y, h1, h2, h3, h4, h5, h6⟩ := h
    dsimp only at h2 h3
    have lv := grown h3
    have same : x.positions.val = l.positions.val := (congrArg Opened.positions h2).trans h6
    have step := foldlM_step (k := i.val - a.val) (by omega) e h1
    rw [← eF] at step
    dsimp only at step
    rw [← h2] at step h5
    obtain ⟨w, ew⟩ : ∃ w, (opened x).body s = some w := by
      rcases step with ⟨_, k, -⟩ | ⟨_, k, -⟩ <;> rcases bind_some.1 k with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> exact ⟨_, h⟩
    rw [ew] at step
    refine spec_bind (body_spec s hs x i v h5 (by rw [same]; omega) (by omega) ew) ?_
    rintro ⟨r, x', v'⟩ k
    refine (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
    rcases r with ⟨⟨⟩⟩ | e' <;> rcases w with e'' | w
    · exact k.elim
    · obtain ⟨k1, k2, k3, k4, k5⟩ := k
      rcases step with ⟨_, ⟨⟩, -⟩ | ⟨_, j, j'⟩
      obtain rfl := Except.ok.inj (try_inj.1 j)
      rw [eF, show i.val - a.val + 1 = i.val + 1 - a.val by omega] at j'
      exact ⟨_, j', k1, by rw [k2, h3, List.append_assoc], by simp; omega, k4, k5.trans same⟩
    · rcases step with ⟨_, j, j'⟩ | ⟨_, ⟨⟩, -⟩
      obtain rfl := Except.error.inj (try_inj.1 j)
      exact (show e' = _ from k) ▸ j'
    · exact k.elim
  · rintro it it' ⟨x, v, r⟩ n ⟨-, h⟩
    simp only [list.List.bodies_loop0.body, n, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rcases r with ⟨⟨⟩⟩ | e'
    · obtain ⟨y, h1, h2, h3, h4, h5, -⟩ := h
      rw [show b.val - a.val = c by omega, e] at h1
      obtain rfl := try_inj.1 h1
      exact ⟨h2, h3, by omega, h5.1⟩
    · obtain rfl : z = .error e' := h
      rfl

theorem bodies_spec (s : Signer) (hs : FitSigner s) (l : list.List) (c : Usize) (told : Slice U8) (out : alloc.vec.Vec U8)
    (hl : Told s l.keys.val.length (opened l)) (hc : c.val < 256) (ho : out.val.length < 2 ^ 40) :
    Answers s out (list.List.bodies l s c told out) ((opened l).bodies s c.val (bytes told.val)) := by
  intro z e
  have := umax
  have sz := hs.sizes
  have n16 : l.positions.val.length ≤ 16 := hl.1.positions.2.1
  have lk : l.keys.val.length ≤ l.positions.val.length := by simpa [opened, keyList] using (hl.1.told.resolve_left fun h => by
    have := hl.2.2.1; have := hl.1.positions.1; simp_all).2.2
  rw [ExceptT.run, Opened.bodies, show (opened l).keys.length = l.keys.val.length by simp [opened, keyList],
    show (opened l).positions.length = l.positions.val.length from rfl] at e
  unfold list.List.bodies
  dsimp only
  split <;> rename_i c1
  · rw [need_neg (fun h => h.1 (by scalar_tac))] at e
    obtain rfl := try_inj.1 e
    exact (spec_ok _).2 rfl
  step as ⟨i, ei⟩
  split <;> rename_i c2
  · rw [need_neg (fun h => by scalar_tac)] at e
    obtain rfl := try_inj.1 e
    exact (spec_ok _).2 rfl
  rw [need_pos ⟨by scalar_tac, by scalar_tac⟩] at e
  simp only [rules, holds_eq, bind_tc_ok, lift, times_one]
  step as ⟨all, ea, _⟩
  rw [slice_all _ (by simp)] at ea
  refine spec_bind ((G.digests G.words).2.2.2.2.2 l.d l.d c c all all).1 fun d hd => ?_
  rw [ea] at hd
  have last (slots : Usize) (h1 : 1 ≤ slots.val) (h2 : slots.val ≤ s.share.group.profile.terms.slots.val) {β : Type} {post : β → Prop}
      (f : alloc.vec.Vec U8 → Usize → Result β) (h : ∀ b : Usize, b.val = l.keys.val.length + c.val → f out b ⦃ post ⦄) :
      (do let p ← Profile.on s.share.group.profile slots
          let i6 ← view.body_bytes p
          let i7 ← c * i6
          let i8 ← i7 + 8#usize
          let out1 ← alloc.vec.Vec.reserve Global out i8
          let i9 ← l.keys.len + c
          f out1 i9) ⦃ post ⦄ := by
    refine spec_bind (((G.parts G.words).1 _ hs.row slots).2 h1 h2) fun p ⟨ep, hp⟩ =>
      spec_bind (((G.digests G.words).2.1 p ⟨_, hs.row, hp⟩).1) fun n hn => ?_
    have : n.val ≤ 8000 := by
      have : p.t = s.share.group.profile.t := by rw [ep]; rfl
      have := Nat.div_le_self 1280 (turnsOf p)
      have : 32 * p.t.val * (1 + p.chain.toNat) ≤ 32 * 67 * 2 := Nat.mul_le_mul (by scalar_tac) (by have := p.chain.toNat_le; omega)
      simp only [hn, bodyBytes, termsBytes, bundles]; omega
    have : c.val * n.val ≤ 256 * 8000 := Nat.mul_le_mul hc.le this
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    step as ⟨o, eo⟩
    step as ⟨i9, e9⟩
    exact eo ▸ h i9 (by simpa using e9)
  have go (b : Usize) (hb : b.val = l.keys.val.length + c.val) := bodies_loop s hs { l with d := d } l.keys.len b c.val out
    (z := z) ⟨⟨hl.1.signers, hl.1.positions, hl.1.picks, hl.1.told⟩, hl.2.1, hl.2.2.1, by simp [opened, keyList]⟩ (by simpa using hb)
    (by scalar_tac) ho (by rw [← e]; simp only [opened, hd])
  split
  · exact last 1#usize (by simp) (by simp; omega) _ go
  · exact last _ (by omega) le_rfl _ go

end Refine.FrazilLarge.Lists
