import Refine.Pingo.Proof.Steps.Answer.Tests
import Refine.PingoHelped.Proof.Steps.Answer.Check
/-! # Answer: check and check_all -/
noncomputable section
namespace Refine.PingoHelped
open Refine.Pingo hiding run_within sizes_length input_length
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo hiding First dig Stage pairs Block nodeOf Named blocking folding Pick Roots Masked Weighs Pool
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes entryWidths)
variable {Γ : Family}
namespace An
open Refine.Pingo.An

/-- What check reads of a ready pool. -/
structure Scene (K : Signer Γ) (pool : glaze_helped.session.Rooted) (ready : glaze_helped.session.Ready) (x : Pool) (tr : Bytes) (m : List Roots) (b : ℕ) : Prop where
  (pid : bytes pool.pid.val = x.pid) (tr : bytes ready.tr.val = tr) (list : Listing K pool x ready.roots m) (hb : b < K.blocks)
  (kl : pool.kappa.length = min K.blocks K.turns) (ka : ∀ v ∈ pool.kappa.val, v.length = Γ.row.active)

variable [X : glaze_helped.Ext] {key : glaze_helped.key.Key} {K : Signer Γ} {O : Outside} {live} (c : Ctx key K O live) {ℓ} (hl : IsLayout K ℓ)
  {call : glaze_helped.session.Call} {b k : ℕ} {ct hash : Bytes} {o : List ℕ} (hc : CallIs Γ call b k ct hash o) (hk : k < K.size)
  {pool ready x tr m} (hs : Scene K pool ready x tr m b) {own own'} (ho : OwnIs K O x.pid b own own') (hy : ∀ p ∈ own', k = p.k ∧ ct = p.ct)
  {mark} (ha : AheadIs K x.pid b call.ahead.val.val mark)
include c hl hc hk hs ho hy ha

theorem check_does (a : Slot Γ) (i : Usize) (hi : i.val = a) (z : Slice U8) (sums)
    (hu : Holds sums.val (List.ofFn fun l => Γ.places.point (without (K.seat b a) fun U => ((K.bit x.pid b k a l U).toNat : F)) K.j)) :
    Doing Is (glaze_helped.session.check key ℓ pool ready call i z sums own) (K.check O x tr m b own' ct k hash o[a.val]! a (bytes z.val)) := by
  intro s
  have big := c.words.max
  have sz := row_sizes c.isKey.group.row.1
  have tp := c.turns
  have tn : key.turns.len.val = K.turns := by simpa using c.isKey.turns.1
  have := c.size
  have := c.blocks
  have := depth_le c
  have lf : params.LEAF.val = 258 := by simp [params.LEAF]
  have lp : x.pid.length = 64 := by rw [← hs.pid]; simp
  have lc : ct.length = 64 := by rw [← hc.hct]; simp
  have lh : hash.length = 48 := by rw [← hc.hh]; simp
  have ia := a.2
  unfold glaze_helped.session.check Signer.check
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, lift]
  refine Glaze.Runs.step (spec_mono (Usize.rem_spec call.b (y := key.turns.len) (by omega)) fun turn ht => ?_)
  replace ht : turn.val = K.turn b := by rw [ht, hc.hb, tn]; rfl
  refine Glaze.Runs.step ?_; step with actives_at c b call.b hc.hb as ⟨v, hv⟩
  have vl : v.val.length = Γ.row.active := by simpa using congrArg List.length hv
  refine Glaze.Runs.step ?_; step as ⟨place, hp⟩
  have vp : place.val = K.seat b a := by rw [hp, ← seat_at hv a (by omega)]; simp [hi]
  rw [run_bind]
  refine doing_bind (read_proof_does c hl z) s (fun pr y hpr => ?_) fun e => by
    simp only [branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok rfl
  obtain ⟨salt, path, masked, fv⟩ := y
  have ⟨y1, y2, y3, y4, y5, _, _⟩ := hpr
  dsimp only at y1 y2 y4
  simp only [branch_ok, bind_tc_ok]
  refine Glaze.Runs.step ?_; step with party_at c _ place vp as ⟨pa, hpa⟩
  refine Glaze.Runs.step ?_; step with input_spec c.words pool.pid (Array.make 2#usize [call.b, pa]).to_slice (by simp) as ⟨blk, hblk⟩
  replace hblk : bytes blk.val = input x.pid [b, K.party (K.seat b a)] := by rw [hblk, hs.pid]; simp [nats, hc.hb, hpa]
  have bl : blk.val.length = 68 := by rw [← bytes_length, hblk, input_length, lp]; rfl
  refine Glaze.Runs.step ?_; step as ⟨lv, hlv, _⟩
  refine Glaze.Runs.step ?_; step with leaf_spec c.laws c.words (alloc.vec.Vec.deref blk) call.k pr.salt lv (by simp [Short, bl]) (by scalar_tac) as ⟨leaf, hleaf⟩
  refine Glaze.Runs.step ?_; step with root_spec c.laws c.words (alloc.vec.Vec.deref blk) (by simp [Short, bl]) leaf call.k (alloc.vec.Vec.deref pr.path)
    (by simp [y3]; scalar_tac) (by rw [hc.hk]; omega) as ⟨rt, hrt⟩
  obtain ⟨m1, m2, m3⟩ := hs.list
  have rl : ready.roots.val.length = Γ.row.T := by rw [← m1]; simpa using congrArg List.length m2
  have pT := (K.seat b a).2
  refine Glaze.Runs.step ?_; step as ⟨rs, hrs⟩
  have er : rs.val.map (bytes ·.val) = (m[(K.seat b a).val]!).2 := by
    have := congrArg (·[(K.seat b a).val]?) m2
    simp only [List.getElem?_map, List.getElem?_eq_getElem (show (K.seat b a).val < ready.roots.val.length by omega),
      List.getElem?_eq_getElem (show (K.seat b a).val < m.length by omega), Option.map_some, Option.some.injEq] at this
    rw [getElem!_pos m _ (by omega), ← this, hrs]; simp [vp]
  have rb : rs.val.length = K.blocks := by rw [← (m3 (K.seat b a)).2, ← er, List.length_map]
  have := hs.hb
  have := hc.hb
  refine Glaze.Runs.step ?_; step as ⟨top, htop⟩
  refine Glaze.Runs.step ?_; step with Refine.Pingo.An.array_eq rt top as ⟨same, hsame⟩
  have test : same = true ↔ climb (nodeOf (input x.pid [b, K.party (K.seat b a)])) (2 ^ K.depth + k)
      (fix 64 (leafName (input x.pid [b, K.party (K.seat b a)]) k salt (masked.take 258))) (path.map (fix 64)) =
      Common.Prog.ret (fix 64 (m[(K.seat b a).val]!).2[b]!) := by
    have e1 : dig leaf = fix 64 (leafName (input x.pid [b, K.party (K.seat b a)]) k salt (masked.take 258)) := by
      rw [dig, fixed, hleaf, deref_val, hblk, hc.hk, y1, hlv, ← y4, lf]; simp [ints, List.map_take]
    have e2 : pr.path.val.map dig = path.map (fix 64) := by rw [← y2, List.map_map]; rfl
    have e3 : (m[(K.seat b a).val]!).2[b]! = bytes top.val := by
      rw [← er, getElem!_pos _ _ (by simp; omega), List.getElem_map, htop]; simp [hc.hb]
    rw [deref_val, deref_val, hblk, e1, e2, hc.hk, Slice.length, deref_val, show pr.path.val.length = K.depth from y3] at hrt
    rw [e3, hsame, ← fix_inj]
    exact ⟨fun h => hrt.trans (congrArg Common.Prog.ret h), fun h => Common.Prog.ret.inj (hrt.symm.trans h)⟩
  rw [run_bind, run_need]
  by_cases q : same = true
  swap
  · rw [if_neg q, if_neg (mt test.2 q)]; exact Glaze.Runs.ok rfl
  rw [if_pos q, if_pos (test.1 q)]
  obtain ⟨sz', es, hsz⟩ := spec_imp_exists sizes_eq
  simp only [es, bind_tc_ok, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, uncurry_apply_pair, Option.bind_eq_bind, Option.bind_some]
  refine Glaze.Runs.step ?_; step with statement_spec c.words (alloc.vec.Vec.deref blk) call.ct call.k call.hash.to_slice (by simp [Short, bl]) (by simp [Short]) as ⟨nm, hnm⟩
  rw [deref_val, hblk, hc.hct, hc.hk, to_slice_val, hc.hh] at hnm
  have tl : turn.val < pool.kappa.val.length := by
    have : K.turn b < K.turns := Nat.mod_lt b tp.1
    have : K.turn b ≤ b := Nat.mod_le b K.turns
    have := hs.kl; scalar_tac
  refine Glaze.Runs.step ?_; step as ⟨kt, hkt⟩
  have kl : kt.val.length = Γ.row.active := hs.ka kt (hkt ▸ List.getElem_mem _)
  refine Glaze.Runs.step ?_; step as ⟨kappa, hka⟩
  have hkap : Holds kappa.val (kappaPoints K x.pid (K.turn b) (K.seat b a) ((m[(K.seat b a).val]!).1[K.turn b]!)) :=
    (m3 _).1 (K.turn b) (by rw [← ht, ← hs.kl]; exact tl) a (seat_turn ..) kt (by rw [← ht, hkt]; simp) kappa (by rw [hka, ← hi]; simp)
  have sl : call.scores.val.length = Γ.row.active := by rw [← hc.len, ← hc.scores]; simp
  have sc : (call.scores.val[i.val]'(by omega)).val = o[a.val]! := by
    rw [← hc.scores, ← hi, getElem!_pos _ _ (by simp; omega)]; simp [nats]
  by_cases mine : K.seat b a = K.j ∧ own.isSome
  · obtain ⟨e, so⟩ := mine
    rcases own with _ | p
    · cases so
    rcases own' with _ | y
    · exact ho.elim
    obtain ⟨-, -, -, -, -, -, -, -, p1, p2, p3, p4, -⟩ := ho
    dsimp only [Loose.leaf] at p3
    obtain ⟨rfl, rfl⟩ := hy y rfl
    dsimp only
    rw [if_pos (UScalar.eq_of_val_eq (by rw [vp, e, c.isKey.set.2.2.2])), if_pos e]
    have l1 := p3.2.2.1.length
    have l2 := p4.2.2.1.length
    simp only [intPoints, List.length_map, List.length_range, List.length_take, List.length_drop, sizes_length] at l1 l2
    refine Glaze.Runs.step ?_; step with extend_spec' _ fe_clone (alloc.vec.Vec.with_capacity field.Fe sz'.to_slice.len) (alloc.vec.Vec.deref p.early.points.ints) (by simp [alloc.vec.Vec.with_capacity]) as ⟨u1, h1⟩
    refine Glaze.Runs.step ?_; step with extend_spec' _ fe_clone u1 (alloc.vec.Vec.deref p.late.points.ints) (by simp [h1, alloc.vec.Vec.with_capacity]; omega) as ⟨u2, h2⟩
    refine Glaze.Runs.step ?_; step as ⟨sent, hsent⟩
    rw [p1]
    refine Glaze.Runs.step ?_; step with point_end c hc x.pid a pr _ hpr y.twist ((m[(K.seat b a).val]!).1[K.turn b]!) nm.deref p.matrix.deref sent u2.deref p.late.points.fields.deref kappa.deref sums lp lc lh
      (by rw [deref_val]; exact hnm) (by rw [deref_val]; exact p2) (hsent ▸ sc)
      (by rw [deref_val, h2, h1, e]; simpa [alloc.vec.Vec.with_capacity] using holds_append p3.2.2.1 p4.2.2.1)
      (by rw [deref_val, e]; exact p4.2.2.2) (by rw [deref_val]; exact hkap) hu as ⟨f, hf⟩
    exact Glaze.Runs.ok ⟨hf, rfl⟩
  have ne : K.seat b a ≠ K.j := fun e => by
    rcases own with _ | p
    · rcases own' with _ | y
      · exact ho ⟨a, e⟩
      · exact ho.elim
    · exact mine ⟨e, rfl⟩
  rw [if_neg ne]
  have np : ¬ place = key.place := fun q => ne (Fin.ext (by rw [← vp, q, c.isKey.set.2.2.2]))
  rcases own with _ | p
  all_goals
    simp only [if_neg np]
    refine Glaze.Runs.step ?_; step with party_at c _ place vp as ⟨pb, hpb⟩
    have tw := c.meets.twist ready.tr call.b call.k pb
    rw [hs.tr, hc.hb, hc.hk, hpb] at tw
    rw [run_bind, run_ends, Option.map_eq_bind, Option.bind_eq_bind, Option.bind_assoc]
    refine Glaze.Runs.bind tw ?_
    rintro w _ - ⟨rfl, -, hvoid, hmat⟩
    simp only [hvoid, bind_tc_ok, Function.comp, Option.bind_some]
    rw [run_bind, run_need]
    by_cases vo : O.void w = true
    · rw [if_pos vo, if_neg (by simp [vo])]; exact Glaze.Runs.ok rfl
    rw [if_neg vo, if_pos (by simpa using vo)]
    refine Glaze.Runs.step ?_; step with hmat (by simpa using vo) as ⟨mat, g1, g2⟩
    refine Glaze.Runs.step ?_; step with early_spec c ha a ne i place hi vp (alloc.vec.Vec.deref blk) (by rw [deref_val]; exact hblk) lp (alloc.vec.Vec.with_capacity field.Fe sz'.to_slice.len) rfl as ⟨u1, h1⟩
    refine Glaze.Runs.step ?_; step with party_at c _ place vp as ⟨pc, hpc⟩
    refine Glaze.Runs.step ?_; step with input_spec c.words call.ct (Array.make 2#usize [call.k, pc]).to_slice (by simp) as ⟨inp, hinp⟩
    replace hinp : bytes inp.val = input ct [k, K.party (K.seat b a)] := by rw [hinp, hc.hct]; simp [nats, hc.hk, hpc]
    refine Glaze.Runs.step ?_; step as ⟨t, ht', _⟩
    have nt : nats t.val = sizes.drop 258 := by rw [ht', ← hsz, lf]; simp [nats, List.map_drop]
    have tl' : t.val.length = 53 := by rw [← nats_length, nt, List.length_drop, sizes_length]
    refine Glaze.Runs.step ?_; step with points_is c label_late _ place vp (alloc.vec.Vec.deref inp) t params.FOLD
      (by rw [Slice.length, deref_val, ← bytes_length, hinp, input_length, lc]; simp)
      (fun k hk => sizes_le _ (List.mem_of_mem_drop (by rw [← nt]; exact List.mem_map_of_mem hk))) (by simp [tl']) (by simp [params.FOLD]) as ⟨late, h3⟩
    rw [deref_val, hinp, nt, show params.FOLD.val = 19 by simp [params.FOLD]] at h3
    have l1 := h1.length
    have l2 := h3.1.length
    simp only [intPoints, List.length_map, List.length_range, List.length_take, List.length_drop, sizes_length] at l1 l2
    refine Glaze.Runs.step ?_; step with extend_spec' _ fe_clone u1 (alloc.vec.Vec.deref late.ints) (by simp; omega) as ⟨u2, h2⟩
    refine Glaze.Runs.step ?_; step as ⟨sent, hsent⟩
    refine Glaze.Runs.step ?_; step with point_end c hc x.pid a pr _ hpr w ((m[(K.seat b a).val]!).1[K.turn b]!) nm.deref mat.deref sent u2.deref late.fields.deref kappa.deref sums lp lc lh
      (by rw [deref_val]; exact hnm) (by rw [deref_val]; exact ⟨g1, g2⟩) (hsent ▸ sc)
      (by rw [deref_val, h2, deref_val]; exact holds_append h1 h3.1) (by rw [deref_val]; exact h3.2) (by rw [deref_val]; exact hkap) hu as ⟨f, hf⟩
    exact Glaze.Runs.ok ⟨hf, rfl⟩

theorem check_all_does (proofs : Slice (alloc.vec.Vec U8)) (ps : List Bytes) (hp : owned proofs.val = ps) (pl : ps.length = Γ.row.active)
    (weights : Slice field.Fe) (γ : Slot Γ → F) (hw : Holds weights.val (List.ofFn γ)) (sums : Slice (Std.Array field.Fe 13#usize))
    (hu : ∀ a : Slot Γ, ∃ h : a.val < sums.val.length, Holds sums.val[a.val].val
      (List.ofFn fun l => Γ.places.point (without (K.seat b a) fun U => ((K.bit x.pid b k a l U).toNat : F)) K.j)) :
    ∀ s, Glaze.Runs (glaze_helped.session.check_all key ℓ pool ready call proofs weights sums own field.Fe.ZERO)
      ((List.finRange _).mapM (fun a => K.check O x tr m b own' ct k hash o[a.val]! a ps[a.val]!) s).run
      fun r y => Res (fun _ v => Is r.2 (Folding.total γ fun a => v.1[a.val]!) ∧ v.2 = s) r.1 y := by
  intro s
  have l1 : proofs.val.length = Γ.row.active := by rw [← pl, ← hp]; simp [owned]
  have l2 : weights.val.length = Γ.row.active := by simpa using hw.length
  unfold glaze_helped.session.check_all glaze_helped.session.check_all_loop
  refine map_loop _ _ _ (fun l s' d => s' = s ∧ Is d (∑ i ∈ Finset.range l.length, (List.ofFn γ)[i]! * l[i]!)) _ _ (by simp [l1]) _ _
    ⟨rfl, by simpa using zero_is⟩ ?_ ?_
  · rintro i hi it it' d l s1 e hl' ⟨rfl, q⟩
    simp only [glaze_helped.session.check_all_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    obtain ⟨su, hsu⟩ := hu ⟨i.val, hi⟩
    dsimp only at su hsu
    refine Glaze.Runs.step ?_; step as ⟨w, hw'⟩
    refine Glaze.Runs.step ?_; step as ⟨v, hv⟩
    refine Glaze.Runs.step ?_; step as ⟨u, hu'⟩
    have ev : ps[i.val]! = bytes (alloc.vec.Vec.deref v).val := by
      rw [← hp, getElem!_pos _ _ (by simp [owned]; omega), hv]; simp [owned]
    rw [ev, ← bind_some (K.check O x tr m b own' ct k hash _ _ _ s1).run]
    refine doing_bind (check_does c hl hc hk hs ho hy ha ⟨i.val, hi⟩ i rfl _ u (hu' ▸ hsu)) s1 (g := some) (fun y z hz => ?_) fun e => by
      simp only [branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok ⟨_, rfl, rfl⟩
    simp only [branch_ok, bind_tc_ok]
    refine Glaze.Runs.step ?_; step with mul_spec w y as ⟨p1, h1⟩
    refine Glaze.Runs.step ?_; step with add_spec d p1 q.1 h1.1 as ⟨p2, h2⟩
    refine Glaze.Runs.ok ⟨_, rfl, rfl, ?_⟩
    rw [List.length_append, List.length_singleton, Finset.sum_range_succ, Finset.sum_congr rfl (g := fun j => (List.ofFn γ)[j]! * l[j]!)
      fun j hj => by rw [getElem!_pos (l ++ [z]) j (by simp at hj ⊢; omega), List.getElem_append_left (by simpa using hj), Nm.bang_eq]]
    rw [q.2, h1.2, hz.2, hw', (hw.get i.val (by omega)).2] at h2
    rw [hl'] at h2 ⊢
    rw [getElem!_pos (l ++ [z]) _ (by simp; omega), List.getElem_append_right (by omega)]
    simpa [hl'] using h2
  · rintro it it' d l s1 e hl' ⟨rfl, q⟩
    simp only [glaze_helped.session.check_all_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_, rfl⟩
    rw [hl', Finset.sum_range] at q
    simpa only [Folding.total, ofFn_bang] using q

end An

end Refine.PingoHelped
