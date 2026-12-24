import Refine.Pingo.Proof.LateSteps.Answer.Check
/-! # Answer under late binding: check and check_all -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
open _root_.Pingo.Relation (Entry)
namespace Late.As
open An
variable {Γ : Family}
attribute [local instance] wide
variable [Keys] {key : key.Key} {K : Signer Γ} {O : Outside} {live} (c : Ctx key K O live) {ℓ} (hl : IsLayout K ℓ)
  {call : session.Call} {b k : ℕ} {ct hash : Bytes} {o : List ℕ} (hc : CallIs Γ call b k ct hash o) (hk : k < K.size)
  {pool ready x tr m} (hs : Scene K pool ready x tr m b) {own own'} (ho : OwnIs K O x.pid b own own') (hy : ∀ p ∈ own', k = p.k ∧ ct = p.ct)
  {mark} (ha : AheadIs K x.pid b call.ahead.val.val mark)
include c hl hc hk hs ho hy ha

theorem check_does (a : Slot Γ) (i : Usize) (hi : i.val = a) (z : Slice U8) (sums)
    (hu : Holds sums.val (List.ofFn fun l => Γ.places.point (without (Γ.seat K.j b a) fun U => ((K.bit x.pid b k a l U).toNat : F)) K.j)) :
    Doing Is (session.bound.late.check key ℓ pool ready call i z sums own) (check K O x tr m b own' ct k hash o[a.val]! a (bytes z.val)) := by
  intro s
  have big := c.words.max
  have sz := row_sizes c.isKey.row.1
  have tp := Nm.turns_pos c.isKey.row.1
  have := c.size
  have := c.blocks
  have := depth_le c
  obtain ⟨sz', es, hsz⟩ := spec_imp_exists sizes_spec
  obtain ⟨n0, en, lf⟩ := spec_imp_exists leaf_spec
  obtain ⟨n1, ee, -⟩ := spec_imp_exists (show relation.late.ENTRIES ⦃ _ => True ⦄ by
    unfold relation.late.ENTRIES; rw [en, bind_tc_ok]; have : params.LATER.val = 53 := by simp [params.LATER]
    step)
  obtain ⟨w1, w2⟩ := widths_eq c (a := sz'.to_slice) (by rw [to_slice_val]; exact hsz)
  have lp : x.pid.length = 64 := by rw [← hs.pid]; simp
  have lc : ct.length = 64 := by rw [← hc.hct]; simp
  have lh : hash.length = 48 := by rw [← hc.hh]; simp
  have ia := a.2
  unfold session.bound.late.check check
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, lift, es, en, ee]
  refine Glaze.Runs.step (spec_mono (seats Γ K.j _ c.isKey.row.1).1 fun n hn => ?_)
  refine Glaze.Runs.step ?_; step as ⟨turn, ht⟩
  rw [hc.hb, hn] at ht
  refine Glaze.Runs.step ?_; step with actives_at c b turn ht as ⟨v, hv⟩
  have vl : v.val.length = Γ.row.active := by simpa using congrArg List.length hv
  refine Glaze.Runs.step ?_; step as ⟨place, hp⟩
  have vp : place.val = Γ.seat K.j b a := by rw [hp, ← seat_at hv a (by omega)]; simp [hi]
  rw [within_bind]
  simp only [bind_assoc, pure_bind]
  refine Glaze.Runs.step (spec_mono (reader_new_spec z) ?_)
  rintro r ⟨-, h0⟩
  rw [run_bind]
  refine (array_reads h0 32#usize).bind (fun sa r1 salt s1 _ y1 h1 _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok rfl
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Glaze.Runs.step (spec_mono (depth_spec c.words ℓ.attempts (by rw [hl.2]; omega)) fun d hd => ?_)
  rw [hl.2] at hd
  replace hd : d.val = K.depth := hd
  rw [run_bind]
  have rd := arrays_reads h1 64#usize d
  rw [hd] at rd
  refine rd.bind (fun pt r2 path s2 _ q2 h2 _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok rfl
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  have y2 := q2.1
  have y3 : pt.val.length = K.depth := by rw [← q2.2, ← q2.1]; simp
  refine Glaze.Runs.step (spec_mono (masked_len_spec c.words _ _ (by simp) w2) fun n2 hn2 => ?_)
  rw [w1] at hn2
  unfold signed
  simp only [bind_assoc]
  rw [run_bind, ← hn2]
  refine (take_reads h2 n2).bind (fun u3 r3 v3 s3 _ q3 h3 _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok rfl
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Glaze.Runs.step (spec_mono (unpack_masked_spec c.words u3 _ _ (by simp) w2) fun mk y4 => ?_)
  rw [w1, q3.1] at y4
  rw [run_bind, run_orElse]
  rcases eg : getSigned (widths Γ) v3 with _ | masked <;> rw [eg] at y4 <;> rcases mk with mk | e <;> simp only [Res, formed, Option.elim] at y4
  · subst y4; simp only [branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok rfl
  obtain ⟨-, g1, g2⟩ := getSigned_some (fun n hn => (widths_le c n hn).1) eg
  have wl : (widths Γ).length = 327 := by rw [widths, List.length_map, table_length]
  have y5 : mk.val.length = 327 := by rw [← wl, ← g1, ← y4, ints_length]
  have y6 : ∀ v ∈ mk.val, |v.val| < 2 ^ 126 := fun v hv => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    have f := g2 i (by omega)
    have w := (widths_le c _ (List.getElem_mem (show i < (widths Γ).length by omega))).2
    rw [← y4, getElem!_pos (ints mk.val) i (by rw [ints_length]; omega), getElem!_pos _ i (by omega)] at f
    have p : (2 : ℤ) ^ ((widths Γ)[i]'(by omega) - 1) ≤ 2 ^ 119 := pow_le_pow_right₀ (by norm_num) (by omega)
    simp only [ints, List.getElem_map, Relation.Fits] at f
    rw [abs_lt]; constructor <;> omega
  simp only [branch_ok, bind_tc_ok, Option.elim, Option.bind_eq_bind, Option.bind_some]
  rw [run_bind]
  refine (folding_reads h3).bind (fun fo r4 fv s4 _ y7 h4 _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok rfl
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Glaze.Runs.step (spec_mono (done_spec h4) ?_)
  rintro _ rfl
  rw [run_bind]
  erw [run_pure]
  rw [Option.bind_eq_bind, Option.bind_some]
  dsimp only
  rw [run_bind, run_done]
  by_cases emp : s4 = []
  swap
  · simp only [if_neg emp, branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok rfl
  simp only [if_pos emp, branch_ok, bind_tc_ok, Option.bind_eq_bind, Option.bind_some]
  refine Glaze.Runs.step ?_; step with party_at c _ place vp as ⟨pa, hpa⟩
  refine Glaze.Runs.step ?_; step with input_spec c.words pool.pid (Array.make 2#usize [call.b, pa]).to_slice (by simp) as ⟨blk, hblk⟩
  replace hblk : bytes blk.val = input x.pid [b, K.party (Γ.seat K.j b a)] := by rw [hblk, hs.pid]; simp [nats, hc.hb, hpa]
  have bl : blk.val.length = 68 := by rw [← bytes_length, hblk, input_length, lp]; rfl
  refine Glaze.Runs.step ?_; step as ⟨lv, hlv, _⟩
  refine Glaze.Runs.step ?_; step with Pingo.leaf_spec c.laws c.words (alloc.vec.Vec.deref blk) call.k sa lv (by simp [Short, bl]) (by scalar_tac) as ⟨leaf, hleaf⟩
  refine Glaze.Runs.step ?_; step with root_spec c.laws c.words (alloc.vec.Vec.deref blk) (by simp [Short, bl]) leaf call.k (alloc.vec.Vec.deref pt)
    (by simp [y3]; scalar_tac) (by rw [hc.hk]; omega) as ⟨rt, hrt⟩
  obtain ⟨m1, m2, m3⟩ := hs.list
  have rl : ready.roots.val.length = Γ.row.T := by rw [← m1]; simpa using congrArg List.length m2
  have pT := (Γ.seat K.j b a).2
  refine Glaze.Runs.step ?_; step as ⟨rs, hrs⟩
  have er : rs.val.map (bytes ·.val) = (m[(Γ.seat K.j b a).val]!).2 := by
    have := congrArg (·[(Γ.seat K.j b a).val]?) m2
    simp only [List.getElem?_map, List.getElem?_eq_getElem (show (Γ.seat K.j b a).val < ready.roots.val.length by omega),
      List.getElem?_eq_getElem (show (Γ.seat K.j b a).val < m.length by omega), Option.map_some, Option.some.injEq] at this
    rw [getElem!_pos m _ (by omega), ← this, hrs]; simp [vp]
  have rb : rs.val.length = K.blocks := by rw [← (m3 (Γ.seat K.j b a)).2, ← er, List.length_map]
  have := hs.hb
  have := hc.hb
  refine Glaze.Runs.step ?_; step as ⟨top, htop⟩
  refine Glaze.Runs.step ?_; step with An.array_eq rt top as ⟨same, hsame⟩
  have test : same = true ↔ climb (nodeOf (input x.pid [b, K.party (Γ.seat K.j b a)])) (2 ^ K.depth + k)
      (fix 64 (leafName (input x.pid [b, K.party (Γ.seat K.j b a)]) k salt (masked.take 274))) (path.map (fix 64)) =
      Common.Prog.ret (fix 64 (m[(Γ.seat K.j b a).val]!).2[b]!) := by
    have e1 : dig leaf = fix 64 (leafName (input x.pid [b, K.party (Γ.seat K.j b a)]) k salt (masked.take 274)) := by
      rw [dig, fixed, hleaf, deref_val, hblk, hc.hk, y1, hlv, ← y4, lf]; simp [ints, List.map_take]
    have e2 : pt.val.map dig = path.map (fix 64) := by rw [← y2, List.map_map]; rfl
    have e3 : (m[(Γ.seat K.j b a).val]!).2[b]! = bytes top.val := by
      rw [← er, getElem!_pos _ _ (by simp; omega), List.getElem_map, htop]; simp [hc.hb]
    rw [deref_val, deref_val, hblk, e1, e2, hc.hk, Slice.length, deref_val, show pt.val.length = K.depth from y3] at hrt
    rw [e3, hsame, ← fix_inj]
    exact ⟨fun h => hrt.trans (congrArg Common.Prog.ret h), fun h => Common.Prog.ret.inj (hrt.symm.trans h)⟩
  rw [run_bind, run_need]
  by_cases q : same = true
  swap
  · rw [if_neg q, if_neg (mt test.2 q)]; exact Glaze.Runs.ok rfl
  rw [if_pos q, if_pos (test.1 q)]
  simp only [bind_tc_ok, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, uncurry_apply_pair, Option.bind_eq_bind, Option.bind_some]
  refine Glaze.Runs.step ?_; step with statement_spec c.words (alloc.vec.Vec.deref blk) call.ct call.k call.hash.to_slice (by simp [Short, bl]) (by simp [Short]) as ⟨nm, hnm⟩
  rw [deref_val, hblk, hc.hct, hc.hk, to_slice_val, hc.hh] at hnm
  have tl : turn.val < pool.kappa.val.length := by
    have := Nat.mod_lt b tp.1; have := Nat.mod_le b Γ.turns; have := hs.kl; scalar_tac
  refine Glaze.Runs.step ?_; step as ⟨kt, hkt⟩
  have kl : kt.val.length = Γ.row.active := hs.ka kt (hkt ▸ List.getElem_mem _)
  refine Glaze.Runs.step ?_; step as ⟨kappa, hka⟩
  have hkap : Holds kappa.val (kappaPoints K x.pid (b % Γ.turns) (Γ.seat K.j b a) ((m[(Γ.seat K.j b a).val]!).1[b % Γ.turns]!)) :=
    (m3 _).1 (b % Γ.turns) (by rw [← ht, ← hs.kl]; exact tl) a (seat_mod ..) kt (by rw [← ht, hkt]; simp) kappa (by rw [hka, ← hi]; simp)
  have sl : call.scores.val.length = Γ.row.active := by rw [← hc.len, ← hc.scores]; simp
  have sc : (call.scores.val[i.val]'(by omega)).val = o[a.val]! := by
    rw [← hc.scores, ← hi, getElem!_pos _ _ (by simp; omega)]; simp [nats]
  refine Glaze.Runs.step ?_; step as ⟨sent, hsent⟩
  by_cases mine : Γ.seat K.j b a = K.j ∧ own.isSome
  · obtain ⟨e, so⟩ := mine
    rcases own with _ | p
    · cases so
    rcases own' with _ | y
    · exact ho.elim
    obtain ⟨-, -, -, -, -, -, -, -, p1, p2, p3, p4, -⟩ := ho
    replace p3 : KnownIs K _ _ (table.take 274) 0 p.early := p3
    obtain ⟨rfl, rfl⟩ := hy y rfl
    dsimp only
    rw [if_pos (UScalar.eq_of_val_eq (by rw [vp, e, c.isKey.set.2])), if_pos e]
    have l1 := p3.2.2.1.length
    have l2 := p4.2.2.1.length
    simp only [intPoints, List.length_map, List.length_range, List.length_take, List.length_drop, An.sizes_length, table_length] at l1 l2
    refine Glaze.Runs.step ?_; step with extend_spec' _ fe_clone (alloc.vec.Vec.with_capacity field.Fe n1) (alloc.vec.Vec.deref p.early.points.ints) (by simp [alloc.vec.Vec.with_capacity]) as ⟨u1, h1⟩
    refine Glaze.Runs.step ?_; step with extend_spec' _ fe_clone u1 (alloc.vec.Vec.deref p.late.points.ints) (by simp [h1, alloc.vec.Vec.with_capacity]; omega) as ⟨u2, h2⟩
    rw [p1]
    refine Glaze.Runs.step ?_; step with point_end c hc x.pid a mk.deref masked (by rw [deref_val]; exact y4) (by simpa using y5) (by simpa using y6) fo fv y7 y.twist ((m[(Γ.seat K.j b a).val]!).1[b % Γ.turns]!) nm.deref p.matrix.deref sent u2.deref p.late.points.fields.deref kappa.deref sums lp lc lh
      (by rw [deref_val]; exact hnm) (by rw [deref_val]; exact p2) (hsent ▸ sc)
      (by rw [deref_val, h2, h1, e]; simpa [alloc.vec.Vec.with_capacity] using holds_append p3.2.2.1 p4.2.2.1)
      (by rw [deref_val, e]; exact p4.2.2.2) (by rw [deref_val]; exact hkap) hu as ⟨f, hf⟩
    exact Glaze.Runs.ok ⟨hf, rfl⟩
  have ne : Γ.seat K.j b a ≠ K.j := fun e => by
    rcases own with _ | p
    · rcases own' with _ | y
      · exact ho ⟨a, e⟩
      · exact ho.elim
    · exact mine ⟨e, rfl⟩
  rw [if_neg ne]
  have np : ¬ place = key.place := fun q => ne (Fin.ext (by rw [← vp, q, c.isKey.set.2]))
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
    refine Glaze.Runs.step ?_; step with early_spec c hc pool.pid (hs.pid ▸ ha) a ne i place hi vp (alloc.vec.Vec.with_capacity field.Fe n1) rfl as ⟨u1, h1⟩
    rw [hs.pid] at h1
    refine Glaze.Runs.step ?_; step with party_at c _ place vp as ⟨pc, hpc⟩
    refine Glaze.Runs.step ?_; step with input_spec c.words call.ct (Array.make 2#usize [call.k, pc]).to_slice (by simp) as ⟨inp, hinp⟩
    replace hinp : bytes inp.val = input ct [k, K.party (Γ.seat K.j b a)] := by rw [hinp, hc.hct]; simp [nats, hc.hk, hpc]
    refine Glaze.Runs.step ?_; step as ⟨t, ht', _⟩
    · simp [lf]
    have nt : nats t.val = sizes.drop 258 := by rw [ht', ← table_drop, table, ← hsz, lf]; simp [nats, List.map_drop]
    have tl' : t.val.length = 53 := by rw [← nats_length, nt, List.length_drop, An.sizes_length]
    refine Glaze.Runs.step ?_; step with points_is c label_late _ place vp (alloc.vec.Vec.deref inp) t params.FOLD
      (by rw [Slice.length, deref_val, ← bytes_length, hinp, input_length, lc]; simp)
      (fun k hk => An.sizes_le _ (List.mem_of_mem_drop (by rw [← nt]; exact List.mem_map_of_mem hk))) (by simp [tl']) (by simp [params.FOLD]) as ⟨late, h3⟩
    rw [deref_val, hinp, nt, show params.FOLD.val = 19 by simp [params.FOLD]] at h3
    have l1 := h1.length
    have l2 := h3.1.length
    simp only [intPoints, List.length_map, List.length_range, List.length_take, List.length_drop, An.sizes_length, table_length] at l1 l2
    refine Glaze.Runs.step ?_; step with extend_spec' _ fe_clone u1 (alloc.vec.Vec.deref late.ints) (by simp; omega) as ⟨u2, h2⟩
    refine Glaze.Runs.step ?_; step with hmat (by simpa using vo) as ⟨mat, g1, g2⟩
    refine Glaze.Runs.step ?_; step with point_end c hc x.pid a mk.deref masked (by rw [deref_val]; exact y4) (by simpa using y5) (by simpa using y6) fo fv y7 w ((m[(Γ.seat K.j b a).val]!).1[b % Γ.turns]!) nm.deref mat.deref sent u2.deref late.fields.deref kappa.deref sums lp lc lh
      (by rw [deref_val]; exact hnm) (by rw [deref_val]; exact ⟨g1, g2⟩) (hsent ▸ sc)
      (by rw [deref_val, h2, deref_val]; exact holds_append h1 h3.1) (by rw [deref_val]; exact h3.2) (by rw [deref_val]; exact hkap) hu as ⟨f, hf⟩
    exact Glaze.Runs.ok ⟨hf, rfl⟩

theorem check_all_does (proofs : Slice (alloc.vec.Vec U8)) (ps : List Bytes) (hp : owned proofs.val = ps) (pl : ps.length = Γ.row.active)
    (weights : Slice field.Fe) (γ : Slot Γ → F) (hw : Holds weights.val (List.ofFn γ)) (sums : Slice (Std.Array field.Fe 13#usize))
    (hu : ∀ a : Slot Γ, ∃ h : a.val < sums.val.length, Holds sums.val[a.val].val
      (List.ofFn fun l => Γ.places.point (without (Γ.seat K.j b a) fun U => ((K.bit x.pid b k a l U).toNat : F)) K.j)) :
    ∀ s, Glaze.Runs (session.bound.late.check_all key ℓ pool ready call proofs weights sums own field.Fe.ZERO)
      ((List.finRange _).mapM (fun a => check K O x tr m b own' ct k hash o[a.val]! a ps[a.val]!) s).run
      fun r y => Res (fun _ v => Is r.2 (Folding.total γ fun a => v.1[a.val]!) ∧ v.2 = s) r.1 y := by
  intro s
  have l1 : proofs.val.length = Γ.row.active := by rw [← pl, ← hp]; simp [owned]
  have l2 : weights.val.length = Γ.row.active := by simpa using hw.length
  unfold session.bound.late.check_all session.bound.late.check_all_loop
  refine map_loop _ _ _ (fun l s' d => s' = s ∧ Is d (∑ i ∈ Finset.range l.length, (List.ofFn γ)[i]! * l[i]!)) _ _ (by simp [l1]) _ _
    ⟨rfl, by simpa using zero_is⟩ ?_ ?_
  · rintro i hi it it' d l s1 e hl' ⟨rfl, q⟩
    simp only [session.bound.late.check_all_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    obtain ⟨su, hsu⟩ := hu ⟨i.val, hi⟩
    dsimp only at su hsu
    refine Glaze.Runs.step ?_; step as ⟨w, hw'⟩
    refine Glaze.Runs.step ?_; step as ⟨v, hv⟩
    refine Glaze.Runs.step ?_; step as ⟨u, hu'⟩
    have ev : ps[i.val]! = bytes (alloc.vec.Vec.deref v).val := by
      rw [← hp, getElem!_pos _ _ (by simp [owned]; omega), hv]; simp [owned]
    rw [ev, ← bind_some (check K O x tr m b own' ct k hash _ _ _ s1).run]
    refine doing_bind (check_does c hl hc hk hs ho hy ha ⟨i.val, hi⟩ i rfl _ u (hu' ▸ hsu)) s1 (g := some) (fun y z hz => ?_) fun e => by
      simp only [branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok ⟨_, rfl, rfl⟩
    simp only [branch_ok, bind_tc_ok]
    refine Glaze.Runs.step ?_; step with mul_spec w y as ⟨p1, h1⟩
    refine Glaze.Runs.step ?_; step with Pingo.add_spec d p1 q.1 h1.1 as ⟨p2, h2⟩
    refine Glaze.Runs.ok ⟨_, rfl, rfl, ?_⟩
    rw [List.length_append, List.length_singleton, Finset.sum_range_succ, Finset.sum_congr rfl (g := fun j => (List.ofFn γ)[j]! * l[j]!)
      fun j hj => by rw [getElem!_pos (l ++ [z]) j (by simp at hj ⊢; omega), List.getElem_append_left (by simpa using hj), Nm.bang_eq]]
    rw [q.2, h1.2, hz.2, hw', (hw.get i.val (by omega)).2] at h2
    rw [hl'] at h2 ⊢
    rw [getElem!_pos (l ++ [z]) _ (by simp; omega), List.getElem_append_right (by omega)]
    simpa [hl'] using h2
  · rintro it it' d l s1 e hl' ⟨rfl, q⟩
    simp only [session.bound.late.check_all_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_, rfl⟩
    rw [hl', Finset.sum_range] at q
    simpa only [Folding.total, ofFn_bang] using q

end Late.As
end Refine.Pingo
