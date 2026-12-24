import Refine.Pingo.Proof.Steps.Picks
/-! # Score -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open ControlFlow
variable {Γ : Family}
namespace Sr

theorem opened_ok {pid b parties cms padded sds l} (h : opened pid b parties cms padded sds = .ok l) :
    l.length = padded.length / 1920 * 1536 ∧ ∀ v ∈ l, v < 1024 := by
  unfold opened at h
  dsimp only at h
  rcases e : getBits (.replicate (padded.length / 1920 * 1536) 10) padded with _ | c <;> rw [e] at h
  · cases h
  simp only [formed, Option.elim_some, Bind.bind, Except.bind] at h
  split_ifs at h
  cases h
  exact ⟨by simp, fun v hv => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 hv; exact ZMod.val_lt _⟩
theorem run_lift {β : Type} (x : Except Abort β) (s : Bytes) :
    ((liftM (m := ExceptT Abort Option) (ExceptT.mk (some x)) : P β) s).run = some (x.map (·, s)) := by cases x <;> rfl
theorem two_bytes (x : U16) : bytes (core.num.U16.to_le_bytes x).to_slice.val = two x.val := by
  rw [Array.val_to_slice]; exact u16_to_le x
/-- The low 13 bits of a score less its mask. -/
theorem shown_val (n : I64) (m : U16) (w o : U16) (hw : w = core.num.U16.wrapping_sub (IScalar.hcast .U16 n) m) (e : U16) (he : e.val = 8191)
    (ho : o.val = (w &&& e).val) : o.val = (Coin.shown n.val (m.val : ℕ)).val := by
  have h1 : ((IScalar.hcast .U16 n).val : ℤ) = n.val % 2 ^ 16 := by rw [IScalar.hcast_val_eq]; simp; omega
  have h2 : w.val = ((IScalar.hcast .U16 n).val + (2 ^ 16 - m.val)) % 2 ^ 16 := by
    rw [hw, core.num.U16.wrapping_sub_val_eq, Scalar.size_eq]; rfl
  have h3 : o.val = w.val % 2 ^ 13 := by rw [ho, UScalar.val_and, he]; exact Nat.and_two_pow_sub_one_eq_mod _ 13
  have bm : m.val < 2 ^ 16 := m.hBounds
  have h4 : (o.val : ℤ) = (n.val - m.val) % 2 ^ 13 := by omega
  have h5 : Coin.shown n.val (m.val : ℕ) = ((n.val - m.val : ℤ) : Coin.Score) := by simp [Coin.shown]
  have := ZMod.val_intCast (n := 2 ^ 13) (n.val - m.val)
  rw [h5]
  exact Nat.cast_injective (R := ℤ) (h4.trans this.symm)

variable [Ext] {key : key.Key} {K : Signer Γ} {O : Outside} {live}
/-- The lists after k attempts. -/
def After (K : Signer Γ) (a : List Attempt) (pid : Bytes) (b : ℕ) (s : Slot Γ) (k : ℕ) (picks : List (Option Pick)) (scores : List I64) (sent : List U16)
    (out : List U8) (y : List (Option (Pick × ℤ) × ℕ)) : Prop :=
  y.length = k ∧ picks = y.map (·.1.map (·.1)) ∧ ints scores = y.map (·.1.elim 0 (·.2)) ∧ nats sent = y.map (·.2) ∧
  bytes out = y.flatMap (two ·.2) ∧ ∀ j c n o, y[j]? = some (some (c, n), o) → (∀ v ∈ c.c.val, |v.val| ≤ 1) ∧ |n| < 2 ^ 40 ∧
    (∀ x ∈ K.part (b % Γ.turns), ∑ i, Relation.spin (fun i => (c.c.val[i.val]!).val) (Relation.whole x.2) i ^ 2 ≤ (Γ.row.Bt : ℤ) ^ 2) ∧
    o = (Coin.shown n (Coin.mask K.j (K.bit pid b j s) : ℕ)).val ∧ ∀ z ∈ a[j]?, z.void = false
theorem After.snoc {a pid b s k picks scores sent out y} (h : After K a pid b s k picks scores sent out y) (p : Option (Pick × ℤ)) (n : I64) (o : U16)
    (t : List U8) (hn : n.val = p.elim 0 (·.2)) (ht : bytes t = two o.val) (hp : ∀ c n, p = some (c, n) → (∀ v ∈ c.c.val, |v.val| ≤ 1) ∧ |n| < 2 ^ 40 ∧
      (∀ x ∈ K.part (b % Γ.turns), ∑ i, Relation.spin (fun i => (c.c.val[i.val]!).val) (Relation.whole x.2) i ^ 2 ≤ (Γ.row.Bt : ℤ) ^ 2) ∧
      o.val = (Coin.shown n (Coin.mask K.j (K.bit pid b k s) : ℕ)).val ∧ ∀ z ∈ a[k]?, z.void = false) :
    After K a pid b s (k + 1) (picks ++ [p.map (·.1)]) (scores ++ [n]) (sent ++ [o]) (out ++ t) (y ++ [(p, o.val)]) := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
  refine ⟨by simp [a1], by simp [a2], by rw [List.map_append, ← a3]; simp [ints, hn], by rw [List.map_append, ← a4]; simp [nats],
    by simp [a5, ht], fun j c m u hu => ?_⟩
  by_cases c1 : j < y.length
  · exact a6 j c m u (by rwa [List.getElem?_append_left c1] at hu)
  · rw [List.getElem?_append_right (by omega), List.getElem?_singleton] at hu
    split_ifs at hu with c2
    obtain ⟨e, rfl⟩ := Prod.mk.inj (Option.some.inj hu)
    obtain rfl : j = k := by omega
    exact hp c m e

theorem ints_are {ty n} (l : List (IScalar ty)) (h : l.length = n) : IntsAre l fun t : Fin n => (l[t.val]!).val :=
  List.ext_getElem (by simpa [ints] using h) fun i h1 h2 => by
    simp only [ints, List.getElem_map, List.getElem_ofFn]; rw [getElem!_pos]
theorem score_runs (c : Ctx key K O live) {d f i} (g : Gives d f i) {b : ℕ} (t : pingo.key.Turn) (part)
    (ht : key.turns.val[b % Γ.turns]? = some (some t)) (hp : K.part (b % Γ.turns) = some part) (p : Pick) (l : glaze.latent.Latent)
    (hc : ∀ v ∈ p.c.val, |v.val| ≤ 1) (lg : l.g.length = 257) (bg : ∀ v ∈ l.g.val, |v.val| < 2 ^ 96) :
    Runs (score.rounded d key.group.val.d t.shape.kappa p.c l) (Signer.scoreOf Γ part.2 p l f i) fun r y => r.1.map (·.val) = y.1 ∧ Gives r.2 f y.2 ∧
      ∀ v ∈ y.1, |v| < 2 ^ 40 ∧ ∑ k, Relation.spin (fun k => (p.c.val[k.val]!).val) (Relation.whole part.2) k ^ 2 ≤ (Γ.row.Bt : ℤ) ^ 2 := by
  have pos : 0 < Γ.turns := by unfold Family.turns; split <;> [omega; exact K.j.pos]
  have tn := c.isKey.turns.2 _ (Nat.mod_lt b pos)
  rw [List.getElem!_eq_getElem?_getD, ht, hp] at tn
  obtain ⟨-, -, -, hk, bk⟩ := tn
  have bang {ty n} (l : List (IScalar ty)) (h : l.length = n) (t : Fin n) : l[t.val]! ∈ l := by
    rw [getElem!_pos l _ (h ▸ t.2)]; exact List.getElem_mem _
  have := rounded_runs c.isKey.row.1 g t.shape.kappa p.c l part.2 _ _ hk (fun t => (bk t).trans_lt (by norm_num)) (ints_are _ (by simp))
    (fun t => hc _ (bang _ (by simp) t)) (ints_are _ lg) fun t => bg _ (bang _ lg t)
  unfold Signer.scoreOf
  dsimp only
  split_ifs at this ⊢ with room
  · rcases e : dither f i with _ | u <;> rw [e] at this
    · exact this
    refine spec_mono this ?_
    rintro ⟨o, d'⟩ ⟨h1, h2, h3⟩
    obtain ⟨v, rfl, hv⟩ := Option.map_eq_some_iff.1 h1
    refine ⟨h1, h2, ?_⟩
    rintro _ ⟨⟩
    exact ⟨hv ▸ h3 v rfl, room⟩
  · rw [this]; exact Runs.ok ⟨rfl, g, by simp⟩

theorem score_loop (c : Ctx key K O live) (v : alloc.vec.Vec session.Block) (b n : Usize) (hv : b.val < v.length) (early) (drawn : session.Drawn) (ct mu : Digest)
    (t : pingo.key.Turn) (part) (ht : key.turns.val[b.val % Γ.turns]? = some (some t)) (hp : K.part (b.val % Γ.turns) = some part)
    (pid tr : Bytes) (a : List Attempt) (hd : DrawnIs K O pid tr b.val drawn a) (hn : n.val = K.size) (s : Slot Γ) (hs : K.slot b.val = some s)
    (l : List ℕ) (picks : alloc.vec.Vec (Option Pick)) (pk : Picked O (bytes mu.val) l a picks.val) (f : Flow) (d) (g : Gives d f 0) (scores : zeroize.Zeroizing (alloc.vec.Vec I64)) (out : alloc.vec.Vec U8)
    (h1 : scores.val.val = []) (h2 : out.val = []) (m : Bytes) : let r := key.group.val.d
    Runs (session.Pool.score_loop ⟨0#usize, n⟩ v b early drawn.fixed drawn.salts drawn.void drawn.latents drawn.nonces drawn.sums drawn.sd drawn.cm
        ct r.row.t r.row.n r.row.f r.row.active r.row.dev1 r.row.dev2 r.row.b r.row.level r.row.chain r.b r.low r.high r.far r.half
        r.tolerance r.extra t d picks scores (alloc.vec.Vec.new _) out)
      (a.zipIdx.foldlM (fun (y : List (Option (Pick × ℤ) × ℕ) × ℕ) (z : Attempt × ℕ) =>
        match if z.1.void then none else O.steer (bytes mu.val) ((l.drop (1536 * z.2)).take 1536) with
        | none => (pure (y.1 ++ [(none, 0)], y.2) : P _)
        | some c => do
          let n ← ends (Signer.scoreOf Γ part.2 c z.1.latent f y.2)
          let v ← orElse .Own n.1
          pure (y.1 ++ [(some (c, v), (Coin.shown v (Coin.mask K.j (K.bit pid b.val z.2 s) : ℕ)).val)], n.2)) ([], 0) m).run
      fun (r : core.result.Result (alloc.vec.Vec U8) Abort × alloc.vec.Vec session.Block) y => match y with
        | .ok z => ∃ out x, r.1 = .Ok out ∧ r.2.val = v.val.set b.val (.Scored early drawn ct x) ∧
            After K a pid b.val s K.size x.picks.val x.scores.val.val x.sent.val out.val z.1.1
        | .error e => r = (.Err e, v) := by
  obtain ⟨d1, -, -, -, d5, -, d7, d8⟩ := hd
  have mx := c.words.max
  have sz := c.size
  intro r
  unfold session.Pool.score_loop
  refine Runs.list_loop a _ _ (fun k x y => Gives x.1 f y.2 ∧ After K a pid b.val s k (picks.val.take k) x.2.1.val.val x.2.2.1.val x.2.2.2.val y.1)
    _ n (hn.trans d1.symm) _ _ m ⟨g, by dsimp only; rw [h1, h2]; exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ _ h => nomatch (List.getElem?_nil.symm.trans h)⟩⟩ ?_ ?_
  · rintro k it it' ⟨d, scores, sent, out⟩ ⟨y, i⟩ hk e ⟨g, af⟩
    dsimp only at g af ⊢
    have l1 : k.val < picks.val.length := pk.1 ▸ hk
    have l2 : scores.val.val.length = k.val := by simpa [ints, af.1] using congrArg List.length af.2.2.1
    have l3 : sent.val.length = k.val := by simpa [nats, af.1] using congrArg List.length af.2.2.2.1
    have l4 : out.val.length = 2 * k.val := by
      rw [← bytes_length, af.2.2.2.2.1, Nm.flat_length _ 2 (fun _ => Nm.two_length _), af.1]
    simp only [session.Pool.score_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine Runs.step ?_; step as ⟨q, eq⟩
    obtain ⟨ep, tq⟩ := pk.2 k.val hk
    have tk := pk.take hk
    rw [show picks.val[k.val]! = q by rw [eq, getElem!_pos]] at ep tq tk
    rw [← ep]
    clear ep eq
    rcases q with _ | p
    · refine Runs.some ?_
      simp only [lift, bind_tc_ok, Cm.deref_mut, uncurry_apply_pair]
      step with extend_spec out (core.num.U16.to_le_bytes 0#u16).to_slice (by simp; omega) as ⟨o1, ho⟩
      step as ⟨s1, hs1⟩
      step as ⟨t1, ht1⟩
      refine ⟨_, rfl, g, ?_⟩
      simp only [ho, tk, hs1, ht1]
      exact af.snoc none 0#i64 0#u16 _ rfl (two_bytes _) fun _ _ h => nomatch h
    have lt : k.val < drawn.latents.val.length := by rw [d5]; simpa using hk
    dsimp only
    refine Runs.step ?_; step as ⟨x, ex⟩
    obtain rfl : x = a[k.val].latent := by simp [ex, d5]
    obtain ⟨-, _, _, _, _, -, -, -, -, -, -, lg, bg⟩ := d8 k.val _ (List.getElem?_eq_getElem hk)
    simp only [run_bind, run_ends, Option.bind_eq_bind, Option.bind_map]
    refine Runs.bind (score_runs c g t part ht hp p _ (tq p rfl).1 lg bg) ?_
    rintro ⟨o, d'⟩ ⟨z, i'⟩ - ⟨eo, g', ro⟩
    dsimp only at eo g' ro
    subst eo
    rcases o with _ | n
    · simp only [uncurry_apply_pair, core.option.Option.ok_or, bind_tc_ok, branch_err, residual_err]
      exact Runs.ok (by simp)
    simp only [uncurry_apply_pair, core.option.Option.ok_or, bind_tc_ok, branch_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    refine Runs.some ?_
    have su := d7 s hs
    have ls : k.val < drawn.sums.val.val.length := by have := congrArg List.length su; simp at this; omega
    step as ⟨z, ez⟩
    have nz : nats z.val = List.ofFn fun l => Coin.bitSum K.j (K.bit pid b.val k.val s l) := by
      have := congrArg (·[k.val]?) su
      simp only [List.getElem?_map, List.getElem?_eq_getElem ls, List.getElem?_range (d1 ▸ hk), Option.map_some] at this
      rw [ez]; exact Option.some.inj this
    step with (makes c.laws c.words _ _ c.isKey.row.2).2.2 _ _ _ z nz as ⟨mask, em⟩
    have sb : params.SCORE_BITS.val = 13 := by simp [params.SCORE_BITS]
    simp only [lift, bind_tc_ok]
    step as ⟨j1, ej1⟩
    have vj : j1.val = 8192 := by rw [ej1, sb]; simp [Nat.shiftLeft_eq, U16.size, U16.numBits]
    step as ⟨j2, ej2⟩
    simp only [_root_.ct.open, bind_tc_ok, Cm.deref_mut, uncurry_apply_pair]
    generalize ho : (core.num.U16.wrapping_sub (IScalar.hcast .U16 n) mask &&& j2) = o
    have vo := shown_val n mask _ o rfl j2 (by omega) (by rw [ho])
    step with extend_spec out (core.num.U16.to_le_bytes o).to_slice (by simp; omega) as ⟨o1, ho1⟩
    step as ⟨s1, hs1⟩
    step as ⟨t1, ht1⟩
    rw [em] at vo
    refine ⟨_, rfl, g', ?_⟩
    simp only [ho1, tk, hs1, ht1, ← vo]
    refine af.snoc (some (p, n.val)) n o _ rfl (two_bytes _) ?_
    rintro _ _ ⟨⟩
    exact ⟨(tq p rfl).1, (ro _ rfl).1, fun x hx => by cases hp.symm.trans hx; exact (ro _ rfl).2, vo, fun z hz => by
      cases (List.getElem?_eq_getElem hk).symm.trans hz; exact (tq p rfl).2⟩
  · rintro it it' ⟨d, scores, sent, out⟩ y e ⟨-, af⟩
    rw [List.take_of_length_le pk.1.le] at af
    simp only [session.Pool.score_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨_, back, _, hb⟩
    subst hb
    exact ⟨_, rfl, out, _, rfl, alloc.vec.Vec.set_val_eq .., d1 ▸ af⟩
end Sr

variable [Ext] {key : key.Key} {K : Signer Γ} {O : Outside} {live} (c : Ctx key K O live) {p s} (h : Stands K O live key p s)
include c h

theorem score_step (x : Slice U8) (fresh) :
    Runs (session.Pool.score p x fresh) (blocking (fun y _ _ b => K.score O y b (bytes fresh.val)) (bytes x.val) s) (Gave (Stands K O live key)) := by
  unfold session.Pool.score
  rw [Cm.arc, bind_tc_ok, h.1]
  obtain ⟨pool, ready, e⟩ | e : (∃ a b, p.stage = .Ready a b) ∨ ∀ a b, p.stage ≠ .Ready a b := by
    cases p.stage <;> simp
  swap
  · have := unready h e (fun y _ _ b => K.score O y b (bytes fresh.val)) (bytes x.val)
    cases e' : p.stage <;> first | exact this | exact (e _ _ e').elim
  have hs := h.2.2
  rw [e] at hs ⊢
  obtain ⟨y, tr, m, rfl⟩ : ∃ y tr m, s = .ready y tr m := by cases s <;> first | exact hs.elim | exact ⟨_, _, _, rfl⟩
  refine block_frame c h.1 h.2.1 hs x _ _ (fun a q r => by simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]) (fun _ _ => rfl) ?_
  intro b u q r s hb l hu hq lq
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  generalize y.blocks[b.val]! = v at hu ⊢
  cases u <;> cases v <;> first | exact hu.elim | exact Runs.ok rfl | skip
  rename_i early drawn bound leaves a ct mu cms padded
  obtain ⟨he, hd, rfl, rfl, rfl, rfl, lc, lp⟩ := hu
  have hw := c.words
  have row := (seats Γ K.j _ c.isKey.row.1)
  have act := c.isKey.row.1.1.active
  simp only [Signer.score, run_bind, run_orElse, Cm.arc, bind_tc_ok]
  refine Runs.step (spec_mono (turn_of_spec c b) fun r4 h4 => ?_)
  rcases hp4 : K.part (b.val % Γ.turns) with _ | part <;> rw [hp4] at h4 <;> rcases r4 with t | e4 <;> first | exact h4.elim | skip
  · cases h4
    simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [branch_ok, bind_tc_ok, Option.elim_some, Option.bind_eq_bind, Option.bind_some, run_bind]
  refine (act ▸ arrays_reads l 48#usize key.group.val.d.row.active).bind (fun sds r' z s' _ hz l' _ => ?_) fun e r' _ => ?_
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  obtain ⟨rfl, lz⟩ := hz
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_bind, run_done]
  refine Runs.step (spec_mono (done_spec l') ?_)
  rintro _ rfl
  split_ifs with hs0
  swap
  · simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  subst hs0
  simp only [branch_ok, bind_tc_ok, Option.bind_eq_bind, Option.bind_some, run_bind]
  refine Runs.step (spec_mono row.1 fun i hi => ?_)
  have pos : 0 < Γ.turns := by unfold Family.turns; split <;> [omega; exact K.j.pos]
  refine Runs.step ?_
  step as ⟨i1, hi1⟩
  rw [hi] at hi1
  refine Runs.step (spec_mono (row.2.1 i1 (hi1 ▸ Nat.mod_lt _ pos)).1 fun v hv => ?_)
  refine Runs.step (spec_mono (parties_spec c _ (List.ofFn (Γ.seat K.j b.val)) (by simpa [hi1, seat_mod, List.map_ofFn, Function.comp_def] using hv)) fun w hw1 => ?_)
  rw [List.map_ofFn] at hw1
  have lw : (alloc.vec.Vec.deref w).length = Γ.row.active := by simpa [nats] using congrArg List.length hw1
  have sz := c.size
  rw [bytes_length] at lc lp
  refine Runs.step (spec_mono (open_spec c.laws hw q.pid b _ (alloc.vec.Vec.deref bound.cms) (alloc.vec.Vec.deref bound.padded)
    (alloc.vec.Vec.deref sds) (by simp; omega) (by rw [lw]; simpa [act] using lz.ge) (by rw [lw]; simp; omega)) fun r7 h7 => ?_)
  simp only [deref_val, hq, hw1] at h7
  rw [Sr.run_lift]
  rcases ho : opened y.pid b.val (List.ofFn fun s => K.party (Γ.seat K.j b.val s)) (bytes bound.cms.val) (bytes bound.padded.val)
    (sds.val.map (bytes ·.val)) with e7 | cl <;> rw [show (K.party ∘ Γ.seat K.j b.val) = fun s => K.party (Γ.seat K.j b.val s) from rfl, ho] at h7 <;> rw [ho] <;>
    rcases r7 with cells | e8 <;> first | exact h7.elim | skip
  · cases h7
    simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  obtain ⟨sl, hsl⟩ := Option.isSome_iff_exists.1 ((c.slot_some b.val).2 he.1)
  obtain ⟨o1, o2⟩ := Sr.opened_ok ho
  rw [bytes_length, lp, Nat.mul_div_cancel _ (by norm_num)] at o1
  simp only [branch_ok, bind_tc_ok, hsl, Except.map, Option.bind_some, Option.elim_some]
  refine Runs.step (spec_mono (Sr.steer_all_spec c bound.mu _ _ a (by simpa using hd.2.2.2.1) hd.1 cl ((congrArg _ (deref_val cells)).trans h7) o1 o2) fun picks pk => ?_)
  refine Runs.step (spec_mono (draws_spec c q.pid b 7#u8 fresh) fun d hd1 => ?_)
  rw [hq, show byte 7#u8 = 7 from rfl] at hd1
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  have na := h.2.1.2
  have mx := hw.max
  refine Runs.step ?_
  step as ⟨i2, hi2⟩
  refine Runs.bind (Sr.score_loop c q.blocks b _ (lq ▸ hb) early drawn bound.ct bound.mu t part h4 hp4 y.pid tr a hd na sl hsl cl picks pk
    _ d hd1 ⟨alloc.vec.Vec.with_capacity I64 p.layout.attempts⟩ (alloc.vec.Vec.with_capacity U8 i2) rfl rfl []) ?_
  rintro ⟨r8, v2⟩ (e9 | z) - h9
  · cases h9; exact Runs.ok rfl
  obtain ⟨out, x', rfl, h2, a1, a2, a3, a4, a5, a6⟩ := h9
  refine Runs.ok ⟨out, _, v2, rfl, a5, h2, he, hd, rfl, ⟨by simp [a1], by simp [a2], by simp [a3], a4, by simp [a1], fun k c' n hk => ?_⟩,
    fun k u w hk hw => ?_⟩ <;> rw [List.getElem?_map, Option.map_eq_some_iff] at hk <;> obtain ⟨⟨_, o⟩, hk, rfl⟩ := hk
  swap
  · exact (a6 k u.1 u.2 o hk).2.2.2.2 w hw
  obtain ⟨b1, b2, b3, b4, -⟩ := a6 k c' n o hk
  refine ⟨b1, b2, b3, fun s' hs' => ?_⟩
  obtain rfl : sl = s' := Option.some.inj (hsl.symm.trans hs')
  rw [← b4, List.getElem!_eq_getElem?_getD, List.getElem?_map, hk]; rfl

end Refine.Pingo
