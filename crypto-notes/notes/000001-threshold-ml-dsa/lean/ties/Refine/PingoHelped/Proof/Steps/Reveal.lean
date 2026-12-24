import Refine.Pingo.Proof.Steps.Reveal
import Refine.Pingo.Proof.Rules
import Refine.PingoHelped.Proof.Steps.Frame
/-! # Reveal -/
noncomputable section
namespace Refine.PingoHelped
open Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
variable {Γ : Family} [glaze_helped.Ext] {key : glaze_helped.key.Key} {K : Signer Γ} {O : Outside} {live}

/-- The frame of a step whose refusal on a used block may be of any kind. -/
theorem block_frame' (c : Ctx key K O live) {p : glaze_helped.session.Pool} {pool ready x tr m} (hk : p.key.val = key) (hl : IsLayout K p.layout)
    (hs : StageIs K O live (.Ready pool ready) (.ready x tr m)) (req : Slice U8) (f : Pool → Bytes → List Roots → ℕ → Block → P (Bytes × Block))
    (k : core.result.Result (Usize × glaze_helped.session.Block) Abort × glaze_helped.session.Rooted × wire.Reader → Result (core.result.Result (alloc.vec.Vec U8) Abort × glaze_helped.session.Pool))
    (err : ∀ e q r, k (.Err e, q, r) = ok (.Err e, { p with stage := .Ready q ready }))
    (used : ∀ b s v, (f x tr m b .used s).run ≠ some (.ok v))
    (go : ∀ (b : Usize) u q r s, b.val < K.blocks → Left r s → BlockIs K O x.pid tr b.val u x.blocks[b.val]! → bytes q.pid.val = x.pid →
      q.blocks.length = K.blocks → Runs (k (.Ok (b, u), q, r)) (f x tr m b.val x.blocks[b.val]! s).run (Left' K O p q ready x tr b.val)) :
    Runs (wire.Reader.new req >>= fun r => glaze_helped.session.take pool r >>= k) (blocking f (bytes req.val) (.ready x tr m))
      (Gave (Stands K O live key)) := by
  obtain ⟨hr, ht, hm⟩ := hs
  have nb : x.blocks.length = K.blocks := hr.2.2.2.2.2.1
  refine Runs.step (spec_mono (reader_new_spec req) fun r ⟨_, h0⟩ => Runs.step (spec_mono (take_block c hr h0) ?_))
  rintro ⟨y, q, r'⟩ ⟨-, h⟩
  simp only [Refine.Pingo.blocking, nb]
  split_ifs at h ⊢ with h1 h2
  · obtain ⟨rfl, rfl⟩ := h
    rw [err]; exact Runs.ok ⟨rfl, hk, hl, hr, ht, hm⟩
  · obtain ⟨rfl, rfl⟩ := h
    rw [err]; exact Runs.ok ⟨rfl, hk, hl, hr, ht, hm⟩
  obtain ⟨b, u, rfl, hb, l, hu, hq, e1, -, e3, ha⟩ := h
  rw [← hb] at h2 ⊢
  have lst : ∀ w y, Listing K { q with blocks := w } { x with blocks := y } ready.roots m := fun w y =>
    ⟨hm.1, hm.2.1, fun a => ⟨by have := (hm.2.2 a).1; unfold KappaIs at this ⊢; dsimp only; rw [e3]; exact this, (hm.2.2 a).2⟩⟩
  have run := go b u q r' _ (by omega) l hu (e1 ▸ hr.1) hq.2.2.2.2.1
  rcases hy : (f x tr m b.val x.blocks[b.val]! ((bytes req.val).drop 2)).run with _ | (e | v) <;> rw [hy] at run
  · exact run
  · exact spec_mono run fun a e => by cases e; exact ⟨rfl, hk, hl, hq, ht, lst q.blocks _⟩
  · refine spec_mono run ?_
    rintro _ ⟨out, u', w, rfl, e, hw, hu'⟩
    exact ⟨e, hk, hl, hq.put (by omega) u' _ hu' (.inr (ha fun hx => used _ _ _ (hx ▸ hy))) w hw, ht, lst w _⟩

omit [glaze_helped.Ext] in
theorem low_bit (x y z : U64) (i : ℕ) (hy : y.val = x.val >>> i) (hz : z.val = (y &&& 1#u64).val) : z = 1#u64 ↔ x.val.testBit i = true := by
  rw [UScalar.eq_equiv, hz, UScalar.val_and, hy, Nat.testBit, Nat.and_comm]
  have : (1#u64).val = 1 := rfl
  rw [this, Nat.one_and_eq_mod_two]
  have := Nat.mod_two_eq_zero_or_one (x.val >>> i)
  simp only [bne_iff_ne]; omega
theorem Ctx.signers_word (c : Ctx key K O live) : glaze_helped.names.all key.set.deref ⦃ w => ∀ i, w.val.testBit i ↔ i ∈ K.signers ⦄ := by
  have e : nats key.set.val = K.signers := c.isKey.set.1
  refine spec_mono (all_spec _ fun x hx => ?_) fun w h i => by rw [h, deref_val, e]
  have : x.val ∈ K.signers := e ▸ List.mem_map_of_mem (deref_val key.set ▸ hx)
  obtain ⟨p, hp⟩ := (mem_signers _).1 this
  have := c.party_lt p; omega

omit [glaze_helped.Ext] in
theorem first_need {β δ : Type} (x : P β) (t : β → Prop) (e) (g : β → P δ) : (x >>= fun v => need (t v) e >>= fun _ => g v) =
    (x >>= fun v => need (t v) e >>= fun _ => pure v) >>= g := by simp only [bind_assoc, pure_bind]
theorem approvers_reads (c : Ctx key K O live) (inside : Bool) {r s} (h : Left r s) : Reading (fun a b => a.val = b)
    (glaze_helped.session.approvers key inside r) r
    (do let V ← number <$> take 8; need (K.Admits V ∧ V.testBit (K.party K.j) = inside) .Refused; pure V) s := by
  unfold glaze_helped.session.approvers Reading
  rw [run_bind]
  refine (read_group_reads h).bind (fun u r' v s' b1 b2 b3 _ => ?_) fun e r' b1 => ?_
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]
    exact Runs.ok ⟨b1, rfl⟩
  subst b2
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_bind, run_need, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
  have := c.party_lt K.j
  refine Runs.step ?_; step with (Ctx.party_spec c) as ⟨i, hi⟩
  refine Runs.step ?_; step as ⟨i1, h1⟩
  refine Runs.step ?_; step as ⟨i2, h2⟩
  have bit := low_bit u i1 i2 _ h1 h2
  rw [hi] at bit
  refine Runs.step ?_; step with (Ctx.signers_word c) as ⟨w, hw⟩
  refine Runs.step ?_; step with approving_spec c.group u w hw as ⟨b, hb⟩
  by_cases k : K.Admits u.val
  · rw [if_pos (hb.2 k)]
    by_cases k2 : u.val.testBit (K.party K.j) = inside
    · rw [if_pos (by rw [bit, k2]), if_pos ⟨k, k2⟩]; exact Runs.ok (y := Except.ok _) ⟨b1, rfl, b3⟩
    · rw [if_neg (by rw [bit]; intro e; exact k2 (Bool.eq_iff_iff.2 (iff_of_eq e))), if_neg fun h => k2 h.2]
      exact Runs.ok (y := Except.error _) ⟨b1, rfl⟩
  · rw [if_neg fun h => k (hb.1 h), if_neg fun h => k h.1]; exact Runs.ok (y := Except.error _) ⟨b1, rfl⟩

omit [glaze_helped.Ext] in
theorem message_reads (approves : Bool) (formed : Option Digest) {r s} (h : Left r s) : Reading (fun a b => bytes a.val = b)
    (glaze_helped.session.message approves formed r) r (Signer.message approves (formed.map (bytes ·.val))) s := by
  unfold glaze_helped.session.message Signer.message Reading
  cases approves
  · simp only [Bool.false_eq_true, if_false, run_bind]
    refine (array_reads h 64#usize).bind (fun u r' v s' b1 b2 b3 _ => ?_) fun e r' b1 => ?_
    swap
    · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]
      exact Runs.ok ⟨b1, rfl⟩
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_done]
    refine Runs.step ?_; step with done_spec b3 as ⟨d, hd⟩
    subst hd
    split
    · simp only [branch_ok, bind_tc_ok]; exact Runs.ok (y := Except.ok _) ⟨b1, b2, b3⟩
    · simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok (y := Except.error _) ⟨b1, rfl⟩
  · simp only [if_true, run_bind, run_orElse]
    cases formed
    · simp only [core.option.Option.ok_or, bind_tc_ok, branch_err, residual_err]
      exact Runs.ok (y := Except.error _) ⟨rfl, rfl⟩
    simp only [core.option.Option.ok_or, bind_tc_ok, branch_ok, Option.map_some, Option.elim, Option.bind_eq_bind, Option.bind_some, run_done]
    refine Runs.step ?_; step with done_spec h as ⟨d, hd⟩
    subst hd
    split
    · simp only [branch_ok, bind_tc_ok]; exact Runs.ok (y := Except.ok _) ⟨rfl, rfl, h⟩
    · simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok (y := Except.error _) ⟨rfl, rfl⟩

theorem gates_spec (c : Ctx key K O live) (b : ℕ) (n : Usize) (r) (ct : Digest) (actives : alloc.vec.Vec Usize) (out) (hn : n.val = Γ.row.f + 1)
    (ha : nats actives.val = List.ofFn fun a => (K.seat b a).val) (ho : out.val = []) :
    glaze_helped.session.Pool.reveal_loop ⟨0#usize, n⟩ key.group key.set key.active key.order key.place key.seeds key.pairs key.links key.turns
      r ct actives out ⦃ r => bytes r.val =
      ((List.finRange _).filter fun a => Keeps a).flatMap fun a => K.gate (K.seat b a) (bytes ct.val) K.j (K.seat b a) ⦄ := by
  have f := c.facts
  have big := @usize_big
  let g (i : ℕ) : Bytes := if h : i < Γ.row.active then K.gate (K.seat b ⟨i, h⟩) (bytes ct.val) K.j (K.seat b ⟨i, h⟩) else []
  rw [show (fun a : Slot Γ => decide (Keeps a)) = fun a => decide (a.val < Γ.row.f + 1) from funext fun a => decide_eq_decide.2 Nat.lt_succ_iff.symm,
    fin_prefix _ f.1 _ g fun i => by simp [g]]
  obtain ⟨la, ga⟩ := get_of_map ha
  unfold glaze_helped.session.Pool.reveal_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec U8) => bytes v.val = (List.range k).flatMap g ∧ v.val.length = 32 * k) _ _ _ _ (by simp)
    ⟨by simp [ho], by simp [ho]⟩ ?_ ?_
  · rintro i it it' v hi e ⟨h1, h2⟩
    simp only [glaze_helped.session.Pool.reveal_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    have hi' : i.val < Γ.row.active := by omega
    step as ⟨u, hu⟩
    step with (Ctx.party_spec c) as ⟨party, hp⟩
    step as ⟨u', hu'⟩
    have eu : u.val = (K.seat b ⟨i.val, hi'⟩).val := hu ▸ ga ⟨i.val, hi'⟩ (by omega)
    step with c.set_spec _ u' (hu' ▸ hu ▸ eu) as ⟨w, hw⟩
    step with gate_spec c _ K.j _ u party w ct eu hp hw as ⟨y, hy⟩
    step as ⟨t, ht⟩
    step as ⟨v1, hv⟩
    exact ⟨_, rfl, by simp [hv, h1, ht, hy, List.range_succ, g, hi'], by simp [hv, h2, ht]; omega⟩
  · rintro it it' v e ⟨h1, -⟩
    simp only [glaze_helped.session.Pool.reveal_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, hn ▸ h1⟩

theorem opener_spec (c : Ctx key K O live) (i : Party Γ) (j : Usize) (hj : j.val = i) (bound : glaze_helped.session.Bound) :
    glaze_helped.session.opener key j bound ⦃ z => bytes z.val.val = K.opener (bytes bound.ct.val) (bytes bound.mu.val) i ⦄ := by
  unfold glaze_helped.session.opener Signer.opener
  step with place_spec (K := K) key.order.deref (by rw [deref_val]; exact c.isKey.set.2.2.1) i j hj as ⟨o, ho⟩
  rcases e : (List.finRange _).find? fun p => K.S p = i with _ | p <;> rw [e] at ho
  · obtain rfl : o = none := by simpa using ho
    obtain ⟨l, g⟩ := get_of_map c.isKey.pairs.2
    have := i.2
    simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, bind_assoc]
    step as ⟨a, ha⟩
    step with (Ctx.party_spec c) as ⟨me, hm⟩
    step with approval_spec c.words as ⟨y, hy⟩
    step as ⟨z, hz⟩
    rw [hz, hy, hm, hj, c.isKey.group.names.1, ha, ← g i (by omega)]; simp [hj]
  · obtain ⟨x, rfl, hx⟩ := Option.map_eq_some_iff.1 ho
    have ep : K.S p = i := by simpa using List.find?_some e
    simp only [bind_assoc]
    step with (Ctx.party_spec c) as ⟨me, hm⟩
    step with gate_spec c p p K.j x j me bound.ct hx (by rw [hj, ← ep]; rfl) hm as ⟨y, hy⟩
    step as ⟨z, hz⟩
    rw [hz, hy]

theorem covers_spec (c : Ctx key K O live) (b V : ℕ) (slot : Usize) (waiting : U64) (x : glaze_helped.session.Bound) (sd) (a : Slot Γ) (hs : slot.val = a)
    (hw : ∀ i : Party Γ, waiting.val.testBit i ↔ K.Waits b V i) : let ρ := key.group.val.d.row
    glaze_helped.session.covered_loop ⟨0#usize, ρ.n⟩ key.group key.set key.active key.order key.place key.seeds key.pairs key.links key.turns
      x.ct x.mu x.cms x.padded ρ.f slot waiting sd ⦃ r => bytes r.val = ((List.finRange _).filter fun i => Keeps a ∧ K.Waits b V i).foldl
        (fun sd i => covered (bytes x.ct.val) i.val (K.party K.j) (K.opener (bytes x.ct.val) (bytes x.mu.val) i) sd) (bytes sd.val) ⦄ := by
  intro ρ
  have keep : Keeps a ↔ slot.val ≤ ρ.f.val := by rw [hs, c.row.1.f]; rfl
  let g (y : Bytes) (i : Party Γ) := if Keeps a ∧ K.Waits b V i then
    covered (bytes x.ct.val) i.val (K.party K.j) (K.opener (bytes x.ct.val) (bytes x.mu.val) i) y else y
  have N := c.row.1.N
  have f := c.facts
  rw [List.foldl_filter]
  unfold glaze_helped.session.covered_loop
  refine index_loop _ (fun k (v : Std.Array U8 48#usize) => bytes v.val = ((List.finRange _).take k).foldl g (bytes sd.val)) _ _ _ _ (by simp) rfl ?_ ?_
  · rintro i it it' v hi e h1
    have hi : i.val < Γ.row.N := N ▸ hi
    have nx : ((List.finRange _).take (i.val + 1)).foldl g (bytes sd.val) = g (bytes v.val) ⟨i.val, hi⟩ := by
      rw [List.take_succ_eq_append_getElem (by simpa using hi), List.foldl_append, ← h1]; simp
    simp only [glaze_helped.session.covered_loop.body, e, bind_tc_ok, uncurry_apply_pair, nx]
    split
    · step as ⟨i2, h2⟩
      step as ⟨i3, h3⟩
      have bit := (low_bit waiting i2 i3 _ h2 h3).trans (hw ⟨i.val, hi⟩)
      split
      · rename_i k
        step with (Ctx.party_spec c) as ⟨me, hm⟩
        step with opener_spec c ⟨i.val, hi⟩ i rfl x as ⟨z, hz⟩
        step as ⟨y, hy⟩
        rw [Nm.full_index, bind_tc_ok]
        step with cover_spec c.laws x.ct i me y.to_slice v (by simp) as ⟨v1, hv⟩
        exact ⟨_, rfl, by simp only [g]; rw [if_pos ⟨keep.2 (by scalar_tac), bit.1 k⟩, hv, hm, to_slice_val, hy, hz]⟩
      · rename_i k
        exact (spec_ok _).2 ⟨_, rfl, by simp only [g]; rw [if_neg fun h => k (bit.2 h.2)]⟩
    · exact (spec_ok _).2 ⟨_, rfl, by simp only [g]; rw [if_neg fun h => by have := keep.1 h.1; scalar_tac]⟩
  · rintro it it' v e h1
    simp only [glaze_helped.session.covered_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [h1, List.take_of_length_le (by simp; exact N.ge)]
    congr 1; funext y p; simp only [g, decide_eq_true_eq]

theorem covered_spec (c : Ctx key K O live) (b : Usize) (V : U64) (drawn : glaze_helped.session.Drawn) (x : glaze_helped.session.Bound) (a : Slot Γ)
    (ha : K.slot b.val = some a) (hl : x.cms.val.length = 64 * Γ.row.active) : glaze_helped.session.covered key b V drawn x ⦃ r =>
      Res (fun u v => bytes u.val = v) r (if ((bytes x.cms.val).drop (64 * a)).take 64 = bytes drawn.cm.val then
        .ok (((List.finRange _).filter fun i => Keeps a ∧ K.Waits b.val V.val i).foldl (fun sd i =>
          covered (bytes x.ct.val) i.val (K.party K.j) (K.opener (bytes x.ct.val) (bytes x.mu.val) i) sd) (bytes drawn.sd.val.val))
        else .error .Refused) ⦄ := by
  have f := c.facts
  have m64 := c.words.max
  have := a.2
  unfold glaze_helped.session.covered
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with c.own_slot b as ⟨o1, ho⟩
  rw [ha] at ho
  obtain ⟨slot, rfl, hslot⟩ := Option.map_eq_some_iff.1 ho
  simp only [core.option.Option.ok_or, bind_tc_ok, branch_ok]
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  step as ⟨i6, h6⟩
  step as ⟨t, ht1, ht2⟩
  have et : bytes t.val = ((bytes x.cms.val).drop (64 * a.val)).take 64 := by
    rw [ht1, ← bytes_drop, ← bytes_take, List.slice, h6, h5, h4, hslot]; simp
  rw [Nm.full_index, bind_tc_ok, ne_of_eq _ (slice_eq _ _), bind_tc_ok, ← et]
  by_cases ne : t.val = drawn.cm.val
  swap
  · rw [if_pos (by simp [ne]), if_neg (by simpa using ne)]; exact (spec_ok _).2 rfl
  rw [if_neg (by simp [ne]), if_pos (by simpa using ne)]
  step with (Ctx.signers_word c) as ⟨w, hw⟩
  step as ⟨others, hothers⟩
  step with c.actives_spec b as ⟨v, hv⟩
  obtain ⟨la, ga⟩ := get_of_map hv
  obtain ⟨lo, go⟩ := c.set
  have mem (y : Usize) (hy : y ∈ v.val) : ∃ s, y.val = (K.seat b.val s).val := by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
    exact ⟨⟨k, la ▸ hk⟩, ga ⟨k, la ▸ hk⟩ hk⟩
  step with group_spec key.order.deref v.deref (fun y hy => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (deref_val key.order ▸ hy)
      exact (go ⟨k, lo ▸ hk⟩ hk).trans_lt ((c.party_lt _).trans (by norm_num)))
    (fun y hy => by
      obtain ⟨s, e⟩ := mem y (deref_val v ▸ hy)
      have := (K.seat b.val s).2
      simp only [Slice.length, deref_val]; omega) as ⟨act, hact⟩
  step as ⟨i7, h7⟩
  step as ⟨waiting, hwait⟩
  have waits (i : Party Γ) : waiting.val.testBit i ↔ K.Waits b.val V.val i := by
    have lt : i.val < 64 := by have := i.2; omega
    have n7 : i7.val.testBit i = !act.val.testBit i := by
      rw [h7]
      show (~~~act.bv).getLsbD i = !act.bv.getLsbD i
      simp [lt]
    rw [hwait, UScalar.val_and, Nat.testBit_and, n7, hothers, UScalar.val_or, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true, hw,
      Bool.not_eq_true', ← Bool.not_eq_true, hact, Signer.Waits]
    refine and_congr_right fun _ => not_congr ⟨?_, ?_⟩
    · rintro ⟨y, hy, e⟩
      obtain ⟨s, es⟩ := mem y (deref_val v ▸ hy)
      have := (K.seat b.val s).2
      refine ⟨s, Fin.ext ?_⟩
      rw [← e, deref_val, es, getElem!_pos _ _ (by omega), go _ (by omega)]; rfl
    · rintro ⟨s, rfl⟩
      have := (K.seat b.val s).2
      have ls : s.val < v.val.length := by have := s.2; omega
      refine ⟨v.val[s.val], by rw [deref_val]; exact List.getElem_mem _, ?_⟩
      rw [ga s, deref_val, getElem!_pos _ _ (by omega), go _ (by omega)]; rfl
  step as ⟨sd0, hsd⟩
  step with covers_spec c b.val V.val slot waiting x sd0 a hslot waits as ⟨out, hout⟩
  step as ⟨s2, hs2⟩
  simp only [to_vec_eq, bind_tc_ok, spec_ok]
  show bytes _ = _
  simp only [vec_mk_val, hs2, to_slice_val]
  rw [hout, hsd]

variable (c : Ctx key K O live) {p s} (h : Stands K O live key p s)
include c h

theorem reveal_step (x : Slice U8) (approves : Bool) (formed : Option Digest) : Runs (glaze_helped.session.Pool.reveal p x approves formed)
    (blocking (fun y tr _ b => K.reveal y tr b approves (formed.map (bytes ·.val))) (bytes x.val) s) (Gave (Stands K O live key)) := by
  unfold glaze_helped.session.Pool.reveal
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  split <;> try exact unready h (by simp [*]) _ _
  rename_i pool ready hp
  obtain ⟨hk, hl, hs⟩ := h
  rw [hp] at hs
  cases s <;> try exact hs.elim
  rename_i y tr m
  have htr : bytes ready.tr.val = tr := hs.2.1
  refine block_frame' c hk hl hs x _ _ (fun e q r => by simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]) ?_ ?_
  · exact fun b s v e => (Yields.bind (Q := fun _ => False) fun _ => .bind fun _ => .bind fun _ => .throw) s v e
  intro b u q r s hb l hu hq nq
  have f := c.facts
  have m64 := c.words.max
  have nq' : q.blocks.val.length = K.blocks := nq
  have := c.size
  have act := c.row.1.active
  subst hk
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, Signer.reveal]
  rw [first_need, run_bind]
  refine (approvers_reads c approves l).bind (fun V r3 v s3 _ eV l3 _ => ?_) fun e r' _ => ?_
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  subst eV
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_bind]
  refine Runs.step ?_; step as ⟨i1, h1⟩
  rw [show 64 * Γ.row.active = i1.val by omega]
  refine (take_reads l3 i1).bind (fun cms r5 v s5 _ ⟨ec, lc⟩ l5 _ => ?_) fun e r' _ => ?_
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  subst ec
  have sc : Short cms := by simp at lc; simp [lc]; omega
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  generalize y.blocks[b.val]! = z at hu
  cases u <;> cases z <;> (try exact hu.elim) <;> (try exact Runs.ok rfl)
  · simp only [run_bind]
    refine (array_reads l5 64#usize).bind (fun sum r7 v s7 _ es l7 _ => ?_) fun e r' _ => ?_
    swap
    · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
    subst es
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine (message_reads approves formed l7).bind (fun mu r9 v s9 _ em _ _ => ?_) fun e r' _ => ?_
    swap
    · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
    subst em
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine Runs.some ?_
    step with own_content_spec c.words ready.tr mu sum b V cms sc as ⟨ct, hct⟩
    step with c.actives_spec b as ⟨actives, ha⟩
    have := c.row.1.f
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step with gates_spec c b.val i2 r9 ct actives (alloc.vec.Vec.with_capacity U8 i3) (by omega) ha rfl as ⟨out, hout⟩
    step as ⟨old, back, _, hback⟩
    exact ⟨_, .Gated ct, _, rfl, by rw [hout, hct, htr], by simp [hback], Or.resolve_right hu id, by rw [hct, htr]⟩
  · rename_i early drawn leaves a sd cm
    obtain ⟨u1, u2, u3, u4⟩ := hu
    simp only [run_bind]
    refine Runs.step ?_; step with Nm.cell_bytes_val as ⟨i2, h2⟩
    have := hl.2
    refine Runs.step ?_; step as ⟨i3, h3⟩
    rw [show K.size * 1920 = i3.val by rw [h3, h2, this]]
    refine (take_reads l5 i3).bind (fun padded r7 v s7 _ ⟨es, lp⟩ l7 _ => ?_) fun e r' _ => ?_
    swap
    · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
    subst es
    have sp : Short padded := by
      have : padded.val.length = i3.val := by simpa using lp
      rw [h2] at h3
      show padded.val.length < _
      omega
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine (message_reads approves formed l7).bind (fun mu r9 v s9 _ em _ _ => ?_) fun e r' _ => ?_
    swap
    · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
    subst em
    obtain ⟨a0, e0⟩ := Option.isSome_iff_exists.1 ((c.slot_some b.val).2 u1.1)
    have lc' : cms.val.length = 64 * Γ.row.active := by simp at lc; omega
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_orElse, e0, Option.elim, Option.bind_eq_bind, Option.bind_some, run_need]
    refine Runs.step ?_; step with sum_spec c.laws q.pid b padded sp as ⟨g, hg⟩
    refine Runs.step ?_; step with own_content_spec c.words ready.tr mu g b V cms sc as ⟨ct, hct⟩
    simp only [to_vec_eq, bind_tc_ok]
    refine Runs.step ?_; step with covered_spec c b V drawn ⟨ct, mu, ⟨cms⟩, ⟨padded⟩⟩ a0 e0 lc' as ⟨o, ho⟩
    have ect := hct
    rw [htr, hg, hq] at ect
    simp only [vec_mk_val, u3, u4, ect] at ho
    split_ifs at ho ⊢ <;> rcases o with out | e <;> try exact ho.elim
    · simp only [branch_ok, bind_tc_ok]
      refine Runs.some ?_
      step as ⟨old, back, _, hback⟩
      exact ⟨_, .Bound early drawn ⟨ct, mu, ⟨cms⟩, ⟨padded⟩⟩, _, rfl, ho, by simp [hback], u1, u2, ect, rfl, rfl, rfl, by simpa using lc',
        by rw [lp, h3, h2, hl.2]⟩
    · cases ho
      simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl

end Refine.PingoHelped
