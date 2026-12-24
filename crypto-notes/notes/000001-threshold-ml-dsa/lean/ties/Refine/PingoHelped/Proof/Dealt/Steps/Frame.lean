import Refine.PingoHelped.Proof.Dealt.Steps.Base
/-! # The frame of a step of a block on dealt masks -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open dealt
open dealt.engine (Engine)
open pingo (wire.Reader)

variable {S : Signer} {O : Outside} {live : Engine → ℕ × ℕ → Prop} {tr : Bytes}

abbrev ReadyIs (S : Signer) (O : Outside) (tr : Bytes) (r : dealt.session.Rooted) (x : Pool) : Prop := PoolIs S O tr 25 (64 * S.blocks) r x
/-- The drafts that were formed ahead for block b. -/
def AheadIs (S : Signer) (O : Outside) (r : dealt.session.Rooted) (x : Pool) (b : ℕ) : Prop := ∀ v ∈ r.ahead.val[b]?, if x.ahead[b]! then
  List.Forall₂ (fun d q => ∃ y ∈ O.drafts (S.blockDeal x.pid b q), IsDrafts S.j d y) v.val S.others else v.val = []
/-- The pool with block b used up. -/
abbrev Pool.spent (x : Pool) (b : ℕ) : Pool := { x with blocks := x.blocks.set b .used }

theorem BlockIs.used {pid b y} (h : BlockIs S O pid tr b .Used y) : y = .used := by cases y <;> first | rfl | exact h.elim
theorem set_self {l : List Block} {b : ℕ} (h : b < l.length) (y) : (l.set b y)[b]! = y := by rw [getElem!_pos _ _ (by simpa)]; simp
theorem set_other {l : List Block} {b i : ℕ} (h : b ≠ i) (y) : (l.set b y)[i]! = l[i]! := by simp [List.getElem?_set_ne h]
/-- A block of a pool takes a new state. -/
theorem PoolIs.put {n len r} {x : Pool} {b : ℕ} (hp : PoolIs S O tr n len r (x.spent b)) (hb : b < S.blocks) (u y)
    (hu : BlockIs S O x.pid tr b u y) (ha : y = .used ∨ AheadIs S O r x b) (v) (hv : v.val = r.blocks.val.set b u) :
    PoolIs S O tr n len { r with blocks := v } { x with blocks := x.blocks.set b y } := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13⟩ := hp
  have p9' : r.blocks.val.length = S.blocks := p9
  have p10' : x.blocks.length = S.blocks := by simpa using p10
  refine ⟨p1, p2, p3, p4, p5, p6, p7, p8, by simp [hv, p9'], by simpa using p10', p11, p12, fun i hi => ?_⟩
  dsimp only
  rw [hv]
  by_cases ei : b = i
  · subst ei
    rw [set_self (by omega)]
    refine ⟨fun w hw => ?_, ha⟩
    obtain rfl : u = w := by simpa [List.getElem?_set_self (show b < r.blocks.val.length by omega)] using hw
    exact hu
  · have := p13 i hi
    dsimp only at this
    rw [set_other ei] at this ⊢
    rwa [List.getElem?_set_ne ei]
/-- The drafts of a block that is used up may change. -/
theorem PoolIs.clear {n len r} {x : Pool} {b : ℕ} (hp : PoolIs S O tr n len r x) (hb : x.blocks[b]! = .used) (w v)
    (hv : v.val = r.ahead.val.set b w) : PoolIs S O tr n len { r with ahead := v } x := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13⟩ := hp
  have p11' : r.ahead.val.length = S.blocks := p11
  refine ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, by simp [hv, p11'], p12, fun i hi => ⟨(p13 i hi).1, ?_⟩⟩
  by_cases ei : b = i
  · exact .inl (ei ▸ hb)
  · dsimp only; rw [hv, List.getElem?_set_ne ei]; exact (p13 i hi).2

variable {r : wire.Reader} {s : Bytes}
/-- take reads the number of a block and leaves it used up. -/
theorem take_block {n len p x} (hp : PoolIs S O tr n len p x) (h : Left r s) : dealt.session.block.take p r ⦃ y p' r' => r'.b = r.b ∧
    if s.length < 2 then y = .Err .Malformed ∧ p' = p else if S.blocks ≤ number (s.take 2) then y = .Err .Refused ∧ p' = p else
      ∃ b u, y = .Ok (b, u) ∧ b.val = number (s.take 2) ∧ Left r' (s.drop 2) ∧ BlockIs S O x.pid tr b.val u x.blocks[b.val]! ∧
        PoolIs S O tr n len p' (x.spent b.val) ∧ (x.blocks[b.val]! ≠ .used → AheadIs S O p' x b.val) ⦄ := by
  unfold dealt.session.block.take
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13⟩ := hp
  step with number_spec' h as ⟨y, r1, hy⟩
  obtain ⟨hb, ⟨b, _, l2, ⟨⟩, rfl, eb, l⟩ | ⟨-, e, -⟩ | ⟨l2, rfl, rfl⟩⟩ := hy.cases
  · simp only [branch_ok, bind_tc_ok]
    have p9' : p.blocks.val.length = S.blocks := p9
    have p11' : p.ahead.val.length = S.blocks := p11
    split
    · refine (spec_ok _).2 ⟨hb, ?_⟩
      rw [if_neg (by omega), if_pos (by scalar_tac)]; exact ⟨rfl, rfl⟩
    have lt : b.val < S.blocks := by scalar_tac
    unfold dealt.session.block.take_loop
    refine spec_bind (index_loop _ (fun _ (v : alloc.vec.Vec (alloc.vec.Vec deal.Drafts)) => v.val.length = S.blocks ∧
        ∀ i : ℕ, v.val[i]? = p.ahead.val[i]? ∨ p.blocks.val[i]? = some dealt.session.block.Block.Used)
      (fun z : alloc.vec.Vec (alloc.vec.Vec deal.Drafts) × Slice U8 × Usize => z.2 = (r1.b, r1.at) ∧ z.1.val.length = S.blocks ∧
        ∀ i : ℕ, z.1.val[i]? = p.ahead.val[i]? ∨ p.blocks.val[i]? = some dealt.session.block.Block.Used)
      _ _ _ (by simp) ⟨p11', fun _ => .inl rfl⟩ ?_ ?_) ?_
    · intro i it it' v hi e ⟨v1, v2⟩
      have hi : i.val < S.blocks := by simpa [p9'] using hi
      simp only [dealt.session.block.take_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      step as ⟨u, hu⟩
      cases u <;> try exact (spec_ok _).2 ⟨_, rfl, v1, v2⟩
      step as ⟨w, back, hw, hback⟩
      simp only [alloc.vec.Vec.clear, bind_tc_ok, spec_ok]
      refine ⟨_, rfl, by simp [hback, v1], fun j => ?_⟩
      by_cases ej : i.val = j
      · exact .inr (by rw [← ej, hu, List.getElem?_eq_getElem])
      · rw [hback]; simpa [List.getElem?_set_ne ej] using v2 j
    · intro it it' v e hv
      simp only [dealt.session.block.take_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, rfl, hv⟩
    rintro ⟨v, _, _⟩ ⟨⟨⟩, v1, v2⟩
    simp only [uncurry_apply_pair]
    step as ⟨u, back, hu, hback⟩
    refine ⟨hb, ?_⟩
    rw [if_neg (by omega), if_neg (by omega)]
    have keep (i : ℕ) (hi : i < S.blocks) : x.blocks[i]! = .used ∨ ∀ w ∈ v.val[i]?, if x.ahead[i]! then
        List.Forall₂ (fun d q => ∃ y ∈ O.drafts (S.blockDeal x.pid i q), IsDrafts S.j d y) w.val S.others else w.val = [] := by
      rcases v2 i with e | e
      · rw [e]; exact (p13 i hi).2
      · exact .inl ((p13 i hi).1 _ e).used
    refine ⟨b, u, rfl, eb, l, (p13 _ lt).1 u (by rw [hu]; exact List.getElem?_eq_getElem _),
      ⟨p1, p2, p3, p4, p5, p6, p7, p8, by simp [hback, p9'], by simpa using p10, v1, p12, fun i hi => ?_⟩, fun ne => (keep _ lt).resolve_left ne⟩
    dsimp only
    rw [hback]
    by_cases ei : b.val = i
    · subst ei
      rw [set_self (by omega)]
      refine ⟨fun w hw => ?_, .inl rfl⟩
      obtain rfl : .Used = w := by simpa [List.getElem?_set_self (show b.val < p.blocks.val.length by omega)] using hw
      trivial
    · rw [set_other ei]
      exact ⟨fun w hw => (p13 i hi).1 w (by simpa [List.getElem?_set_ne ei] using hw), keep i hi⟩
  · cases e
  · simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
    exact ⟨rfl, by rw [if_pos l2]; exact ⟨rfl, rfl⟩⟩

/-- What a step of block b leaves: its reply with the next pool, or its refusal with the block used up. -/
def Leaves (S : Signer) (O : Outside) (p : dealt.session.Pool) (ready : dealt.session.Ready) (x : Pool) (tr : Bytes) (b : ℕ)
    (r : core.result.Result (alloc.vec.Vec U8) Abort × dealt.session.Pool) : Except Abort ((Bytes × Block) × Bytes) → Prop
  | .ok v => ∃ out q, r = (.Ok out, { p with stage := .Ready q ready }) ∧ bytes out.val = v.1.1 ∧
      let x' := { x with blocks := x.blocks.set b v.1.2 }; ReadyIs S O tr q (if v.1.2 = .used then S.forget x' b else x')
  | .error e => ∃ q, r = (.Err e, { p with stage := .Ready q ready }) ∧ ReadyIs S O tr q (x.spent b)
theorem Leaves.err {p ready x b q e} (h : ReadyIs S O tr q (x.spent b)) :
    Leaves S O p ready x tr b (.Err e, { p with stage := .Ready q ready }) (.error e) := ⟨q, rfl, h⟩
/-- A reply that leaves the block in a state other than used. -/
theorem Leaves.put {p ready x b q out u y w rest m} (h : ReadyIs S O tr q (Pool.spent x b)) (hb : b < S.blocks) (hy : y ≠ .used)
    (hu : BlockIs S O x.pid tr b u y) (ha : AheadIs S O q x b) (hw : w.val = q.blocks.val.set b u) (ho : bytes out.val = m) :
    Leaves S O p ready x tr b (.Ok out, { p with stage := .Ready { q with blocks := w } ready }) (.ok ((m, y), rest)) :=
  ⟨out, _, rfl, ho, by dsimp only; rw [if_neg hy]; exact h.put hb u y hu (.inr ha) w hw⟩

theorem block_frame {key} {p : dealt.session.Pool} {pool ready x linked v} (hk : p.key.val = key) (hl : IsLayout p.layout S.toGroup)
    (hs : StageIs S O live (.Ready pool ready) (.ready x tr linked v)) (req : Slice U8)
    (f : Pool → Bytes → Bytes → K × L → ℕ → Block → P (Bytes × Block))
    (k : core.result.Result (Usize × dealt.session.block.Block) Abort × dealt.session.Rooted × wire.Reader →
      Result (core.result.Result (alloc.vec.Vec U8) Abort × dealt.session.Pool))
    (err : ∀ e q r, k (.Err e, q, r) = ok (.Err e, { p with stage := .Ready q ready }))
    (go : ∀ (b : Usize) u q r, b.val < S.blocks → r.b = req → 2 ≤ req.length → b.val = number ((bytes req.val).take 2) →
      Left r ((bytes req.val).drop 2) → BlockIs S O x.pid tr b.val u x.blocks[b.val]! → ReadyIs S O tr q (x.spent b.val) →
      (x.blocks[b.val]! ≠ .used → AheadIs S O q x b.val) →
      Runs (k (.Ok (b, u), q, r)) (f x tr linked v b.val x.blocks[b.val]! ((bytes req.val).drop 2)).run (Leaves S O p ready x tr b.val)) :
    Runs (wire.Reader.new req >>= fun r => dealt.session.block.take pool r >>= k) (S.blocking f (bytes req.val) (.ready x tr linked v))
      (Gave (Stands S O live key)) := by
  obtain ⟨hr, ht⟩ := hs
  have nb : x.blocks.length = S.blocks := hr.2.2.2.2.2.2.2.2.2.1
  refine Runs.step (spec_mono (reader_new_spec req) fun r ⟨e0, h0⟩ => Runs.step (spec_mono (take_block hr h0) ?_))
  rintro ⟨y, q, r'⟩ ⟨eb, h⟩
  simp only [Signer.blocking, nb]
  split_ifs at h ⊢ with h1 h2
  · obtain ⟨rfl, rfl⟩ := h
    rw [err]; exact Runs.ok ⟨rfl, hk, hl, hr, ht⟩
  · obtain ⟨rfl, rfl⟩ := h
    rw [err]; exact Runs.ok ⟨rfl, hk, hl, hr, ht⟩
  obtain ⟨b, u, rfl, hb, l, hu, hq, ha⟩ := h
  have run := go b u q r' (by omega) (eb.trans e0) (show 1 < req.val.length by simpa using h1) hb l hu hq ha
  rw [← hb]
  rcases hy : (f x tr linked v b.val x.blocks[b.val]! ((bytes req.val).drop 2)).run with _ | (e | w) <;> rw [hy] at run
  · exact run
  · refine spec_mono run ?_
    rintro _ ⟨q', rfl, h⟩
    exact ⟨rfl, hk, hl, h, ht⟩
  · refine spec_mono run ?_
    rintro _ ⟨out, q', rfl, e, h⟩
    exact ⟨e, hk, hl, h, ht⟩

/-- A stage that is not ready refuses and stays. -/
theorem unready {key} {p : dealt.session.Pool} {s} (h : Stands S O live key p s) (hp : ∀ a b, p.stage ≠ .Ready a b) (f req) :
    Runs (ok (.Err .Refused, p)) (S.blocking f req s) (Gave (Stands S O live key)) := by
  have := h.2.2
  cases s <;> first | exact Runs.ok ⟨rfl, h⟩ | skip
  cases e : p.stage <;> rw [e] at this <;> first | exact this.elim | exact (hp _ _ e).elim
/-- A ready pool of the code stands for a ready state. -/
theorem Stands.ready {key} {p : dealt.session.Pool} {s a b} (h : Stands S O live key p s) (hp : p.stage = .Ready a b) :
    ∃ x tr linked v, s = .ready x tr linked v ∧ StageIs S O live (.Ready a b) (.ready x tr linked v) := by
  have := h.2.2
  rw [hp] at this
  cases s <;> first | exact this.elim | exact ⟨_, _, _, _, rfl, this⟩

theorem attempt_reads [Dealing] {key : key.dealt.Key} {ℓ} (c : Ctx key S O live ℓ) (h : Left r s) :
    Reading (fun a b => a.val = b ∧ b < S.size) (dealt.session.block.attempt_of r ℓ) r S.attempt s := by
  unfold dealt.session.block.attempt_of Signer.attempt Reading
  rw [run_bind]
  refine (number_reads h).bind (fun u r' v s' b1 b2 b3 _ => ?_) fun e r' b1 => ?_
  · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_bind, run_need]
    have := c.layout.2.1
    by_cases k : v < S.size
    · rw [if_pos k, if_pos (by scalar_tac)]; exact Runs.ok (y := Except.ok _) ⟨b1, ⟨b2.1, k⟩, b3⟩
    · rw [if_neg k, if_neg (by scalar_tac)]; exact Runs.ok (y := Except.error _) ⟨b1, rfl⟩
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]
    exact Runs.ok ⟨b1, rfl⟩
theorem arrays_reads (h : Left r s) (N n : Usize) : Reading (fun a b => a.val.map (bytes ·.val) = b ∧ b.length = n.val)
    (dealt.session.block.arrays N r n) r (many n.val (take N.val)) s := by
  unfold dealt.session.block.arrays dealt.session.block.arrays_loop
  refine mapM_loop _ _ (fun ys s (x : wire.Reader × alloc.vec.Vec (Std.Array U8 N)) => x.1.b = r.b ∧ Left x.1 s ∧ x.2.val.map (bytes ·.val) = ys)
    _ n _ s ⟨rfl, h, rfl⟩ ?_ ?_
  · rintro k it it' ⟨r1, out⟩ ys s hk e hl ⟨h1, h2, h3⟩
    have : out.val.length = k.val := by rw [← hl, ← h3]; simp
    simp only [dealt.session.block.arrays_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [← Option.map_id' (x := (take N.val s).run)]
    refine (array_reads h2 N).map (fun u r' v s' b1 b2 b3 _ => ?_) fun e r' b1 => ?_
    · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      step as ⟨o, ho⟩
      exact ⟨_, rfl, b1.trans h1, b3, by simp [ho, b2, ← h3]⟩
    · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, spec_ok]
      exact ⟨_, rfl, b1.trans h1, rfl⟩
  · rintro it it' ⟨r1, out⟩ ys s e hl ⟨h1, h2, h3⟩
    simp only [dealt.session.block.arrays_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h1, ⟨h3, hl⟩, h2⟩
theorem scores_reads (h : Left r s) (n : Usize) : Reading (fun a b => nats a.val = b ∧ b.length = n.val ∧ ∀ o ∈ b, o < 2 ^ 13)
    (dealt.session.block.scores r n) r (many n.val score') s := by
  unfold dealt.session.block.scores dealt.session.block.scores_loop
  refine mapM_loop _ _ (fun ys s (x : wire.Reader × alloc.vec.Vec U16) => x.1.b = r.b ∧ Left x.1 s ∧ nats x.2.val = ys ∧ ∀ o ∈ ys, o < 2 ^ 13)
    _ n _ s ⟨rfl, h, rfl, by simp⟩ ?_ ?_
  · rintro k it it' ⟨r1, out⟩ ys s hk e hl ⟨h1, h2, h3, h4⟩
    have : out.val.length = k.val := by rw [← hl, ← h3]; simp
    simp only [dealt.session.block.scores_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [← Option.map_id' (x := (score' s).run)]
    refine (score_reads h2).map (fun u r' v s' b1 b2 b3 _ => ?_) fun e r' b1 => ?_
    · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      step as ⟨o, ho⟩
      refine ⟨_, rfl, b1.trans h1, b3, by rw [ho, nats_append, ← h3, ← b2.1]; rfl, fun o ho => ?_⟩
      rcases List.mem_append.1 ho with m | m
      exacts [h4 o m, List.mem_singleton.1 m ▸ b2.2]
    · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, spec_ok]
      exact ⟨_, rfl, b1.trans h1, rfl⟩
  · rintro it it' ⟨r1, out⟩ ys s e hl ⟨h1, h2, h3, h4⟩
    simp only [dealt.session.block.scores_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h1, ⟨h3, hl, h4⟩, h2⟩

end Refine.PingoHelped.Dealt
