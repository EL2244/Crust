import Refine.Gyre.Proof.Tags
import Refine.Gyre.Proof.Check
import Refine.Gyre.Proof.Work
/-! # A member between its test and its lock: sums, requests, echoes, the opened ends and votes

The lock itself is `LockSpec`, proved with the steps after it. -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common gyre Rust
open _root_.Gyre _root_.Gyre.Circuit _root_.Gyre.Engine
variable [X : gyre.Ext] (O : Party.Oracles)

/-- The lock: the member erases its seeds and pads, and goes on with the program `K` that follows it. -/
def LockSpec : Prop := Words64 → Answers O → ∀ keyed (x : member.Member) y r K (me : Option Party.Identity) req,
  Base O keyed x y → Joined x y → r.vote = .none → r.locked = false → Secrets x y →
  LinksIs O x.links y r false → bytes x.view.val = r.view → y.task.who.T ≤ r.members.length → Next x y K → r.shown = 0 →
  member.Member.lock x ⦃ o x' => Says O keyed x (y.enter O E Ends me req r (.lock K)) o x' ⦄
variable {O}

/-! ## Facts of a member between its test and its lock -/
theorem early_facts {keyed : Bool} {x : member.Member} {y : Party.Member} {r : Party.Run} (hi : Inv O keyed x y) (he : Early y r) :
    Base O keyed x y ∧ Joined x y ∧ y.task.who.T ≤ r.members.length ∧ Secrets x y ∧ Before O x y r ∧ bytes x.view.val = r.view := by
  obtain ⟨hb, hph⟩ := hi
  obtain ⟨hp, hv, hl⟩ := he
  unfold Phase at hph; rw [hp] at hph
  obtain ⟨hj, hT, hr⟩ := hph
  rw [hv] at hr; simp only [hl] at hr
  exact ⟨hb, hj, hT, hr.1, hr.2.1, hr.2.2⟩
theorem before_links {x : member.Member} {y : Party.Member} {r : Party.Run} (h : Before O x y r) :
    ∃ p, LinksIs O x.links y r p := by
  obtain ⟨-, h⟩ := h
  revert h
  cases x.stage <;> simp only [false_imp_iff, imp_self, true_implies]
  all_goals first | exact fun h => ⟨_, h.1⟩ | skip
theorem links_false {l : links.Links} {y : Party.Member} {r : Party.Run} {p : Bool} (h : LinksIs O l y r p) : LinksIs O l y r false :=
  { h with pad := fun e => by cases e }

omit X in
theorem Talks.with_stage {x : member.Member} {y : Party.Member} {r : Party.Run} {p : Bool} (h : Talks O x y r p) (s : member.Stage) :
    Talks O { x with stage := s } y r p := ⟨h.links, h.sid, h.view, h.who, h.f, h.small, h.fsmall, h.members⟩

omit X in
theorem run_vote (y : Party.Member) (r : Party.Run) (me : Option Party.Identity) (b : Bytes) (hl : r.locked = false) :
    y.run O E Ends me r 8 b = .ok (y.echo O { r with vote := .cast } 7) := by
  unfold Party.Member.run
  simp only [hl, Bool.false_eq_true, false_and, ↓reduceIte]
  rfl

theorem multiplying_sum {x : member.Member} {y : Party.Member} {r : Party.Run} (h : Before O x y r) (hs : Multiplying x.stage) :
    LinksIs O x.links y r true ∧ ∃ v k, r.plan = .sum v k ∧ Holds x.local.val v ∧ v.length < 2 ^ 24 := by
  obtain ⟨-, h⟩ := h
  rcases hs with hs | hs | hs <;> rw [hs] at h <;> simp only at h
  · obtain ⟨hl, -, τ, n, w, v, k, -, -, hp, hvl, hloc, -⟩ := h
    exact ⟨hl, v, k, hp, hloc, by omega⟩
  · obtain ⟨hl, -, K, c, i, -, -, hf, hloc⟩ := h
    cases i with
    | zero => exact absurd hf (by simp [FoldAt])
    | succ i =>
      obtain ⟨-, -, v, f, hp, hlen, -⟩ := hf
      exact ⟨hl, v, _, hp, hloc v _ hp, by omega⟩
  · obtain ⟨hl, -, K, c, -, -, hf, hloc⟩ := h
    obtain ⟨-, v, f, hp, hlen, -⟩ := hf
    exact ⟨hl, v, _, hp, hloc v _ hp, by omega⟩
omit X in
theorem run_again (y : Party.Member) (r : Party.Run) (me : Option Party.Identity) (b : Bytes) (hl : r.locked = false)
    {v : List Fq} {k : List Fq → Plan Fq} (hp : r.plan = .sum v k) :
    y.run O E Ends me r 4 b = match Party.request b 0 r.members y.batch.f with
      | none => .error .malformed
      | some q => .ok (y.answerParts O r v q, y) := by
  unfold Party.Member.run
  simp only [hl, hp, Bool.false_eq_true, false_and, ↓reduceIte]
  cases Party.request b 0 r.members y.batch.f <;> rfl

theorem handle_early_four (x : member.Member) (me' : Option task.Identity) (b : Slice U8) :
    member.Member.handle_early x me' 4#u8 b = (do
      let r ← member.Member.requested x b 0#usize
      match r with
      | .Ok val => do let v ← member.Member.parts x val; ok (core.result.Result.Ok v, x)
      | .Err e => ok (core.result.Result.Err e, x)) := by
  unfold member.Member.handle_early
  split
  all_goals try (rename_i heq; exact absurd heq (by decide))
  · congr 1; funext r; cases r <;> simp [tb_branch_ok, tb_branch_err, tb_residual_err]
  · rename_i a1 a2 a3 a4 a5 a6 a7 a8 a9; exact absurd (by decide) a6

omit X in
theorem quorum_vote (y : Party.Member) (r : Party.Run) (V : Bytes) (b : Bytes) :
    y.Quorum O { r with view := V } 7 b ↔ y.Quorum O r 7 b := by
  unfold Party.Member.Quorum Party.Member.proofs Party.Member.statement
  simp
omit X in
open Classical in
theorem handle_voted (y : Party.Member) (r : Party.Run) (me : Option Party.Identity) (b : Bytes) (hp : y.phase = .running r)
    (hc : r.vote = .cast) : y.handle O H E Ends me 9 b =
      if y.Quorum O r 7 b then (.ok (6 :: y.seed, y.at' { r with vote := .disclosed }) : Party.Reply) else .error .tooFew := by
  unfold Party.Member.handle
  rw [hp]; simp only [hc, ne_eq, not_true_eq_false, ↓reduceIte]
  split <;> rfl

omit X in
open Classical in
theorem run_echoed (y : Party.Member) (r : Party.Run) (me : Option Party.Identity) (b : Bytes) (hl : r.locked = false)
    {k : Plan Fq} (hp : r.plan = .echo k) : y.run O E Ends me r 5 b =
      if y.Quorum O r 1 b then (.ok (y.enter O E Ends me ⟨[], []⟩ { r with view := O.view r.view 5 [] } k) : Party.Reply)
      else .error .tooFew := by
  unfold Party.Member.run
  simp only [hl, hp, Bool.false_eq_true, false_and, ↓reduceIte, Party.Member.echoKind]
  split <;> rfl

theorem base_view {keyed : Bool} {x : member.Member} {y : Party.Member} (hb : Base O keyed x y) (a : Array U8 64#usize) :
    Base O keyed { x with view := a } y :=
  ⟨hb.task, hb.valid, hb.called, hb.me, hb.link, hb.hedge, hb.calls, hb.seen, hb.stated, hb.earlier, hb.approved, hb.stored,
    hb.last, hb.key⟩
omit X in
theorem joined_view {x : member.Member} {y : Party.Member} (hj : Joined x y) (a : Array U8 64#usize) : Joined { x with view := a } y :=
  ⟨hj.shape, hj.sane, hj.mine, hj.f, hj.within, hj.count, hj.len⟩
theorem phase_early {keyed : Bool} {x : member.Member} {y : Party.Member} {r : Party.Run} (hp : y.phase = .running r)
    (hv : r.vote = .none) (hl : r.locked = false) (hj : Joined x y) (hT : y.task.who.T ≤ r.members.length) (hsec : Secrets x y)
    (hbf : Before O x y r) (hview : bytes x.view.val = r.view) : Phase O keyed x y := by
  unfold Phase; rw [hp]; simp only [hv, hl, Bool.false_eq_true, ↓reduceIte]
  exact ⟨hj, hT, hsec, hbf, hview⟩

omit X in
theorem run_opened (y : Party.Member) (r : Party.Run) (me : Option Party.Identity) (b : Bytes) (hl : r.locked = false)
    {v : List Fq} {note : Note} {k : List Fq → Plan Fq} (hp : r.plan = .show v note k) : y.run O E Ends me r 6 b =
      match y.opened O r 2 v b with
      | none => .error .tooFew
      | some o => .ok (y.enter O E Ends me ⟨[], []⟩ { r with view := O.view r.view 6 (Party.pack o) } (k o)) := by
  unfold Party.Member.run
  simp only [hl, hp, Bool.false_eq_true, false_and, ↓reduceIte, Party.Member.showKind]
  cases y.opened O r 2 v b <;> rfl

omit X in
theorem run_sums (y : Party.Member) (r : Party.Run) (me : Option Party.Identity) (b : Bytes) (hl : r.locked = false)
    {v : List Fq} {k : List Fq → Plan Fq} (hp : r.plan = .sum v k) : y.run O E Ends me r 3 b =
      match Party.unpack b 0 v.length with
      | none => .error .malformed
      | some o => match Party.request b (Party.packedLen v.length) r.members y.batch.f with
        | none => .error .malformed
        | some q => .ok (y.enter O E Ends me q { r with view := O.view r.view 3 (Party.pack o) } (k o)) := by
  unfold Party.Member.run
  simp only [hl, hp, Bool.false_eq_true, false_and, ↓reduceIte]
  cases Party.unpack b 0 v.length with
  | none => rfl
  | some o => cases Party.request b (Party.packedLen v.length) r.members y.batch.f <;> rfl
omit X in
theorem late_stage_eq (a b : member.Stage) : member.Stage.Insts.CoreCmpPartialEqStage.eq a b ⦃ r => r = true ↔ a = b ⦄ := by
  cases a <;> cases b <;> simp [member.Stage.Insts.CoreCmpPartialEqStage.eq, read_discriminant, member.Stage.read_discriminant]
omit X in
theorem unpack_some {b : Bytes} {i n : ℕ} {v : List Fq} (h : Party.unpack b i n = some v) :
    v.length = n ∧ Party.pack v = Party.cut b i (Party.packedLen n) := by
  unfold Party.unpack at h
  split at h
  · rename_i hh; cases h; exact hh.2.choose_spec
  · cases h

theorem before_at {x : member.Member} {y : Party.Member} {r : Party.Run} (h : Before O x y r) (r' : Party.Run) :
    Before O x (y.at' r') r := by
  obtain ⟨h0, h⟩ := h
  refine ⟨h0, ?_⟩
  revert h
  cases x.stage <;> simp only [imp_self]
  all_goals exact fun h => ⟨h.1.congr ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩, h.2⟩
/-- From `x`, the member `x'` stands before the next round of sums of the program `P`. -/
def Awaits (O : Party.Oracles) (keyed : Bool) (x : member.Member) (y : Party.Member) (r : Party.Run) (P : Plan Fq) (x' : member.Member) :
    Prop := ∃ V v k, x'.seen = x.seen ∧ x'.hedge = x.hedge ∧ Base O keyed x' y ∧ Joined x' y ∧ Secrets x' y ∧ bytes x'.view.val = V ∧
  LinksIs O x'.links y r true ∧ Holds x'.local.val v ∧ v.length < 2 ^ 24 ∧
  (∀ me m, y.enter O E Ends me m r P = y.enter O E Ends me m { r with view := V } (.sum v k)) ∧
  Before O x' y { r with view := V, plan := .sum v k }
theorem asks_parts (hW : Words64) (hA : Answers O) {keyed : Bool} {x x' : member.Member} {y : Party.Member} {r : Party.Run} {P : Plan Fq}
    (h : Awaits O keyed x y r P x') (hv : r.vote = .none) (hl : r.locked = false) (hT : y.task.who.T ≤ r.members.length)
    (me : Option Party.Identity) {q : links.Request} {m : Party.Request} (hq : RequestIs q m) (hok : ReqOk r.members y.batch.f m)
    (c : Option check.Check) :
    member.Member.parts { x' with check := c } q ⦃ o => Says O keyed x (y.enter O E Ends me m r P) o x' ⦄ := by
  obtain ⟨V, v, k, h1, h2, hb, hj, hs, hV, hlk, hloc, hlen, hen, hbf⟩ := h
  have ht : Talks O x' y { r with view := V } true := talks_mk hb hj (hlk.congr ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩) hV
  have ht' : Talks O { x' with check := c } y { r with view := V } true :=
    ⟨ht.links, ht.sid, ht.view, ht.who, ht.f, ht.small, ht.fsmall, ht.members⟩
  refine spec_mono (parts_spec hW hA ht' hb.last v hloc hlen q m hq hok) fun o ho => ?_
  rw [hen]
  exact ⟨h1, h2, ho, ⟨hb.task, hb.valid, hb.called, hb.me, hb.link, hb.hedge, hb.calls, hb.seen, hb.stated, hb.earlier, hb.approved,
    hb.stored, hb.last, hb.key⟩, phase_early rfl hv hl ⟨hj.shape, hj.sane, hj.mine, hj.f, hj.within, hj.count, hj.len⟩ hT hs
      (before_at hbf _) hV⟩
/-- The end of the circuits, as `products` writes it in two places. -/
def finishWork (x : member.Member) (w : work.Work) : Result member.Member := do
  let v ← work.Work.ready w
  let o ← work.Work.fresh_key w
  let s ← match o with | none => ok x.key | some key => ok key
  let (a, x1) ← member.Member.draw { x with work := none, ready := v, key := s }
  let c ← check.Check.new w.claims a
  let s2 ← check.Check.ask c (alloc.vec.Vec.deref x1.fresh) 0#usize
  ok { x1 with stage := .Folding, check := some c, «local» := s2 }
theorem ending_next {keyed : Bool} {x : member.Member} {y : Party.Member} {w : work.Work} {K : Plan Fq} (hb : Base O keyed x y)
    (hblank : Blank x) (h : Ending x y w K) : ∃ rs o, work.Work.ready w = ok rs ∧ work.Work.fresh_key w = ok o ∧
      x.task.kind ≠ .Reshare ∧ Next { x with ready := rs, key := o.getD x.key } y K ∧ (o = none ∨ x.task.sharing = none) := by
  unfold Ending at h
  cases hk : x.task.kind <;> rw [hk] at h <;> simp only at h
  · obtain ⟨rs, e1, -⟩ := spec_imp_exists h.1
    obtain ⟨o, e2, h3⟩ := spec_imp_exists h.2
    refine ⟨rs, o, e1, e2, by simp, ?_, .inr ?_⟩
    · simp only [Next, hk]
      cases o with
      | none => exact .inl ⟨hblank.2.2.2.1 hk, h3⟩
      | some key => exact .inr h3
    · have h4 := hb.valid.2.2.2.1
      have h5 := hb.task.sharing
      rw [hb.task.kind, hk] at h4
      cases e : x.task.sharing with
      | none => rfl
      | some s =>
        rw [e] at h5
        generalize y.task.sharing = z at h4 h5
        cases h5
        simp [kind] at h4
  · obtain ⟨s, hs, B, hB, h1, h2⟩ := h
    obtain ⟨rs, e1, ms, hf, hms, hK⟩ := spec_imp_exists h1
    obtain ⟨o, e2, rfl⟩ := spec_imp_exists h2
    refine ⟨rs, none, e1, e2, by simp, ?_, .inl rfl⟩
    have l := hf.length_eq
    have f0 : x.first.val = 0 := hblank.2.1
    simp only [Next, hk]
    refine ⟨s, hs, ms, 2 * B, ?_, ?_, ?_, ?_, hK⟩
    · show x.first.val ≤ _; omega
    · show rs.val.length ≤ 64; omega
    · show List.Forall₂ _ (rs.val.drop x.first.val) ms; rw [f0]; exact hf
    · simp; omega
theorem finish_spec (hA : Answers O) {keyed : Bool} {x : member.Member} {y : Party.Member} {r : Party.Run} {τ : ℕ → Fq} {w : work.Work}
    {P : Plan Fq} (hb : Base O keyed x y) (hj : Joined x y) (hs : Secrets x y) (hl : LinksIs O x.links y r true)
    (hv : bytes x.view.val = r.view) (hsh : r.shown = 0) (hblank : Blank x) (hfresh : Streams x.fresh 2944 τ)
    (hd : WorkDone τ (Ending x y) w P) : finishWork x w ⦃ x' => Awaits O keyed x y r P x' ⦄ := by
  obtain ⟨cs, K, rfl, hc, h2, h16, hend⟩ := hd
  obtain ⟨rs, o, e1, e2, hre, hK, hkey⟩ := ending_next hb hblank hend
  obtain ⟨f, hf, hnew⟩ := check_new τ (alloc.vec.Vec.deref x.fresh) (by simpa [Streams] using hfresh) w.claims cs hc h2 h16 K
  unfold finishWork
  rw [e1, bind_tc_ok, e2, bind_tc_ok]
  refine spec_bind (Pₘ := fun s => s = o.getD x.key) (by cases o <;> simp) fun s hs' => ?_
  subst hs'
  refine spec_bind (draw_spec hA _) fun p hp => ?_
  rcases p with ⟨γ, x1⟩
  obtain ⟨hγ, V, hV, rfl⟩ := hp
  have hγ' : ExtIs γ (O.challenge r.view) := by rw [← hv]; exact hγ
  have hV' : bytes V.val = O.view r.view 14 (Party.pack (List.ofFn (O.challenge r.view))) := by rw [← hv]; exact hV
  refine spec_bind (hnew γ _ hγ') fun c hfold => ?_
  have hfold' := hfold
  obtain ⟨-, -, v, g, hP, hlen, hask⟩ := hfold'
  refine spec_bind (hask 0#usize (by simp)).1 fun s2 hs2 => (spec_ok _).2 ?_
  refine ⟨_, v, _, rfl, rfl, ⟨hb.task, hb.valid, hb.called, hb.me, fun _ => hb.link fun c => hre c.1, hb.hedge, hb.calls, hb.seen,
    hb.stated, hb.earlier, hb.approved, hb.stored, hb.last, ?_⟩, ⟨hj.shape, hj.sane, hj.mine, hj.f, hj.within, hj.count, hj.len⟩, hs, hV', hl, hs2,
    by omega, fun me m => by rw [hf, ← hP]; rfl, hsh, hl.congr ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩, hre, K, c, 6, rfl, hK, ?_, ?_⟩
  · rcases hkey with rfl | e
    · exact hb.key
    · refine fun k => ⟨(hb.key k).1, fun _ s h => ?_⟩
      exact absurd (e ▸ h : s ∈ (none : Option task.Sharing)) (by simp)
  · show FoldAt _ K 6 x.folds.val c _
    rw [hblank.1, ← hP]; exact hfold
  · intro v' k' e; cases e; exact hs2
theorem member_products (hA : Answers O) {keyed : Bool} {x : member.Member} {y : Party.Member} {r : Party.Run} {τ : ℕ → Fq} {n : ℕ}
    {w : work.Work} {P : Plan Fq} (hb : Base O keyed x y) (hj : Joined x y) (hs : Secrets x y) (hl : LinksIs O x.links y r true)
    (hv : bytes x.view.val = r.view) (hsh : r.shown = 0) (hst : x.stage = .Products) (hblank : Blank x)
    (hfresh : Streams x.fresh 2944 τ) (hw : x.work = some w) (o : Slice U32)
    (h : work.Work.take w x.task o ⦃ w' => work.Work.impl.taken w' ⦃ a => work.rounds x.task.kind ⦃ b => work.Work.impl.live w' ⦃ c =>
      if a.val < b.val ∧ 0 < c.val then WorkAt x.task τ (Ending x y) n w' P else WorkDone τ (Ending x y) w' P ⦄ ⦄ ⦄ ⦄) :
    member.Member.products x o ⦃ x' => Awaits O keyed x y r P x' ⦄ := by
  unfold member.Member.products
  simp only [core.option.Option.take, hw]
  show (work.Work.take w x.task o >>= fun w' => (_ : Result member.Member)) ⦃ _ ⦄
  refine spec_bind h fun w' h1 => spec_bind h1 fun a h2 => spec_bind h2 fun b h3 => ?_
  obtain ⟨c, e, h4⟩ := spec_imp_exists h3
  split
  · rename_i hab
    rw [e, bind_tc_ok]
    split
    · rename_i hc
      rw [if_pos ⟨by scalar_tac, by scalar_tac⟩] at h4
      cases n with
      | zero => exact h4.elim
      | succ n =>
        obtain ⟨v, k, rfl, hlen, hask⟩ := h4
        refine spec_bind hask fun p hp => ?_
        rcases p with ⟨s, w3⟩
        obtain ⟨hs3, hnext⟩ := hp
        refine (spec_ok _).2 ⟨r.view, v, k, rfl, rfl, ⟨hb.task, hb.valid, hb.called, hb.me, hb.link, hb.hedge, hb.calls, hb.seen,
          hb.stated, hb.earlier, hb.approved, hb.stored, hb.last, hb.key⟩,
          ⟨hj.shape, hj.sane, hj.mine, hj.f, hj.within, hj.count, hj.len⟩, hs, hv, hl, hs3, by omega, fun _ _ => rfl, hsh, ?_⟩
        simp only [hst]
        exact ⟨hl.congr ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩, hblank, τ, n, w3, v, k, rfl, hfresh, rfl, hlen, hs3, hnext⟩
    · rename_i hc
      rw [if_neg (fun h => hc (by scalar_tac))] at h4
      exact finish_spec hA hb hj hs hl hv hsh hblank hfresh h4
  · rename_i hab
    rw [if_neg (fun h => hab (by scalar_tac))] at h4
    exact finish_spec hA hb hj hs hl hv hsh hblank hfresh h4
/-- What `sums` does once the sums and the request have parsed and the view has taken the sums in. -/
def sumsTail (x : member.Member) (val : alloc.vec.Vec U32) (q : links.Request) (a : Array U8 64#usize) :
    Result (core.result.Result (alloc.vec.Vec U8) message.Abort × member.Member) := do
  let b ← member.Stage.Insts.CoreCmpPartialEqStage.eq x.stage member.Stage.Products
  if b then
    let x1 ← member.Member.products { x with view := a } (alloc.vec.Vec.deref val)
    let v1 ← member.Member.parts x1 q
    ok (core.result.Result.Ok v1, x1)
  else
    let (γ, x1) ← member.Member.draw { x with view := a }
    let (o1, o2) := core.option.Option.take x1.check
    match o1 with
    | none => ok (core.result.Result.Err message.Abort.OutOfTurn, { x1 with check := o2 })
    | some c =>
      let (reply, x2, c2) ← member.Member.after_sums { x1 with check := o2 } c (alloc.vec.Vec.deref val) q γ
      ok (core.result.Result.Ok reply, { x2 with check := some c2 })
theorem sums_head (hA : Answers O) {keyed x y r} (me : Option Party.Identity) (b : Slice U8) (hi : Inv O keyed x y) (he : Early y r)
    {v : List Fq} {k : List Fq → Plan Fq} (hl : LinksIs O x.links y r true) (hv : bytes x.view.val = r.view) (hp : r.plan = .sum v k)
    (hloc : Holds x.local.val v) (hvl : v.length < 2 ^ 24)
    (hgo : ∀ (val : alloc.vec.Vec U32) o q m (a : Array U8 64#usize), Holds val.val o → o.length = v.length → RequestIs q m →
      ReqOk r.members y.batch.f m → bytes a.val = O.view r.view 3 (Party.pack o) → sumsTail x val q a ⦃ r' x' => Gives O keyed x y
        (.ok (y.enter O E Ends me m { r with view := O.view r.view 3 (Party.pack o) } (k o))) r' x' ⦄) :
    member.Member.sums x b ⦃ r' x' => Gives O keyed x y (y.run O E Ends me r 3 (bytes b.val)) r' x' ⦄ := by
  have ht : Talks O x y r true := talks_of hi he.1 hl hv
  have hlen : x.local.val.length = v.length := hloc.length
  have hn : (alloc.vec.Vec.len x.local).val = v.length := by simp [hlen]
  unfold member.Member.sums
  refine spec_bind (unpack_spec b 0#usize (alloc.vec.Vec.len x.local) (by rw [hn]; omega)) fun ov hov => ?_
  have hov' : Option.Rel (fun v w => Holds (alloc.vec.Vec.val v) w) ov (Party.unpack (bytes b.val) 0 v.length) := by
    rw [← hn]; exact hov
  clear hov
  have hrun := run_sums (O := O) y r me (bytes b.val) he.2.2 hp
  cases hu : Party.unpack (bytes b.val) 0 v.length with
  | none =>
    rw [hu] at hov' hrun
    cases hov'
    refine spec_bind (Pₘ := fun z => z = .Err .Malformed) (by simp [core.option.Option.ok_or]) fun z hz => ?_
    subst hz
    refine spec_bind (Pₘ := fun cf => cf = .Break (.Err .Malformed)) (by rw [tb_branch_err, spec_ok]) fun cf hcf => ?_
    subst hcf
    refine spec_bind (Pₘ := fun z => z = .Err .Malformed) (by rw [tb_residual_err, spec_ok]) fun z hz => ?_
    subst hz
    rw [spec_ok, hrun]
    exact ⟨rfl, rfl, rfl, hi⟩
  | some o =>
    rw [hu] at hov' hrun
    cases hov' with
    | some hval =>
    rename_i val
    obtain ⟨hol, hpack⟩ := unpack_some hu
    refine spec_bind (Pₘ := fun z => z = .Ok val) (by simp [core.option.Option.ok_or]) fun z hz => ?_
    subst hz
    refine spec_bind (Pₘ := fun cf => cf = .Continue val) (by rw [tb_branch_ok, spec_ok]) fun cf hcf => ?_
    subst hcf
    refine spec_bind (packed_len_spec _ (by rw [hn]; omega)) fun i hi' => ?_
    rw [hn] at hi'
    refine spec_bind (requested_spec ht b i) fun res hres => ?_
    rw [hi'] at hres
    cases res with
    | Err e =>
      obtain ⟨rfl, hm⟩ := hres
      rw [hm] at hrun
      refine spec_bind (Pₘ := fun cf => cf = .Break (.Err .Malformed)) (by rw [tb_branch_err, spec_ok]) fun cf hcf => ?_
      subst hcf
      refine spec_bind (Pₘ := fun z => z = .Err .Malformed) (by rw [tb_residual_err, spec_ok]) fun z hz => ?_
      subst hz
      rw [spec_ok, hrun]
      exact ⟨rfl, rfl, rfl, hi⟩
    | Ok q =>
      obtain ⟨m, hm, hq, hok⟩ := hres
      rw [hm] at hrun
      refine spec_bind (Pₘ := fun cf => cf = .Continue q) (by rw [tb_branch_ok, spec_ok]) fun cf hcf => ?_
      subst hcf
      refine spec_bind (packed_len_spec _ (by rw [hn]; omega)) fun i1 hi1 => ?_
      rw [hn] at hi1
      have hbl : Party.packedLen v.length ≤ b.val.length := by
        have := congrArg List.length hpack
        simp only [Party.cut, List.length_take, List.length_drop, Rust.bytes_length] at this
        have hpl : (Party.pack o).length = Party.packedLen v.length := by simp [Party.pack, hol]
        omega
      refine spec_bind (tb_slice_to_read b i1 (by omega)) fun s hs2 => ?_
      refine spec_bind (hA.view x.view message.SUMS s) fun a ha => ?_
      have hva : bytes a.val = O.view r.view 3 (Party.pack o) := by
        rw [ha, hs2, Rust.bytes_take, hi1, ← hv, hpack]; simp only [message.SUMS, Party.cut, List.drop_zero]; rfl
      rw [hrun]
      exact hgo val o q m a hval hol hq hok hva

theorem sums_products (hW : Words64) (hA : Answers O) {keyed x y r} (me : Option Party.Identity) (b : Slice U8)
    (hi : Inv O keyed x y) (he : Early y r) (hb : b.val.length < 2 ^ 32) (hs : x.stage = .Products) :
    member.Member.sums x b ⦃ r' x' => Gives O keyed x y (y.run O E Ends me r 3 (bytes b.val)) r' x' ⦄ := by
  obtain ⟨hb, hj, hT, hs', hbf, hv⟩ := early_facts hi he
  obtain ⟨hsh, hbf⟩ := hbf
  rw [hs] at hbf; simp only at hbf
  obtain ⟨hl, hblank, τ, n, w, v, k, hw, hfresh, hp, hvl, hloc, hnext⟩ := hbf
  refine sums_head hA me b hi he hl hv hp hloc (by omega) fun val o q m a hval hol hq hok hva => ?_
  unfold sumsTail
  refine spec_bind (late_stage_eq x.stage .Products) fun sb hsb => ?_
  rw [if_pos (hsb.2 hs)]
  refine spec_bind (member_products hA (r := { r with view := O.view r.view 3 (Party.pack o) }) (base_view hb a) (joined_view hj a) hs'
    (hl.congr ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩) hva hsh hs hblank hfresh hw _ (hnext _ o (by simpa using hval) hol)) fun x1 h1 => ?_
  exact spec_bind (asks_parts hW hA h1 he.2.1 he.2.2 hT me hq hok x1.check) fun v1 h2 => (spec_ok _).2 h2
/-- A fold by 16: the member asks for the next fold or the last one. -/
theorem fold_step (hW : Words64) (hA : Answers O) {keyed : Bool} {x : member.Member} {y : Party.Member} {r : Party.Run} {K : Plan Fq}
    {c : check.Check} {i : ℕ} {P : Plan Fq} (hb : Base O keyed x y) (hj : Joined x y) (hs : Secrets x y) (hl : LinksIs O x.links y r true)
    (hv : bytes x.view.val = r.view) (hsh : r.shown = 0) (hst : x.stage = .Folding) (hre : x.task.kind ≠ .Reshare) (hK : Next x y K)
    (hn : x.folds.val < 6) (hvo : r.vote = .none) (hlo : r.locked = false) (hT : y.task.who.T ≤ r.members.length)
    (me : Option Party.Identity) {q : links.Request} {m : Party.Request} (hq : RequestIs q m) (hok : ReqOk r.members y.batch.f m)
    (o : Slice U32) (γ : Array U32 16#usize) (h : ∀ a : Usize, a.val = 480 * x.folds.val → check.Check.fold c o x.fresh.deref a γ ⦃ c' =>
      LastAt x.fresh.deref K c' P ∨ FoldAt x.fresh.deref K i (x.folds.val + 1) c' P ⦄) :
    member.Member.after_sums x c o q γ ⦃ p => Says O keyed x (y.enter O E Ends me m r P) p.1 { p.2.1 with check := some p.2.2 } ⦄ := by
  unfold member.Member.after_sums
  have fv : check.FOLD_VALUES.val = 480 := by simp [check.FOLD_VALUES]
  have big := Rust.usize_big
  refine spec_bind (late_stage_eq x.stage .Folding) fun sb hsb => ?_
  rw [if_pos (hsb.2 hst)]
  step as ⟨a, ha⟩
  refine spec_bind (h a (by rw [ha, fv, Nat.mul_comm])) fun c2 h2 => ?_
  step as ⟨n1, hn1⟩
  have close (st : member.Stage) (s : field.Shares) (v : List Fq) (k : List Fq → Plan Fq) (hP : P = .sum v k) (hs4 : Holds s.val v)
      (hlen : v.length < 2 ^ 24) (hbf : Before O { x with stage := st, folds := n1, «local» := s, check := some c2 } y
        { r with plan := .sum v k }) :
      (member.Member.parts { x with stage := st, folds := n1, «local» := s } q >>= fun v1 =>
        ok (v1, ({ x with stage := st, folds := n1, «local» := s } : member.Member), c2)) ⦃ p =>
        Says O keyed x (y.enter O E Ends me m r P) p.1 { p.2.1 with check := some p.2.2 } ⦄ :=
    spec_bind (asks_parts hW hA (x := x) (x' := { x with stage := st, folds := n1, «local» := s, check := some c2 }) (P := P)
      ⟨r.view, v, k, rfl, rfl, ⟨hb.task, hb.valid, hb.called, hb.me, hb.link, hb.hedge, hb.calls, hb.seen, hb.stated, hb.earlier,
        hb.approved, hb.stored, hb.last, hb.key⟩, ⟨hj.shape, hj.sane, hj.mine, hj.f, hj.within, hj.count, hj.len⟩, hs, hv, hl, hs4, hlen,
        fun _ _ => by rw [hP], hbf⟩ hvo hlo hT me hq hok x.check) fun v1 h3 => (spec_ok _).2 h3
  rcases h2 with h2 | h2
  · have h2' := h2
    obtain ⟨e, v, g, hP, hlen, hask, -⟩ := h2'
    rw [e, bind_tc_ok, if_pos rfl]
    obtain ⟨s4, e4, hs4⟩ := spec_imp_exists hask
    refine spec_bind (Pₘ := fun p => p = (member.Stage.Last, s4)) (by simp only [e4, bind_tc_ok, spec_ok]) fun p hp => ?_
    subst hp
    exact close .Last s4 v _ hP hs4 (by omega) ⟨hsh, hl.congr ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩, hre, K, c2, rfl, hK, hP ▸ h2,
      fun v' k' e => by cases e; exact hs4⟩
  · cases i with
    | zero => exact h2.elim
    | succ i =>
      have h2' := h2
      obtain ⟨e, hlt, v, g, hP, hlen, hask⟩ := h2'
      rw [e, bind_tc_ok, if_neg (by simp)]
      refine spec_bind (Pₘ := fun p => p.1 = x.stage ∧ Holds p.2.val v) ?_ fun p hp => ?_
      · step as ⟨a2, ha2⟩
        exact spec_bind (hask a2 (by rw [ha2, fv, hn1, Nat.mul_comm])).1 fun s4 hs4 => (spec_ok _).2 ⟨rfl, hs4⟩
      · rcases p with ⟨st, s4⟩
        obtain ⟨e1, hs4⟩ := hp
        obtain rfl : st = .Folding := e1.trans hst
        refine close .Folding s4 v _ hP hs4 (by omega) ⟨hsh, hl.congr ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩, hre, K, c2, i + 1, rfl, hK, ?_,
          fun v' k' e => by cases e; exact hs4⟩
        show FoldAt _ K (i + 1) n1.val c2 _
        rw [hn1, ← hP]; exact h2
/-- The last fold: the member echoes its view, or complains at a challenge of zero. -/
theorem last_step (hA : Answers O) {keyed : Bool} {x : member.Member} {y : Party.Member} {r : Party.Run} {K : Plan Fq}
    {c : check.Check} {P : Plan Fq} (hb : Base O keyed x y) (hj : Joined x y) (hs : Secrets x y) (hl : LinksIs O x.links y r true)
    (hv : bytes x.view.val = r.view) (hsh : r.shown = 0) (hst : x.stage = .Last) (hre : x.task.kind ≠ .Reshare) (hK : Next x y K)
    (hvo : r.vote = .none) (hlo : r.locked = false) (hT : y.task.who.T ≤ r.members.length) (me : Option Party.Identity)
    (q : links.Request) (m : Party.Request) (o : Slice U32) (γ : Array U32 16#usize) (h : check.Check.ends c o x.fresh.deref γ ⦃ e =>
      match e with
      | none => P = .stop
      | some e => ∃ u, ∃ g : List Fq → Plan Fq, P = .echo (.show u [] g) ∧ Holds e.val u ∧ u.length = 48 ∧
        ∀ (o' : Slice U32) w', Holds o'.val w' → w'.length = 48 → check.ends_meet o' ⦃ b => g w' = if b then .lock K else .stop ⦄ ⦄) :
    member.Member.after_sums x c o q γ ⦃ p => Says O keyed x (y.enter O E Ends me m r P) p.1 { p.2.1 with check := some p.2.2 } ⦄ := by
  unfold member.Member.after_sums
  refine spec_bind (late_stage_eq x.stage .Folding) fun sb hsb => ?_
  rw [if_neg (fun e => by have := hsb.1 e; rw [hst] at this; cases this)]
  refine spec_bind h fun e he => ?_
  cases e with
  | none =>
    obtain rfl : P = .stop := he
    refine spec_bind (complain_spec x) fun p hp => ?_
    rcases p with ⟨w, x1⟩
    obtain ⟨hw, rfl⟩ := hp
    refine (spec_ok _).2 ⟨rfl, rfl, hw.trans (by simp [Party.Member.enter, hlo]), ⟨hb.task, hb.valid, hb.called, hb.me, hb.link,
      hb.hedge, hb.calls, hb.seen, hb.stated, hb.earlier, hb.approved, hb.stored, hb.last, hb.key⟩, ?_⟩
    exact phase_early rfl hvo hlo ⟨hj.shape, hj.sane, hj.mine, hj.f, hj.within, hj.count, hj.len⟩ hT hs
      ⟨hsh, links_false (hl.congr ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩), rfl⟩ hv
  | some e =>
    obtain ⟨u, g, rfl, hu, h48, hg⟩ := he
    have ht : Talks O x y r true := talks_mk hb hj hl hv
    have ht' : Talks O { x with stage := .EchoedView, «local» := e } y r true :=
      ⟨ht.links, ht.sid, ht.view, ht.who, ht.f, ht.small, ht.fsmall, ht.members⟩
    refine spec_bind (echo_spec hA ht' message.ON_VIEW) fun p hp => ?_
    rcases p with ⟨w, x1⟩
    obtain ⟨st, hst', hw, rfl⟩ := hp
    have e1 : ((message.ON_VIEW : U8) : ℕ) = 1 := by simp [message.ON_VIEW]
    rw [e1] at hst' hw
    have en : y.enter O E Ends me m r (.echo (.show u [] g)) = y.echo O { r with plan := .echo (.show u [] g) } 1 := by
      simp only [Party.Member.enter, Party.Member.echoKind, hlo, Bool.false_eq_true, ↓reduceIte]
    rw [en]
    refine (spec_ok _).2 ⟨rfl, rfl, hw, ⟨hb.task, hb.valid, hb.called, hb.me, hb.link, hb.hedge, hb.calls, hb.seen,
      congrArg some hst', hb.stated, hb.approved, hb.stored, hb.last, hb.key⟩, ?_⟩
    exact phase_early rfl hvo hlo ⟨hj.shape, hj.sane, hj.mine, hj.f, hj.within, hj.count, hj.len⟩ hT hs
      ⟨hsh, links_false (hl.congr ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩), .inr ⟨u, g, rfl, hre, hu, h48, K, hK, hg⟩⟩ hv
/-- After the sums of a fold, the challenge comes first. -/
theorem fold_tail (hA : Answers O) {keyed : Bool} {x : member.Member} {y : Party.Member} {r : Party.Run} {c : check.Check}
    (hst : x.stage ≠ .Products) (hc : x.check = some c) (me : Option Party.Identity) (val : alloc.vec.Vec U32) (q : links.Request)
    (m : Party.Request) (a : Array U8 64#usize) (ha : bytes a.val = r.view) (f : Engine.Ext Fq → Plan Fq)
    (h : ∀ γ (V : Array U8 64#usize), ExtIs γ (O.challenge r.view) →
      bytes V.val = O.view r.view 14 (Party.pack (List.ofFn (O.challenge r.view))) →
      member.Member.after_sums { x with view := V, check := none } c val.deref q γ ⦃ p => Says O keyed x
        (y.enter O E Ends me m { r with view := O.view r.view 14 (Party.pack (List.ofFn (O.challenge r.view))) } (f (O.challenge r.view)))
        p.1 { p.2.1 with check := some p.2.2 } ⦄) :
    sumsTail x val q a ⦃ r' x' => Gives O keyed x y (.ok (y.enter O E Ends me m r (.coin f))) r' x' ⦄ := by
  unfold sumsTail
  refine spec_bind (late_stage_eq x.stage .Products) fun sb hsb => ?_
  rw [if_neg (fun e => hst (hsb.1 e))]
  refine spec_bind (draw_spec hA _) fun p hp => ?_
  rcases p with ⟨γ, x1⟩
  obtain ⟨hγ, V, hV, rfl⟩ := hp
  have h1 := h γ V (by rw [← ha]; exact hγ) (by rw [← ha]; exact hV)
  show (match x.check with
    | none => _
    | some c => member.Member.after_sums { x with view := V, check := none } c val.deref q γ >>= _) ⦃ _ ⦄
  rw [hc]
  exact spec_bind h1 fun p hp => (spec_ok _).2 hp
theorem sums_folding (hW : Words64) (hA : Answers O) {keyed x y r} (me : Option Party.Identity) (b : Slice U8)
    (hi : Inv O keyed x y) (he : Early y r) (hb : b.val.length < 2 ^ 32) (hs : x.stage = .Folding ∨ x.stage = .Last) :
    member.Member.sums x b ⦃ r' x' => Gives O keyed x y (y.run O E Ends me r 3 (bytes b.val)) r' x' ⦄ := by
  obtain ⟨hb, hj, hT, hs', hbf, hv⟩ := early_facts hi he
  obtain ⟨hsh, hbf⟩ := hbf
  rcases hs with hs | hs <;> rw [hs] at hbf <;> simp only at hbf
  · obtain ⟨hl, hre, K, c, i, hc, hK, hf, hloc⟩ := hbf
    cases i with
    | zero => exact hf.elim
    | succ i =>
      obtain ⟨-, hn, v, f, hp, hlen, hask⟩ := hf
      refine sums_head hA me b hi he hl hv hp (hloc _ _ hp) (by omega) fun val o q m a hval hol hq hok hva => ?_
      refine fold_tail hA (r := { r with view := O.view r.view 3 (Party.pack o) }) (by simp [hs]) hc me val q m a hva _ fun γ V hγ hV => ?_
      exact fold_step hW hA (x := { x with view := V, check := none })
        (r := { r with view := O.view (O.view r.view 3 (Party.pack o)) 14 (Party.pack (List.ofFn (O.challenge (O.view r.view 3 (Party.pack o))))) })
        ⟨hb.task, hb.valid, hb.called, hb.me, hb.link, hb.hedge, hb.calls, hb.seen, hb.stated, hb.earlier, hb.approved, hb.stored, hb.last,
          hb.key⟩
        ⟨hj.shape, hj.sane, hj.mine, hj.f, hj.within, hj.count, hj.len⟩ hs' (hl.congr ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩) hV hsh hs hre hK hn
        he.2.1 he.2.2 hT me hq hok _ γ fun a ha => (hask a ha).2 _ o γ _ (by simpa using hval) (hol.trans hlen) hγ
  · obtain ⟨hl, hre, K, c, hc, hK, hf, hloc⟩ := hbf
    obtain ⟨-, v, f, hp, hlen, -, hends⟩ := hf
    refine sums_head hA me b hi he hl hv hp (hloc _ _ hp) (by omega) fun val o q m a hval hol hq hok hva => ?_
    refine fold_tail hA (r := { r with view := O.view r.view 3 (Party.pack o) }) (by simp [hs]) hc me val q m a hva _ fun γ V hγ hV => ?_
    exact last_step hA (x := { x with view := V, check := none })
      (r := { r with view := O.view (O.view r.view 3 (Party.pack o)) 14 (Party.pack (List.ofFn (O.challenge (O.view r.view 3 (Party.pack o))))) })
      ⟨hb.task, hb.valid, hb.called, hb.me, hb.link,
      hb.hedge, hb.calls, hb.seen, hb.stated, hb.earlier, hb.approved, hb.stored, hb.last, hb.key⟩
      ⟨hj.shape, hj.sane, hj.mine, hj.f, hj.within, hj.count, hj.len⟩ hs' (hl.congr ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩) hV hsh hs hre hK
      he.2.1 he.2.2 hT me q m _ γ (hends _ o γ _ (by simpa using hval) (hol.trans hlen) hγ)
theorem again_spec (hW : Words64) (hA : Answers O) {keyed x y r} (me : Option Party.Identity) (me' : Option task.Identity)
    (b : Slice U8) (hi : Inv O keyed x y) (he : Early y r) (hb : b.val.length < 2 ^ 32) (hs : Multiplying x.stage) :
    member.Member.handle_early x me' 4#u8 b ⦃ r' x' => Gives O keyed x y (y.run O E Ends me r 4 (bytes b.val)) r' x' ⦄ := by
  obtain ⟨hb, hj, hT, hs', hbf, hv⟩ := early_facts hi he
  obtain ⟨hl, v, k, hp, hloc, hlen⟩ := multiplying_sum hbf hs
  have ht : Talks O x y r true := talks_of hi he.1 hl hv
  rw [handle_early_four]
  refine spec_bind (requested_spec ht b 0#usize) fun res hres => ?_
  rw [run_again y r me _ he.2.2 hp]
  cases res with
  | Ok q =>
    obtain ⟨m, hm, hq, hok⟩ := hres
    have hm' : Party.request (bytes b.val) 0 r.members y.batch.f = some m := hm
    rw [hm']
    refine spec_bind (parts_spec hW hA ht hb.last v hloc hlen q m hq hok) fun o ho => ?_
    rw [spec_ok]
    exact ⟨rfl, rfl, ho, hi⟩
  | Err e =>
    obtain ⟨rfl, hm⟩ := hres
    have hm' : Party.request (bytes b.val) 0 r.members y.batch.f = none := hm
    rw [hm', spec_ok]
    exact ⟨rfl, rfl, rfl, hi⟩
theorem echoed_view_spec (hW : Words64) (hA : Answers O) (hlock : LockSpec O) {keyed x y r} (me : Option Party.Identity)
    (b : Slice U8) (hi : Inv O keyed x y) (he : Early y r) (hb : b.val.length < 2 ^ 32) (hs : x.stage = .EchoedView) :
    member.Member.echoed_view x b ⦃ r' x' => Gives O keyed x y (y.run O E Ends me r 5 (bytes b.val)) r' x' ⦄ := by
  obtain ⟨hb, hj, hT, hs', hbf, hv⟩ := early_facts hi he
  obtain ⟨hsh, hbf⟩ := hbf
  rw [hs] at hbf; simp only at hbf
  obtain ⟨hl, hcase⟩ := hbf
  have ht : Talks O x y r false := talks_of hi he.1 hl hv
  have hkeys : ∀ i ∈ r.members, 1 ≤ i ∧ i ≤ x.task.committee.keys.val.length := fun i hi => ⟨(ht.members.2 i hi).1, (ht.members.2 i hi).2.2⟩
  unfold member.Member.echoed_view
  refine spec_bind (topic_spec ht message.ON_VIEW) fun t htp => ?_
  refine spec_bind (links_quorum_spec hW hA hl x.task.committee ht.who t _ htp b (by omega) hkeys) fun q hq => ?_
  obtain ⟨k, hk⟩ : ∃ k, r.plan = .echo k := by
    rcases hcase with ⟨-, K, -, hp⟩ | ⟨u, g, hp, -⟩ <;> exact ⟨_, hp⟩
  rw [run_echoed y r me _ he.2.2 hk]
  have e1 : ((message.ON_VIEW : U8) : ℕ) = 1 := by simp [message.ON_VIEW]
  rw [e1] at hq
  split
  · rename_i hq'
    rw [if_pos (hq.1 hq')]
    simp only [lift, bind_tc_ok]
    refine spec_bind (hA.view x.view message.ECHOED _) fun a ha => ?_
    have hva : bytes a.val = O.view r.view 5 [] := by rw [ha, ← hv]; simp [message.ECHOED]; rfl
    refine spec_bind (work_kind_eq x.task.kind task.Kind.Reshare) fun kb hkb => ?_
    split
    · rename_i hkt
      have hre : x.task.kind = .Reshare := hkb.1 hkt
      obtain ⟨K, hK, hk'⟩ : ∃ K, Next x y K ∧ k = .lock K := by
        rcases hcase with ⟨-, K, hK, hp⟩ | ⟨u, g, hp, hE⟩
        · rw [hk] at hp; cases hp; exact ⟨K, hK, rfl⟩
        · exact absurd hre hE.1
      subst hk'
      refine spec_bind (hlock hW hA keyed { x with view := a } y { r with view := O.view r.view 5 [] } K me ⟨[], []⟩
        (base_view hb a) (joined_view hj a) he.2.1 he.2.2 hs' (hl.congr ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩) hva hT hK hsh) fun p hp => ?_
      rcases p with ⟨v, x''⟩
      show (ok (core.result.Result.Ok v, x'') : Result _) ⦃ _ ⦄
      rw [spec_ok]
      exact hp
    · rename_i hkt
      have hre : x.task.kind ≠ .Reshare := fun h => hkt (hkb.2 h)
      obtain ⟨u, g, hk', hE⟩ : ∃ u g, k = .show u [] g ∧ Ends48 x y u g := by
        rcases hcase with ⟨h1, -⟩ | ⟨u, g, hp, hE⟩
        · exact absurd h1 hre
        · rw [hk] at hp; cases hp; exact ⟨u, g, rfl, hE⟩
      subst hk'
      refine spec_bind (copy_spec x.local) fun ends hends => ?_
      subst hends
      have ht' : Talks O { x with view := a } y { r with view := O.view r.view 5 [] } false :=
        ⟨hl.congr ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩, ht.sid, hva, ht.who, ht.f, ht.small, ht.fsmall, ht.members⟩
      refine spec_bind (show_spec hW hA ht' message.ON_ENDS x.local u hE.2.1 (by rw [hE.2.2.1]; norm_num) .ShownEnds)
        fun p hp => ?_
      rcases p with ⟨o, x''⟩
      obtain ⟨st, hst, ho, hx⟩ := hp
      show (ok (core.result.Result.Ok o, x'') : Result _) ⦃ _ ⦄
      rw [spec_ok]
      have e2 : ((message.ON_ENDS : U8) : ℕ) = 2 := by simp [message.ON_ENDS]
      rw [e2] at hst ho
      subst hx
      refine ⟨rfl, rfl, ?_, ?_⟩
      · rw [ho]; simp only [Party.Member.enter, he.2.2, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, Party.Member.showKind]; rfl
      · refine ⟨⟨hb.task, hb.valid, hb.called, hb.me, hb.link, hb.hedge, hb.calls, hb.seen, ?_, hb.stated, hb.approved, hb.stored,
          hb.last, hb.key⟩, ?_⟩
        · show some (bytes st.val) = some _
          rw [hst]; simp only [Party.Member.enter, he.2.2, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, Party.Member.showKind]; rfl
        · simp only [Party.Member.enter, he.2.2, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, Party.Member.showKind,
            Party.Member.vouch, Party.Member.at']
          exact phase_early rfl he.2.1 rfl ⟨hj.shape, hj.sane, hj.mine, hj.f, hj.within, hj.count, hj.len⟩ hT hs'
            ⟨rfl, hl.congr ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩, u, g, rfl, hE⟩ hva
  · rename_i hq'
    rw [if_neg (fun h => hq' (hq.2 h)), spec_ok]
    exact ⟨rfl, rfl, rfl, hi⟩
theorem opened_ends_spec (hW : Words64) (hA : Answers O) (hlock : LockSpec O) {keyed x y r} (me : Option Party.Identity)
    (b : Slice U8) (hi : Inv O keyed x y) (he : Early y r) (hb : b.val.length < 2 ^ 32) (hs : x.stage = .ShownEnds) :
    member.Member.opened_ends x b ⦃ r' x' => Gives O keyed x y (y.run O E Ends me r 6 (bytes b.val)) r' x' ⦄ := by
  obtain ⟨hb, hj, hT, hs', hbf, hv⟩ := early_facts hi he
  obtain ⟨hsh, hbf⟩ := hbf
  rw [hs] at hbf; simp only at hbf
  obtain ⟨hl, u, g, hp, hE⟩ := hbf
  have ht : Talks O x y r false := talks_of hi he.1 hl hv
  obtain ⟨hre, hloc, hu48, K, hK, hg⟩ := hE
  unfold member.Member.opened_ends
  refine spec_bind (opened_spec hW hA ht message.ON_ENDS u hloc (by omega) b (by omega)) fun p hp' => ?_
  rcases p with ⟨res, x1⟩
  have e2 : ((message.ON_ENDS : U8) : ℕ) = 2 := by simp [message.ON_ENDS]
  rw [e2] at hp'
  revert hp'
  cases hop : y.opened O r 2 u (bytes b.val) with
  | none =>
    intro hp'; obtain ⟨rfl, rfl⟩ := hp'
    simp only [run_opened y r me _ he.2.2 hp, hop]
    refine spec_bind (Pₘ := fun cf => cf = .Break (.Err .TooFew)) (by rw [tb_branch_err, spec_ok]) fun cf hcf => ?_
    subst hcf
    refine spec_bind (Pₘ := fun z => z = .Err .TooFew) (by rw [tb_residual_err, spec_ok]) fun z hz => ?_
    subst hz
    rw [spec_ok]
    exact ⟨rfl, rfl, rfl, hi⟩
  | some o =>
    rintro ⟨vals, v', rfl, hvals, hv', rfl⟩
    simp only [run_opened y r me _ he.2.2 hp, hop]
    refine spec_bind (Pₘ := fun cf => cf = .Continue vals) (by rw [tb_branch_ok, spec_ok]) fun cf hcf => ?_
    subst hcf
    have ho48 : o.length = 48 := by rw [opened_length hop, hu48]
    refine spec_bind (hg (alloc.vec.Vec.deref vals) o (by simpa using hvals) ho48) fun mb hmb => ?_
    rw [hmb]
    cases mb with
    | true =>
      rw [if_pos rfl, if_pos rfl]
      refine spec_bind (hlock hW hA keyed { x with view := v' } y { r with view := O.view r.view 6 (Party.pack o) } K me ⟨[], []⟩
        (base_view hb v') (joined_view hj v') he.2.1 he.2.2 hs' (hl.congr ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩) hv' hT hK hsh) fun p hp => ?_
      rcases p with ⟨w, x''⟩
      show (ok (core.result.Result.Ok w, x'') : Result _) ⦃ _ ⦄
      rw [spec_ok]; exact hp
    | false =>
      rw [if_neg (by simp), if_neg (by simp)]
      refine spec_bind (complain_spec _) fun p hp => ?_
      rcases p with ⟨w, x''⟩
      obtain ⟨hw, rfl⟩ := hp
      show (ok (core.result.Result.Ok w, _) : Result _) ⦃ _ ⦄
      rw [spec_ok]
      refine ⟨rfl, rfl, ?_, ⟨hb.task, hb.valid, hb.called, hb.me, hb.link, hb.hedge, hb.calls, hb.seen, hb.stated, hb.earlier,
        hb.approved, hb.stored, hb.last, hb.key⟩, ?_⟩
      · rw [hw]; simp [Party.Member.enter, he.2.2]
      · simp only [Party.Member.enter, Party.Member.at']
        exact phase_early rfl he.2.1 he.2.2 ⟨hj.shape, hj.sane, hj.mine, hj.f, hj.within, hj.count, hj.len⟩ hT hs'
          ⟨hsh, hl.congr ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩, rfl⟩ hv'
theorem vote_spec (hW : Words64) (hA : Answers O) {keyed x y r} (me : Option Party.Identity) (me' : Option task.Identity)
    (b : Slice U8) (hi : Inv O keyed x y) (he : Early y r) (hs : Undecided x.stage ∨ x.stage = .Complained) :
    member.Member.handle_early x me' 8#u8 b ⦃ r' x' => Gives O keyed x y (y.run O E Ends me r 8 (bytes b.val)) r' x' ⦄ := by
  obtain ⟨hb, hj, hT, hs', hbf, hv⟩ := early_facts hi he
  obtain ⟨p, hl⟩ := before_links hbf
  have ht : Talks O x y r p := talks_of hi he.1 hl hv
  unfold member.Member.handle_early
  split
  all_goals try (rename_i heq; exact absurd heq (by decide))
  refine spec_bind (echo_spec hA (ht.with_stage .Voted) message.ON_VOTE) fun q hq => ?_
  rcases q with ⟨o, x'⟩
  obtain ⟨st, hst, ho, hx⟩ := hq
  show (ok (core.result.Result.Ok o, x') : Result _) ⦃ _ ⦄
  rw [spec_ok, run_vote y r me _ he.2.2]
  have e7 : ((message.ON_VOTE : U8) : ℕ) = 7 := by simp [message.ON_VOTE]
  rw [e7] at hst ho
  refine ⟨by rw [hx], by rw [hx], ?_, ?_⟩
  · rw [ho]; rfl
  · subst hx
    refine ⟨⟨hb.task, hb.valid, hb.called, hb.me, hb.link, hb.hedge, hb.calls, hb.seen, ?_, hb.stated, hb.approved, hb.stored,
      hb.last, hb.key⟩, ?_⟩
    · show some (bytes st.val) = some _
      rw [hst]; rfl
    · show Joined _ _ ∧ _ ≤ _ ∧ (_ = member.Stage.Voted ∧ Secrets _ _ ∧ LinksIs O _ _ _ false)
      exact ⟨⟨hj.shape, hj.sane, hj.mine, hj.f, hj.within, hj.count, hj.len⟩, hT, rfl, hs',
        links_false (hl.congr ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩)⟩
theorem rounds_of_lock (hlock : LockSpec O) : RoundsSpec O := fun hW hA _ x y r me b hi he hb =>
  ⟨fun hs => by rcases hs with hs | hs | hs
                · exact sums_products hW hA me b hi he hb hs
                · exact sums_folding hW hA me b hi he hb (.inl hs)
                · exact sums_folding hW hA me b hi he hb (.inr hs),
   fun me' hs => again_spec hW hA me me' b hi he hb hs,
   fun hs => echoed_view_spec hW hA hlock me b hi he hb hs,
   fun hs => opened_ends_spec hW hA hlock me b hi he hb hs,
   fun me' hs => vote_spec hW hA me me' b hi he hs⟩
theorem voted_spec : VotedSpec O := by
  intro hW hA keyed x y r me b hi hp hc hb
  obtain ⟨hbs, hph⟩ := hi
  have hph' := hph
  unfold Phase at hph'; rw [hp] at hph'
  obtain ⟨hj, hT, hr⟩ := hph'
  rw [hc] at hr
  obtain ⟨hst, hsec, hl⟩ := hr
  let r0 : Party.Run := { r with view := bytes x.view.val }
  have hl0 : LinksIs O x.links y r0 false := hl.congr ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩
  have ht : Talks O x y r0 false := talks_mk hbs hj hl0 rfl
  unfold member.Member.voted
  refine spec_bind (topic_spec ht message.ON_VOTE) fun t htp => ?_
  have hkeys : ∀ i ∈ r0.members, 1 ≤ i ∧ i ≤ x.task.committee.keys.val.length := fun i hi => ⟨(ht.members.2 i hi).1, (ht.members.2 i hi).2.2⟩
  refine spec_bind (links_quorum_spec hW hA hl0 x.task.committee ht.who t _ htp b (by omega) hkeys) fun q hq => ?_
  rw [handle_voted y r me _ hp hc]
  have e7 : ((message.ON_VOTE : U8) : ℕ) = 7 := by simp [message.ON_VOTE]
  rw [e7, quorum_vote] at hq
  split
  · rename_i hq'
    rw [if_pos (hq.1 hq')]
    simp only [lift, bind_tc_ok]
    refine spec_bind (Pₘ := fun d : Slice U8 => d.val = x.seed.val) (by
      simp [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFullSlice.index]) fun sd esd => ?_
    refine spec_bind (Rust.extend_spec _ _ ?_) fun v hv => ?_
    · have := Rust.usize_big; simp [alloc.slice.Slice.into_vec, Array.make, esd]; omega
    rw [spec_ok]
    refine ⟨rfl, rfl, ?_, ?_⟩
    · rw [hv, esd]; simp [alloc.slice.Slice.into_vec, Array.make, message.SEED, hsec.1]; rfl
    · refine ⟨⟨hbs.task, hbs.valid, hbs.called, hbs.me, hbs.link, hbs.hedge, hbs.calls, hbs.seen, hbs.stated, hbs.earlier,
        hbs.approved, hbs.stored, hbs.last, hbs.key⟩, ?_⟩
      exact ⟨⟨hj.shape, hj.sane, hj.mine, hj.f, hj.within, hj.count, hj.len⟩, hT, rfl⟩
  · rename_i hq'
    rw [if_neg (fun h => hq' (hq.2 h)), spec_ok]
    exact ⟨rfl, rfl, rfl, hbs, hph⟩
theorem attest_step : AttestSpec O := by
  exact fun _ hA _ x y me b hi _ => attest_spec hA x y hi.1.stated hi.1.earlier me b
end Refine.Gyre
