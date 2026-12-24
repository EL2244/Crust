import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.Guard
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.GuardAhead
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.Still
/-! # With no collision the guard never acts: the steps of a machine -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Guard
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open MoulinHelped.Sealed.OnBytes.Guard (sizeAt size_at)
variable {G : Setup} {α β : Type} {W : Wire G} {g : Tbl G} {R : Kept W} {s s' : Mid G} {i : Party G}

theorem depth_eq {a : Proc G} (b : a.memory.batch.isSome) : a.depth = a.past.length + 1 := by simp [Proc.depth, b]
/-- A live party that leaves its run early has not passed that point. -/
def Stays (i : Party G) (a : Proc G) : Prop := a.live → (isBatch a.t → i ∉ a.t.holders → Ahead a.t i (a.past.length + 1) a.memory) ∧
  (isMove a.t → i ∉ a.t.receivers → a.past.length ≤ 3)
theorem pool_some {m : Memory G} {b p} (e : pool m = some (b, p)) : m.phases 0 = some b := by
  unfold pool at e
  rcases c : m.phases 0 with _ | b' <;> rw [c] at e
  · cases e
  · obtain ⟨_, -, u⟩ := Option.map_eq_some_iff.1 e; cases u; rfl
variable (W) in
/-- The run b of a four-round phase waits on the context v, where its party has sent. -/
def Hangs (s : Mid G) (i : Party G) (t : Task G) (b : Phase G) (v : Dig) : Prop := ∀ next ∈ b.wait, ∃ f y l n, b.log = (f, y) :: l ∧ Staged n (.send f next) ∧
  (s.spoke.lookup (v, i)).isSome ∧ ∃ N th, At W s.seen th N ∧ N.t = t ∧ Loop s.seen th (attemptsOf b) n (liveOf (attemptsOf b) f.step) v
theorem Hangs.mono {t b v} (h : Hangs W s i t b v) (e : Ext g R s s') : Hangs W s' i t b v := fun k m =>
  let ⟨f, y, l, n, a₁, a₂, a₃, N, th, b₁, b₂, b₃⟩ := h k m
  ⟨f, y, l, n, a₁, a₂, e.spoke _ a₃, N, th, Rung.mono b₁ e.seen, b₂, b₃.mono e.seen⟩
theorem fit_at {t : Task G} {ts v n N th} {o : Outgoing G OutputShares} {next : Broadcast G → (Party G → Vals) → PostCommit G β} (st : Staged n (.send o next))
    (c₁ : At W s.seen th N) (e : N.t = t) (c₂ : Loop s.seen th ts n (liveOf ts o.step) v) : Fit W s.seen v (.inr (t.signers, sizeOf t ts o.step, o.step matches .accept _)) := by
  obtain rfl : stageOf o.step = n := st.1
  subst e
  exact .inr ⟨_, _, _, _, _, c₁, c₂, by rw [size_at]; cases o.step <;> rfl⟩
variable (g R) in
/-- A process before round 2 holds what its start read and sent. After it, its hash has a node that fixes its names. -/
structure Placed (s : Mid G) (i : Party G) (a : Proc G) (κ : Ring G) (sent : (Party G → Ct) × Bytes × Bytes) : Prop where
  (mem : i ∈ everyone a.t) (sane : isBatch a.t → Sane a.memory) (after : a.waits → a.memory.batch.isSome)
  fresh : a.memory.batch = none → a.past = [] ∧ (∃ y, heldIn W (R i) i a.t a.parts = some (y, κ)) ∧ (.inr (.inl (i, a.source)), a.nonce) ∈ s.seen ∧
    s.seen.Lists a.t a.parts sent.2 ∧ ∀ j ∈ mates i a.t, sent.1 j = cipher g i ⟨bare a.t, a.parts, W.keyIn (listing a.t sent.2 j) j⟩ a.source j
  node : a.memory.batch.isSome → ∃ N, At W s.seen a.th N ∧ N.t = a.t ∧ N.rid = a.rid ∧ N.first = a.first ∧ N.d = a.past.length ∧
    Ringed W s.seen (cipher g i) (madeAt g) (R i) i a.t N.u N.row κ
  gave : a.live → a.waits → 2 ≤ a.depth → s.Gave .view a.th i
  (titled : Titled W s.seen a.t a.parts) (new : κ.new = a.t.receivers) (stays : Stays i a)
  quick : ∀ k, (a.quick k).isSome → isBatch a.t ∧ ∃ b, a.memory.phases (k + 1) = some b ∧ Hangs W s i a.t b (a.phase k).2
variable {a : Proc G} {κ : Ring G} {sent : (Party G → Ct) × Bytes × Bytes}
theorem Placed.mono (h : Placed g R s i a κ sent) (e : Ext g R s s') : Placed g R s' i a κ sent :=
  ⟨h.mem, h.sane, h.after, fun u => let ⟨x, y, z, v, w⟩ := h.fresh u; ⟨x, y, e.seen z, v.mono e.seen, w⟩,
    fun u => let ⟨N, c, x, y, z, v, r⟩ := h.node u; ⟨N, Rung.mono c e.seen, x, y, z, v, by simpa using r.mono e.seen []⟩,
    fun x y z => e.gave _ _ _ (h.gave x y z), h.titled.mono e.seen, h.new, h.stays, fun k u => let ⟨c, b, x, y⟩ := h.quick k u; ⟨c, b, x, y.mono e⟩⟩
theorem Placed.grow (h : Placed g R s i a κ sent) {R' : Kept W} (u : ∀ j, ∃ x, R' j = R j ++ x) : Placed g R' s i a κ sent := by
  obtain ⟨l, e⟩ := u i
  exact ⟨h.mem, h.sane, h.after, fun u => let ⟨x, ⟨y, v⟩, z, w⟩ := h.fresh u; ⟨x, ⟨y, e ▸ held_append v l⟩, z, w⟩,
    fun u => let ⟨N, c, x, y, z, v, r⟩ := h.node u; ⟨N, c, x, y, z, v, e ▸ r.mono (List.Subset.refl _) l⟩, h.gave, h.titled, h.new, h.stays, h.quick⟩
theorem Placed.dead (h : Placed g R s i a κ sent) : Placed g R s i { a with live := false } κ sent :=
  ⟨h.mem, h.sane, h.after, h.fresh, h.node, nofun, h.titled, h.new, nofun, h.quick⟩
theorem Placed.aged (h : Placed g R s i a κ sent) (n) : Placed g R s i { a with age := n } κ sent :=
  ⟨h.mem, h.sane, h.after, h.fresh, h.node, h.gave, h.titled, h.new, h.stays, h.quick⟩
theorem still_batch {t : Task G} (b : isBatch t) : ¬ isMove t ∧ t.receivers = ∅ := by cases t <;> first | exact ⟨nofun, rfl⟩ | cases b
theorem Placed.plain (h : Placed g R s i a κ sent) (bt : isBatch a.t) : κ.new = ∅ := h.new.trans (still_batch bt).2
/-- A party with a run past the commit point is a holder. -/
theorem Placed.holder (h : Placed g R s i a κ sent) (bt : isBatch a.t) {n} (c : (a.memory.phases n).isSome) {a' : Proc G} (e : a'.t = a.t) (e' : a'.live = a.live) : Stays i a' := fun u =>
  ⟨fun _ o => (by have := ((h.stays (e' ▸ u)).1 bt (e ▸ o)).1 n; rw [this] at c; cases c), fun m => ((still_batch bt).1 (e ▸ m)).elim⟩
theorem tagging_batch {t : Task G} (b : isBatch t) (d) : tagging t d = taggers t d := by cases t <;> first | rfl | cases b
theorem everyone_batch {t : Task G} (b : isBatch t) : everyone t = t.parties := by cases t <;> first | exact union_empty _ | cases b
theorem kind_rid {v N} {l : Seen G} (c : At W l v N) : Kind W l N.rid (!isBatch N.t) := ⟨_, _, rfl, .inl (Rung.named c)⟩
theorem kind_first {v N} {l : Seen G} (c : At W l v N) : Kind W l N.first (!isBatch N.t) := ⟨_, _, rfl, .inr ⟨_, _, _, _, Rung.root c⟩⟩
theorem kind_at {v N} {l : Seen G} (c : At W l v N) : Kind W l v (!isBatch N.t) := ⟨_, _, rfl, .inr ⟨_, _, _, _, c⟩⟩
theorem Placed.proper (h : Placed g R s i a κ sent) (b : a.memory.batch.isSome) : Proper g R s.seen ((.view, a.th, i), tagging a.t a.depth, κ) :=
  let ⟨N, c, x, _, _, v, r⟩ := h.node b; .inl ⟨rfl, N, c, by rw [x, v, depth_eq b], x ▸ r⟩
theorem Placed.kinds (h : Placed g R s i a κ sent) (b : a.memory.batch.isSome) : Kind W s.seen a.rid (!isBatch a.t) ∧ Kind W s.seen a.first (!isBatch a.t) :=
  let ⟨_, c, x, y, z, _⟩ := h.node b; ⟨x ▸ y ▸ kind_rid c, x ▸ z ▸ kind_first c⟩
theorem Placed.role (h : Placed g R s i a κ sent) (b : a.memory.batch.isSome) : Role W s.seen a.rid κ.new :=
  let ⟨N, c, x, y, _⟩ := h.node b; ⟨N.t, N.u, y ▸ Rung.named c, x ▸ h.new⟩
/-- The node after one more reply. -/
theorem Placed.next (h : Placed g R s i a κ sent) (b : a.memory.batch.isSome) {r list th} (u : (.inl (.view a.th r list), th) ∈ s.seen) {m : Memory G}
    (c : m.batch.isSome) (sane : isBatch a.t → Sane m ∧ ∀ j, m.phases (j + 1) = a.memory.phases (j + 1)) (live : Bool) (gave : live → waiting m → s.Gave .view th i)
    (stays : Stays i { a with th := th, past := r :: a.past, memory := m, live := live }) :
    Placed g R s i { a with th := th, past := r :: a.past, memory := m, live := live } κ sent :=
  let ⟨N, n, x, y, z, v, w⟩ := h.node b
  ⟨h.mem, fun b => (sane b).1, fun _ => c, fun e => (by rw [show m.batch = none from e] at c; cases c),
    fun _ => ⟨{ N with d := N.d + 1 }, Rung.next n u, x, y, z, congrArg (· + 1) v, w⟩, fun x y _ => gave x y, h.titled, h.new, stays,
    fun k q => let ⟨c, y⟩ := h.quick k q; ⟨c, by dsimp only; rw [(sane c).2]; exact y⟩⟩
/-- A change of run k + 1, and of its context and kept message. -/
theorem Placed.set (h : Placed g R s i a κ sent) (bt : isBatch a.t) (b₀ : a.memory.batch.isSome) {n} (c₀ : (a.memory.phases n).isSome) (k) {b : Phase G} (w : b.wait.isSome → b.log ≠ []) {v : Dig × Dig} {q}
    (u : ∀ j ≠ k, q j = a.quick j) (x : Hangs W s i a.t b v.2) :
    Placed g R s i { a with memory.phases := update a.memory.phases (k + 1) (some b), phase := update a.phase k v, quick := q } κ sent := by
  refine ⟨h.mem, fun _ => (h.sane bt).setPhase b₀ _ w, fun _ => b₀, h.fresh, h.node, fun x y z => h.gave x (by simpa [Proc.waits] using y) z,
    h.titled, h.new, h.holder bt c₀ rfl rfl, fun j m => ⟨bt, ?_⟩⟩
  by_cases c : j = k
  · subst c; exact ⟨b, update_self .., by simpa using x⟩
  · dsimp only at m ⊢; rw [update_of_ne (by omega), update_of_ne c]; exact (h.quick j (u j c ▸ m)).2
/-- A change of the ready run that keeps its steps. -/
theorem Placed.zero (h : Placed g R s i a κ sent) (bt : isBatch a.t) {b b' : Phase G} (e : a.memory.phases 0 = some b) (w : b'.wait = b.wait) (w' : b'.log = b.log) :
    Placed g R s i { a with memory.phases := update a.memory.phases 0 (some b') } κ sent :=
  have b₀ := (h.sane bt).after 0 (by rw [e]; rfl)
  ⟨h.mem, fun _ => (h.sane bt).setPhase b₀ 0 (by rw [w, w']; exact (h.sane bt).phase 0 b e), fun _ => b₀, h.fresh, h.node,
    fun x y z => h.gave x (by simpa [Proc.waits, e, w] using y) z, h.titled, h.new,
    h.holder bt (n := 0) (by rw [e]; rfl) rfl rfl, fun j m => by dsimp only; rw [update_of_ne j.succ_ne_zero]; exact h.quick j m⟩

/-! ## Batches -/
theorem only_needs {l : Seen G} {D : Form G Unit} {rid u v} (k : Kind W l rid false ∧ κ.new = ∅) (x : Need G) : Only (Free W l) (old κ (needs i D rid u v x)) := by
  rcases x with _ | ⟨_, _, _ | _⟩ | _ | _
  exacts [⟨trivial, fun _ => trivial⟩, ⟨k, fun _ => ⟨trivial, fun _ => trivial⟩⟩, ⟨k, fun _ => ⟨trivial, fun _ => trivial⟩⟩, trivial,
    ⟨trivial, fun _ => trivial⟩]
theorem only_old {Z : Type} {V : Z → Type} {P} {p : Prog Z V α} (n : NoDraw p) {r : (z : Z) → Steps G (V z)} (h : ∀ z, Only P (old κ (r z))) :
    Only P (old κ (p.via r)) := by
  induction p with
  | ret a => trivial
  | draw => exact n.elim
  | ask z k ih => exact (old_bind κ (r z) fun v => (k v).via r) ▸ Only.bind (h z) fun v => ih v (n v)
variable {D : Form G Unit} {l : Shares G}
theorem fine_inner (f : Fair g R s) (k : Kind W s.seen a.rid false ∧ κ.new = ∅) {c u v n x} {P : Out G × Memory G → Prop} (h : Leaves P (Sessions.step D.level i l c a.memory n x))
    (hP : ∀ y tags, P y → P ((y.1.1, tags), y.2) := by exact fun _ _ u => u) : Fine g R i (old κ (a.inner i D l c u v n x)) s fun y _ => P y := by
  refine .calm f (List.Subset.refl _) ?_ (OnBytes.Guard.leaves_via (Rule.leaves_bind (OnBytes.Guard.leaves_via h _) fun y u => ?_) _)
  · rw [Proc.inner, old_bind]
    refine Only.bind (only_old (still_step ..).1 (only_needs k)) fun y => ?_
    dsimp only; split
    · split_ifs
      · rw [old_bind, old_each]; exact Only.bind (only_each fun _ => by exact ⟨trivial, fun _ => trivial⟩) fun _ => trivial
      · trivial
    · trivial
  · dsimp only; split
    · split_ifs
      exacts [Rule.leaves_bind (Rule.leaves_true _) fun _ _ => hP y _ u, hP y _ u]
    · exact hP y _ u
theorem leaves_when {Z : Type} {U : Z → Type} {p : Prog Z U α} {P P' : α → Prop} {c : Prop} (h : Leaves P p) (h' : c → Leaves P' p) : Leaves (fun y => P y ∧ (c → P' y)) p := by
  induction p with
  | ret => exact ⟨h, h'⟩
  | draw q k ih => exact fun b => ih b (h b) fun o => h' o b
  | ask z k ih => exact fun v => ih v (h v) fun o => h' o v
theorem fine_plain (f : Fair g R s) {x : Want G} (h : Free W s.seen (.old κ x)) : Fine g R i (old κ (want x)) s fun _ _ => True :=
  fine_free f (List.Subset.refl _) h
theorem Fine.obind {p : Steps G α} {f : α → Steps G β} {Q Q'} (h : Fine g R i (old κ p) s Q) (h' : ∀ a s', Ext g R s s' → Q a s' → Fine g R i (old κ (f a)) s' Q') :
    Fine g R i (old κ (p >>= f)) s Q' := by rw [old_bind]; exact h.bind h'
theorem Placed.drop (h : Placed g R s i a κ sent) (w) : Fine g R i (old κ (a.drop w)) s fun y s' => ∀ b ∈ y, Placed g R s' i b.2 κ sent :=
  .ret fun _ e => by cases e; exact h.dead
theorem fine_asked (f : Fair g R s) {n} {p : PostCommit G β} (h : Staged n p) : Fine g R i (old κ ((asked p).via (want <| .ora ·))) s fun q _ => Staged n q :=
  .calm f (List.Subset.refl _) (only_old (still_asked p).1 fun _ => ⟨trivial, fun _ => trivial⟩) (OnBytes.Guard.leaves_via (OnBytes.Guard.leaves_via h.asked _) _)
theorem fine_send (f : Fair g R s) (h : Placed g R s i a κ sent) (bt : isBatch a.t) (b₀ : a.memory.batch.isSome) {n₀} (c₀ : (a.memory.phases n₀).isSome) (k) (b : Phase G) {v o next n N th}
    (st : Staged n (.send o next)) (c₁ : At W s.seen th N) (e₀ : N.t = a.t) (c₂ : Loop s.seen th (attemptsOf b) n (liveOf (attemptsOf b) o.step) v) :
    Fine g R i (old κ (a.padded i k b v o next)) s fun y s' => ∀ b ∈ y, Placed g R s' i b.2 κ sent :=
  Fine.obind (fine_padded f (fit_at st c₁ e₀ c₂) (h.plain bt)) fun _ _ e u => .ret fun _ m => by
    cases m
    exact (h.mono e).set bt b₀ c₀ k (fun _ => List.cons_ne_nil _ _) (fun j c => update_of_ne c ..) fun _ m => by
      cases m; exact ⟨_, _, _, n, rfl, st, u, _, _, Rung.mono c₁ e.seen, e₀, c₂.mono e.seen⟩
theorem fine_fast (f : Fair g R s) (bt : isBatch a.t) (h : Placed g R s i a κ sent) (k r) :
    Fine g R i (old κ (a.fast i D l k r)) s fun y s' => ∀ b ∈ y, Placed g R s' i b.2 κ sent := by
  have no {s} : Fine g R i (old κ (pure none : Steps G (Option (Word G × Proc G)))) s fun y s' => ∀ b ∈ y, Placed g R s' i b.2 κ sent := .ret nofun
  unfold Proc.fast; split
  swap; · exact no
  rename_i ts b p e
  have e₀ := pool_some (Prod.mk.inj e).2
  have b₀ := (h.sane bt).after 0 (by rw [e₀]; rfl)
  obtain ⟨N, c, x₀, -⟩ := h.node b₀
  split
  · exact no
  rename_i fr
  have ne : ts ≠ [] := (not_not.1 fr).2.2.2.1
  refine Fine.obind (fine_hash _) fun v _ e₁ u₁ => Fine.obind (fine_asked (e₁.fair f) (staged_fast i b.transcript.task p ts r.msg)) fun o _ e₂ u₂ => ?_
  split
  swap; · exact no
  rename_i o next
  have x := e₁.trans e₂
  have at' (y : List (Broadcast G)) (o) : attemptsOf (⟨i, ⟨b.transcript.task, { request := (ts, r.msg), fast := true } :: y⟩, o, [], none, none⟩ : Phase G) = ts := by
    simp [attemptsOf, ne]
  have hz := (h.mono x).zero bt (b' := { b with result := some (some { p with image := fun τ => if τ ∈ ts then none else p.image τ }) }) e₀ rfl rfl
  have w : ∃ A im, o.step = .w A im := by have := u₂.1; cases e : o.step <;> simp_all [stageOf]
  obtain ⟨A, im, w⟩ := w
  refine fine_send (a := { a with memory.phases := _, phase := update a.phase k (v, v) }) (x.fair f)
    ⟨hz.mem, hz.sane, hz.after, hz.fresh, hz.node, hz.gave, hz.titled, hz.new, hz.stays, fun j m => ⟨bt, ?_⟩⟩ bt b₀ (n₀ := 0) (by simp) k _ u₂ (Rung.mono c x.seen) x₀
    (by rw [at', w]; exact .first (e₂.seen u₁))
  obtain ⟨-, b', y, z⟩ := hz.quick j m
  have : j ≠ k := fun c => by
    subst c
    have := (not_not.1 fr).1
    dsimp only at y; rw [update_of_ne j.succ_ne_zero, this] at y; cases y
  exact ⟨b', y, by dsimp only; rw [update_of_ne this]; exact z⟩
theorem fine_sum (f : Fair g R s) (bt : isBatch a.t) (h : Placed g R s i a κ sent) (k y) :
    Fine g R i (old κ (a.sum i D k y)) s fun y s' => ∀ b ∈ y, Placed g R s' i b.2 κ sent := by
  have no {s} : Fine g R i (old κ (pure none : Steps G (Option (Word G × Proc G)))) s fun y s' => ∀ b ∈ y, Placed g R s' i b.2 κ sent := .ret nofun
  unfold Proc.sum; split
  swap; · exact no
  rename_i b m _ p e
  obtain ⟨e₁, e₂, -⟩ : _ ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using e
  split
  swap; · exact no
  rename_i next o _ e'
  obtain ⟨e₃, e₄⟩ := Prod.mk.inj e'
  obtain ⟨-, b', x, hg⟩ := h.quick k (by rw [e₂]; rfl)
  cases e₁.symm.trans x
  obtain ⟨o', _, _, n, lg, st, sp, N, th, c₁, z₁, c₂⟩ := hg next e₃
  rw [lg] at e₄; cases e₄
  have b₀ := (h.sane bt).after _ (by rw [e₁]; rfl)
  have at' (y : Vals) : attemptsOf { b with transcript := ⟨b.transcript.task, { sum := y } :: b.transcript.past⟩, wait := none } = attemptsOf b := by
    simp [attemptsOf]
  have ends {s'} (e : Ext g R s s') (w : Word G) (y : Vals) : Fine g R i (old κ (pure (some (w, { a with memory.phases := (update a.memory.phases (k + 1)
      (some { b with transcript := ⟨b.transcript.task, { sum := y } :: b.transcript.past⟩, wait := none })) })) : Steps G (Option (Word G × Proc G)))) s'
      fun y s' => ∀ b ∈ y, Placed g R s' i b.2 κ sent := .ret fun _ m => by
    cases m
    have := (h.mono e).set bt b₀ (n := k + 1) (by rw [e₁]; rfl) k (b := { b with transcript := ⟨b.transcript.task, { sum := y } :: b.transcript.past⟩, wait := none }) nofun
      (v := a.phase k) (q := a.quick) (fun _ _ => rfl) nofun
    rwa [update_eq_self] at this
  refine Fine.obind (fine_asked f (st.2 _ _)) fun o₂ s₁ x₁ u₁ => ?_
  split
  swap; · exact ends x₁ _ _
  rename_i o₂ next₂
  have rest (ok : Bool) (s₂) (x₂ : Ext g R s₁ s₂) : Fine g R i (old κ (if ¬ ok then pure (some (.summed 0, { a with memory.phases := (update a.memory.phases (k + 1)
      (some { b with transcript := ⟨b.transcript.task, { sum := cut (sizeOf a.t (attemptsOf b) o.step) y } :: b.transcript.past⟩, wait := none })) })) else do
      a.padded i k { b with transcript := ⟨b.transcript.task, { sum := cut (sizeOf a.t (attemptsOf b) o.step) y } :: b.transcript.past⟩, wait := none }
        (← want (.hash (.context (a.phase k).2 o₂.step p.maskedKey (cut (sizeOf a.t (attemptsOf b) o.step) y)
          (toldOf D a.t (attemptsOf { b with transcript := ⟨b.transcript.task, { sum := cut (sizeOf a.t (attemptsOf b) o.step) y } :: b.transcript.past⟩, wait := none })
            (sizeOf a.t (attemptsOf b) o.step) o₂.step p.maskedKey (cut (sizeOf a.t (attemptsOf b) o.step) y))))) o₂ next₂)) s₂
      fun y s' => ∀ b ∈ y, Placed g R s' i b.2 κ sent := by
    have x := x₁.trans x₂
    split
    · exact ends x _ _
    refine Fine.obind (fine_hash _) fun v _ x₃ u₃ => ?_
    have x := x.trans x₃
    exact fine_send (x.fair f) (h.mono x) bt b₀ (n₀ := k + 1) (by rw [e₁]; rfl) k _ u₁ (Rung.mono c₁ x.seen) z₁ (by rw [at'] at u₃ ⊢; exact .next (c₂.mono x.seen) u₃)
  dsimp only
  split
  · rename_i rel
    have acc : (o.step matches .accept _) = true := by
      have a₁ : stageOf o.step = n := st.1; have a₂ : stageOf o₂.step = n + 1 := u₁.1
      rw [rel] at a₂
      cases e : o.step <;> simp_all [stageOf] <;> omega
    exact Fine.obind (fine_verdict (x₁.fair f) (acc ▸ fit_at st (Rung.mono c₁ x₁.seen) z₁ (c₂.mono x₁.seen)) (x₁.spoke _ sp) (h.plain bt)) fun ok s₂ x₂ _ => rest ok s₂ x₂
  · exact Fine.obind (Fine.ret (Q := fun _ _ => True) (a := true) trivial) fun ok s₂ x₂ _ => rest ok s₂ x₂
theorem fine_take (f : Fair g R s) (bt : isBatch a.t) (h : Placed g R s i a κ sent) (armed x) :
    Fine g R i (old κ (a.take i D l armed x)) s fun y s' => ∀ b ∈ y, Placed g R s' i b.2 κ sent := by
  have no {s} : Fine g R i (old κ (pure none : Steps G (Option (Word G × Proc G)))) s fun y s' => ∀ b ∈ y, Placed g R s' i b.2 κ sent := .ret nofun
  have sane := h.sane bt
  have plain : κ.new = ∅ := h.new.trans (still_batch bt).2
  have kinds {s} (h : Placed g R s i a κ sent) (b : a.memory.batch.isSome) : (Kind W s.seen a.rid false ∧ κ.new = ∅) ∧ Kind W s.seen a.first false := by
    have := h.kinds b; simp only [bt, Bool.not_true] at this; exact ⟨⟨this.1, plain⟩, this.2⟩
  have phase (k) (x : Command (types G Unit) ⊕ In G) (b : a.memory.batch.isSome) {n} (c₀ : (a.memory.phases n).isSome) {s₁} (e₁ : Ext g R s s₁) (u v) : Fine g R i (old κ (a.inner i D l 0 u v (k + 1) x)) s₁
      fun y s' => (a.quick k = none ∨ x.isLeft ∧ isSent y.1) → ∀ p, Placed g R s' i { a with memory := y.2, phase := update a.phase k p } κ sent :=
    (fine_inner (e₁.fair f) (kinds (h.mono e₁) b).1 (leaves_phase _ _ _ _ sane k _)).imp fun y _ e₂ u q p => by
      have h := h.mono (e₁.trans e₂)
      refine ⟨h.mem, fun _ => u.1, fun _ => u.2.1 ▸ b, fun c => h.fresh (u.2.1 ▸ c), fun c => h.node (u.2.1 ▸ c),
        fun x y z => h.gave x (u.2.2.1.symm.trans y) (by simpa only [Proc.depth, u.2.1] using z), h.titled, h.new, h.holder bt c₀ rfl rfl, fun j m => ⟨bt, ?_⟩⟩
      obtain ⟨-, b, x, z⟩ := h.quick j m
      have : j ≠ k := fun c => by
        subst c
        rcases q with q | q
        · dsimp only at m; rw [q] at m; cases m
        · have := u.2.2.2.2 q.1 (by rw [x]; rfl); rw [q.2] at this; cases this
      exact ⟨b, (u.2.2.2.1 j this).trans x, by dsimp only; rw [update_of_ne this]; exact z⟩
  unfold Proc.take
  split
  · exact no
  rename_i live
  have live : a.live := by simpa using live
  cases x with
  | first nonces list =>
    dsimp only; split
    swap; · exact no
    rename_i d
    obtain ⟨past, ⟨y₀, holds⟩, drawn, cts⟩ := h.fresh (by by_contra c; rw [depth_eq (by simpa [Option.isSome_iff_ne_none] using c)] at d; cases d)
    refine (fine_plain f (by exact trivial)).obind fun _ _ e₀ _ => ?_
    split
    · exact (h.mono e₀).drop _
    refine Fine.obind (fine_hash _) fun rid _ e₁ u₁ => Fine.obind (fine_hash _) fun th s₂ e₂ u₂ => ?_
    have n : At W s₂.seen th ⟨_, _, rid, th, list.row, 0⟩ := .first ⟨e₂.seen u₁, h.titled.mono ((e₀.trans e₁).trans e₂).seen⟩ u₂ rfl
    have k₁ : Kind W s₂.seen rid false := by simpa only [bt, Bool.not_true] using kind_rid n
    have k₂ : Kind W s₂.seen th false := by simpa only [bt, Bool.not_true] using kind_at n
    have e₂ := (e₀.trans e₁).trans e₂
    have ahead (o : i ∉ a.t.holders) : Ahead a.t i 1 a.memory := by simpa only [past, List.length_nil] using (h.stays live).1 bt o
    refine Fine.obind (Q := fun y _ => (Sane y.2 ∧ y.2.phases = a.memory.phases) ∧ (i ∉ a.t.holders → Ahead a.t i 1 y.2)) (fine_inner (a := { a with rid := rid, first := th, th := th }) (e₂.fair f) ⟨k₁, plain⟩
      (leaves_when (leaves_begin _ _ _ _ sane _) fun o => begin_ahead _ _ _ (ahead o))) fun y _ e₃ ⟨u₃, u₀⟩ => ?_
    refine (fine_plain ((e₂.trans e₃).fair f) (by exact k₂.mono e₃.seen)).obind fun _ _ e₄ _ => ?_
    have e₄ := e₃.trans e₄
    refine Fine.obind (fine_any ((e₂.trans e₄).fair f) (by rw [old_mapM]; exact only_mapM (fun _ => by exact ⟨trivial, fun _ => trivial⟩) _)) fun _ _ e₅ _ => ?_
    have e₅ := e₄.trans e₅
    refine Fine.obind (fine_any ((e₂.trans e₅).fair f) (by
      rw [old_mapM]; exact only_mapM (fun _ => by exact ⟨⟨k₁.mono e₅.seen, plain⟩, fun _ => ⟨trivial, fun _ => trivial⟩⟩) _)) fun _ _ e₆ _ => .ret fun b e => ?_
    cases e
    have e₆ := e₅.trans e₆
    exact ⟨h.mem, fun _ => u₃.1, u₃.1.waits, fun _ => ⟨past, ⟨y₀, holds⟩, (e₂.trans e₆).seen drawn, cts.1.mono (e₂.trans e₆).seen, cts.2⟩,
      fun _ => ⟨_, Rung.mono n e₆.seen, rfl, rfl, rfl, by rw [past]; rfl, _, holds, .inl ⟨bt, rfl⟩⟩, fun _ _ c => (by
        simp only [Proc.depth, past] at c; split at c <;> simp at c), h.titled.mono (e₂.trans e₆).seen, h.new,
      fun _ => ⟨fun _ o => by simpa only [past, List.length_nil] using u₀ o, fun m => ((still_batch bt).1 m).elim⟩,
      fun k m => by dsimp only; rw [u₃.2]; exact (h.mono (e₂.trans e₆)).quick k m⟩
  | reply r handed tags sum list own =>
    dsimp only; split
    swap; · exact no
    rename_i w
    have b := h.after w
    refine (fine_plain f (by exact trivial)).obind fun _ s₀ e₀ _ => ?_
    split
    · exact (h.mono e₀).drop _
    have rest (ok : Bool) (s₁) (e₁ : Ext g R s₀ s₁) : Fine g R i (old κ (if ¬ ok ∨ r.request.1 ≠ [] then a.drop .nothing else do
        let th ← want (.hash (.view a.th r { list with of := only (taggers a.t a.depth) list }))
        let y ← a.inner i D l (← a.coins i r.sid) a.th th 0 (.inr (.reply r handed tags))
        let a := { a with th := th, past := r :: a.past, memory := y.2 }
        match y.1.1 with
        | .sent b => do
          let last := i ∉ a.t.holders ∧ commits a.memory
          let z ← want (.close .view th (taggers a.t a.depth) last (a.bytes i D b (← want (.seeds a.source a.first)) y.1.2))
          pure (some (.sealed z, { a with live := ¬ last }))
        | .complaint j => a.drop (.complaint j)
        | _ => a.deposit i D)) s₁ fun y s' => ∀ b ∈ y, Placed g R s' i b.2 κ sent := by
      have e₁ := e₀.trans e₁
      split
      · exact (h.mono e₁).drop _
      rename_i q
      have q : r.request.1 = [] := by by_contra c; exact q (.inr c)
      refine Fine.obind (fine_hash _) fun th _ e₂ u₂ => ?_
      have e₂ := e₁.trans e₂
      refine Fine.obind (fine_any (e₂.fair f) ?_) fun _ _ e₃ _ => Fine.obind (fine_inner ((e₂.trans e₃).fair f) (kinds (h.mono (e₂.trans e₃)) b).1
        (leaves_when (leaves_reply _ _ _ _ sane w q handed tags) fun o => reply_ahead _ _ _ ((h.stays live).1 bt o) o r handed tags)) fun y s₄ e₄ ⟨u₄, u₀⟩ => ?_
      · unfold Proc.coins; split
        swap; · trivial
        rw [old_bind]
        refine Only.bind (by exact ⟨(kinds (h.mono e₂) b).2, fun _ => trivial⟩) fun _ => ?_
        rw [old_map, old_each]
        exact Only.bind (only_each fun _ => by exact ⟨trivial, fun _ => trivial⟩) fun _ => trivial
      have e := (e₂.trans e₃).trans e₄
      have u₂ := (e₃.trans e₄).seen u₂
      have off : Placed g R s₄ i { a with th := th, past := r :: a.past, memory := y.2, live := false } κ sent :=
        (h.mono e).next b u₂ u₄.2.1 (fun _ => ⟨u₄.1, u₄.2.2.2⟩) false nofun nofun
      dsimp only
      split
      · rename_i e₉
        have sent' : isSent y.1 := by simp [isSent, e₉]
        refine (fine_plain (e.fair f) (by exact (kinds (h.mono e) b).2)).obind fun _ _ e₅ _ => Fine.obind (fine_close ((e.trans e₅).fair f) ?_ ?_)
          fun _ _ e₆ u₆ => .ret fun b' e' => ?_
        · have := ((h.mono (e.trans e₅)).next b (e₅.seen u₂) u₄.2.1 (fun _ => ⟨u₄.1, u₄.2.2.2⟩) false nofun nofun).proper u₄.2.1
          rwa [tagging_batch bt] at this
        · have mp : i ∈ a.t.parties := everyone_batch bt ▸ h.mem
          unfold taggers; split
          swap; · exact mp
          rename_i c
          by_contra o
          have := ((u₀ o).2 sent').2 fun z => o (holders_plain z ▸ mp)
          simp only [Proc.depth, u₄.2.1, if_true, List.length_cons] at c; omega
        · cases e'; exact (h.mono ((e.trans e₅).trans e₆)).next b ((e₅.trans e₆).seen u₂) u₄.2.1 (fun _ => ⟨u₄.1, u₄.2.2.2⟩) _ (fun _ _ => u₆)
            fun _ => ⟨fun _ o => ((u₀ o).2 sent').1, fun m => ((still_batch bt).1 m).elim⟩
      · exact .ret fun _ e => by cases e; exact off
      · rename_i e' _
        have u : isSent y.1 = false := by unfold isSent; split; exacts [(e' _ ‹_›).elim, rfl]
        unfold Proc.deposit; split
        swap; · exact .ret fun _ e => by cases e; exact off
        rename_i e₇
        have inside : i ∈ a.t.holders := by_contra fun o => by have := pool_some e₇; rw [(u₀ o).1 0] at this; cases this
        have up : Placed g R s₄ i { a with th := th, past := r :: a.past, memory := y.2 } κ sent :=
          (h.mono e).next b u₂ u₄.2.1 (fun _ => ⟨u₄.1, u₄.2.2.2⟩) a.live (fun _ c => by have := u₄.2.2.1 c; rw [u] at this; cases this)
            fun _ => ⟨fun _ o => (o inside).elim, fun m => ((still_batch bt).1 m).elim⟩
        refine Fine.obind (fine_hash _) fun _ _ x₁ u₁ => Fine.obind (fine_deposit ((e.trans x₁).fair f) u₁ plain) fun _ _ x₂ _ =>
          Fine.obind (fine_close (((e.trans x₁).trans x₂).fair f) ?_ ?_) fun _ _ x₃ _ => .ret fun _ m => ?_
        · have := (up.mono (x₁.trans x₂)).proper u₄.2.1
          rwa [tagging_batch bt] at this
        · unfold taggers; split
          exacts [inside, holders_sub inside]
        · cases m; exact (up.mono ((x₁.trans x₂).trans x₃)).zero bt (pool_some e₇) rfl rfl
    dsimp only
    split
    · exact Fine.obind (Fine.ret (Q := fun _ _ => True) trivial) fun ok s₁ e₁ _ => rest ok s₁ e₁
    · rename_i d
      cases sum
      · exact Fine.obind (Fine.ret (Q := fun _ _ => True) (a := false) trivial) fun ok s₁ e₁ _ => rest ok s₁ e₁
      refine Fine.obind (Q := fun _ _ => True) ?_ fun ok s₁ e₁ _ => rest ok s₁ e₁
      exact fine_due (e₀.fair f) (tagging_batch bt _ ▸ (h.mono e₀).proper b) (e₀.gave _ _ _ (h.gave live w (by rw [depth_eq b] at d ⊢; omega)))
  | handed marks =>
    dsimp only; split
    swap; · exact no
    rename_i w
    refine Fine.obind (Q := fun _ _ => True) ?_ fun _ _ e _ => (h.mono e).drop _
    rw [old_mapM]
    exact fine_expects marks f (tagging_batch bt _ ▸ h.proper (h.after w.1)) (h.gave live w.1 w.2) _ fun j m => by simpa [others] using m
  | stop =>
    dsimp only; split
    swap; · exact no
    rename_i w
    have b := h.after w
    obtain ⟨N, c, x, y, -, -, z, holds, ring⟩ := h.node b
    unfold Proc.stop; split
    · exact no
    refine (fine_plain f (by exact (kinds h b).2)).obind fun _ _ e₁ _ => Fine.obind (fine_any (e₁.fair f) (by
      rw [old_mapM]; exact only_mapM (fun _ => by exact ⟨(kinds (h.mono e₁) b).1, fun _ => trivial⟩) _)) fun _ _ e₂ _ =>
      Fine.obind (fine_close ((e₁.trans e₂).fair f) (.inr ⟨rfl, a.t, N.u, z, ?_, rfl, holds, (ring.resolve_right fun u => u.1 bt).2⟩) (everyone_batch bt ▸ h.mem))
        fun _ _ e₃ _ => (h.mono ((e₁.trans e₂).trans e₃)).drop _
    exact Root.mono (x ▸ y ▸ Rung.named c) (e₁.trans e₂).seen
  | sign k r =>
    dsimp only; split
    swap; · exact no
    rename_i w
    have c₀ : (a.memory.phases 0).isSome := by have := w.1; unfold ready at this; cases e : a.memory.phases 0 <;> simp_all
    have b : a.memory.batch.isSome := sane.after 0 c₀
    unfold Proc.sign; split
    swap; · exact no
    refine (fine_plain f (by exact trivial)).obind fun _ _ e₁ _ => (phase k _ b c₀ e₁ _ _).obind fun y _ _ u => .ret fun b e => ?_
    split at e <;> cases e
    rename_i sent
    exact u (.inr ⟨rfl, by simp [isSent, sent]⟩) _
  | online k x tags =>
    dsimp only; split
    swap; · exact no
    rename_i qk
    unfold Proc.online; split
    swap; · exact no
    rename_i w
    have c₀ : (a.memory.phases (k + 1)).isSome := by rw [w]; rfl
    have b : a.memory.batch.isSome := sane.after _ c₀
    split
    swap; · exact no
    refine (fine_plain f (by exact trivial)).obind fun _ _ e₁ _ => (phase k _ b c₀ e₁ _ _).obind fun y _ _ u => .ret fun b e => ?_
    cases e
    exact u (.inl (Option.isNone_iff_eq_none.1 qk)) _
  | fast k r => dsimp only; split; exacts [fine_fast f bt h k r, no]
  | sum k y => exact fine_sum f bt h k y
  | drop =>
    dsimp only; split
    exacts [h.drop _, no]
  | spoil k =>
    refine .ret fun b e => ?_
    obtain ⟨y, q, rfl⟩ := Option.map_eq_some_iff.1 e
    exact h.dead
  | pass => exact no

/-! ## Key runs -/
theorem Fine.ite {c : Prop} {_ : Decidable c} {p q : Acts G α} {Q} (h : Fine g R i p s Q) (h' : Fine g R i q s Q) : Fine g R i (if c then p else q) s Q := by
  split <;> assumption
theorem only_seat {a : Seat G} {l : Seen G} {u} (k : Kind W l a.proc.rid true ∧ Role W l a.proc.rid a.ring.new) (x : Need G) : Only (Free W l) (a.needs i W u x) := by
  rcases x with _ | _ | _ | _
  exacts [⟨trivial, fun _ => trivial⟩, ⟨k, fun _ => trivial⟩, trivial, ⟨trivial, fun _ => trivial⟩]
theorem only_tags {a : Seat G} {l : Seen G} (f v b) : Only (Free W l) (a.tags i W f v b) := by
  unfold Seat.tags; split
  exacts [only_each fun _ => by exact ⟨trivial, fun _ => trivial⟩, trivial]
theorem leaves_dealt (t : Task G) : Leaves (fun y => y.2.batch.isSome) (dealt i t) :=
  Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun _ _ => rfl
theorem leaves_replied (t : Task G) {m : Memory G} (b : m.batch.isSome) (share rid w r handed tags) :
    Leaves (fun y => y.2.1.batch.isSome) (replied i t m share rid w r handed tags) := by
  have on' {m : Memory G} (b : m.batch.isSome) (a p) : Leaves (fun y => y.2.1.batch.isSome) (onward t m a p) :=
    Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun _ _ => b
  unfold replied; split
  · refine Rule.leaves_bind (Rule.leaves_true _) fun y _ => ?_
    split
    exacts [on' b _ _, b]
  · refine Rule.leaves_bind (Rule.leaves_true _) fun y _ => ?_
    split
    swap; · exact b
    dsimp only; split
    · unfold entered; dsimp only; split
      exacts [on' rfl _ _, on' rfl _ _, rfl]
    · exact Rule.leaves_bind (Rule.leaves_true _) fun _ _ => rfl
  · exact b
theorem take_layer (a : Seat G) (armed x) : a.take i W armed (.layer x) = if isBatch a.proc.t then
      Option.map (fun y => (y.1, { a with proc := y.2 }, none)) <$>
        old a.ring (a.proc.take i (formOf W) ((keyIn a.proc.t).toList.map (i, ·, a.share)) armed x)
    else match x with
      | .reply r handed tags sum list own => if a.proc.live ∧ a.proc.waits then a.reply i W r handed tags sum list own else pure none
      | .drop => if a.proc.live ∧ (a.proc.depth = 0 ∨ a.proc.waits) then a.drop else pure none
      | _ => pure none := by
  rcases a with ⟨⟨t, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩; cases t <;> rfl
theorem take_greet (a : Seat G) (armed nonces cts list own) : a.take i W armed (.greet nonces cts list own) =
    if a.proc.live ∧ a.proc.depth = 0 ∧ ¬ isBatch a.proc.t ∧ W.cts (bare a.proc.t) i own = some cts ∧ entryOf a.proc.t i list.row = list i then
      a.greet i W nonces cts list own else pure none := by
  rcases a with ⟨⟨t, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩; cases t <;> rfl
theorem inside_key {t : Task G} {d} (m : i ∈ everyone t) (b : ¬ isBatch t) (h : isMove t → i ∉ t.receivers → d < 6) : i ∈ tagging t d := by
  cases t with
  | keygen => unfold tagging taggers; dsimp only; split <;> exact (mem_union.1 m).resolve_right (notMem_empty _)
  | batch => exact (b rfl).elim
  | reshare => unfold tagging; dsimp only; split; exacts [by_contra fun o => by have := h rfl o; omega, m]
variable (g R) in
def Seated (s : Mid G) (i : Party G) (a : Seat G) : Prop := Placed g R s i a.proc a.ring (a.sent, a.about)
theorem fine_seat {a : Seat G} (f : Fair g R s) (h : Seated g R s i a) (armed x) : Fine g R i (a.take i W armed x) s fun y s' => ∀ b ∈ y, Seated g R s' i b.2.1 := by
  have no {s} : Fine g R i (pure none : Acts G (Result G)) s fun y s' => ∀ b ∈ y, Seated g R s' i b.2.1 := .ret nofun
  have drop {s'} (e : Ext g R s s') : Fine g R i a.drop s' fun y s' => ∀ b ∈ y, Seated g R s' i b.2.1 := .ret fun _ e' => by cases e'; exact (Placed.mono h e).dead
  cases x with
  | layer x =>
    rw [take_layer]
    split
    · rename_i bt
      refine (fine_take f bt h armed x).bind fun y _ _ u => .ret fun b e => ?_
      obtain ⟨z, e₁, rfl⟩ := Option.map_eq_some_iff.1 e
      exact u z e₁
    rename_i bt
    split
    rotate_left
    · exact Fine.ite (drop .rfl) no
    · exact no
    split
    swap; · exact no
    rename_i r handed tags sum list own w
    have b := h.after w.2
    have alive := w.1
    have kt : (!isBatch a.proc.t) = true := by simpa using bt
    refine (fine_plain f (by exact trivial)).bind fun _ s₀ e₀ _ => ?_
    split
    · exact drop e₀
    have rest (ok : Bool) (s₁) (e₁ : Ext g R s₀ s₁) : Fine g R i (if ¬ ok then a.drop else do
        let th ← old a.ring (want (.hash (.view a.proc.th r { list with of := only (tagging a.proc.t a.proc.depth) list })))
        let w ← if a.proc.t matches .keygen _ ∧ commits a.proc.memory then wish (.wide a.proc.source th) else pure 0
        let y ← (replied i a.proc.t a.proc.memory a.share a.proc.rid w r handed tags).via (a.needs i W a.proc.th)
        let p := { a.proc with th := th, past := r :: a.proc.past, memory := y.2.1 }
        let .sent b := y.1.1 | a.ends y.2.1
        let last := Departs i p.t ∧ p.depth = 5
        let z ← old a.ring (want (.close .view th (tagging p.t p.depth) last (p.bytes i (formOf W) b 0 (← a.tags i W (faceOf p.memory 0) th b))))
        pure (some (.sealed z, { a with proc := { p with live := ¬ last } },
          y.2.2.map fun x => (x.1, x.2, ⟨fun j => if j ∈ G.members x.1.committee then a.ring j else none, ∅⟩)))) s₁
        fun y s' => ∀ b ∈ y, Seated g R s' i b.2.1 := by
      have e₁ := e₀.trans e₁
      split
      · exact drop e₁
      refine Fine.bind (fine_hash _) fun th s₂ e₂ u₂ => ?_
      have e₂ := e₁.trans e₂
      have next {s'} (e : Ext g R s₂ s') {m : Memory G} (c : m.batch.isSome) := (Placed.mono h (e₂.trans e)).next b (e.seen u₂) c (fun u => (bt u).elim)
      have tail (w s₃) (e₃ : Ext g R s₂ s₃) : Fine g R i (do
          let y ← (replied i a.proc.t a.proc.memory a.share a.proc.rid w r handed tags).via (a.needs i W a.proc.th)
          let p := { a.proc with th := th, past := r :: a.proc.past, memory := y.2.1 }
          let .sent b := y.1.1 | a.ends y.2.1
          let last := Departs i p.t ∧ p.depth = 5
          let z ← old a.ring (want (.close .view th (tagging p.t p.depth) last (p.bytes i (formOf W) b 0 (← a.tags i W (faceOf p.memory 0) th b))))
          pure (some (.sealed z, { a with proc := { p with live := ¬ last } },
            y.2.2.map fun x => (x.1, x.2, ⟨fun j => if j ∈ G.members x.1.committee then a.ring j else none, ∅⟩)))) s₃
          fun y s' => ∀ b ∈ y, Seated g R s' i b.2.1 := by
        refine Fine.bind (.calm ((e₂.trans e₃).fair f) (List.Subset.refl _) (only_via (still_replied ..).1
          (only_seat ⟨kt ▸ ((Placed.mono h (e₂.trans e₃)).kinds b).1, (Placed.mono h (e₂.trans e₃)).role b⟩)) (OnBytes.Guard.leaves_via (leaves_replied _ b ..) _)) fun y _ e₄ c => ?_
        have e₄ := e₃.trans e₄
        dsimp only
        split
        swap; · exact .ret fun _ e' => by cases e'; exact (Placed.mono h (e₂.trans e₄)).dead
        refine Fine.bind (fine_any ((e₂.trans e₄).fair f) (only_tags ..)) fun _ _ e₀ _ => ?_
        replace e₄ := e₄.trans e₀
        refine Fine.bind (fine_close ((e₂.trans e₄).fair f) ((next e₄ c false nofun nofun).proper c) (inside_key h.mem bt (fun m o => by
          have := (h.stays alive).2 m o; simp only [Proc.depth, c, if_true, List.length_cons]; omega))) fun _ _ e₅ u₅ => .ret fun _ e' => ?_
        cases e'
        refine next (e₄.trans e₅) c _ (fun _ _ => u₅) fun lv => ⟨fun u => (bt u).elim, fun m o => ?_⟩
        have := (h.stays alive).2 m o
        have n : ¬ (Departs i a.proc.t ∧ a.proc.past.length + 1 + 1 = 5) := by simpa only [Proc.depth, c, if_true, List.length_cons, decide_eq_true_eq] using lv
        have dp : Departs i a.proc.t := ⟨(by generalize a.proc.t = t at m; cases t <;> first | rfl | cases m), o⟩
        simp only [dp, true_and] at n
        show a.proc.past.length + 1 ≤ 3; omega
      refine Fine.ite ?_ ?_
      · obtain ⟨N, n, x, -⟩ := (next .rfl b false nofun nofun).node b
        exact Fine.bind (fine_free (x := .wide _ th) (e₂.fair f) (List.Subset.refl _) (show Kind W s₂.seen th true from kt ▸ x ▸ kind_at n)) fun w s₃ e₃ _ => tail w s₃ e₃
      · exact tail 0 _ .rfl
    dsimp only
    split
    · exact Fine.bind (Fine.ret (Q := fun _ _ => True) trivial) fun ok s₁ e₁ _ => rest ok s₁ e₁
    · rename_i d
      cases sum
      · exact Fine.bind (Fine.ret (Q := fun _ _ => True) (a := false) trivial) fun ok s₁ e₁ _ => rest ok s₁ e₁
      refine Fine.bind (Q := fun _ _ => True) ?_ fun ok s₁ e₁ _ => rest ok s₁ e₁
      exact fine_due (e₀.fair f) ((Placed.mono h e₀).proper b) (e₀.gave _ _ _ (h.gave w.1 w.2 (by rw [depth_eq b] at d ⊢; omega)))
  | greet nonces cts list own =>
    rw [take_greet]
    split
    swap; · exact no
    rename_i w
    obtain ⟨past, ⟨y, holds⟩, drawn, sends⟩ := h.fresh (by by_contra c; have := w.2.1; rw [depth_eq (by simpa [Option.isSome_iff_ne_none] using c)] at this; cases this)
    refine Fine.bind (fine_cts _) fun c _ e₀ u₀ => ?_
    split
    · exact drop e₀
    rename_i q
    obtain ⟨q₁, q₂⟩ : list i = c ∧ nonces i = a.proc.nonce := by simpa using q
    refine Fine.bind (fine_hash _) fun rid _ e₁ u₁ => Fine.bind (fine_hash _) fun th s₂ e₂ u₂ => ?_
    have n : At W s₂.seen th ⟨_, _, rid, th, list.row, 0⟩ := .first ⟨e₂.seen u₁, h.titled.mono ((e₀.trans e₁).trans e₂).seen⟩ u₂ rfl
    have u₀ := (e₁.trans e₂).seen u₀
    have e₂ := (e₀.trans e₁).trans e₂
    refine Fine.bind (fine_context ..) fun cx s₃ e' made => ?_
    replace n : At W s₃.seen th ⟨_, _, rid, th, list.row, 0⟩ := Rung.mono n e'.seen
    replace u₀ := e'.seen u₀
    replace e₂ := e₂.trans e'
    have k₁ : Kind W s₃.seen rid true := by simpa only [w.2.2.1, Bool.not_false] using kind_rid n
    refine Fine.bind (.calm (e₂.fair f) (List.Subset.refl _) (only_via (still_dealt ..).1 (only_seat ⟨k₁, _, _, Rung.named n, h.new⟩)) (OnBytes.Guard.leaves_via (leaves_dealt _) _))
      fun z _ e₃ b => .ret fun _ e => ?_
    cases e
    refine ⟨h.mem, fun u => (w.2.2.1 u).elim, fun _ => b, fun e => (by rw [show z.2.batch = none from e] at b; cases b),
      fun _ => ⟨_, Rung.mono n e₃.seen, rfl, rfl, rfl, by rw [past]; rfl, _, holds, .inr ⟨w.2.2.1, a.proc.source, cts, own, a.about, ?_, ?_, sends.1.mono (e₂.trans e₃).seen, w.2.2.2.1, ?_⟩⟩, fun _ _ c => (by
        simp only [Proc.depth, past] at c; split at c <;> simp at c), h.titled.mono (e₂.trans e₃).seen, h.new,
      fun _ => ⟨fun u => (w.2.2.1 u).elim, fun _ _ => by rw [past]; exact Nat.zero_le _⟩, fun k m => (w.2.2.1 (h.quick k m).1).elim⟩
    · have := (e₂.trans e₃).seen drawn
      rw [← q₂, ← entry_map h.mem nonces] at this; exact this
    · have := e₃.seen u₀
      rw [← q₁, ← w.2.2.2.2] at this; exact this
    · rw [← made]; exact joined_congr sends.2
theorem lookup_zip (f : Party G → Ct) {j : Party G} (l : List (Party G)) (m : j ∈ l) : ((l.zip (l.map f)).lookup j).getD 0 = f j := by
  induction l with
  | nil => cases m
  | cons k l ih =>
    by_cases c : j = k
    · subst c; simp
    · simpa [List.lookup_cons, beq_false_of_ne c] using ih ((List.mem_cons.1 m).resolve_left c)
variable (g R) in
def AllSeated (d : Desk G) (s : Mid G) (i : Party G) : Prop := ∀ p, ∀ a ∈ d.procs p, Seated g R s i a
theorem fine_reads {a : Seat G} (f : Fair g R s) (y) : Fine g R i (a.reads i W y) s fun _ _ => True := by
  refine fine_any f ?_
  have ite {c : Prop} {_ : Decidable c} {p q : Acts G (Given G)} (h : Only (Free W s.seen) p) (h' : Only (Free W s.seen) q) :
      Only (Free W s.seen) (if c then p else q) := by split <;> assumption
  unfold Seat.reads
  refine ite (Only.bind ?_ fun _ => trivial) trivial
  cases y with
  | reply y =>
    rw [Proc.reads]; dsimp only; split_ifs
    all_goals first | trivial | exact ⟨trivial, fun _ => trivial⟩
  | _ => trivial
theorem fine_desk {d : Desk G} (f : Fair g R s) (e : R i = d.named) (h : AllSeated g R d s i) (x) :
    Fine g R i (d.step i W x) s fun y s' => AllSeated g R y.2 s' i ∧ ∃ l, y.2.named = d.named ++ l := by
  have put {s'} (e : Ext g R s s') (p) (o : Option (Seat G)) (u : ∀ a ∈ o, Seated g R s' i a) (l) :
      AllSeated g R { d with named := l, procs := update d.procs p o } s' i := fun p' a m => by
    by_cases c : p' = p
    · subst c; simp only [update_self] at m; exact u a m
    · simp only [update_of_ne c] at m; exact Placed.mono (h p' a m) e
  have same : ∃ l, d.named = d.named ++ l := ⟨[], by simp⟩
  have give {s₀} (e₀ : Ext g R s s₀) (p x) : Fine g R i (d.give i W p x) s₀ fun y s' => AllSeated g R y.2 s' i ∧ ∃ l, y.2.named = d.named ++ l := by
    unfold Desk.give; split
    swap; · exact .ret ⟨fun p a m => Placed.mono (h p a m) e₀, same⟩
    rename_i e
    refine (fine_seat (e₀.fair f) (Placed.mono (h _ _ e) e₀) _ _).bind fun y s' e' u => ?_
    split
    · exact .ret ⟨put (e₀.trans e') _ _ (fun _ m => by cases m; exact Placed.aged (u _ rfl) _) _, _, rfl⟩
    · exact .ret ⟨fun p a m => Placed.mono (h p a m) (e₀.trans e'), same⟩
  unfold Desk.step
  split
  · exact .ret ⟨h, same⟩
  · exact .ret ⟨h, same⟩
  · split
    swap; · exact .ret ⟨h, same⟩
    rename_i y holds
    split
    swap; · exact .ret ⟨h, same⟩
    rename_i ok
    refine Fine.bind (fine_admits ..) fun v _ e₀ u₀ => ?_
    split
    · exact .ret ⟨fun p a m => Placed.mono (h p a m) e₀, same⟩
    rename_i yes
    refine Fine.bind (fine_nonce _) fun u _ e₁ u₁ => Fine.bind (fine_sends ..) fun c _ e₂ u₂ => .ret ⟨put ((e₀.trans e₁).trans e₂) _ _ (fun _ m => ?_) _, same⟩
    cases m
    have held := holds
    rw [show Desk.holds i W d _ _ = heldIn W (R i) i _ _ by rw [e]; rfl] at held
    refine ⟨ok.2.2, fun _ => sane_fresh, nofun, fun _ => ⟨rfl, ⟨y.1, held⟩, e₂.seen u₁, (u₀ (by simpa using yes)).2.mono (e₁.trans e₂).seen, fun j m => ?_⟩, nofun, fun _ => nofun,
      ⟨(held_cases held).imp fun _ u => u.1, (u₀ (by simpa using yes)).1.mono (e₁.trans e₂).seen, ok.2.1⟩, held_new held,
      fun _ => ⟨fun _ _ => ⟨fun _ => rfl, nofun⟩, fun _ _ => Nat.zero_le _⟩, nofun⟩
    show ((List.zip _ c).lookup j).getD 0 = _
    rw [u₂]; exact lookup_zip _ _ (mem_placed.2 m)
  · refine .ret ⟨?_, by dsimp only; split <;> exact same⟩
    dsimp only; split
    exacts [put .rfl _ _ (h _) _, h]
  · exact give .rfl _ _
  · rename_i p y
    refine Fine.bind (Q := fun _ _ => True) ?_ fun x s₀ e₀ _ => (give e₀ p x).bind fun z _ _ u => .ret ?_
    · cases d.procs p
      exacts [.ret trivial, fine_reads f _]
    dsimp only; split
    swap; · exact u
    refine ⟨fun p' b m => ?_, u.2⟩
    by_cases c : p' = p
    · subst c; simp only [Desk.erase, update_self] at m
      obtain ⟨b', m', rfl⟩ := Option.mem_map.1 m
      exact Placed.dead (u.1 _ _ m')
    · simp only [Desk.erase, update_of_ne c] at m; exact u.1 _ _ m
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Guard
