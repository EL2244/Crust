import Refine.FrazilRobust.Proof.Safe.Party.Runs
import Refine.FrazilRobust.Proof.Rules.Simple
/-! # Steps that return unless names clash, and the counts of a party -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.FrazilRobust.Proof.Letters
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open seed_engine (Abort)
open Common (Bytes)
open frazil_robust.ahead (Ahead)
variable {α β σ : Type} {C : Prop}

/-! ## Steps that return if C holds -/
/-- The steps return and meet Q, or C fails and they do not return. -/
def Tends (C : Prop) (x : Acts σ α) (s : σ) (Q : Except Abort α → σ → Prop) : Prop := Goes x s Q ∨ ¬ C ∧ Fits.Ends x s fun _ _ => False
namespace Tends
variable {s : σ} {Q : Except Abort β → σ → Prop}
theorem mono {C' x} {Q' : Except Abort β → σ → Prop} (h : Tends C x s Q) (c : C' → C) (h' : ∀ r t, Q r t → Q' r t) : Tends C' x s Q' :=
  h.imp (·.mono h') fun q => ⟨mt c q.1, q.2⟩
theorem bind {x : Acts σ α} {f : α → Acts σ β} {P : Except Abort α → σ → Prop} (h : Tends C x s P)
    (ho : ∀ a t, P (.ok a) t → Tends C (f a) t Q) (he : ∀ e t, P (.error e) t → Q (.error e) t) : Tends C (x >>= f) s Q := by
  rcases h with ⟨⟨e | a, t⟩, u, p⟩ | ⟨c, h⟩
  · exact .inl ⟨(.error e, t), by rw [acts_bind, u, bind_tc_ok], he e t p⟩
  · rcases ho a t p with ⟨r, v, q⟩ | ⟨c, h⟩
    · exact .inl ⟨r, by rw [acts_bind, u, bind_tc_ok]; exact v, q⟩
    · exact .inr ⟨c, fun r w v => h r w (by rwa [acts_bind, u, bind_tc_ok] at v)⟩
  · exact .inr ⟨c, .bind _ h (fun _ _ => id) fun _ _ q => q.elim⟩
theorem get {f : σ → Acts σ β} (h : Tends C (f s) s Q) : Tends C (get >>= f) s Q :=
  bind (P := fun r t => r = .ok s ∧ t = s) (.inl ⟨_, acts_get s, rfl, rfl⟩) (by rintro _ _ ⟨⟨⟩, rfl⟩; exact h) (by rintro _ _ ⟨⟨⟩, -⟩)
theorem modify {g} {f : Unit → Acts σ β} (h : Tends C (f ()) (g s) Q) : Tends C (modify g >>= f) s Q :=
  bind (P := fun r u => r = .ok () ∧ u = g s) (.inl ⟨_, acts_modify g s, rfl, rfl⟩) (by rintro _ _ ⟨-, rfl⟩; exact h) (by rintro _ _ ⟨⟨⟩, -⟩)
theorem caught {x : Acts σ α} {f : Except Abort α → Acts σ β} {P : Except Abort α → σ → Prop} (h : Tends C x s P)
    (ho : ∀ r t, P r t → Tends C (f r) t Q) : Tends C (caught x >>= f) s Q := by
  refine bind (P := fun r t => ∃ a, r = .ok a ∧ P a t) ?_ (fun _ t ⟨_, e, q⟩ => by cases e; exact ho _ t q) fun _ _ ⟨_, e, _⟩ => nomatch e
  rcases h with ⟨r, u, p⟩ | ⟨c, h⟩
  · exact .inl ⟨(.ok r.1, r.2), by show thenMap _ _ = _; rw [u]; exact bind_tc_ok .., _, rfl, p⟩
  · exact .inr ⟨c, fun _ _ u => let ⟨_, v, _⟩ := map_ok u; h _ _ v⟩
/-- A fold, where I holds of the items that are left, and E after a refusal. -/
theorem fold {ι : Type} {f : β → ι → Acts σ β} (I : List ι → β → σ → Prop) (E : σ → Prop) : ∀ (l : List ι) {b s}, I l b s →
    (∀ x l b t, I (x :: l) b t → Tends C (f b x) t fun r u => match r with | .ok c => I l c u | .error _ => E u) →
    Tends C (l.foldlM f b) s fun r u => match r with | .ok c => I [] c u | .error _ => E u
  | [], _, _, h, _ => .inl (.pure h)
  | x :: l, b, s, h, k => by rw [List.foldlM_cons]; exact (k x l b s h).bind (fun _ _ p => fold I E l p k) fun _ _ p => p
theorem ends {x : Acts σ β} (h : Tends C x s Q) : Fits.Ends x s Q := fun r t u => by
  rcases h with ⟨y, v, p⟩ | ⟨-, h⟩
  exacts [by cases ok_inj (v.symm.trans u); exact p, (h r t u).elim]
theorem goes {x : Acts σ β} (h : Tends C x s Q) (c : C) : Goes x s Q := h.resolve_right fun q => q.1 c
end Tends
/-- Steps that return meet what holds of each end. -/
theorem both {x : Acts σ α} {s P Q} (h : Goes x s P) (k : Fits.Ends x s Q) : Goes x s fun r t => P r t ∧ Q r t :=
  let ⟨r, e, p⟩ := h; ⟨r, e, p, k _ _ e⟩

variable [X : Ext] {aes : Cipher}
/-- A reply returns, unless the batch locks under the name of another one. -/
theorem stepped_tends (O : Outside aes) {u} (hu : u < 2 ^ 62) {b : Bench} (L : Live b.holder u) (F : FitBench b)
    (B : Busy aes b.holder.share b.holder.keys b.work u) {reply : Slice U8} (hr : reply.val.length < 2 ^ 40) :
    Tends (Early b.work ∨ ∀ x ∈ b.shelf, x.source.rid = b.work.source.rid → x.source = b.work.source) (stepped aes reply) b
      fun r b' => After aes b u b' ∧ Brief r := by
  by_cases c : Early b.work ∨ ∀ x ∈ b.shelf, x.source.rid = b.work.source.rid → x.source = b.work.source
  · exact .inl (stepped_goes O hu L F B hr c)
  have B' := B
  unfold Busy at B
  refine .get ?_
  dsimp only
  split <;> rename_i e
  swap
  · rw [e] at B
    exact .inl ((Work.inRun_goes O hu L F e B reply).catch' (fun a t ⟨m, k⟩ => ⟨⟨m.1, (k a rfl).1, m.2⟩, fun _ c => by cases c; exact (k a rfl).2⟩)
      fun _ t ⟨m, _⟩ => .modify (.throw ⟨⟨m.1, trivial, Work.kin_trans m.2 (Work.kin_ended t)⟩, fun _ c => nomatch c⟩))
  swap
  · exact .inl (.throw ⟨⟨Work.signed_self L, B'.mono (by omega), Work.kin_of rfl rfl⟩, fun _ c => nomatch c⟩)
  rename_i r l
  rw [e] at B
  obtain ⟨x, h⟩ := B
  have no (e) : Work.Stepped aes b u (.error e) b := ⟨Work.mid_self L, fun _ c => nomatch c⟩
  have rd : Tends (Early b.work ∨ ∀ x ∈ b.shelf, x.source.rid = b.work.source.rid → x.source = b.work.source) (ready r l reply) b (Work.Stepped aes b u) := by
    obtain ⟨y, q, -⟩ := spec_imp_exists (h.on.finish O.1.words O.1.cipher O.2.1 reply)
    have step {α : Type} {x : Calling α} {f : α → Acts Bench Bytes} {C} (h : Ends x fun _ => True) (k : ∀ a, Tends C (f a) b (Work.Stepped aes b u)) :
        Tends C (inside x >>= f) b (Work.Stepped aes b u) :=
      Tends.bind (P := fun _ t => t = b) (.inl (.ends h (fun _ _ => rfl) fun _ => rfl)) (fun a _ p => p ▸ k a) fun _ _ p => p ▸ no _
    refine step (.ask (q ▸ .ret trivial)) fun z => step (.plainly fun _ _ => trivial) fun g => .get (step (Ends.test.mono fun _ _ => trivial) fun _ => ?_)
    exact .inr ⟨c, .bind (fun _ _ => False) (.last fun _ v => c (.inr (demand_ok v).1.2.2.1)) (fun _ _ => id) fun _ _ q => q.elim⟩
  by_cases n : x.now = .Locked ∧ ¬ Goes (ready r l reply) b (Work.Stepped aes b u)
  · refine .inr ⟨c, .catch' (fun _ _ => False) ?_ (fun _ _ => id) fun _ _ q => q.elim⟩
    obtain ⟨_, ph, rfl⟩ := spec_imp_exists (h.on.phase O.1.words)
    refine .bind (fun r t => r = .ok x.now ∧ t = b) (.last fun _ v => ?_) (fun _ _ q => nomatch q.1) ?_
    · obtain ⟨_, w, rfl⟩ := ask_ok v
      cases ok_inj (ph.symm.trans w)
      exact ⟨rfl, rfl⟩
    · rintro _ _ ⟨⟨⟩, ⟨⟩⟩
      rw [if_pos n.1]
      exact (rd.resolve_left n.2).2
  · exact .inl ((Work.round_goes O hu L F.source.1 h reply fun k => not_not.1 fun z => n ⟨k, z⟩).catch'
      (fun a t ⟨m, k⟩ => ⟨⟨m.1, (k a rfl).1, m.2⟩, fun _ c => by cases c; exact (k a rfl).2⟩)
      fun _ t ⟨m, _⟩ => .modify (.throw ⟨⟨m.1, trivial, Work.kin_trans m.2 (Work.kin_ended t)⟩, fun _ c => nomatch c⟩))

/-! ## Counts -/
/-- The counts of batches, attempts and served parts. -/
def counts (M : Memory) : ℕ × ℕ × ℕ := (M.batches, M.attempts, M.served)
omit X in
theorem close_same (M : Memory) (i keep) : counts (M.close i keep) = counts M ∧ (M.close i keep).work = M.work ∧ (M.close i keep).holder = M.holder := by
  unfold Memory.close; cases M.lists[i]? <;> exact ⟨rfl, rfl, rfl⟩
omit X in
theorem spend_same (M : Memory) (short kind) : counts (M.spend short kind) = counts M ∧ (M.spend short kind).work = M.work :=
  List.foldlRecOn (motive := fun N : Memory => counts N = counts M ∧ N.work = M.work) _ _ ⟨rfl, rfl⟩ fun N q _ _ => by
    dsimp only; split
    exacts [⟨(close_same ..).1.trans q.1, (close_same ..).2.1.trans q.2⟩, q]
theorem onList_same {M : Memory} {i o} (kind b) (e : M.lists[i]? = some o) :
    Fits.Ends (onList aes i kind b) M fun _ N => counts N = counts M ∧ N.work = M.work := by
  refine (Fits.onList_ends kind b e).mono ?_
  rintro _ N (⟨_, -, -, -, rfl⟩ | ⟨-, -, _, _, _, -, rfl⟩ | ⟨⟨_, _, _, -, rfl⟩, -⟩ | ⟨-, _, _, _, -, rfl⟩ | ⟨-, rfl⟩)
  exacts [⟨rfl, rfl⟩, ⟨(close_same ..).1, (close_same ..).2.1⟩, ⟨(close_same ..).1, (close_same ..).2.1⟩, ⟨rfl, rfl⟩, ⟨(close_same ..).1, (close_same ..).2.1⟩]
theorem joins_few (salt v) (h : holder.Holder) : Fits.Ends (joins salt v) h fun r _ => ∀ y, r = .ok y → y.1.source.order.attempts.val ≤ 128 := by
  have a (e : Abort) : ∀ y : Ahead × Bytes, Except.error e = .ok y → y.1.source.order.attempts.val ≤ 128 := fun _ e => nomatch e
  unfold joins
  refine .get (.inside a fun _ _ => .inside a fun _ _ => .inside a fun _ _ => .inside a fun _ _ => .inside a fun _ _ => .inside a fun s e =>
    .inside a fun ⟨L, G⟩ _ => ?_)
  dsimp -zeta only
  extract_lets rest
  have hr (c) : Fits.Ends (rest c) h fun r _ => ∀ y, r = .ok y → y.1.source.order.attempts.val ≤ 128 :=
    .becomes (.keep (I := fun _ => True) (fun _ _ _ => trivial) (fun e _ _ => a e) fun _ _ _ => .inside a fun _ _ =>
      .pure fun _ c => by cases c; exact (sourceOf_ok (ok_inj e)).1.body.1.1)
  exact .ite (fun _ => .value (hr _)) fun _ => .inside a fun _ _ => hr _
/-- The counts after k parts. -/
def Up (k : ℕ) (M N : Memory) : Prop := N.batches ≤ M.batches + k ∧ N.attempts ≤ M.attempts + 128 * k ∧ N.served ≤ M.served + k ∧ N.begun ≤ M.begun + k
omit X in
theorem Up.trans {k j M N O} (a : Up k M N) (b : Up j N O) : Up (k + j) M O := by unfold Up at *; omega
theorem onPart_counts (kind b) (M : Memory) : Fits.Ends (onPart aes kind b) M fun _ N =>
    N.batches ≤ M.batches + 1 ∧ N.attempts ≤ M.attempts + 128 ∧ N.served = M.served := by
  let Q (N : Memory) := N.batches ≤ M.batches + 1 ∧ N.attempts ≤ M.attempts + 128 ∧ N.served = M.served
  have of {N} (h : counts N = counts M) : Q N := by simp only [counts, Prod.mk.injEq] at h; simp only [Q]; omega
  have a (_ : Abort) : Q M := of rfl
  have w {α : Type} (x : Acts Bench α) : Fits.Ends (onWork x) M fun _ => Q := Fits.onWork_ends (of rfl) fun _ _ _ _ _ => of rfl
  have sg (v f) : Fits.Ends (signing v f) M fun _ => Q := .get (.inside a fun _ _ => .inside a fun _ _ => .becomes (.pure (of rfl)))
  unfold onPart
  refine .get ?_
  dsimp only
  split
  · exact .inside a fun _ _ => .inside a fun _ _ => .keep (I := fun N => counts N = counts M)
      ((Fits.holderActs_ends (P := fun _ _ => True) fun _ _ _ => trivial).mono fun _ _ ⟨_, _, q⟩ => q ▸ rfl) (fun _ _ => of)
      fun _ _ q => .inside (fun _ => of q) fun _ _ => .modify (.pure (of q))
  · refine .inside a fun _ _ => .inside a fun salt _ => .becomes (.bind _ (Fits.holderActs_ends (joins_few salt _ _))
      (fun _ _ ⟨t, _, q⟩ => q ▸ of rfl) fun y _ ⟨t, p, q⟩ => .modify (.pure ?_))
    have := p y rfl
    subst q
    exact ⟨le_rfl, Nat.add_le_add_left this _, rfl⟩
  iterate 3 exact w _
  · exact .inside a fun _ _ => .caught _ (Fits.onWork_ends (Q := fun _ N => counts N = counts M) rfl fun _ _ _ _ _ => rfl) fun _ t q =>
      .modify (.map (.last fun _ _ => of q))
  · exact .inside a fun _ _ => .becomes (.pure (of rfl))
  · exact .inside a fun _ _ => .becomes (.pure (of (spend_same ..).1))
  · exact .map (.last fun _ _ => of rfl)
  · refine .ite (fun _ => w _) fun _ => .inside a fun _ _ => .inside a fun i e => ?_
    obtain ⟨o, q⟩ := Fits.find_some (Fits.orElse_ok (ok_inj e))
    exact (Fits.onHeld_ends q (Fits.light_account _ _ _)).mono fun _ _ ⟨_, _, _, _, z⟩ => z ▸ of rfl
  · exact .inside a fun _ _ => .inside a fun _ _ => .last fun _ _ => of rfl
  · exact w _
  · exact .map (.last fun _ _ => of rfl)
  · unfold sealing
    refine .get ?_
    dsimp only
    split
    · exact .inside a fun _ _ => .inside a fun _ _ => .inside a fun _ _ => .inside a fun _ _ => sg _ _
    · intro _ _ u
      obtain ⟨z, -, c⟩ := map_ok u
      cases c; exact of rfl
    · exact .inside a fun _ _ => sg _ _
    · exact .throw (of rfl)
  · refine .inside a fun _ _ => ?_
    split
    · obtain ⟨o, q⟩ := Fits.find_some ‹_›
      exact (onList_same _ _ q).mono fun _ _ z => of z.1
    · exact .ite (fun _ => .throw (of rfl)) fun _ => .pure (of rfl)
theorem listing_same (b) (M : Memory) : Fits.Ends (listing aes b) M fun _ N => counts N = counts M ∧ N.work = M.work :=
  .catch' _ (Fits.begins_ends b M) (fun _ _ ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e⟩ => e ▸ ⟨rfl, rfl⟩) fun _ _ q => .modify (.throw (by
    cases (q : _ = M)
    cases (Memory.coinIn b).bind M.find
    exacts [⟨rfl, rfl⟩, ⟨(close_same ..).1, (close_same ..).2.1⟩]))
theorem takesPart_up (a x) (M : Memory) : Fits.Ends (takesPart aes a x) M fun _ => Up 1 M := fun r N e => by
  have d := (Fits.takesPart_did a x M r N e).counts
  have : Fits.Ends (takesPart aes a x) M fun _ N => N.batches ≤ M.batches + 1 ∧ N.attempts ≤ M.attempts + 128 ∧ N.served ≤ M.served + 1 := by
    refine .modify (.caught (fun _ N => N.batches ≤ M.batches + 1 ∧ N.attempts ≤ M.attempts + 128 ∧ N.served ≤ M.served + 1)
      (.ite (fun _ => (listing_same _ _).mono fun _ N q => ?_) fun _ => (onPart_counts _ _ _).mono fun _ N q => ?_) fun r t q => ?_)
    · simp only [counts, Prod.mk.injEq] at q; split at q <;> omega
    · dsimp only at q; split at q <;> omega
    · cases r
      exacts [.ite (fun _ => .pure q) fun _ => .ite (fun _ => .pure q) fun _ => .throw q, .pure q]
  have := this r N e
  simp only [Fits.served] at d
  unfold Up; omega
omit X in
theorem parts_small : ∀ {n b l}, partsOf n b = some l → l.length ≤ n ∧ ∀ x ∈ l, x.2.length ≤ b.length
  | n + 1, k :: b, l, h => by
    rw [partsOf] at h
    split at h
    · cases h; simp
    obtain ⟨x, e, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨l, h', rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨a, c⟩ := parts_small h'
    rw [nextPart] at e
    split at e <;> cases e
    exact ⟨Nat.succ_le_succ a, List.forall_mem_cons.2 ⟨by simp; omega, fun y m => (c y m).trans (by simp; omega)⟩⟩
  | 0, _, _, h | _ + 1, [], _, h => by simp [partsOf] at h
theorem answers_up (n b) (M : Memory) : Fits.Ends (answers aes n b) M fun _ => Up 256 M := by
  have z (k) : Up k M M := by unfold Up; omega
  by_cases h : M.last.1 < n
  swap
  · intro _ _ e; rw [Fits.answers_old h] at e; cases ok_inj e; exact z _
  refine (Fits.answers_new h (Q := fun _ => Up 256 M) ?_).mono fun _ _ ⟨t, q, e⟩ => e ▸ q
  refine .inside (fun _ => z _) fun l e => .keep (I := Up 256 M) ?_ (fun _ _ => id) fun y _ q => .inside (fun _ => q) fun _ _ => ?_
  · have len := (parts_small (Option.filter_eq_some_iff.1 (Fits.orElse_ok (ok_inj e))).1).1
    suffices ∀ (l : List Part) a k N, Up k M N → Fits.Ends (l.foldlM (takesPart aes) a) N fun _ => Up (k + l.length) M from
      (this l _ 0 M (z 0)).mono fun _ _ q => by unfold Up at *; omega
    intro l
    induction l with
    | nil => exact fun _ _ _ q => .pure q
    | cons x l ih =>
      intro a k N q
      rw [List.foldlM_cons, List.length_cons, Nat.add_comm l.length, ← Nat.add_assoc]
      exact .keep ((takesPart_up a x N).mono fun _ _ => q.trans) (fun _ _ p => by unfold Up at *; omega) fun c t p => ih c _ t p
  · split
    exacts [.ite (fun _ => .throw q) fun _ => .pure q, .pure q]

end Refine.FrazilRobust.Proof.Letters
