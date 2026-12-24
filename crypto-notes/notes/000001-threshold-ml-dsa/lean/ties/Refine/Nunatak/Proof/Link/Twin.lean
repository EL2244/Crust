import Refine.Nunatak.Statement.Link
import Refine.Nunatak.Proof.Game.Sim
/-! # A call at the two bases: with the keys in the notes, and with the keys of honest links at the holder -/
noncomputable section
namespace Refine.Nunatak.Code
open Common _root_.Nunatak _root_.Nunatak.Protocol Wire Classical Function
open nunatak (Abort)

abbrev Run' := RunOn Asks Replies
def purposes : List String := ["1", "2", "3", "4", "close", "skip"]
def label (s : String) : Bytes := ascii ("nunatak/sign-" ++ s)
theorem label_inj : ∀ s ∈ purposes, ∀ s' ∈ purposes, label s = label s' → s = s' := by decide +kernel
variable (mac : Mac) (c : Corruption)
/-- Both signers are honest in these roles. -/
def Pairs (r : nunatak.Roles) : Prop := c.active = true → r.dealer.val = c.party
/-- The notes N, the links l of the forger's notes and the holder S, with the names M, after at most n tests. -/
structure Rel (M : Names) (n : ℕ) (N : Notes) (l : Bytes → Bytes) (S : Holder) : Prop where
  names : N.names = M
  keys : ∀ sid, if l sid = away then ∃ k, S.keys.lookup sid = some k ∧ N.link sid = .ofFn k else N.link sid = l sid
  tagged : ∀ e ∈ S.tagged, ∃ s ∈ purposes, e.2.1 = label s ∧ (e.1, s, e.2.2) ∈ N.sealed
  won : N.forged = true → S.won = true
  held : ∀ p, ∀ b ∈ (N.party p).batches, (Pairs c b.2 ↔ l b.1 = away) ∧ b.1 ∈ M.batches
  plans : M.plans.length = M.batches.length ∧ ∀ sid, ∀ y ∈ M.plans[M.batch sid]?, (Pairs c y.2.roles ↔ l sid = away) ∧ sid ∈ M.batches
  fresh : (∀ sid, sid ∉ M.batches → S.keys.lookup sid = none) ∧ S.keys.length ≤ M.batches.length
  tests : S.tests ≤ n
  back : S.won = true → N.forged = true
  sealedT : ∀ e ∈ N.sealed, (l e.1 = away → (e.1, label e.2.1, e.2.2) ∈ S.tagged) ∧ (e.1 ∈ M.batches ∨ e.1 = [])
  long : [] ∉ M.batches
/-- A program with the holder's asks, run against a host and the holder. -/
def under {α : Type} (h : Host) (q : Prog Asks Replies α) (st : MState) (S : Holder) : world.Prog ((α × MState) × Holder) :=
  (q.serve (passing h) st).serve (holder mac) S
/-- The two runs give the same result and state, and notes that differ in the links alone. -/
def Match {α : Type} (M : Names) (n : ℕ) (r : (α × Notes) × MState) (r' : ((α × Notes) × MState) × Holder) : Prop :=
  ∃ l, r'.1 = ((r.1.1, { r.1.2 with link := l }), r.2) ∧ Rel c M n r.1.2 l r'.2
def Twin {α : Type} (k : ℕ) (x : Run α) (x' : Run' α) : Prop := ∀ h M n N l S st, Rel c M n N l S →
  Sim (Match c M (n + k)) (fun _ => False) (sem h x N st) (under mac h (x'.run.run { N with link := l }) st S)

variable {mac c} {α β : Type} {M : Names} {n k j : ℕ} {N : Notes} {l : Bytes → Bytes} {S : Holder}
theorem Sim.weaken {R R' : α → β → Prop} {Bad p q} (h : Sim R Bad p q) (i : ∀ a b, R a b → R' a b) : Sim R' Bad p q := by
  induction h with
  | ret r => exact .ret (i _ _ r)
  | draw l _ ih => exact .draw l ih
  | bad b => exact .bad b
theorem Sim.seq {α' β' : Type} {R : α → β → Prop} {R' : α' → β' → Prop} {p q} (h : Sim R (fun _ => False) p q)
    {f : α → world.Prog α'} {g : β → world.Prog β'} (ok : ∀ a b, R a b → Sim R' (fun _ => False) (f a) (g b)) :
    Sim R' (fun _ => False) (p >>= f) (q >>= g) := h.bind ok fun _ x => x.elim
theorem Rel.more (h : Rel c M n N l S) {m} (e : n ≤ m) : Rel c M m N l S :=
  ⟨h.names, h.keys, h.tagged, h.won, h.held, h.plans, h.fresh, h.tests.trans e, h.back, h.sealedT, h.long⟩
theorem under_bind (h : Host) (q : Prog Asks Replies α) (f : α → Prog Asks Replies β) (st S) :
    under mac h (q >>= f) st S = under mac h q st S >>= fun r => under mac h (f r.1.1) r.1.2 r.2 := by
  unfold under; rw [serve_seq, serve_seq]
theorem serve_closed (x : world.Prog α) (S : Holder) : (closed x).serve (holder mac) S = (·, S) <$> x := by
  induction x with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask e => exact e.elim
theorem under_up (h : Host) (x : Below α) (st S) : under mac h (up x) st S = (·, S) <$> x.serve h st := by
  induction x generalizing st with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b st)
  | ask y k ih =>
    show under mac h (call (R := Replies) (.inl y) >>= fun r => up (k r)) st S = _ <$> (h y st >>= _)
    rw [under_bind, map_bind]
    have : under mac h (call (R := Replies) (.inl y)) st S = (·, S) <$> h y st := by
      unfold under; rw [serve_call]; exact serve_closed _ S
    rw [this, bind_map_left]
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem sim_to_map {p : world.Prog α} {f : α → β} {R : α → β → Prop} (h : ∀ a, R a (f a)) : Sim R (fun _ => False) p (f <$> p) := by
  induction p with
  | ret a => exact .ret (h a)
  | draw l k ih => exact .draw l ih
  | ask e => exact e.elim

theorem Twin.mono {x : Run α} {x'} (h : Twin mac c k x x') (e : k ≤ j) : Twin mac c j x x' := fun H M n N l S st r =>
  (h H M n N l S st r).weaken fun _ _ ⟨l, a, b⟩ => ⟨l, a, b.more (by omega)⟩
theorem Twin.bind' {x : Run α} {x'} {f : α → Run β} {f'} (h : Twin mac c k x x') (hf : ∀ a, Twin mac c j (f a) (f' a)) :
    Twin mac c (k + j) (x >>= f) (x' >>= f') := fun H M n N l S st r => by
  rw [sem_bind, ex_bind, under_bind]
  refine (h H M n N l S st r).seq fun a b ⟨l', e, r'⟩ => ?_
  rcases a with ⟨⟨_ | a, N'⟩, st'⟩ <;> rw [e]
  · exact .ret ⟨l', rfl, r'.more (by omega)⟩
  · exact Nat.add_assoc n k j ▸ hf a H M (n + k) N' l' b.2 st' r'
/-- A step with no test, and then the rest. -/
theorem Twin.bind {x : Run α} {x'} {f : α → Run β} {f'} (h : Twin mac c 0 x x') (hf : ∀ a, Twin mac c k (f a) (f' a)) :
    Twin mac c k (x >>= f) (x' >>= f') := (h.bind' hf).mono (by omega)
/-- A step, and then a rest with no test. -/
theorem Twin.then {x : Run α} {x'} {f : α → Run β} {f'} (h : Twin mac c k x x') (hf : ∀ a, Twin mac c 0 (f a) (f' a)) :
    Twin mac c k (x >>= f) (x' >>= f') := h.bind' hf
theorem Twin.tryCatch {x : Run α} {x'} {f : Abort → Run α} {f'} (h : Twin mac c k x x') (hf : ∀ e, Twin mac c 0 (f e) (f' e)) :
    Twin mac c k (tryCatch x f) (tryCatch x' f') := fun H M n N l S st r => by
  rw [sem_tryCatch]
  show Sim _ _ _ (under mac H ((x'.run.run _) >>= _) st S)
  rw [under_bind]
  refine (h H M n N l S st r).seq fun a b ⟨l', e, r'⟩ => ?_
  rcases a with ⟨⟨a | a, N'⟩, st'⟩ <;> rw [e]
  · exact hf a H M (n + k) N' l' b.2 st' r'
  · exact .ret ⟨l', rfl, r'⟩
theorem Twin.pure (a : α) : Twin mac c k (pure a) (pure a) := fun _ _ _ _ l _ _ r => .ret ⟨l, rfl, r.more (by omega)⟩
theorem Twin.throw (e : Abort) : Twin mac c k (throw e : Run α) (throw e) := fun _ _ _ _ l _ _ r => .ret ⟨l, rfl, r.more (by omega)⟩
theorem Twin.throw_bind (e : Abort) (f : α → Run β) (f' : α → Run' β) :
    Twin mac c k (MonadExcept.throw e >>= f) (MonadExcept.throw e >>= f') := fun _ _ _ _ l _ _ r => .ret ⟨l, rfl, r.more (by omega)⟩
theorem Twin.ite (d : Prop) [Decidable d] {x y : Run α} {x' y'} (a : Twin mac c k x x') (b : Twin mac c k y y') :
    Twin mac c k (if d then x else y) (if d then x' else y') := by split; exacts [a, b]
theorem Twin.mapM {γ : Type} {f : γ → Run α} {f'} (h : ∀ a, Twin mac c k (f a) (f' a)) (u : List γ) :
    Twin mac c (k * u.length) (u.mapM f) (u.mapM f') := by
  induction u with
  | nil => exact .pure _
  | cons a u ih =>
    rw [List.mapM_cons, List.mapM_cons]
    exact ((h a).bind' fun _ => ih.then fun _ => .pure _).mono (by simp [Nat.mul_succ, Nat.add_comm])
theorem Twin.forM {γ : Type} {f : γ → Run PUnit} {f'} (h : ∀ a, Twin mac c 0 (f a) (f' a)) (u : List γ) :
    Twin mac c 0 (u.forM f) (u.forM f') := by
  induction u with
  | nil => exact .pure _
  | cons a u ih => exact (h a).bind fun _ => ih
theorem Twin.ask (x : Protocol.Ask etaMac) : Twin mac c 0 (ask x) (ask x) := fun H M n N l S st r => by
  have : under mac H ((Wire.ask x : Run' _).run.run { N with link := l }) st S =
      (fun a => (((.ok a.1, { N with link := l }), a.2), S)) <$> H (.inr x) st := by
    show under mac H (up (call (.inr x)) >>= fun a => Pure.pure (Except.ok a, _)) st S = _
    rw [under_bind, under_up, serve_call, bind_map_left, ← bind_pure_comp]; rfl
  rw [sem_ask, this, ← bind_pure_comp]
  exact (Sim.refl (leaves_true _)).seq fun a b e => e.1 ▸ .ret ⟨l, rfl, r⟩

variable (p : Party)
theorem Twin.me : Twin mac c 0 (me p) (me p) := fun _ _ _ _ l _ _ r => .ret ⟨l, rfl, r⟩
theorem Twin.index (t) : Twin mac c 0 (index p t) (index p t) := fun _ _ _ _ l _ _ r => .ret ⟨l, rfl, r⟩
theorem Twin.released (a) : Twin mac c 0 (released p a) (released p a) := fun _ _ _ _ l _ _ r => .ret ⟨l, rfl, r⟩
theorem Rel.upd (r : Rel c M n N l S) {f : Note → Note} (hf : ∀ b ∈ (f (N.party p)).batches, (Pairs c b.2 ↔ l b.1 = away) ∧ b.1 ∈ M.batches) :
    Rel c M n (N.upd p f) l S :=
  ⟨r.names, r.keys, r.tagged, r.won, fun q b hb => by
    by_cases e : q = p
    · subst e; exact hf b (by simpa using hb)
    · exact r.held q b (by rwa [upd_party_ne _ _ _ e] at hb), r.plans, r.fresh, r.tests, r.back, r.sealedT, r.long⟩
theorem Twin.change {f : Note → Note} (hf : ∀ n, ∀ b ∈ (f n).batches, b ∈ n.batches := by exact fun _ _ x => x) :
    Twin mac c 0 (change p f) (change p f) := fun _ _ _ _ l _ _ r => .ret ⟨l, rfl, r.upd p fun b x => r.held p b (hf _ b x)⟩
theorem Twin.approvals (f : Notes → Party → List ((Bytes × nunatak.Roles) × Bool)) (e : ∀ N l, f { N with link := l } = f N) :
    Twin mac c 0 (modify fun N => { N with approvals := f N }) (modify fun N => { N with approvals := f N }) :=
  fun _ _ _ N l _ _ r => .ret ⟨l, by dsimp only; rw [e], r.names, r.keys, r.tagged, r.won, r.held, r.plans, r.fresh, r.tests, r.back, r.sealedT, r.long⟩
omit p in
theorem lift_run (q : Prog Asks Replies α) (N : Notes) : (monadLift q : Run' α).run.run N = q >>= fun a => pure (.ok a, N) := by
  show (q >>= fun a => pure (a, N)) >>= _ = _
  rw [bind_assoc]; rfl
theorem Rel.idIn (r : Rel c M n N l S) (t) : ((N.party p).id t).1 ∈ M.batches ∨ ((N.party p).id t).1 = [] := by
  unfold Note.id
  cases e : (N.party p).batches[(N.party p).attempts[t]!.batch]? with
  | none => exact .inr rfl
  | some b => exact .inl (r.held p b (List.mem_of_getElem? e)).2
theorem Rel.pairOf (r : Rel c M n N l S) (t) (e : l ((N.party p).id t).1 = away) : (N.party p).Pair c t := by
  have k := r.keys ((N.party p).id t).1
  rw [if_pos e] at k
  unfold Note.Pair Note.roles
  unfold Note.id at e k
  cases a : (N.party p).batches[(N.party p).attempts[t]!.batch]? with
  | none =>
    rw [a] at k
    obtain ⟨y, u, -⟩ := k
    have := r.fresh.1 [] r.long
    simp only [Option.elim] at u
    rw [this] at u; cases u
  | some b =>
    rw [a] at e
    exact ⟨b.2, rfl, (r.held p b (List.mem_of_getElem? a)).1.2 e⟩
theorem Twin.tagOf (t) {s} (hs : s ∈ purposes := by decide) (d) : Twin mac c 0 (tagOf mac p t s d) (tagOf mac p t s d) :=
  fun H M n N l S st r => by
  have k := r.keys ((N.party p).id t).1
  rw [sem_tagOf]
  have e : (Wire.tagOf mac p t s d : Run' _).run.run { N with link := l } = _ :=
    lift_run (Base.tag mac (l ((N.party p).id t).1) ((N.party p).id t).1 s d) { N.seal ((N.party p).id t).1 s d with link := l }
  rw [e]
  show Sim _ _ _ (under mac H ((if l ((N.party p).id t).1 = away then _ else _ : Prog Asks Replies Bytes) >>= _) st S)
  clear e
  split at k <;> rename_i e
  · obtain ⟨y, a, b⟩ := k
    rw [if_pos e]
    refine .ret ⟨l, by simp only [Holder.mac, a, Notes.linkAt, b]; rfl, ?_⟩
    show Rel c M n (N.seal ((N.party p).id t).1 s d) l { S with tagged := if (S.keys.lookup ((N.party p).id t).1).isSome then
      (((N.party p).id t).1, label s, d) :: S.tagged else S.tagged }
    rw [a, Option.isSome_some, if_pos rfl]
    refine ⟨r.names, r.keys, fun x hx => ?_, r.won, r.held, r.plans, r.fresh, r.tests, r.back, fun x hx => ?_, r.long⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨s, hs, rfl, List.mem_cons_self⟩
      · obtain ⟨u, v, w, z⟩ := r.tagged x hx; exact ⟨u, v, w, List.mem_cons_of_mem _ z⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨fun _ => List.mem_cons_self, r.idIn p t⟩
      · exact ⟨fun z => List.mem_cons_of_mem _ ((r.sealedT x hx).1 z), (r.sealedT x hx).2⟩
  · rw [if_neg e]
    refine .ret ⟨l, by simp only [Notes.linkAt, k], r.names, r.keys, fun x hx => ?_, r.won, r.held, r.plans, r.fresh, r.tests, r.back, fun x hx => ?_, r.long⟩
    · obtain ⟨u, v, w, z⟩ := r.tagged x hx; exact ⟨u, v, w, List.mem_cons_of_mem _ z⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨fun z => absurd z e, r.idIn p t⟩
      · exact r.sealedT x hx
theorem Twin.check {stop stop'} (h : ∀ e, Twin mac c 0 (stop e) (stop' e)) (t) {s} (hs : s ∈ purposes := by decide) (len log x) :
    Twin mac c 1 (check mac c p stop t s len log x) (check mac c p stop' t s len log x) := fun H M n N l S st r => by
  have k := r.keys ((N.party p).id t).1
  rw [sem_check]
  have e : (Wire.check mac c p stop' t s len log x).run.run { N with link := l } =
      if x.length ≠ len then (stop' .Malformed).run.run { N with link := l } else
      Base.test mac (l ((N.party p).id t).1) ((N.party p).id t).1 s (log ++ x.take (len - 32)) (x.drop (len - 32)) >>= fun b =>
        (if b = false then stop' .Mac else
          if (N.party p).Pair c t ∧ (((N.party p).id t).1, s, log ++ x.take (len - 32)) ∉ N.sealed then
            set { N with link := l, forged := true } else Pure.pure () : Run' Unit).run.run { N with link := l } := by
    show (ExceptT.run (if x.length ≠ len then _ else _ : Run' Unit)).run _ = _
    split
    · rfl
    · rw [ex_bind, lift_run, bind_assoc]
      congr 1; funext b
      cases b
      · rfl
      · show (ExceptT.run (_root_.ite _ _ _ : Run' Unit)).run _ = (ExceptT.run (_root_.ite _ _ _ : Run' Unit)).run _
        simp only [Bool.true_eq_false, if_false]
        unfold Note.Pair
        split_ifs <;> rfl
  rw [e]
  clear e
  split
  · exact (h _).mono (j := 1) (by omega) H M n N l S st r
  show Sim _ _ _ (under mac H ((if l ((N.party p).id t).1 = away then _ else _ : Prog Asks Replies Bool) >>= _) st S)
  have last {S' : Holder} {b : Bool} (eb : b = decide (x.drop (len - 32) = (N.linkAt mac p t).tag s (log ++ x.take (len - 32))))
      (r' : Rel c M (n + 1) N l { S' with won := S.won }) (up' : S.won = true → S'.won = true) (w : b = true → (N.party p).Pair c t →
        (((N.party p).id t).1, s, log ++ x.take (len - 32)) ∉ N.sealed → S'.won = true)
      (w' : S'.won = true → S.won = true ∨ (b = true ∧ (N.party p).Pair c t ∧
        (((N.party p).id t).1, s, log ++ x.take (len - 32)) ∉ N.sealed)) :
      Sim (Match c M (n + 1)) (fun _ => False)
        (if x.drop (len - 32) ≠ (N.linkAt mac p t).tag s (log ++ x.take (len - 32)) then sem H (stop .Mac) N st
          else Pure.pure ((.ok (), N.flag c p t s (log ++ x.take (len - 32))), st))
        (under mac H ((if b = false then stop' .Mac else
          if (N.party p).Pair c t ∧ (((N.party p).id t).1, s, log ++ x.take (len - 32)) ∉ N.sealed then
            set { N with link := l, forged := true } else Pure.pure () : Run' Unit).run.run { N with link := l }) st S') := by
    subst eb
    split <;> rename_i e
    · rw [if_pos (by simpa using e)]
      exact h _ H M (n + 1) N l S' st ⟨r'.names, r'.keys, r'.tagged, fun z => up' (r'.won z), r'.held, r'.plans, r'.fresh, r'.tests,
        fun z => (w' z).elim r'.back fun y => absurd (by simpa using y.1) e, r'.sealedT, r'.long⟩
    rw [if_neg (by simpa using e)]
    unfold Notes.flag
    split <;> rename_i f
    · exact .ret ⟨l, rfl, r'.names, r'.keys, r'.tagged, fun _ => w (by simpa using e) f.1 f.2, r'.held, r'.plans, r'.fresh, r'.tests, fun _ => rfl, r'.sealedT, r'.long⟩
    · exact .ret ⟨l, rfl, r'.names, r'.keys, r'.tagged, fun z => up' (r'.won z), r'.held, r'.plans, r'.fresh, r'.tests,
        fun z => (w' z).elim r'.back fun y => absurd y.2 f, r'.sealedT, r'.long⟩
  split at k <;> rename_i e
  · obtain ⟨y, a, b⟩ := k
    rw [if_pos e]
    refine last (b := decide (S.mac mac _ (label s) _ = some _)) ?_
      ⟨r.names, r.keys, r.tagged, r.won, r.held, r.plans, r.fresh, Nat.succ_le_succ r.tests, r.back, r.sealedT, r.long⟩
      (fun z => by simp [z]) (fun u _ v => ?_) fun z => ?_
    rotate_left 2
    · have z : (S.won || _ && _) = true := z
      rw [Bool.or_eq_true, Bool.and_eq_true] at z
      exact z.imp_right fun y => ⟨y.1, r.pairOf p t e, fun v => absurd ((r.sealedT _ v).1 e) (of_decide_eq_true y.2)⟩
    · simp only [Holder.mac, a, Notes.linkAt, b, Option.map_some, Option.some.injEq, Link.tag, label, eq_comm]
    · have : (((N.party p).id t).1, label s, log ++ x.take (len - 32)) ∉ S.tagged := fun z => by
        obtain ⟨s', a₁, a₂, a₃⟩ := r.tagged _ z
        exact v (label_inj s hs s' a₁ a₂ ▸ a₃)
      show (S.won || _ && _) = true
      rw [Bool.or_eq_true, Bool.and_eq_true]
      exact .inr ⟨u, decide_eq_true this⟩
  · rw [if_neg e]
    refine last (S' := S) (by simp only [Notes.linkAt, k]) (r.more (by omega)) id (fun _ ⟨ρ, a, b⟩ _ => absurd ?_ e) .inl
    obtain ⟨y, a₁, rfl⟩ := Option.map_eq_some_iff.1 a
    simpa only [Note.id, a₁, Option.elim] using (r.held p y (List.mem_of_getElem? a₁)).1.1 b

end Refine.Nunatak.Code
