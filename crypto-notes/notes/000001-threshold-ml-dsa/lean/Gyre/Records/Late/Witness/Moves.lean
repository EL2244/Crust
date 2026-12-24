import Gyre.Records.Late.Proof.StepResolve
import Gyre.Reshare.Witness.Armed
/-! # Moves of the late game with resharing on a fixed table, for a set of honest members -/
noncomputable section
namespace Gyre.Records.Late.Witness
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows trim Event View Plan Coins Suite Ext header gyre gyreGood Valid muOf)
open Gyre.Reshare (Committee program tape slice pick dealt)
variable {p : Setup} {κ : Kinds p} {α β : Type}

section
variable (F : Format κ) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (T : (x : In κ) → x.Out) (ω : Draws κ)
/-- One move of the game, with the oracles answered by the table `T`. -/
def Next (s s' : State κ) : Prop := ∃ mv r, hostL F Γ H E T plainHook ω (.inr mv) (s, ()) = pure (r, s', ())
abbrev Later := Relation.ReflTransGen (Next F Γ H E T ω)
/-- Honest code gives `a` on the table. -/
def Ev (c : Act κ Empty (fun _ => Unit) α) (a : α) : Prop := ∀ l, ∃ l', c.serve (resolveT F T) l = pure (a, l')
/-- The digest of the transcript after the events `U`. -/
def chain (head : κ.Digest) (U : View p) : κ.Digest := U.foldl (fun V e => digest F T (.next V e)) head
end
variable {F : Format κ} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {T : (x : In κ) → x.Out} {ω : Draws κ}
theorem chain_snoc (head) (U : View p) (e) : chain F T head (U ++ [e]) = digest F T (.next (chain F T head U) e) := by simp [chain]
namespace Ev
theorem pure (a : α) : Ev F T (pure a) a := fun l => ⟨l, rfl⟩
theorem bind {c : Act κ Empty (fun _ => Unit) α} {f : α → Act κ Empty (fun _ => Unit) β} {a b} (h : Ev F T c a) (h' : Ev F T (f a) b) :
    Ev F T (c >>= f) b := fun l => by
  obtain ⟨l₁, e⟩ := h l
  obtain ⟨l₂, e'⟩ := h' l₁
  exact ⟨l₂, by rw [serve_seq, e, pure_bind, e']⟩
theorem map {c : Act κ Empty (fun _ => Unit) α} {a} (h : Ev F T c a) (f : α → β) : Ev F T (f <$> c) (f a) := h.bind (pure _)
theorem hash (a : Datum κ) : Ev F T (hash a) (digest F T a) := fun _ => ⟨_, rfl⟩
theorem look (x : In κ) : Ev F T (look x) (T x) := fun _ => ⟨_, rfl⟩
theorem each {n} {f : Fin n → Act κ Empty (fun _ => Unit) α} {v : Fin n → α} (h : ∀ i, Ev F T (f i) (v i)) : Ev F T (each n f) v := by
  induction n with
  | zero => rw [Subsingleton.elim v Fin.elim0]; exact pure _
  | succ n ih =>
    rw [each_succ]
    exact (h 0).bind ((ih fun i => h i.succ).bind fun l => ⟨l, congrArg (fun a : Fin (n + 1) → α => (Pure.pure (a, l) : Prog Empty _ _)) (Fin.cons_self_tail v)⟩)
end Ev
/-- The moves of a process that has joined a batch. -/
def Inner : Move κ → Prop | .start .. | .deal .. | .receive .. => False | _ => True
variable (hF : ∀ a, NoDraw (F.code a))
include hF
theorem next_of (mv : Move κ) {s s' : State κ} {v} (h : Ev F T (drive F Γ H E plainHook ω mv s ()) (v, s', ())) :
    ∃ l, Next F Γ H E T ω s { s' with log := l } := by
  obtain ⟨l, e⟩ := h s.log
  exact ⟨l, mv, _, by rw [hostL_eq hF, e]; rfl⟩
theorem next_step (mv : Move κ) {s s' : State κ} {v x sid M} (hx : s.procs[mv.proc s]? = some x) (hb : x.batch = some (sid, M))
    (hm : Inner mv)
    (h : Ev F T (step F Γ H E plainHook ω.1 (mv.proc s) x sid M mv s ()) (v, s', ())) : ∃ l, Next F Γ H E T ω s { s' with log := l } := by
  refine next_of hF mv (v := v) ?_
  cases mv <;> first | exact hm.elim | (simp only [drive, hx, hb, Option.elim_some]; exact h)
omit hF

/-- What new shares and gifts meet. -/
structure Rule (κ : Kinds p) where (share : Share κ → Prop) (gift : (Party p × κ.Digest × κ.Digest) × List Fq → Prop)
/-- A job that moves a key moves it to a committee within its bound. -/
def Safe (x : Job κ) : Prop := ∀ c a, x = .reshare c a → (κ.next c).Fit
/-- Shares and gifts stay, each new one meets `R`, and each new opening after a lock is one of a safe job. -/
structure Mono (R : Rule κ) (s s' : State κ) : Prop where
  disk : s.disk <+: s'.disk
  share : ∀ k ∈ s'.disk, k ∈ s.disk ∨ R.share k
  gifts : s.gifts <+: s'.gifts
  gift : ∀ y ∈ s'.gifts, y ∈ s.gifts ∨ R.gift y
  first : ∀ y ∈ s'.first, y ∈ s.first ∨ Safe y.job
variable {R : Rule κ}
theorem Mono.mark {s s' : State κ} (e : s'.disk = s.disk) (e' : s'.gifts = s.gifts) (h : ∀ y ∈ s'.first, y ∈ s.first ∨ Safe y.job) : Mono R s s' :=
  ⟨e ▸ List.prefix_refl _, fun _ h => .inl (e ▸ h), e' ▸ List.prefix_refl _, fun _ h => .inl (e' ▸ h), h⟩
theorem Mono.of {s s' : State κ} (e : s'.disk = s.disk) (e' : s'.gifts = s.gifts := by rfl) (e'' : s'.first = s.first := by rfl) : Mono R s s' :=
  .mark e e' fun _ h => .inl (e'' ▸ h)
theorem Mono.trans {a b c : State κ} (h : Mono R a b) (h' : Mono R b c) : Mono R a c :=
  ⟨h.disk.trans h'.disk, fun x hx => (h'.share x hx).elim (h.share x) .inr, h.gifts.trans h'.gifts,
    fun x hx => (h'.gift x hx).elim (h.gift x) .inr, fun x hx => (h'.first x hx).elim (h.first x) .inr⟩
theorem Mono.stored {s s' : State κ} (h : Mono R s s') {j name v} (e : s.stored j name = some v) : s'.stored j name = some v := by
  obtain ⟨l, hl⟩ := h.disk
  rw [State.stored, ← hl, List.find?_append, show s.disk.find? _ = some v from e]; rfl
theorem Mono.gave {s s' : State κ} (h : Mono R s s') {j sid V v} (e : s.gift j sid V = some v) : s'.gift j sid V = some v := by
  obtain ⟨l, hl⟩ := h.gifts
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 e
  rw [State.gift, ← hl, List.find?_append, hy]; rfl
/-- The process number `n j` of each member `j` of `J` meets `a j`. -/
def At (n : Party p → ℕ) (J : Finset (Party p)) (s : State κ) (a : Party p → Proc κ → Prop) : Prop :=
  ∀ j ∈ J, ∃ x, s.procs[n j]? = some x ∧ a j x
def Frame (n : Party p → ℕ) (J : Finset (Party p)) (s s' : State κ) : Prop :=
  s'.procs.length = s.procs.length ∧ ∀ k, (∀ j ∈ J, n j ≠ k) → s'.procs[k]? = s.procs[k]?
theorem Frame.trans {n J} {a b c : State κ} (h : Frame n J a b) (h' : Frame n J b c) : Frame n J a c :=
  ⟨h'.1.trans h.1, fun k hk => (h'.2 k hk).trans (h.2 k hk)⟩
theorem each_member {n : Party p → ℕ} {J : Finset (Party p)} (inj : Set.InjOn n J) {s₀ : State κ} {a b : Party p → Proc κ → Prop}
    {Q : Party p → State κ → Prop} (hQ : ∀ j s s', Mono R s s' → Q j s → Q j s')
    (step : ∀ s, Mono R s₀ s → Frame n J s₀ s → At n J s (fun i y => a i y ∨ b i y) → ∀ j ∈ J, ∀ x, s.procs[n j]? = some x → a j x →
      ∃ s' y, Later F Γ H E T ω s s' ∧ Mono R s s' ∧ Q j s' ∧ s'.procs = s.procs.set (n j) y ∧ b j y) (h : At n J s₀ a) :
    ∃ s', Later F Γ H E T ω s₀ s' ∧ Mono R s₀ s' ∧ Frame n J s₀ s' ∧ At n J s' b ∧ ∀ j ∈ J, Q j s' := by
  suffices H' : ∀ I ⊆ J, ∃ s', Later F Γ H E T ω s₀ s' ∧ Mono R s₀ s' ∧ Frame n I s₀ s' ∧ At n I s' b ∧ ∀ j ∈ I, Q j s' from H' J subset_rfl
  intro I
  induction I using Finset.induction with
  | empty => exact fun _ => ⟨s₀, .refl, .of rfl, ⟨rfl, fun _ _ => rfl⟩, by simp [At], by simp⟩
  | insert i I hi ih =>
    intro hI
    have hiJ := hI (mem_insert_self i I)
    have hIJ : I ⊆ J := (subset_insert i I).trans hI
    obtain ⟨s, l, m, f, t, q⟩ := ih hIJ
    have old j (hj : j ∈ J) (hn : j ∉ I) : ∃ x, s.procs[n j]? = some x ∧ a j x := by
      obtain ⟨x, e, ax⟩ := h j hj
      exact ⟨x, (f.2 _ fun k hk ek => hn (inj (hIJ hk) hj ek ▸ hk)).trans e, ax⟩
    obtain ⟨x, e, ax⟩ := old i hiJ hi
    obtain ⟨s', y, l', m', q', e', ay⟩ := step s m ⟨f.1, fun k hk => f.2 k fun j hj => hk j (hIJ hj)⟩ (fun j hj => by
      by_cases hjI : j ∈ I
      exacts [(t j hjI).imp fun _ z => ⟨z.1, .inr z.2⟩, (old j hj hjI).imp fun _ z => ⟨z.1, .inl z.2⟩]) i hiJ x e ax
    refine ⟨s', l.trans l', m.trans m', ⟨by rw [e', List.length_set, f.1], fun k hk => ?_⟩, fun j hj => ?_, fun j hj => ?_⟩
    · rw [e', List.getElem?_set_ne (hk i (mem_insert_self ..))]; exact f.2 k fun j hj => hk j (mem_insert_of_mem hj)
    · rcases mem_insert.1 hj with rfl | hj
      · exact ⟨y, by rw [e', List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1], ay⟩
      · obtain ⟨z, ez, az⟩ := t j hj
        exact ⟨z, by rw [e', List.getElem?_set_ne fun en => hi (inj hiJ (hIJ hj) en ▸ hj)]; exact ez, az⟩
    · rcases mem_insert.1 hj with rfl | hj
      exacts [q', hQ j s s' m' (q j hj)]
/-- No other process is in the batch. -/
def Alone (n : Party p → ℕ) (J : Finset (Party p)) (sid : κ.Digest) (s : State κ) : Prop :=
  ∀ k y, s.procs[k]? = some y → (∀ j ∈ J, n j ≠ k) → y.batch.map (·.1) ≠ some sid
theorem Alone.frame {n J sid} {s s' : State κ} (h : Alone n J sid s) (f : Frame n J s s') : Alone n J sid s' :=
  fun k y e hk => h k y ((f.2 k hk).symm.trans e) hk
theorem member_at {n J sid} {s : State κ} (h : Alone n J sid s) (t : At n J s fun j y => y.party = j) {j} (hj : j ∈ J) {x}
    (e : s.procs[n j]? = some x) (hb : x.batch.map (·.1) = some sid) : s.member sid j = some (x, n j) := by
  obtain ⟨x', e', hp⟩ := t j hj
  obtain rfl : x' = x := Option.some.inj (e'.symm.trans e)
  obtain ⟨⟨y, k⟩, hy⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (xs := s.procs.zipIdx)
    (p := fun y => decide (y.1.party = j ∧ y.1.batch.map (·.1) = some sid))).2 ⟨(x', n j), List.mem_zipIdx_iff_getElem?.2 e, by simp [hp, hb]⟩)
  have a := List.mem_zipIdx_iff_getElem?.1 (List.mem_of_find?_eq_some hy)
  have c : y.party = j ∧ y.batch.map (·.1) = some sid := by simpa using List.find?_some hy
  obtain ⟨i, hi, rfl⟩ : ∃ i ∈ J, n i = k := by by_contra! no; exact h k y a no c.2
  obtain ⟨z, ez, pz⟩ := t i hi
  obtain rfl : z = y := Option.some.inj (ez.symm.trans a)
  obtain rfl : i = j := pz.symm.trans c.1
  obtain rfl : z = x' := Option.some.inj (ez.symm.trans e)
  exact hy

/-- A batch of honest dealers, with its program on sharings. -/
structure Bat (κ : Kinds p) where
  (job : Job κ) (line : Option (Line κ)) (sid : κ.Digest) (M : Hellos κ) (J : Finset (Party p)) (n : Party p → ℕ) (head : κ.Digest)
  (points : Party p → Party p → Rows p Fq) (plan : Plan Fq[X])
variable (F T) in
/-- Member `j` after the events `U`. -/
structure Bat.Is (b : Bat κ) (U : View p) (j : Party p) (x : Proc κ) : Prop where
  (party : x.party = j) (job : x.job = b.job) (line : x.line = b.line) (batch : x.batch = some (b.sid, b.M)) (points : x.points = b.points j)
  (seen : x.seen = some ⟨b.J, b.head, U, chain F T b.head U⟩) (halted : x.halted = false)
variable (Γ H E R) in
/-- From the state `s` on, each member runs the program on its shares. -/
def Bat.Runs (b : Bat κ) (s : State κ) : Prop := ∀ s', Mono R s s' → ∀ j ∈ b.J, ∀ x : Proc κ, x.party = j → x.job = b.job → x.line = b.line →
  x.batch = some (b.sid, b.M) → x.points = b.points j → ∀ U,
    node Γ H E s' x b.J U = ((b.plan.run U).1.map (eval (b.job.com.point j)), (b.plan.run U).2)
structure Bat.Fine (b : Bat κ) : Prop where
  (inj : Set.InjOn b.n b.J) (listed : ∀ j ∈ b.J, (b.M j).isSome) (quorum : b.job.com.T ≤ #b.J) (many : 2 * b.job.com.f + 1 ≤ #b.J)
  (degree : b.job.com.f ≤ p.f) (low : b.plan.Low b.job.com.f) (safe : Safe b.job)
variable (F Γ H E T ω R) in
def Moved (b : Bat κ) (s : State κ) (a : Party p → Proc κ → Prop) (Q : State κ → Prop) : Prop :=
  ∃ s', Later F Γ H E T ω s s' ∧ Mono R s s' ∧ Frame b.n b.J s s' ∧ At b.n b.J s' a ∧ Q s'
variable {b : Bat κ} {s : State κ} {U : View p}
theorem Bat.Runs.mono (k : b.Runs Γ H E R s) {s'} (m : Mono R s s') : b.Runs Γ H E R s' := fun t m' => k t (m.trans m')
theorem Bat.Runs.place (k : b.Runs Γ H E R s) {s'} (m : Mono R s s') {j} (hj : j ∈ b.J) {x} (h : b.Is F T U j x) {c} (hc : (b.plan.run U).1 = c) :
    place Γ H E s' x = (c.map (eval (b.job.com.point j)), (b.plan.run U).2) := by
  rw [Late.place, h.seen]; exact hc ▸ k s' m j hj x h.party h.job h.line h.batch h.points U
theorem Moved.then {a a' Q Q'} (h : Moved F Γ H E T ω R b s a Q) (h' : ∀ s', Mono R s s' → Frame b.n b.J s s' → At b.n b.J s' a →
    Moved F Γ H E T ω R b s' a' Q') : Moved F Γ H E T ω R b s a' Q' := by
  obtain ⟨s₁, l, m, f, t, -⟩ := h
  obtain ⟨s₂, l', m', f', t', q⟩ := h' s₁ m f t
  exact ⟨s₂, l.trans l', m.trans m', f.trans f', t', q⟩
theorem valid_at (B : b.Fine) (o : Alone b.n b.J b.sid s) {y : Party p → Claim κ}
    (t : At b.n b.J s fun j x => x.party = j ∧ x.batch = some (b.sid, b.M) ∧ y j ∈ x.said.map (·.1)) {j} (hj : j ∈ b.J) :
    s.valid b.sid b.M (y j) j := by
  obtain ⟨x, e, -, hb, hy⟩ := t j hj
  exact ⟨B.listed j hj, .inr ⟨_, member_at o (fun i hi => (t i hi).imp fun _ z => ⟨z.1, z.2.1⟩) hj e (by rw [hb]; rfl), hy⟩⟩
end Gyre.Records.Late.Witness
