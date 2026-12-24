import Glaze.Game.Proof.RimeKeys.RunsSteps
/-! # Honest key generation: four rounds, the certification and Recover -/
noncomputable section
namespace Glaze.Game.RimeKeys.Runs
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical
open Finset hiding image
open scoped ENNReal
open Generated.Runs
variable {Γ : Setting} {test : Pair → Prop} {tests : ℕ → Pair → Prop} {hides : Prop} {u α : Type} {i : Party Γ.ρ} {H : (x : Under Γ) → u → PMF (Hashes₃ Γ x × u)}
  {bad G : Party Γ.ρ → Prop} {w : Env₇ Γ u} {runs : Party Γ.ρ → ℕ} {Qa Qs Qr : ℕ} {z : Outer Γ tests hides u} {r : Turn Γ tests hides}
  {e₁ e₂ e₃ e₄ : Entries Γ.ρ} {sec : Party Γ.ρ → Secrets} {salt : Dig} {a : Rho × Mat}

theorem first_step {st c x} (pos : ∀ i, 0 < runs i) (tied : Tied st z.1) (cor : z.1.log.Corrupt = bad) (blank : ∀ i, (full st z.1 i).2 = empty Γ)
    (quiet : ∀ i run x o n, .step i run x o n ∉ z.1.log.events) (un : ∀ l x, .inr x ∉ z.1.shared.signed l) (keys : z.1.shared.keys = fun _ => none) :
    Sat (net H (model₇ Γ tests hides runs Qa Qs Qr)) (everyone 0 (.inl (.keygen c x)) st) z fun r y => ∃ es sec, At bad (fun _ => True) [] es sec r y ∧
      Grows (fun _ => False) z.around y.around ∧ ∀ i, y.2.2 (.coin i (sec i).coin) = some (es i).digest := by
  refine (round _ (fun i y s => Posted True [] (fun b s w => w.2.2 (.coin i s.coin) = some b.digest) y (s.1 0) s.2) tied
    (fun i => ⟨?_, fun _ t ⟨o, n, m⟩ => quiet _ _ _ _ _ m⟩) (fun i j w o n ne l => ⟨?_, fun c t ⟨o, n, m⟩ =>
      (List.mem_cons.1 m).elim (fun m => ne (by injection m with m; exact m.symm)) fun m => l.2 c t ⟨o, n, m⟩⟩)
    (fun i => only_step (only_bind (only_call trivial) fun _ => only_pure))
    (fun i j y s w w' n b p => p.keep fun _ _ => b.table _ _) fun i bad w g _ => ?_).mono fun _ _ c =>
      let ⟨es, sec, a, g, p⟩ := c.1.at (F := fun i b s w => w.2.2 (.coin i s.coin) = some b.digest) id id un keys
        (fun _ _ _ _ _ m => (quiet _ _ _ _ _ m).elim) nofun c.2
      ⟨es, sec, cor ▸ a, g, fun i => p i trivial⟩
  · refine lt_of_eq_of_lt (List.countP_eq_zero.2 fun e m => ?_) (pos i)
    split
    exacts [(quiet _ _ _ _ _ m).elim, nofun]
  · refine lt_of_eq_of_lt ?_ l.1
    exact List.countP_cons_of_neg (by simpa using ne)
  · refine sat_turn (P := Posted True [] fun b s w => w.2.2 (.coin i s.coin) = some b.digest) ?_
    exact does_bind (does_op (sat_bind.2 (sat_sample fun c => sat_map.2 (sat_holds.mono fun v w' e =>
      sat_pure.2 ⟨blank i, fun n => (n trivial).elim, fun _ => ⟨_, rfl, rfl, e⟩⟩))))

theorem second_step (h : At bad (fun _ => True) [] e₁ sec r z) :
    Sat (net H (model₇ Γ tests hides runs Qa Qs Qr)) (everyone 0 (.inr (.next (entries r.1))) r.2) z fun r y => ∃ e₂,
      At bad (fun _ => True) [e₁] e₂ sec r y ∧ Grows (· = 0) z.around y.around ∧
        ∀ i, (e₂ i).bytes = (sec i).coin ∧ .inl (e₁, e₂ i) ∈ y.1.shared.signed i := by
  rw [h.entries]
  refine (h.round' e₁ (fun i => Posted True [e₁] fun b s w => s = sec i ∧ b.bytes = s.coin ∧ .inl (e₁, b) ∈ w.1.signed i)
    (fun i j _ _ _ _ _ _ b p => p.keep fun _ _ c => ⟨c.1, c.2.1, b.signed _ c.2.2⟩) (fun i _ _ n => (n ⟨trivial, rfl⟩).elim)
    fun i bad w _ _ _ _ => ?_).mono fun r y c => ?_
  · rw [advance, if_neg (not_not.2 rfl)]
    exact does_bind (does_op (sat_pure.2 (does_bind (does_op (sat_map.2 (sat_sign (sat_pure.2
      ⟨rfl, fun n => (n trivial).elim, fun _ => ⟨_, rfl, rfl, rfl, rfl, by simp [Trail.step]⟩⟩)))))))
  obtain ⟨es, sec', a, g, p⟩ := c.1.at (G := fun _ => True) (F := fun i b s w => s = sec i ∧ b.bytes = s.coin ∧ .inl (e₁, b) ∈ w.1.signed i)
    (by simp) (by simp) h.unsigned h.keys h.logged nofun c.2
  obtain rfl : sec' = sec := funext fun i => (p i trivial).1
  exact ⟨es, h.corrupt ▸ a, g, fun i => (p i trivial).2⟩

/-- The coins are open. -/
structure Opened (bad : Party Γ.ρ → Prop) (e₁ e₂ : Entries Γ.ρ) (sec : Party Γ.ρ → Secrets) (r : Turn Γ tests hides)
    (z : Outer Γ tests hides u) : Prop where
  stage : At bad (fun _ => True) [e₁] e₂ sec r z
  coins : ∀ i, z.2.2 (.coin i (e₂ i).bytes) = some (e₁ i).digest
  signed : ∀ i, .inl (e₁, e₂ i) ∈ z.1.shared.signed i
theorem two_steps {st} (pos : ∀ i, 0 < runs i) (tied : Tied st z.1) (cor : z.1.log.Corrupt = bad) (blank : ∀ i, (full st z.1 i).2 = empty Γ)
    (quiet : ∀ i run x o n, .step i run x o n ∉ z.1.log.events) (un : ∀ l x, .inr x ∉ z.1.shared.signed l) (keys : z.1.shared.keys = fun _ => none)
    (fresh : Fresh z.2.2) : Sat (net H (model₇ Γ tests hides runs Qa Qs Qr)) (relayed st 1) z fun r y =>
      ∃ e₁ e₂ sec, Opened bad e₁ e₂ sec r y ∧ Fresh y.2.2 := by
  simp only [relayed]
  exact (first_step pos tied cor blank quiet un keys).bind fun r y ⟨e₁, sec, a, g, c⟩ => (second_step a).mono fun r' y' ⟨e₂, a', g', b⟩ =>
    ⟨e₁, e₂, sec, ⟨a', fun i => (b i).1 ▸ g'.table _ _ (c i), fun i => (b i).2⟩, g'.fresh (by simp) (g.fresh (by simp) fresh)⟩

/-- The table holds salt and matrix. -/
def Holds (e₁ e₂ : Entries Γ.ρ) (salt : Dig) (a : Rho × Mat) (T : Cells Γ) : Prop :=
  T (.salt e₁ fun l => (e₂ l).bytes) = some (salt, a.1) ∧ T (.matrix a.1) = some a.2
theorem Holds.mono {T T' : Cells Γ} (h : Holds e₁ e₂ salt a T) (k : Grown T T') : Holds e₁ e₂ salt a T' := ⟨k _ _ h.1, k _ _ h.2⟩
/-- The entry of round 3, for the samples `d`. -/
def Veiled (test : Pair → Prop) (hides : Prop) (e₁ e₂ : Entries Γ.ρ) (a : Rho × Mat) (i : Party Γ.ρ) (d : Samples) (b : Entry) (s : Secrets) (T : Cells Γ) : Prop :=
  s.drawn = d ∧ ∃ pad, T (.pad [e₁, e₂] i s.op) = some pad ∧ pad.1 = b.digest ∧
    b.hidden = image a.2 ((piece test d).getD 0) + if hides then pad.2 else 0
theorem Veiled.mono {d b s} {T T' : Cells Γ} (h : Veiled test hides e₁ e₂ a i d b s T) (k : Grown T T') : Veiled test hides e₁ e₂ a i d b s T' :=
  let ⟨x, pad, y, v⟩ := h; ⟨x, pad, k _ _ y, v⟩
/-- The entries of round 3 are out. -/
def Hidden (bad : Party Γ.ρ → Prop) (salt : Dig) (a : Rho × Mat) (d : Party Γ.ρ → Samples) (r : Turn Γ tests hides)
    (z : Outer Γ tests hides u) : Prop := ∃ e₁ e₂ e₃ sec, At bad (fun i => piece (tests (process 0)) (d i) ≠ none) [e₁, e₂] e₃ sec r z ∧ Holds e₁ e₂ salt a z.2.2 ∧
      ∀ i, piece (tests (process 0)) (d i) ≠ none → Veiled (tests (process 0)) hides e₁ e₂ a i (d i) (e₃ i) (sec i) z.2.2
theorem Gives.via {Q β γ σ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {p : Prog Q R α} {f : α → Prog Q R β} {s a} {L : PMF γ} {P}
    (g : Gives h p s a) (b : Via h (f a) s L P) : Via h (p >>= f) s L P := g.bind_via fun _ _ e => e.1 ▸ e.2 ▸ b
theorem third_step (h : Opened bad e₁ e₂ sec r z) (holds : Holds e₁ e₂ salt a z.2.2) :
    Via (net H (model₇ Γ tests hides runs Qa Qs Qr)) (everyone 0 (.inr (.next (entries r.1))) r.2) z (each Γ.ρ.N fun _ => samples)
      (Hidden bad salt a) := by
  rw [h.stage.entries]
  refine (h.stage.round e₂ (fun i d => Posted (piece (tests (process 0)) d ≠ none) [e₁, e₂] fun b s w => Veiled (tests (process 0)) hides e₁ e₂ a i d b s w.2.2)
    (fun _ _ _ _ _ _ _ _ _ b p => p.keep fun _ _ c => c.mono b.table) (fun i _ _ _ n => (n ⟨trivial, rfl⟩).elim)
    fun i bad w _ _ g _ => ?_).mono fun d r y c => ?_
  · have hold := holds.mono g.table
    rw [advance, if_neg (not_not.2 rfl)]
    change Via _ (Prog.serve _ (each _ _ >>= _) _) _ _ _
    rw [serve_seq]
    refine Gives.via (does_checks ⟨rfl, rfl⟩) ?_
    dsimp only
    rw [serve_seq]
    refine Gives.via (does_coins (fun l => g.table _ _ (h.coins l)) ⟨rfl, rfl⟩) ?_
    dsimp only
    rw [if_pos ⟨fun l => g.signed l (h.signed l), fun _ => rfl⟩, serve_seq]
    refine Gives.via (does_expand (salt := salt) (a := a) hold.1 hold.2 ⟨rfl, rfl⟩) ?_
    dsimp only
    rw [serve_seq, op₇, serve_call, operate₇, bind_assoc]
    refine via_draw fun d => ?_
    rcases e : piece (tests (process 0)) d with _ | p
    · exact sat_bind.2 (sat_pure.2 (sat_pure.2 ⟨rfl, fun _ => rfl, fun n => (n rfl).elim⟩))
    · exact sat_bind.2 (sat_bind.2 (sat_sample fun op => sat_map.2 (sat_holds.mono fun pad w' c =>
        sat_pure.2 ⟨rfl, fun n => (n nofun).elim, fun _ => ⟨_, rfl, rfl, rfl, pad, c, rfl, by rw [e]; rfl⟩⟩)))
  obtain ⟨es, sec', b, g, p⟩ := c.1.at (G := fun i => piece (tests (process 0)) (d i) ≠ none) (F := fun i b s w => Veiled (tests (process 0)) hides e₁ e₂ a i (d i) b s w.2.2)
    (by simp) (by simp) h.stage.unsigned h.stage.keys h.stage.logged nofun c.2
  exact ⟨e₁, e₂, es, sec', h.stage.corrupt ▸ b, holds.mono g.table, p⟩

theorem fourth_step (h : At bad G [e₁, e₂] e₃ sec r z) (es : Entries Γ.ρ) :
    Sat (net H (model₇ Γ tests hides runs Qa Qs Qr)) (everyone 0 (.inr (.next es)) r.2) z fun r y => ∃ e₄,
      At bad (fun i => G i ∧ es i = e₃ i) [e₁, e₂, es] e₄ sec r y ∧ Grown z.2.2 y.2.2 ∧ ∀ i, G i ∧ es i = e₃ i → (e₄ i).bytes = (sec i).op := by
  refine (h.round' es (fun i => Posted (G i ∧ es i = e₃ i) [e₁, e₂, es] fun b s _ => s = sec i ∧ b.bytes = s.op)
    (fun i j _ _ _ _ _ _ b p => p.keep fun _ _ => id) (fun i _ _ n _ => ⟨rfl, fun _ => rfl, fun c => (n c).elim⟩)
    fun i bad w c m _ _ => ?_).mono fun r y c => ?_
  · rw [advance, if_neg (not_not.2 rfl)]
    exact does_bind (does_op (sat_pure.2 (sat_pure.2 ⟨rfl, fun n => (n ⟨c, m⟩).elim, fun _ => ⟨_, rfl, rfl, rfl, rfl⟩⟩)))
  obtain ⟨e₄, sec', b, g, p⟩ := c.1.at (G := fun i => G i ∧ es i = e₃ i) (F := fun i b s _ => s = sec i ∧ b.bytes = s.op)
    (by simp) (by simp) h.unsigned h.keys h.logged nofun c.2
  exact ⟨e₄, h.corrupt ▸ { b with run := fun i c => (p i c).1 ▸ b.run i c }, g.table, fun i c => (p i c).1 ▸ (p i c).2⟩

/-- The data that the entries give. -/
def dataOf (hides : Prop) (e₁ e₂ e₃ e₄ : Entries Γ.ρ) (salt : Dig) (a : Rho × Mat) (pads : Party Γ.ρ → Dig × Image) : Data Γ.ρ :=
  ⟨[e₁, e₂, e₃, e₄], salt, a, fun l => (e₃ l).hidden - if hides then (pads l).2 else 0⟩
/-- How the certification ends at party `i`, where `g` says that its run goes on. -/
structure Ends (i : Party Γ.ρ) (X : Data Γ.ρ) (g : Prop) (d : Samples) (o : Said₇ Γ) (s : Stored Γ) (w : Env₇ Γ u) : Prop where
  said : o = .quiet ∨ o = .signed X
  only : ∀ x, .inr x ∈ w.1.signed i → x = X
  loaded : s.2 = fun _ => none
  pass : g → o = .signed X ∧ s.1 X = some d ∧ .inr X ∈ w.1.signed i
theorem does_keep {x run P} {s : Secrets × Stored Γ} (ok : x.load test i s.1.drawn ≠ none) (b : P (True, s.1, update s.2.1 x (some s.1.drawn), s.2.2) w) :
    Does H test hides bad i run (op₇ (.keep x)) s w P := does_op (sat_pure.2 (by rwa [if_neg ok]))
theorem fifth_step (h : At bad G [e₁, e₂, e₃] e₄ sec r z) (holds : Holds e₁ e₂ salt a z.2.2) (es : Entries Γ.ρ) (pads : Party Γ.ρ → Dig × Image)
    (opens : ∀ l, z.2.2 (.pad [e₁, e₂] l (es l).bytes) = some (pads l) ∧ (pads l).1 = (e₃ l).digest)
    (fit : ∀ i, G i → (dataOf hides e₁ e₂ e₃ es salt a pads).load (tests (process 0)) i (sec i).drawn ≠ none) :
    Sat (net H (model₇ Γ tests hides runs Qa Qs Qr)) (everyone 0 (.inr (.next es)) r.2) z fun r' z' => Stepped (· = 3) 0 (.inr (.next es)) z r' z' ∧
      ∀ i, Ends i (dataOf hides e₁ e₂ e₃ es salt a pads) (G i ∧ es i = e₄ i) (sec i).drawn (r'.1 i) (full r'.2 z'.1 i).2 z'.around := by
  refine h.round' es (fun i o _ => Ends i (dataOf hides e₁ e₂ e₃ es salt a pads) (G i ∧ es i = e₄ i) (sec i).drawn o)
    (fun i j _ _ _ _ _ n c p => ⟨p.said, c.others i n.symm ▸ p.only, p.loaded, fun a => c.others i n.symm ▸ p.pass a⟩)
    (fun i _ w n e => ⟨.inl rfl, fun x m => (h.unsigned i x (e ▸ m)).elim, rfl, fun c => (n c).elim⟩) fun i bad w c m g e => ?_
  have no (x) : .inr x ∉ w.1.signed i := e ▸ h.unsigned i x
  have hold := holds.mono g.table
  rw [advance, if_neg (not_not.2 rfl)]
  refine does_bind (does_pads (fun l => g.table _ _ (opens l).1) ?_)
  dsimp only
  rw [if_pos (by exact fun l => (opens l).2)]
  refine does_bind (does_expand (salt := salt) (a := a) hold.1 hold.2
    (does_bind (does_keep (x := dataOf hides e₁ e₂ e₃ es salt a pads) (fit i c) ?_)))
  dsimp only
  rw [if_pos trivial]
  have e (X : Item Γ.ρ) : update w.1.signed i (insert X (w.1.signed i)) i = insert X (w.1.signed i) := update_self ..
  exact does_bind (does_op (sat_map.2 (sat_sign (sat_pure.2 ⟨.inr rfl, fun x m => Sum.inr.inj (((e _).subset m).resolve_right (no x)), rfl,
    fun _ => ⟨rfl, update_self (dataOf hides e₁ e₂ e₃ es salt a pads) _ fun _ => none, (e _).superset (Set.mem_insert ..)⟩⟩))))

theorem lets_other {z : Outer Γ tests hides u} {p x} (l : Logged z.1.log) :
    (∀ i, Lets (model₇ Γ tests hides runs Qa Qs Qr) (Nat.pair p 1) (.inl (.other x)) i z.1.log) ∧ ∀ i j w o n, j ≠ i →
      Lets (model₇ Γ tests hides runs Qa Qs Qr) (Nat.pair p 1) (.inl (.other x)) i w →
      Lets (model₇ Γ tests hides runs Qa Qs Qr) (Nat.pair p 1) (.inl (.other x)) i (w.add (.step j (Nat.pair p 1) (.inl (.other x)) o n)) :=
  ⟨fun _ => ⟨trivial, fun _ _ ⟨_, _, m⟩ => nomatch (Nat.pair_eq_pair.1 (show Nat.pair p 1 = Nat.pair 0 0 from (l _ _ _ _ _ m).1)).2⟩,
    fun _ _ _ _ _ ne l => ⟨trivial, fun c t ⟨o, n, m⟩ =>
      (List.mem_cons.1 m).elim (fun m => ne (by injection m with m; exact m.symm)) fun m => l.2 c t ⟨o, n, m⟩⟩⟩
theorem only_other {run x} {s : (scheme₇ Γ tests hides).State} : Only (Fine (· = 9)) ((scheme₇ Γ tests hides).step i run (.inl (.other x)) () s) :=
  only_step (only_bind (only_each fun _ => only_call trivial) fun _ => only_ite (only_bind (only_call rfl) fun _ => only_pure) only_pure)
theorem last_step {st p} {X : Data Γ.ρ} {d : Party Γ.ρ → Samples} {s : Party Γ.ρ → Pair} (tied : Tied st z.1) (l : Logged z.1.log)
    (sure : z.1.shared.Certified X) (box : ∀ i, (full st z.1 i).2.1 X = some (d i)) (new : ∀ i, (full st z.1 i).2.2 = fun _ => none)
    (fit : ∀ i, X.load (tests (process (Nat.pair p 1))) i (d i) = some (s i)) :
    Sat (net H (model₇ Γ tests hides runs Qa Qs Qr)) (everyone (Nat.pair p 1) (.inl (.other X)) st) z fun r y =>
      Grows (· = 9) z.around y.around ∧ ∀ i, ∃ pair, (full r.2 y.1 i).2.2 (X, p) = some (X.start i (s i) pair) ∧
        ∀ l, y.1.shared.keys (X.salt, min i l, max i l) = some (pair l) := by
  refine (round (· = 9) (fun i _ q w => ∃ pair, q.2.2 (X, p) = some (X.start i (s i) pair) ∧ ∀ l, w.1.keys (X.salt, min i l, max i l) = some (pair l))
    tied (lets_other l).1 (lets_other l).2 (fun _ => only_other) (fun i j _ _ _ _ _ b ⟨pair, e, c⟩ => ⟨pair, e, fun l => b.keys _ _ (c l)⟩)
    fun i bad w g _ => ?_).mono fun _ _ c => ⟨c.1.grows, c.2⟩
  refine sat_turn (P := fun _ _ q w => ∃ pair, q.2 (X, p) = some (X.start i (s i) pair) ∧ ∀ l, w.1.keys (X.salt, min i l, max i l) = some (pair l)) ?_
  refine does_bind (does_checks ?_)
  dsimp only
  rw [if_pos fun l => g.signed l (sure l)]
  refine does_bind (does_op ?_)
  rw [operate₇, box i, Option.bind_some, fit i, Option.elim_some]
  have keys := sat_each (h := low H bad i) (s := w) (f := fun l => ask₇ (.key X.salt l)) (fun _ => True)
    (fun l y w => w.1.keys (X.salt, min i l, max i l) = some y) (fun l w _ => sat_key fun y _ a b => ⟨trivial, a, fun _ _ _ c => b _ _ c⟩) trivial
  refine keys.bind fun pair w' c => sat_pure.2 (sat_pure.2 ?_)
  refine ⟨pair, ?_, c.2⟩
  simp only [process, Nat.unpair_pair, update_self, new i, Option.none_or]

/-- The run of `l` has ended, and `l` signed no data. -/
structure Dead (l : Party Γ.ρ) (r : Turn Γ tests hides) (z : Outer Γ tests hides u) : Prop where
  tied : Tied r.2 z.1
  logged : Logged z.1.log
  run : ((full r.2 z.1 l).1 0).1 = none
  unsigned : ∀ x, .inr x ∉ z.1.shared.signed l
theorem Dead.next {l} (h : Dead l r z) (es) : Sat (net H (model₇ Γ tests hides runs Qa Qs Qr)) (everyone 0 (.inr (.next es)) r.2) z (Dead l) := by
  refine (round (fun _ => True) (fun i _ q w => i = l → (q.1 0).1 = none ∧ ∀ x, .inr x ∉ w.1.signed l) h.tied (fun _ => lets_next)
    (fun _ _ _ _ _ _ _ => lets_next) (fun _ => only_any _) (fun i j _ _ _ _ n b p e => ⟨(p e).1, b.others l (e ▸ n.symm) ▸ (p e).2⟩)
    fun i bad w g e => ?_).mono fun _ _ c => ⟨c.1.tied, c.1.logged h.logged nofun, (c.2 l rfl).1, (c.2 l rfl).2⟩
  by_cases c : i = l
  swap; · exact sat_true.mono fun _ _ _ e => (c e).elim
  subst c
  refine sat_turn (P := fun _ q _ w => i = i → q.1 = none ∧ ∀ x, .inr x ∉ w.1.signed i) ?_
  rw [h.run]
  exact sat_pure.2 fun _ => ⟨rfl, e ▸ h.unsigned⟩
theorem Dead.last {l p x} (h : Dead l r z) : Sat (net H (model₇ Γ tests hides runs Qa Qs Qr)) (everyone (Nat.pair p 1) (.inl (.other x)) r.2) z
    fun _ y => ∀ x, .inr x ∉ y.1.shared.signed l :=
  (round (· = 9) (fun _ _ _ _ => True) h.tied (lets_other h.logged).1 (lets_other h.logged).2 (fun _ => only_other) (fun _ _ _ _ _ _ _ _ => id)
    fun _ _ _ _ _ => sat_true).mono fun _ _ c x m => h.unsigned x (c.1.grows.unsigned (by simp) l x m)

end Glaze.Game.RimeKeys.Runs
