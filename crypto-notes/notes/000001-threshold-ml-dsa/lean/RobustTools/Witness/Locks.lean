import RobustTools.Witness.LocksSteps
import RobustTools.Witness.Entries
/-! The end of a batch among three preparers: runs that end ready, a run that opens, and three controls. -/
noncomputable section
namespace RobustTools.Witness.Ending
open Finset Function Classical Common Tallying Proof Proof.Lock
open Committing (State)
set_option linter.unusedSectionVars false
variable {H : Type} [Fintype H] {f : ℕ} {G : Tallying H f} {Seed : Type} [Fintype Seed] [Nonempty Seed]

/-- A caller of the rules of the preparers. -/
abbrev Run (G : Tallying H f) (Seed : Type) [Fintype Seed] [Nonempty Seed] := Prog (G.Step Seed) (fun _ => G.Shown Seed) Unit
/-- Rules for the preparers. -/
abbrev Rules (G : Tallying H f) (Seed : Type) [Fintype Seed] [Nonempty Seed] :=
  G.Step Seed → G.Memory → Both G Seed (G.Shown Seed × G.Memory)
/-- The memory of the preparers after a run on the true entries. -/
def ends (e : Rules G Seed) (A : Run G Seed) : PMF G.Memory := G.played (latched ((·.2) <$> A.serve e (blank G)))

def digest : G.Shown Seed → G.Dg | .digest g => g | _ => Classical.arbitrary _
def entry : G.Shown Seed → G.Entry × G.Salt | .reveal x => x | _ => (0, Classical.arbitrary _)
def string : G.Shown Seed → Seed | .locked s => s | _ => Classical.arbitrary _

/-- A key, a frame whose preparers are a corrupt `i` and two honest `j` and `l`, their terms with tested values that cancel, and a salt and
a string for `i`. -/
structure Three (G : Tallying H f) (Seed : Type) where
  (κ : G.Key) (a : G.Frame) (i j l : H) (d d' : G.Own) (salt : G.Salt) (seed : Seed)
  senders : ∀ k, k ∈ a.P ↔ k = i ∨ k = j ∨ k = l
  (first : i ∈ G.corrupt) (second : j ∉ G.corrupt) (third : l ∉ G.corrupt) (apart : j ≠ l) (used : a.rings.Nonempty)
  (many : 2 * f + 1 ≤ #a.P) (zero : ∀ c ∈ a.rings, d.e c + d'.e c = 0)

namespace Three
variable (T : Three G Seed)
/-- One of three values, by holder. -/
def by' {A : Type} (x y z : A) (k : H) : A := if k = T.j then y else if k = T.l then z else x
/-- Notes, and the commits of both honest preparers. -/
def commits (k : G.Dg → G.Dg → Run G Seed) : Run G Seed :=
  .ask (.note T.a.blind T.j) fun n => .ask (.note T.a.blind T.l) fun n' => .ask (.hash' (T.a.blind, T.i, T.seed)) fun n₀ =>
  .ask (.commit T.κ T.j T.a T.d (T.by' (digest n₀) (digest n) (digest n'))) fun c =>
  .ask (.commit T.κ T.l T.a T.d' (T.by' (digest n₀) (digest n) (digest n'))) fun c' => k (digest c) (digest c')
/-- Then the root and both reveals. The rest gets the list of entries. -/
def reveals (k : (H → G.Entry × G.Salt) → Run G Seed) : Run G Seed := T.commits fun c c' =>
  .ask (.hash (.commit T.κ T.i (-(T.d.t + T.d'.t)) T.salt)) fun c₀ =>
  .ask (.hash (.root T.κ fun x => if x ∈ T.a.P then some (T.by' (digest c₀) c c' x) else none)) fun ρ =>
  .ask (.root T.κ T.j (digest ρ)) fun e => .ask (.root T.κ T.l (digest ρ)) fun e' =>
    k (T.by' (-(T.d.t + T.d'.t), T.salt) (entry e) (entry e'))

/-- What holds after the commits, for the notes `n` and the strings `s` behind them. -/
structure Calm (h' : (G.locks Seed).Hash → G.Dg) (m : G.Memory) (v : (G.locks Seed).State) (n : H → G.Dg) (s : H → Seed) : Prop where
  sent : ∀ b k, m.sent b k = if b = T.a.blind ∧ (k = T.j ∨ k = T.l) then some (T.κ, T.a, n) else none
  alive : ∀ b k, ¬ m.dead b k
  fair : ¬ m.foul
  stand : ∀ k ∈ T.a.P, h' (T.a.blind, k, s k) = n k
  noted : ∀ k, k = T.j ∨ k = T.l → v.noted T.a.blind k = some (s k, n k)
  own : ∀ k, k ≠ T.j → k ≠ T.l → s k = T.seed
/-- The seat of an honest preparer holds a root that the list fits. -/
def Fits (h : G.commits.Hash → G.Dg) (t : G.commits.State) (E : H → G.Entry × G.Salt) (k : H) : Prop :=
  ∃ x ρ, t.seat T.κ k = some x ∧ x.root = some ρ ∧ (¬ x.listed ∧ ¬ x.gone) ∧ x.frame = T.a ∧
    fixed h (Committing.fits T.κ x.frame ρ (update E k (x.m, x.salt))) = .pure True

/-- The step opens a batch. -/
def Opens : G.Step Seed → Prop | .open .. => True | _ => False

variable {T} {w : G.Table} {h : G.commits.Hash → G.Dg} {h' : (G.locks Seed).Hash → G.Dg} {m : G.Memory} {u : Sides G Seed} {v n s E}
  {e : Rules G Seed} (same : ∀ x, ¬ Opens x → e x = ending x)

theorem Calm.live (k : T.Calm h' m v n s) {x} (hx : x = T.j ∨ x = T.l) : m.live T.κ x = some (T.a, n) :=
  live_eq (by rw [k.sent, if_pos ⟨rfl, hx⟩]) (k.alive _ _) fun b y c => by
    rw [k.sent] at c
    split_ifs at c
    cases c; rfl

theorem facts : T.l ≠ T.j ∧ T.i ≠ T.j ∧ T.i ≠ T.l ∧ T.j ∈ T.a.P ∧ T.l ∈ T.a.P :=
  ⟨T.apart.symm, fun c => T.second (c ▸ T.first), fun c => T.third (c ▸ T.first), (T.senders _).2 (.inr (.inl rfl)),
    (T.senders _).2 (.inr (.inr rfl))⟩

include same in
theorem commits_run {k r} (hr : r ∈ (lawWith (plain w h h') ((T.commits k).serve e (blank G)) ((.start _, ()), .start _)).support) :
    ∃ m u n s z z', T.Calm h' m u.2 n s ∧ (∀ κ x, ¬ m.passed κ x ∧ ¬ m.ready κ x) ∧
      u.1.1.seat T.κ T.j = some ⟨T.a, real w (.enter T.κ T.j T.a T.d), z, none, False, False, False⟩ ∧
      u.1.1.seat T.κ T.l = some ⟨T.a, real w (.enter T.κ T.l T.a T.d'), z', none, False, False, False⟩ ∧
      r ∈ (lawWith (plain w h h') ((k (h (.commit T.κ T.j (real w (.enter T.κ T.j T.a T.d)) z))
        (h (.commit T.κ T.l (real w (.enter T.κ T.l T.a T.d')) z'))).serve e m) u).support := by
  have ne := T.apart
  obtain ⟨ne', ij, il, pj, pl⟩ := T.facts
  obtain ⟨_, h₁, hr⟩ := mem_step hr
  rw [same _ id] at h₁
  obtain ⟨y, rfl⟩ := on_note T.second rfl h₁
  obtain ⟨_, h₁, hr⟩ := mem_step hr
  rw [same _ id] at h₁
  obtain ⟨y', rfl⟩ := on_note T.third (by simp [ne', Locking.State.start]) h₁
  obtain ⟨_, h₁, hr⟩ := mem_step hr
  rw [same _ id] at h₁
  obtain rfl := on_hash' h₁
  obtain ⟨_, h₁, hr⟩ := mem_step hr
  rw [same _ id] at h₁
  obtain ⟨z, rfl⟩ := on_commit ⟨by simp [digest, by', ne], rfl, id, pj, T.used⟩ ⟨mem_sdiff.2 ⟨pj, T.second⟩, rfl, T.used⟩ h₁
  obtain ⟨_, h₁, hr⟩ := mem_step hr
  rw [same _ id] at h₁
  obtain ⟨z', rfl⟩ := on_commit ⟨by simp [digest, by', ne'], by simp [ne'], id, pl, T.used⟩
    ⟨mem_sdiff.2 ⟨pl, T.third⟩, by simp [seat_put, ne', State.start], T.used⟩ h₁
  refine ⟨_, _, T.by' (h' (T.a.blind, T.i, T.seed)) (h' (T.a.blind, T.j, y)) (h' (T.a.blind, T.l, y')), T.by' T.seed y y', z, z',
    ⟨fun b k => ?_, fun _ _ => id, ?_, fun k hk => ?_, ?_, fun k a b => by simp [by', a, b]⟩, fun _ _ => ⟨id, id⟩,
    by simp only [seat_put, ne, and_false, if_false, and_self, if_true], by simp only [seat_put, and_self, if_true], hr⟩
  · simp only [put_eq, digest]; split_ifs <;> grind
  · rintro ((c | c | ⟨_, _, _, c, -⟩) | c | ⟨b, k, x, c, d⟩)
    · exact c
    · exact not_le.2 c T.many
    · cases c
    · exact not_le.2 c T.many
    · have c' := (put_eq (fun _ _ => none) _ _ _ b k).symm.trans c
      split_ifs at c' with q
      cases c'
      exact d.elim (fun d => d.2.elim (fun d => ne (q.2.symm.trans d)) (· rfl)) (·.2 rfl)
  · rcases (T.senders k).1 hk with rfl | rfl | rfl <;> simp [by', ij, il, ne']
  · rintro k (rfl | rfl) <;> simp [by', ne, ne']

include same in
theorem reveals_run (hides : Hides G.corrupt G.hidden) {k r}
    (hr : r ∈ (lawWith (plain w h h') ((T.reveals k).serve e (blank G)) ((.start _, ()), .start _)).support) :
    ∃ m u n s E, r ∈ (lawWith (plain w h h') ((k E).serve e m) u).support ∧ T.Calm h' m u.2 n s ∧ T.Fits h u.1.1 E T.j ∧
      T.Fits h u.1.1 E T.l ∧ ∀ κ x, ¬ m.passed κ x ∧ ¬ m.ready κ x := by
  have ne := T.apart
  obtain ⟨ne', ij, il, pj, pl⟩ := T.facts
  obtain ⟨m, u, n, s, z, z', calm, none, sj, sl, hr⟩ := commits_run same hr
  obtain ⟨_, h₁, hr⟩ := mem_step hr
  rw [same _ id] at h₁
  obtain rfl := on_hash h₁
  obtain ⟨_, h₁, hr⟩ := mem_step hr
  rw [same _ id] at h₁
  obtain rfl := on_hash h₁
  obtain ⟨_, h₁, hr⟩ := mem_step hr
  rw [same _ id] at h₁
  obtain rfl := on_root (calm.live (.inl rfl)) sj ⟨rfl, id⟩ h₁
  obtain ⟨_, h₁, hr⟩ := mem_step hr
  rw [same _ id] at h₁
  obtain rfl := on_root (calm.live (.inr rfl)) ((seat_put ..).trans ((if_neg fun c => ne' c.2).trans sl)) ⟨rfl, id⟩ h₁
  have lists := trueLists _ G.commits h T.κ T.a (T.by' (-(T.d.t + T.d'.t), T.salt) (real w (.enter T.κ T.j T.a T.d), z)
      (real w (.enter T.κ T.l T.a T.d'), z')) fun c hc => by
    have two : T.a.P \ G.corrupt = {T.j, T.l} := Finset.ext fun k => by
      have := T.first; have := T.second; have := T.third
      simp only [mem_sdiff, T.senders, mem_insert, mem_singleton]; grind
    have z := Entries.sum_hid wordSpan hides c T.many (w.1 T.κ c)
    have z' : ∑ i, w.2 T.a.blind c i * (T.d.e c + T.d'.e c) i = 0 := by rw [T.zero c hc]; simp
    rw [two, sum_pair ne] at z
    rw [show T.a.P = {T.i, T.j, T.l} from Finset.ext fun k => by simp [T.senders], sum_insert (by simp [ij, il]), sum_pair ne]
    simp only [by', ij, il, ne', if_false, if_true, Entries.real_enter, if_pos hc, Pi.neg_apply, Pi.add_apply, mul_add, sum_add_distrib] at z' ⊢
    linear_combination z + z'
  have root : (fun x => if x ∈ T.a.P then some (T.by' (h (.commit T.κ T.i (-(T.d.t + T.d'.t)) T.salt))
      (h (.commit T.κ T.j (real w (.enter T.κ T.j T.a T.d)) z)) (h (.commit T.κ T.l (real w (.enter T.κ T.l T.a T.d')) z')) x) else Option.none) =
      fun x => if x ∈ T.a.P then some (h (.commit T.κ x (T.by' (-(T.d.t + T.d'.t), T.salt) (real w (.enter T.κ T.j T.a T.d), z)
        (real w (.enter T.κ T.l T.a T.d'), z') x).1 (T.by' (-(T.d.t + T.d'.t), T.salt) (real w (.enter T.κ T.j T.a T.d), z)
        (real w (.enter T.κ T.l T.a T.d'), z') x).2)) else Option.none := funext fun x => by
    split_ifs with c
    · rcases (T.senders x).1 c with rfl | rfl | rfl <;> simp [by', ij, il, ne']
    · rfl
  rw [← root] at lists
  refine ⟨_, _, _, _, _, hr, calm, ⟨_, _, (seat_put ..).trans ((if_neg fun c => ne c.2).trans ((seat_put ..).trans (if_pos ⟨rfl, rfl⟩))), rfl,
    ⟨id, id⟩, rfl, Eq.trans (congrArg _ (congrArg _ (update_eq_self_iff.2 ?_))) lists⟩,
    ⟨_, _, (seat_put ..).trans (if_pos ⟨rfl, rfl⟩), rfl, ⟨id, id⟩, rfl, Eq.trans (congrArg _ (congrArg _ (update_eq_self_iff.2 ?_))) lists⟩,
    none⟩
  · simp [by', entry]
  · simp [by', entry, ne']

/-- An honest preparer takes the list, passes and locks. -/
theorem lists_run (calm : T.Calm h' m u.2 n s) {x} (hx : x = T.j ∨ x = T.l) (fits : T.Fits h u.1.1 E x) {r}
    (hr : r ∈ (lawWith (plain w h h') (ending (.list T.κ x E) m) u).support) :
    r.1 = (.locked (s x), { m with passed := fun κ l => m.passed κ l ∨ (κ = T.κ ∧ l = x) }) ∧ T.Calm h' r.1.2 r.2.2 n s ∧
      ∀ y ≠ x, T.Fits h u.1.1 E y → T.Fits h r.2.1.1 E y := by
  obtain ⟨y, ρ, seat, root, new, -, fits⟩ := fits
  obtain ⟨L, rfl⟩ := on_list (calm.live hx) seat root new fits (calm.noted x hx) hr
  exact ⟨rfl, { calm with }, fun k hk ⟨y', ρ', seat', rest⟩ => ⟨y', ρ', (seat_put ..).trans ((if_neg fun c => hk c.2).trans seat'), rest⟩⟩

variable (T)
/-- Both honest preparers pass, lock and take the strings of all three. -/
def whole (k : Run G Seed) : Run G Seed := T.reveals fun E =>
  .ask (.list T.κ T.j E) fun a => .ask (.list T.κ T.l E) fun b => .ask (.ready T.κ T.j (T.by' T.seed (string a) (string b))) fun _ =>
    .ask (.ready T.κ T.l (T.by' T.seed (string a) (string b))) fun _ => k
/-- After the commits `l` opens and shows its entry. -/
def early : Run G Seed := T.commits fun _ _ => .ask (.open T.a.blind T.l) fun _ => .ask (.give T.κ T.l) fun _ => .ret ()
/-- Preparer `j` passes and locks, and then `l` opens. -/
def split : Run G Seed := T.reveals fun E => .ask (.list T.κ T.j E) fun _ => .ask (.open T.a.blind T.l) fun _ => .ret ()
/-- Preparer `j` passes, locks, and takes the string of `i` for all three. -/
def guessed : Run G Seed := T.reveals fun E => .ask (.list T.κ T.j E) fun _ => .ask (.ready T.κ T.j fun _ => T.seed) fun _ => .ret ()
variable {T}

include same in
theorem whole_run (hides : Hides G.corrupt G.hidden) {k r}
    (hr : r ∈ (lawWith (plain w h h') ((T.whole k).serve e (blank G)) ((.start _, ()), .start _)).support) :
    ∃ m u n s, T.Calm h' m u.2 n s ∧ (m.passed T.κ T.j ∧ m.passed T.κ T.l) ∧ (m.ready T.κ T.j ∧ m.ready T.κ T.l) ∧
      r ∈ (lawWith (plain w h h') (k.serve e m) u).support := by
  obtain ⟨m, u, n, s, E, hr, calm, fj, fl, -⟩ := reveals_run same hides hr
  obtain ⟨⟨_, u⟩, h₁, hr⟩ := mem_step hr
  rw [same _ id] at h₁
  obtain ⟨rfl, calm, keep⟩ := lists_run calm (.inl rfl) fj h₁
  obtain ⟨⟨_, u⟩, h₁, hr⟩ := mem_step hr
  rw [same _ id] at h₁
  obtain ⟨rfl, calm, -⟩ := lists_run calm (.inr rfl) (keep _ T.facts.1 fl) h₁
  have pre : ∀ x ∈ T.a.P, h' (T.a.blind, x, T.by' T.seed (s T.j) (s T.l) x) = n x := fun x hx => by
    rw [← calm.stand x hx, by']
    split_ifs with a b
    exacts [by rw [a], by rw [b], by rw [calm.own x a b]]
  obtain ⟨_, h₁, hr⟩ := mem_step hr
  rw [same _ id] at h₁
  obtain rfl := on_ready (calm.live (.inl rfl)) (.inl (.inr ⟨rfl, rfl⟩)) pre h₁
  obtain ⟨_, h₁, hr⟩ := mem_step hr
  rw [same _ id] at h₁
  obtain rfl := on_ready (y := (T.a, n)) (by exact calm.live (.inr rfl)) (by exact .inr ⟨rfl, rfl⟩) pre h₁
  refine ⟨_, _, n, s, ?_, ?_, ?_, hr⟩
  exacts [{ calm with }, ⟨.inl (.inr ⟨rfl, rfl⟩), .inr ⟨rfl, rfl⟩⟩, ⟨.inl (.inr ⟨rfl, rfl⟩), .inr ⟨rfl, rfl⟩⟩]

theorem mem_ends {A : Run G Seed} (hm : m ∈ (ends e A).support) :
    ∃ w h h' u, (((), m), u) ∈ (lawWith (plain w h h') (A.serve e (blank G)) ((.start _, ()), .start _)).support := by
  obtain ⟨w, h, h', u, hr⟩ := mem_played hm
  obtain ⟨y, hy, c⟩ := mem_lawWith_map.1 hr
  cases c
  exact ⟨w, h, h', _, hy⟩

end Three
open Three

variable (T : Three G Seed) (hides : Hides G.corrupt G.hidden)
include hides

/-- **A true batch ends ready.** Three preparers, one of them corrupt, play notes, the tally, locks and strings. Both honest ones end
ready, no promise is broken, and nobody has opened. -/
theorem readyPlay : ∀ m ∈ (ends ending (T.whole (.ret ()))).support,
    m.ready T.κ T.j ∧ m.ready T.κ T.l ∧ ¬ m.foul ∧ ∀ b k, ¬ m.dead b k := fun m hm => by
  obtain ⟨w, h, h', u, hr⟩ := mem_ends hm
  obtain ⟨m', u', n, s, calm, -, ready, hr⟩ := whole_run (fun _ _ => rfl) hides hr
  cases mem_lawWith_pure.1 hr
  exact ⟨ready.1, ready.2, calm.fair, calm.alive⟩

/-- **A ready preparer does not open.** After the same run a call to open changes nothing. -/
theorem lockedStays : ∀ m ∈ (ends ending (T.whole (.ask (.open T.a.blind T.l) fun _ => .ret ()))).support,
    m.ready T.κ T.j ∧ ∀ b k, ¬ m.dead b k := fun m hm => by
  obtain ⟨w, h, h', u, hr⟩ := mem_ends hm
  obtain ⟨m', u', n, s, calm, passed, ready, hr⟩ := whole_run (fun _ _ => rfl) hides hr
  obtain ⟨_, h₁, hr⟩ := mem_step hr
  simp only [ending] at h₁
  rw [if_neg fun c => c.2 _ ((calm.sent _ _).trans (if_pos ⟨rfl, .inr rfl⟩)) passed.2] at h₁
  cases mem_lawWith_pure.1 h₁
  cases mem_lawWith_pure.1 hr
  exact ⟨ready.1, calm.alive⟩

omit hides in
/-- **A batch opens before any lock.** After both commits one honest preparer opens, with no broken promise, and nobody has passed. -/
theorem opensPlay : ∀ m ∈ (ends ending T.early).support, m.dead T.a.blind T.l ∧ ¬ m.foul ∧ ∀ κ x, ¬ m.passed κ x := fun m hm => by
  obtain ⟨w, h, h', u, hr⟩ := mem_ends hm
  obtain ⟨m', u', n, s, z, z', calm, none, -, -, hr⟩ := commits_run (fun _ _ => rfl) hr
  obtain ⟨_, h₁, hr⟩ := mem_step hr
  simp only [ending] at h₁
  rw [if_pos ⟨T.third, fun y _ => (none _ _).1⟩] at h₁
  obtain rfl := on_free h₁
  obtain ⟨_, h₁, hr⟩ := mem_step hr
  simp only [ending] at h₁
  cases mem_lawWith_pure.1 hr
  split_ifs at h₁
  · obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 h₁
    exact ⟨.inr ⟨rfl, rfl⟩, calm.fair, fun κ x => (none κ x).1⟩
  · cases mem_lawWith_pure.1 h₁
    exact ⟨.inr ⟨rfl, rfl⟩, calm.fair, fun κ x => (none κ x).1⟩

/-- **Control: a pass is not enough.** One honest preparer passes and the other one opens, with no broken promise. A rule that took the
pass for ready would leave an opened batch with a party that holds it as ready. -/
theorem passAlone : ∀ m ∈ (ends ending T.split).support,
    m.passed T.κ T.j ∧ m.dead T.a.blind T.l ∧ ¬ m.foul ∧ ¬ m.ready T.κ T.j := fun m hm => by
  obtain ⟨w, h, h', u, hr⟩ := mem_ends hm
  obtain ⟨m', u', n, s, E, hr, calm, fj, -, none⟩ := reveals_run (fun _ _ => rfl) hides hr
  obtain ⟨⟨_, u⟩, h₁, hr⟩ := mem_step hr
  obtain ⟨rfl, calm, -⟩ := lists_run calm (.inl rfl) fj h₁
  obtain ⟨_, h₁, hr⟩ := mem_step hr
  simp only [ending] at h₁
  rw [if_pos ⟨T.third, fun y _ c => c.elim (none _ _).1 fun c => T.facts.1 c.2⟩] at h₁
  obtain rfl := on_free h₁
  cases mem_lawWith_pure.1 hr
  exact ⟨.inr ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩, calm.fair, (none _ _).2⟩

/-- **Control: a known string.** If there is one string only, then for all sizes of salts and digests a party ends ready beside an
honest preparer that has not passed or has opened, with no broken promise. -/
theorem oneString [Subsingleton Seed] : ∀ m ∈ (ends ending T.guessed).support, m.Torn ∧ ¬ m.foul := fun m hm => by
  obtain ⟨w, h, h', u, hr⟩ := mem_ends hm
  obtain ⟨m', u', n, s, E, hr, calm, fj, -, none⟩ := reveals_run (fun _ _ => rfl) hides hr
  obtain ⟨⟨_, u⟩, h₁, hr⟩ := mem_step hr
  obtain ⟨rfl, calm, -⟩ := lists_run calm (.inl rfl) fj h₁
  obtain ⟨_, h₁, hr⟩ := mem_step hr
  obtain rfl := on_ready (calm.live (.inl rfl)) (.inr ⟨rfl, rfl⟩)
    (fun x hx => by rw [Subsingleton.elim T.seed (s x)]; exact calm.stand x hx) h₁
  cases mem_lawWith_pure.1 hr
  exact ⟨⟨T.κ, T.j, _, _, .inr ⟨rfl, rfl⟩, (calm.sent _ _).trans (if_pos ⟨rfl, .inl rfl⟩), T.l, mem_sdiff.2 ⟨T.facts.2.2.2.2, T.third⟩,
    .inl fun c => c.elim (none _ _).1 fun c => T.facts.1 c.2⟩, calm.fair⟩

omit hides in
/-- The rules, but a preparer opens at any time. -/
def lax : Rules G Seed
  | .open b j, m => (.blinds ·, { m with dead := fun b' l => m.dead b' l ∨ (b' = b ∧ l = j) }) <$> tally (.free b)
  | x, m => ending x m

/-- **Control: an opening after the lock.** If a preparer may open after its lock, a party ends ready beside an honest preparer that has
opened or has not passed, with no broken promise. -/
theorem lateOpening : ∀ m ∈ (ends lax (T.whole (.ask (.open T.a.blind T.l) fun _ => .ret ()))).support, m.Torn ∧ ¬ m.foul :=
  fun m hm => by
  obtain ⟨w, h, h', u, hr⟩ := mem_ends hm
  obtain ⟨m', u', n, s, calm, -, ready, hr⟩ := whole_run (fun x hx => by cases x <;> first | rfl | exact absurd trivial hx) hides hr
  obtain ⟨_, h₁, hr⟩ := mem_step hr
  obtain rfl := on_free h₁
  cases mem_lawWith_pure.1 hr
  exact ⟨⟨T.κ, T.j, _, _, ready.1, (calm.sent _ _).trans (if_pos ⟨rfl, .inl rfl⟩), T.l, mem_sdiff.2 ⟨T.facts.2.2.2.2, T.third⟩,
    .inr (.inr ⟨rfl, rfl⟩)⟩, calm.fair⟩

omit hides in
/-- **The premises can be met** among four holders with one corrupt, for each set of strings. -/
theorem endingMeets : Tally.tallyLone.Ok ∧ Nonempty (Three Tally.tallyLone Seed) :=
  ⟨Tally.tallyFour_ok (Places.hides_lone 0), ⟨⟨false, Tally.trio, 0, 1, 2, ⟨0, 0⟩, ⟨0, 0⟩, false, Classical.arbitrary _,
    fun k => by simp [Tally.trio], by simp, by simp, by simp, by decide, univ_nonempty, by decide, fun _ _ => add_zero _⟩⟩⟩

end RobustTools.Witness.Ending
