import Sylvanite.Proof.Impl.BridgeHolderOps
import Sylvanite.Proof.Impl.Bridge
/-! The verdict on code/bridge/src/holder.rs. Statements: Proof/Impl/BridgeHolderDefs.lean. -/
open Aeneas Aeneas.Std sylvanite_bridge Result holder

namespace Sylvanite.Impl.Hold
open Bridge (Buf Ends Few SchemeEnds ends)
variable {S K St Sk E R : Type} {I : sylvanite_core.scheme.Scheme S K St Sk E} {J : sylvanite_core.error.Rand R}
  {h h' : Holder K St}

/-- The calls on a key return. -/
def Sound (I : sylvanite_core.scheme.Scheme S K St Sk E) (k : K) : Prop := Few (I.blind_coins k) ∧ ∀ xs info coins,
  Ends (I.blind k xs info coins) ∧ ∀ req st resp, I.blind k xs info coins = ok (.Ok (req, st)) → Ends (I.finalize k st resp)

structure Made (I : sylvanite_core.scheme.Scheme S K St Sk E) (h : Holder K St) : Prop where
  wf : WF h
  keys : ∀ k, h.key = some k → Sound I k
  jobs : ∀ c j k resp, job h c = some j → h.key = some k → Ends (I.finalize k j.state resp)

def Plain : Reply → Prop | .Outputs _ | .Fail .Verify | .Key _ => False | _ => True

/-- `g` is `h`, perhaps in a later period. -/
def Later (h g : Holder K St) : Prop := g = h ∨ ∃ p, h.era < p ∧ g = { h with era := p, spent := 0#u64 }

inductive Out (I : sylvanite_core.scheme.Scheme S K St Sk E) (J : sylvanite_core.error.Rand R) (h : Holder K St)
    (rec : Option Record) (c : Call) (s : Turn) (h' : Holder K St) : Prop
  | same {y} : Plain y → s = .End y → Later h h' → Out I J h rec c s h'
  | key {y a k} : Plain y ∨ h.trusted = true ∧ (∃ z, y = .Key z) → s = .End y → h.key = none → h' = { h with key := some k } →
      c = .Validate a ∧ I.validate h.code a.deref h.key_ref.deref = ok (.Ok k) ∨
        c = .Load a ∧ h.trusted = true ∧ I.from_short h.code a.deref h.key_ref.deref = ok (.Ok k) → Out I J h rec c s h'
  | less {d} : s = .End .Done → Puts h d none h' → Out I J h rec c s h'
  | more {g d k xs} {t : Buf} {rng rng' q st} : Later h g → h.key = some k →
      sylvanite_core.scheme.blind_with I J k xs t.deref rng = ok (.Ok (q, st), rng') → s = .End (.Request q) →
      Puts g d (some ⟨d, st⟩) h' → Out I J h rec c s h'
  | raise {x y g d resp now a b} {n : U64} : rec = some x → c = .Finalize d resp now → Renews h x now y g →
      y.count.val < h.limit.val → n.val = g.spent.val + 1 → a.val = text y.period.val (y.count.val + 1) →
      b.val = text y.period.val y.count.val → s = .Save a → h' = { g with spent := n, wait := .Check d resp b } →
      Out I J h rec c s h'

theorem Renews.later {x t y g} (r : Renews h x t y g) : Later h g := by
  rw [r.2]; split
  exacts [.inr ⟨_, ‹_›, rfl⟩, .inl rfl]

theorem Later.same {g} (l : Later h g) : g.key = h.key ∧ g.key_ref = h.key_ref ∧ g.jobs = h.jobs ∧ g.limit = h.limit ∧
    (h.era < g.era ∨ g.era = h.era ∧ g.spent = h.spent) := by
  rcases l with rfl | ⟨p, l, rfl⟩
  exacts [⟨rfl, rfl, rfl, rfl, .inr ⟨rfl, rfl⟩⟩, ⟨rfl, rfl, rfl, rfl, .inl l⟩]

theorem out {rng rec c s rng'} (b : Begins I J h rng rec c s h' rng') : Out I J h rec c s h' := by
  have en : ∀ {y g}, Ends' y g rng s h' rng' → Later h g → Plain y → Out I J h rec c s h' :=
    fun p l n => .same n p.1 (p.2.1 ▸ l)
  cases c
  case Finalize =>
    cases rec; · exact en b (.inl rfl) trivial
    obtain ⟨y, g, r, b⟩ := b
    unfold Counts at b; split_ifs at b with _ m
    any_goals exact en b r.later trivial
    obtain ⟨n, a, z, e₁, e₂, e₃, e₄, e₅, -⟩ := b
    exact .raise rfl rfl r (r.later.same.2.2.2.1 ▸ not_le.1 (not_or.1 m).1) e₁ e₂ e₃ e₄ e₅
  case Cancel =>
    simp only [Begins] at b; split at b
    exacts [en b (.inl rfl) trivial, .less b.1 b.2.1]
  case Blind =>
    cases rec; · exact en b (.inl rfl) trivial
    obtain ⟨y, g, r, b⟩ := b
    unfold Starts at b; split_ifs at b
    any_goals exact en b r.later trivial
    obtain ⟨k, ⟨q, st⟩ | _, ek, e, b⟩ := b
    exacts [.more r.later (r.key ▸ ek) e b.1 b.2, .same (y := .Fail .Blind) trivial b.1 (b.2 ▸ r.later)]
  case Validate =>
    simp only [Begins] at b
    by_cases m : h.key.isSome
    · rw [if_pos m] at b; exact en b (.inl rfl) trivial
    rw [if_neg m] at b
    obtain ⟨k | _, e, b⟩ := b
    swap; · exact en b (.inl rfl) trivial
    dsimp only at b
    split at b
    · obtain ⟨z, -, b⟩ := b
      exact .key (.inr ⟨‹_›, z, rfl⟩) b.1 (by simpa using m) b.2.1 (.inl ⟨rfl, e⟩)
    · exact .key (y := .Done) (.inl trivial) b.1 (by simpa using m) b.2.1 (.inl ⟨rfl, e⟩)
  case Load =>
    simp only [Begins] at b; split_ifs at b with t m
    any_goals exact en b (.inl rfl) trivial
    obtain ⟨k | _, e, b⟩ := b
    swap; · exact en b (.inl rfl) trivial
    exact .key (y := .Done) (.inl trivial) b.1 (by simpa using m) b.2.1 (.inr ⟨rfl, by simpa using t, e⟩)

theorem Puts.same {d x g} (e : Puts h d x g) : g.key = h.key ∧ g.key_ref = h.key_ref ∧ g.era = h.era ∧ g.spent = h.spent :=
  ⟨by rw [e.1], by rw [e.1], by rw [e.1], by rw [e.1]⟩

theorem Puts.less {d g} (e : Puts h d none g) {c j} (q : job g c = some j) : job h c = some j := by
  rw [e.2.1] at q; split at q; exacts [(nomatch q), q]

theorem spec_of {α} {x : Result α} {p : α → Prop} {a} (s : WP.spec x p) (e : x = ok a) : p a := Bridge.of_ok s e

/-- If nothing is pending and `begin` returns on a Blind, its specification holds without a hypothesis on the generator. -/
theorem begun (w : WF h) (i : h.wait = .Nothing) {record c t xs now rng s rng'}
    (e : begin I J h record (.Blind c t xs now) rng = ok (s, h', rng')) :
    WF h' ∧ ∃ rec, Read record rec ∧ Out I J h rec (.Blind c t xs now) s h' := by
  by_cases b : Returns I J h rng (.Blind c t xs now)
  · obtain ⟨w, rec, rd, b⟩ := spec_of (begin_spec record _ rng w i b) e
    exact ⟨w, rec, rd, out b⟩
  simp only [Returns, not_forall] at b
  obtain ⟨k, ek, n⟩ := b
  unfold begin at e
  simp only [i, waits, bind_tc_ok, Bool.false_eq_true, if_false] at e
  obtain ⟨rec, er⟩ := Bridge.bind_inv e
  have rd : Read record rec := by
    cases record with
    | none => cases Result.ok_injective er; exact nofun
    | some b => exact spec_of (read_spec b) er
  rw [er, bind_tc_ok] at e
  cases rec with
  | none =>
    simp only [wipe, holder.fail, bind_tc_ok] at e
    cases Result.ok_injective e
    exact ⟨w, none, rd, .same (y := .Fail .Store) trivial rfl (.inl rfl)⟩
  | some x =>
    obtain ⟨⟨y, g⟩, ey, r⟩ := WP.spec_imp_exists (renewed_spec (x := x) w now)
    replace r : Renews h x now y g := r
    simp only [ey, bind_tc_ok] at e
    change (start I J g y rng c t.deref xs >>= _) = _ at e
    obtain ⟨o, eo, q⟩ := WP.spec_imp_exists (refusal_spec (h := g) y c t xs)
    unfold start at e
    simp only [eo, bind_tc_ok] at e
    cases o with
    | some a =>
      simp only [wipe, bind_tc_ok] at e
      cases Result.ok_injective e
      refine ⟨(r.idle ⟨w, i⟩).toWF, _, rd, .same (y := .Fail a) ?_ rfl r.later⟩
      split_ifs at q <;> cases q <;> trivial
    | none =>
      unfold blind at e
      simp only [sylvanite_ct.public_slice, bind_tc_ok, r.key, ek] at e
      obtain ⟨_, e⟩ := Bridge.bind_inv e
      obtain ⟨_, e⟩ := Bridge.bind_inv e
      exact (n (Bridge.bind_inv e)).elim

theorem Made.resumes (m : Made I h) (saved) : resume I h saved ⦃ s h' => WF h' ∧ Resumes I h saved s h' ⦄ :=
  resume_spec saved m.wf fun _ _ _ _ _ _ _ a b => m.jobs _ _ _ _ a b

theorem Made.resumed (m : Made I h) {saved s} (e : resume I h saved = ok (s, h')) : WF h' ∧ Resumes I h saved s h' :=
  by have := spec_of (m.resumes saved) e; exact this

theorem Made.resume (m : Made I h) {saved s} (e : resume I h saved = ok (s, h')) : Made I h' := by
  obtain ⟨w, r⟩ := m.resumed e
  unfold Resumes at r
  cases q : h.wait <;> cases saved <;> simp only [q] at r
  any_goals (obtain ⟨-, rfl⟩ : _ ∧ h' = _ := r; exact ⟨w, m.keys, m.jobs⟩)
  swap; · obtain ⟨-, _, -, rfl⟩ := r; exact ⟨w, m.keys, m.jobs⟩
  obtain ⟨_, _, y, _, g, -, -, -, p, r⟩ := r
  have k : g.key = h.key := p.same.1
  cases y <;> obtain ⟨-, rfl⟩ := r <;>
    exact ⟨w, fun x e => m.keys x (k ▸ e), fun c j x resp a b => m.jobs c j x resp (p.less a) (k ▸ b)⟩

variable (T : SchemeEnds I) (U : ShortEnds I)
include T U

theorem returns (rng : R) (c) (b : ∀ n t xs now, c = .Blind n t xs now → Returns I J h rng c) : Returns I J h rng c := by
  cases c
  case Validate => exact (T.make _ _ _).1.imp fun _ e => ⟨e, fun _ _ => (U.make _ _ (.new _)).1⟩
  case Load => exact (U.make ..).2
  case Blind => exact b _ _ _ _ rfl
  all_goals trivial

/-- What `begin` did. -/
theorem begins (w : WF h) {record c rng s rng'} (e : begin I J h record c rng = ok (s, h', rng')) : WF h' ∧
    ∃ rec, (Read record rec ∨ s = .End (.Fail .Store)) ∧ Out I J h rec c s h' := by
  by_cases i : h.wait = .Nothing
  · by_cases b : ∃ n t xs now, c = .Blind n t xs now
    · obtain ⟨_, _, _, _, rfl⟩ := b
      obtain ⟨w, rec, rd, o⟩ := begun w i e
      exact ⟨w, rec, .inl rd, o⟩
    obtain ⟨w, rec, rd, b⟩ := spec_of (begin_spec record c rng w i (returns T U rng c fun _ _ _ _ q => (b ⟨_, _, _, _, q⟩).elim)) e
    exact ⟨w, rec, .inl rd, out b⟩
  · cases Result.ok_injective ((busy record c rng i).symm.trans e)
    exact ⟨w, none, .inr rfl, .same (y := .Fail .Store) trivial rfl (.inl rfl)⟩

theorem Made.begin (m : Made I h) {record c rng s rng'} (e : begin I J h record c rng = ok (s, h', rng')) : Made I h' := by
  obtain ⟨w, _, -, b⟩ := begins T U m.wf e
  have lt : ∀ {g}, Later h g → (∀ k, g.key = some k → Sound I k) ∧ ∀ c j k resp, job g c = some j →
      g.key = some k → Ends (I.finalize k j.state resp) := fun a => by
    simp only [job, a.same.1, a.same.2.2.1]; exact ⟨m.keys, m.jobs⟩
  cases b with
  | same _ _ l => exact ⟨w, (lt l).1, (lt l).2⟩
  | less _ a => exact ⟨w, fun k q => m.keys k (a.same.1 ▸ q), fun c j k r x y => m.jobs c j k r (a.less x) (a.same.1 ▸ y)⟩
  | raise _ _ r _ _ _ _ _ z => subst z; exact ⟨w, (lt r.later).1, (lt r.later).2⟩
  | key _ _ n z o =>
    subst z
    refine ⟨w, fun x q => ?_, fun c j x resp q z => ?_⟩
    · cases q; exact o.elim (T.key _ _ _ _ ·.2) (U.key _ _ _ _ ·.2.2)
    · simpa [n] using m.wf.key (c := c) q
  | more l ek eb _ p =>
    refine ⟨w, fun k q => (lt l).1 k (p.same.1 ▸ q), fun c x k' resp a b => ?_⟩
    rw [p.2.1] at a; rw [p.same.1] at b
    split at a
    · cases a; cases ek.symm.trans (l.same.1 ▸ b)
      rw [(Bridge.fresh I J).blind] at eb
      obtain ⟨_, _, -, -, z⟩ := Bridge.drawn_inv eb
      obtain ⟨c, -, z⟩ := z _ rfl
      exact ((m.keys _ ek).2 _ _ _).2 _ _ resp z
    · exact (lt l).2 c x k' resp a b

theorem made (r : Reached I J h) : Made I h := by
  induction r with
  | new e =>
    obtain ⟨w, -, -, -, -, -, -, -, a, -, -, b, -⟩ := new_ok e
    exact ⟨w, by simp [a], by simp [job, b]⟩
  | begin _ e m => exact m.begin T U e
  | resume _ e m => exact m.resume e

theorem holderEnds : HolderEnds I J := fun d => by
  refine ⟨fun code limit burst period trusted list => ?_,
    fun h r => ⟨fun record c rng => ?_, fun s => ends ((made T U r).resumes s)⟩⟩
  swap
  · by_cases i : h.wait = .Nothing
    swap; · exact ⟨_, busy record c rng i⟩
    refine ends (begin_spec record c rng (made T U r).wf i (returns T U rng c ?_))
    rintro _ _ _ _ rfl k e
    have := (made T U r).keys k e
    rw [(Bridge.fresh I J).blind]
    exact Bridge.drawn_ends d this.1 (fun c => (this.2 _ _ c).1) _
  unfold holder.new
  dsimp only
  split_ifs with _ _ _ m
  any_goals exact ⟨_, rfl⟩
  by_cases k : Scheme.Known code.val
  swap; · rw [Scheme.naming.unknown code k, bind_tc_ok]; exact ⟨_, rfl⟩
  obtain ⟨_, -, sp⟩ := Scheme.naming.shape code k
  obtain ⟨_, es, s, rfl, -⟩ := WP.spec_imp_exists sp
  simp only [es, bind_tc_ok]
  exact (head_ok list (fun z => m (by scalar_tac)) _).elim fun _ q => ⟨_, q.2⟩

theorem rules : Rules I J where
  raised h record c rng s h' rng' r e := by
    obtain ⟨-, rec, rd, b⟩ := begins T U (made T U r).wf e
    cases b with
    | @same y n e => subst e; exact ⟨by rcases y with _ | _ | _ | _ | ⟨_ | _ | _ | _ | _ | _ | _⟩ <;> first | exact id | exact fun _ => n, nofun⟩
    | @key y _ _ n e =>
      subst e
      refine ⟨?_, nofun⟩
      rcases n with n | ⟨-, _, rfl⟩
      · rcases y with _ | _ | _ | _ | ⟨_ | _ | _ | _ | _ | _ | _⟩ <;> first | exact id | exact fun _ => n
      · exact id
    | less e => subst e; exact ⟨id, nofun⟩
    | more _ _ _ e => subst e; exact ⟨id, nofun⟩
    | raise q ec rn l _ a b es z =>
      subst es z q
      refine ⟨id, ?_⟩
      rintro _ ⟨⟩
      refine ⟨_, _, _, _, _, ec, rd.resolve_right nofun, rfl, ?_, ?_⟩
      · unfold current; split
        exacts [le_of_lt ‹_›, le_rfl]
      · rw [← rn.1]; exact ⟨l, a, b⟩
  checked h saved s h' r e := by
    have z := ((made T U r).resumed e).2
    unfold Resumes at z
    cases w : h.wait <;> cases saved <;> simp only [w] at z
    any_goals (obtain ⟨rfl, rfl⟩ : _ ∧ h' = _ := z; exact ⟨by simp, nofun, by simp⟩)
    swap; · obtain ⟨rfl, _, -, rfl⟩ := z; exact ⟨by simp, nofun, by simp⟩
    obtain ⟨j, k, _ | _, st, g, a, b, c, -, rfl, rfl⟩ := z
    · exact ⟨fun _ => ⟨rfl, _, _, _, rfl⟩, by rintro _ ⟨⟩; exact ⟨_, _, _, j, k, st, rfl, rfl, a, b, c⟩, nofun⟩
    · exact ⟨fun _ => ⟨rfl, _, _, _, rfl⟩, nofun, nofun⟩
  listed h r := by
    refine ⟨fun saved s h' e => ?_, fun record c rng s h' rng' e => ?_⟩
    · have z := ((made T U r).resumed e).2
      unfold Resumes at z
      cases w : h.wait <;> cases saved <;> simp only [w] at z
      any_goals (obtain ⟨-, rfl⟩ : _ ∧ h' = _ := z; exact ⟨rfl, rfl⟩)
      swap; · obtain ⟨-, _, -, rfl⟩ := z; exact ⟨rfl, rfl⟩
      obtain ⟨j, k, _ | _, st, g, -, -, -, p, -, rfl⟩ := z <;> exact ⟨p.same.2.1, p.same.1⟩
    obtain ⟨-, _, -, z⟩ := begins T U (made T U r).wf e
    cases z with
    | same p es l => exact ⟨l.same.2.1, fun _ q => by cases es.symm.trans q; exact p.elim, fun n => (n l.same.1).elim⟩
    | less es a => exact ⟨a.same.2.1, fun _ q => (nomatch es.symm.trans q), fun n => (n a.same.1).elim⟩
    | more l _ _ es a => exact ⟨a.same.2.1.trans l.same.2.1, fun _ q => (nomatch es.symm.trans q),
        fun n => (n (a.same.1.trans l.same.1)).elim⟩
    | raise _ _ rn _ _ _ _ es z =>
      subst z; exact ⟨rn.later.same.2.1, fun _ q => (nomatch es.symm.trans q), fun n => (n rn.key).elim⟩
    | key p es n z o =>
      subst z
      exact ⟨rfl, fun _ q => by cases es.symm.trans q; exact p.elim False.elim (·.1), fun _ => ⟨n, _, _, rfl, o⟩⟩
  burst h r := by
    have m := made T U r
    refine ⟨m.wf.spent, fun record c rng s h' rng' e => ?_, fun saved s h' e => ?_⟩
    · obtain ⟨-, _, -, z⟩ := begins T U m.wf e
      cases z with
      | same _ _ l => exact l.same.2.2.2.2.imp id fun q => ⟨q.1, q.2.ge⟩
      | less _ a => exact .inr ⟨a.same.2.2.1, a.same.2.2.2.ge⟩
      | more l _ _ _ a => rw [a.same.2.2.1, a.same.2.2.2]; exact l.same.2.2.2.2.imp id fun q => ⟨q.1, q.2.ge⟩
      | key _ _ _ z => subst z; exact .inr ⟨rfl, le_rfl⟩
      | raise _ _ rn _ en _ _ _ z =>
        subst z
        exact rn.later.same.2.2.2.2.imp id fun q => ⟨q.1, by rw [UScalar.le_equiv, ← q.2]; exact en ▸ Nat.le_succ _⟩
    · have z := (m.resumed e).2
      unfold Resumes at z
      cases w : h.wait <;> cases saved <;> simp only [w] at z
      any_goals (obtain ⟨-, rfl⟩ : _ ∧ h' = _ := z; exact ⟨rfl, fun n => (n rfl).elim⟩)
      swap; · obtain ⟨-, k, ek, rfl⟩ := z; exact ⟨rfl, fun _ => ⟨rfl, ek, _, rfl⟩⟩
      obtain ⟨j, k, _ | _, st, g, -, -, -, p, -, rfl⟩ := z <;> exact ⟨p.same.2.2.1, fun n => (n p.same.2.2.2).elim⟩

omit T U in
/-- For any set of schemes and any generator. -/
theorem holder_verified (I : sylvanite_core.scheme.Scheme S K St Sk E) (J : sylvanite_core.error.Rand R) :
    Ops I J ∧ (SchemeEnds I → ShortEnds I → Rules I J ∧ HolderEnds I J) :=
  ⟨ops I J, fun t u => ⟨rules t u, holderEnds t u⟩⟩

end Sylvanite.Impl.Hold
