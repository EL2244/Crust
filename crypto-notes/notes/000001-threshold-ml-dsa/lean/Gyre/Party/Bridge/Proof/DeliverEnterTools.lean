import Gyre.Party.Bridge.Proof.DeliverFacts
import Gyre.Party.Bridge.Proof.DeliverClaims
import Gyre.Keyed.Proof.TypedShape
import Gyre.Band.Engine.Proof.Good
/-! # Tools for a member that enters a node -/
noncomputable section
namespace Gyre.Party.Bridge
variable [Width]
noncomputable def su_good : su.Good := by unfold su suiteOf; split; exacts [Band.Engine.good, Engine.gyreGood]
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest Primitives Seeds Service Book Proofs)
open Gyre.Keyed.Typed (In Node Code Record Sent drive Calm place opens tagsOn valid)
set_option linter.unusedSectionVars false
variable {p : Setup} {κ : Fixed} {α β : Type} {gt : (x : In p (prims κ)) → x.Out} {gp : Table} {z : Seeds p.N (prims κ)}
  {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {sign : Seed → Seed32} {w : World p κ} {n : ℕ} {t : TProc p κ} {B : TBatch p κ}
variable {v : Drawn.Vault p} {c : Committee} {c₀ : Record p (prims κ)} {x x' : Member} {wl : Drawn.Wallet p} {t' : TProc p κ}
  {D : Finset (Party p)} {r : Run} {y : Shade p} {u : Pub p} {l₀ : List (Party p × Bytes)}
theorem Base.congr (b : Base gt gp c x t) (hx : x'.me = x.me ∧ x'.task = x.task ∧ x'.s1 = x.s1 ∧ x'.hello = x.hello ∧ x'.spareSeed = x.spareSeed := by
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (ht : t'.party = t.party ∧ t'.job = t.job ∧ t'.key = t.key ∧ t'.task = t.task ∧ t'.s1 = t.s1 ∧ t'.nonce = t.nonce ∧ t'.spare = t.spare := by
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) (ha : ∀ d ∈ x'.approved, ∃ e ∈ t'.approved, d = digestBytes e) : Base gt gp c x' t' := by
  obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := hx; obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ := ht
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ha⟩ <;> simp only [a₁, a₂, a₃, a₄, a₅, b₁, b₂, b₃, b₄, b₅, b₆, b₇]
  exacts [b.me, b.task, b.sign, b.name, b.key, b.share, b.hello]
theorem Dealt.congr (h : Dealt gt x wl t B) (hx : x'.batch = x.batch ∧ x'.task = x.task ∧ x'.seed = x.seed := by exact ⟨rfl, rfl, rfl⟩)
    (ht : t'.party = t.party ∧ t'.job = t.job ∧ t'.batch = t.batch ∧ t'.out = t.out ∧ t'.coins = t.coins ∧ t'.own = t.own := by
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) : Dealt gt x' wl t' B := by
  obtain ⟨a₁, a₂, a₃⟩ := hx; obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := ht
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [b₆, b₄, b₁]; exact h.own⟩ <;> simp only [a₁, a₂, a₃, b₁, b₂, b₃, b₄, b₅]
  exacts [h.batch, h.sid, h.listed, h.spare, h.objections, h.size, h.keys]
theorem Ground.congr {b b'} (g : Ground gt gp z v c c₀ b) (he : b'.enrolled = b.enrolled) (hl : b'.links = b.links) : Ground gt gp z v c c₀ b' :=
  ⟨g.sizes, g.keys, fun j m σ => by simpa only [look, he] using g.verify j m σ, fun i hi l => by simpa only [look, hl] using g.link i hi l,
    g.apart, g.kem, g.distinct, g.name⟩
theorem opens_marks (k : Plan Fq) (V : View p) : opens k V = (marks k V).2.2 := by
  have : ∀ V : View p, V.foldl (fun (x : (Plan Fq × Bool) × ℕ) e => let y := x.1.1.after e; let l := x.1.2 || y.2
      ((y.1, l), match y.1 with | .show _ note _ => if l then (if note = [] then x.2 + 1 else 1) else 0 | _ => x.2)) ((k, false), 0) =
      (((marks k V).1, (marks k V).2.1), (marks k V).2.2) := fun V => by
    induction V using List.reverseRecOn with
    | nil => rfl
    | append_singleton V e ih =>
      rw [List.foldl_append, ih, marks_append]
      simp only [List.foldl_cons, List.foldl_nil, advance, arrive, Plan.after_eq, shownAt]
      generalize (((marks k V).1.pre e).settle) = a
      obtain ⟨a, l⟩ := a
      cases a <;> cases l <;> cases (marks k V).2.1 <;> simp [Plan.front] <;> exact if_congr Iff.rfl rfl rfl
  exact congrArg Prod.snd (this V)
theorem place_marks {rest V} (hb : t.batch = some B) (hs : t.seen = some ⟨D, rest, V⟩) :
    place su H E t = ((marks (t.plan su H E B ⟨D, rest, V⟩) rest).1, (marks (t.plan su H E B ⟨D, rest, V⟩) rest).2.1) := by
  simp only [place, hb, hs]; exact (marks_run _ _).symm
/-- The translator finds the form of the node from public data. -/
theorem skeleton_spec (b : Base gt gp c x t) (h : Dealt gt x wl t B) (hy : y.task = x.task ∧ y.batch = x.batch) (hD : u.D = Party.rising D)
    (live : u.halted = false) {V} (hs : t.seen = some ⟨D, u.events, V⟩) :
    (skeleton H E y u).1.map (fun _ => PUnit.unit) = (place su H E t).1.map (fun _ => PUnit.unit) ∧ (skeleton H E y u).2 = (place su H E t).2 := by
  have e : skeleton H E y u = (program su H E (Gyre.Keyed.Typed.rows t.job B.M * (#D - p.f)) 0 0 (t.job.task (p := p) t.key.1 t.key.2.1)).run u.events := by
    simp only [skeleton, live, Bool.false_eq_true, if_false, hy.1, hy.2, hD, h.size.1, h.size.2.1, Nat.add_sub_cancel, Party.length_rising,
      Task.suite, b.task.2.2.2.1, b.task.2.2.2.2.1]
    congr 2
    unfold typedJob sharingKey
    rcases hs : x.task.sharing with _ | s
    · cases x.task.kind <;> rfl
    · obtain ⟨k₁, k₂, -⟩ := b.key.2 s hs
      rw [← k₁, ← k₂]; rfl
  have m : (program su H E (Gyre.Keyed.Typed.rows t.job B.M * (#D - p.f)) 0 0 (t.job.task (p := p) t.key.1 t.key.2.1)).map (fun _ => PUnit.unit) =
      (t.plan su H E B ⟨D, u.events, V⟩).map fun _ => PUnit.unit := by
    rw [Gyre.Keyed.Typed.Proc.plan, Engine.program_eq, Engine.program_eq]
    exact (programIn_map (forget Fq) su_good H E _ 0 0 _).symm.trans (programIn_map (forget Fq) su_good H E _ t.s1 (Engine.tape D t.points) _)
  have := (Plan.run_map _ _ u.events).symm.trans ((congrArg (·.run u.events) m).trans (Plan.run_map _ _ u.events))
  simp only [e, place, h.batch, hs]
  exact Prod.mk.inj this
theorem neat_at (N : Neat p) (b : Base gt gp c x t) (V : Gyre.Keyed.Typed.Seen p) (rest : View p) :
    let y := marks (t.plan su H E B V) rest
    y.1.front.2.1.length ≤ 2 ^ 24 ∧ y.2.2 ≤ 3 ∧
      (∀ e : Event p, (advance y e).1.front.1 = 7 → (∃ o, e = .shown o) ∧ (y.1.pre e).front.1 = 7 ∧ y.2.1 = true) ∧
      (y.1.front.1 = 4 → y.2.1 = true) ∧ ∀ W : View p, (∀ e ∈ W, ∃ γ, e = .coin γ) →
        (marks (t.plan su H E B V) (rest ++ W)).1.front.1 = 1 → W.length < 60 := by
  refine N H E _ _ _ _ rest fun a k n e => ?_
  have m := b.task.2.2.2.2.2
  rw [e] at m
  obtain ⟨s, -, rfl, rfl⟩ := m
  have := b.sign s; omega
theorem Gives.refresh (hn : y.n = n) (hp : w.s.procs[n]? = some t) : Gives gt gp z H E sign (refresh κ y u) w
    (t.seen.elim { u with halted := t.halted } fun V => { u with events := V.rest, view := digestBytes V.V, halted := t.halted }, t.halted) w := by
  obtain ⟨o, g, e₁, e₂⟩ := gives_status (gt := gt) (gp := gp) (z := z) (H := H) (E := E) (sign := sign) hp
  refine (hn ▸ g).bind ?_
  rw [e₂, e₁]; cases t.seen <;> exact .pure _
theorem Gives.noteKept (k b) (hb : b.length + 1 < 2 ^ 64) : Gives gt gp z H E sign (noteKept κ wd k b) w ((seen κ gt gp).digest k b)
    { w with d := { w.d with
      kept := (byte k :: b, (seen κ gt gp).digest k b) :: w.d.kept
      twin := w.d.twin || decide (∃ e ∈ w.d.kept, e.2 = (seen κ gt gp).digest k b ∧ e.1 ≠ byte k :: b) } } := by
  refine (dig k b).bind ((modify _).bind ?_)
  dsimp only
  rw [if_pos (by simpa using hb)]
  exact pure _
variable (gt gp z sign w n t B v c c₀ x wl D r y u l₀) in
/-- What holds when a member is about to enter a node, or to answer at one. -/
structure Ready : Prop extends Setting gt gp z w t B v c c₀ x wl r D where
  room : n < w.d.shades.length
  proc : w.s.procs[n]? = some t
  said : ∀ a, a ∈ x.stated ∨ a ∈ x.earlier → ∃ e ∈ t.said, a = digestBytes e
  view : r.view.length = 64
  past : ∀ e ∈ w.d.signed, e.2 = (seen κ gt gp).digest (e.1.headD 0).val e.1.tail ∧ (e.1.head? = some 14 ∨ e.1.head? = some 11)
  apart : w.d.twin = false → (w.d.signed.map (·.2)).Nodup
  log : ∃ l, w.b.signed = l ++ l₀ ∧ (l.map fun e => e.2.drop (e.2.length - 64)).Perm (w.d.signed.map (·.2))
  who : y.n = n ∧ y.me = x.me ∧ y.party = t.party ∧ y.task = x.task ∧ y.name = digestBytes t.task ∧ y.hello = x.hello.take helloHead
  same : y.seen = x.seen ∧ y.approved = x.approved ∧
    (y.stored.map fun a => (a.1, a.2.1, a.2.2.1)) = (x.stored.map fun a => (a.1.sharing.name, a.1.sharing.rho, a.1.sharing.t)) ∧
    (w.Fits sign → y.stored.map (·.2.2.2) = x.stored.map (·.2))
  batch : y.batch = x.batch ∧ y.seed = List.ofFn wl.seed
  pub : u.D = r.members ∧ u.shown = r.shown ∧ u.vote = r.vote ∧ u.stated = x.stated ∧ u.earlier = x.earlier ∧
    (∀ a ∈ u.stated, a = (seen κ gt gp).digest 17 u.text ∧ u.text.length = 193) ∧
    ∀ a ∈ u.earlier, a = (seen κ gt gp).digest 17 u.earlierText ∧ u.earlierText.length = 193
/-- The member ends at `r'` with no new signature and no new share. -/
theorem Ready.ends (A : Ready gt gp z sign w n t B v c c₀ x wl D r y u l₀) {r' : Run} {u' : Pub p} {st er lg fs}
    (ht : t'.party = t.party ∧ t'.job = t.job ∧ t'.key = t.key ∧ t'.task = t.task ∧ t'.s1 = t.s1 ∧ t'.nonce = t.nonce ∧ t'.spare = t.spare ∧
      t'.approved = t.approved ∧ t'.batch = t.batch ∧ t'.out = t.out ∧ t'.coins = t.coins ∧ t'.own = t.own)
    (live : Live gt H E { x with phase := .running r', stated := st, earlier := er, log := lg } r' t' B D)
    (hu : u'.D = r'.members ∧ u'.locked = r'.locked ∧ u'.shown = r'.shown ∧ u'.vote = r'.vote ∧ u'.stated = st ∧ u'.earlier = er ∧
      u'.halted = t'.halted ∧ (∀ a ∈ u'.stated, a = (seen κ gt gp).digest 17 u'.text ∧ u'.text.length = 193) ∧
      (∀ a ∈ u'.earlier, a = (seen κ gt gp).digest 17 u'.earlierText ∧ u'.earlierText.length = 193) ∧
      (t'.halted = false → u'.view = r'.view ∧ (∀ V ∈ t'.seen, u'.events = V.rest) ∧ ∀ v note k, r'.plan = .show v note k → u'.own = v)) :
    Here gt gp z H E sign v c c₀ l₀ n { x with phase := .running r', stated := st, earlier := er, log := lg } wl
      { w with
        d := { w.d with shades := w.d.shades.set n { y with phase := .running u' } }
        s := { w.s with procs := w.s.procs.set n t', first := fs } } { y with phase := .running u' } t' := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, k₁, k₂, k₃⟩ := ht
  exact ⟨A.ground, A.record, List.getElem?_set_self A.room, List.getElem?_set_self (List.getElem?_eq_some_iff.1 A.proc).1,
    A.base.congr (by exact ⟨rfl, rfl, rfl, rfl, rfl⟩) ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ (h₈ ▸ A.base.approved),
    ⟨B, D, A.dealt.congr (by exact ⟨rfl, rfl, rfl⟩) ⟨h₁, h₂, h₉, k₁, k₂, k₃⟩, live⟩,
    ⟨by rw [h₁, h₄]; exact A.who, A.same, A.batch.1, A.batch.2, u', rfl, hu⟩,
    ⟨fun e he => ⟨(A.past e he).1, (A.past e he).2.imp id .inl⟩, A.apart, A.log⟩⟩
end Gyre.Party.Bridge
