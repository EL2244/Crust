import Gyre.Party.Many.Proof.Outer
/-! # The move join -/
noncomputable section
namespace Gyre.Party.Many
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped ENNReal
open Gyre.Keyed (Key Digest)
open Gyre.Records (Seeds Service Book Public)
open Gyre.Records.Typed (In Node Code Calm Record Held Duty calm_hash enlist find)
variable [Width] {p : Setup} {κ : Fixed} {K : ℕ} {α β : Type} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {dec : Decoder}
  {gt : (x : In p (primitives p κ K)) → x.Out} {gp : Table} {v : Locks p K} {z : Ring p (primitives p κ K)} {d : Desk p} {s : TState p κ K}
  {b : TBook p κ K} {x : Drawn.State p} {c : Committee} {j : Party p}

/-! ## The typed start -/
section Enlist
variable {σ : Records.Typed.Drawn p (primitives p κ K)} {disk : List (Held p (primitives p κ K))} {r : Record p (primitives p κ K)} {a : Fin K}
omit [Width] in
theorem calm_enlist {o} (job links) : Calm o (enlist enc σ disk j job r links) := by
  have held (name next) (f : Held p (primitives p κ K) → Digest → Digest → _) : Calm o ((find disk j name).elim (pure none) (fun k => do
      let d ← Records.Typed.hash (.key k.rho k.t)
      let task ← Records.Typed.hash (.task job k.committee (some d) next)
      pure (f k d task)) : Code p (primitives p κ K) (Option (Duty p (primitives p κ K)))) :=
    .elim (.pure _) fun _ => (calm_hash _).bind fun _ => (calm_hash _).bind fun _ => .pure _
  cases job
  · exact (calm_named' _).bind fun _ => (calm_sound' ..).bind fun _ => .ite ((Calm.map _ (calm_hash _)).bind fun _ => .pure _) (.pure _)
  · exact (held ..).bind fun _ => .pure _
  · exact (calm_named' _).bind fun _ => (calm_sound' ..).bind fun _ => .ite ((held ..).bind fun _ => .pure _) (.pure _)
theorem enlist_keygen {n} (S : Seated gt gp z.public c r) (o : c.origin = zeros 64 ∧ c.parent = zeros 64) (mem : j ∈ r.com.members)
    (slot : σ.slot (fun x => x.1 = j ∧ x.2.1 = digestOf (c.purpose (seen κ gt gp)) ∧ x.2.2.2 = r.keys j) = some a) :
    evC gt z b (enlist enc σ disk j (.keygen n) r (linkSigs κ K r.com c)) = some (⟨.keygen n, gt (.hash (.task (.keygen n) (digestOf (c.name (seen κ gt gp))) none none)),
      r, digestOf (c.purpose (seen κ gt gp)), digestOf (c.name (seen κ gt gp)), r, (0, 0, 0), 0, r.com.Fit⟩, a) := by
  have z₁ : r.origin = 0 ∧ r.parent = 0 := by rw [S.eq, ← digestOf_zeros, ← o.1]; exact ⟨rfl, congrArg digestOf (o.2.trans o.1.symm)⟩
  simp only [enlist, evC_bind, S.named]
  rw [if_pos ⟨z₁.1, z₁.2, S.sound⟩]
  simp only [evC_bind, evC_map, evC_hash, evC_pure, Option.bind_some, if_pos (And.intro S.ok mem), slot]; rfl
theorem enlist_sign {name w B links k} (hk : find disk j name = some k) (ok : k.record.com.Ok) (mem : j ∈ k.record.com.members)
    (slot : σ.slot (fun x => x.1 = j ∧ x.2.1 = k.purpose ∧ x.2.2.2 = k.record.keys j) = some a) :
    evC gt z b (enlist enc σ disk j (.sign name w B) r links) = some (⟨.sign name w B,
      gt (.hash (.task (.sign name w B) k.committee (some (gt (.hash (.key k.rho k.t)))) none)), k.record, k.purpose, k.committee, r,
      (k.rho, k.t, gt (.hash (.key k.rho k.t))), k.root, k.fit⟩, a) := by
  simp only [enlist, hk, Option.elim_some, evC_bind, evC_hash, evC_pure, Option.bind_some, if_pos (And.intro ok mem), slot]; rfl
theorem enlist_reshare {name n k} (S : Seated gt gp z.public c r) (o : r.origin = name ∧ r.parent = k.committee) (hk : find disk j name = some k)
    (ok : k.record.com.Ok) (mem : j ∈ k.record.com.members)
    (slot : σ.slot (fun x => x.1 = j ∧ x.2.1 = k.purpose ∧ x.2.2.2 = k.record.keys j) = some a) :
    evC gt z b (enlist enc σ disk j (.reshare name n) r (linkSigs κ K r.com c)) = some (⟨.reshare name n,
      gt (.hash (.task (.reshare name n) k.committee (some (gt (.hash (.key k.rho k.t)))) (some (digestOf (c.name (seen κ gt gp)))))), k.record, k.purpose,
      k.committee, r, (k.rho, k.t, gt (.hash (.key k.rho k.t))), k.root, k.fit⟩, a) := by
  simp only [enlist, evC_bind, S.named]
  rw [if_pos ⟨o.1, ⟨k, hk, o.2⟩, S.sound⟩]
  simp only [hk, Option.elim_some, evC_bind, evC_hash, evC_pure, Option.bind_some, if_pos (And.intro ok mem), slot]; rfl
end Enlist
/-- The share on which a typed process starts. -/
def shareOf (s : TState p κ K) (j : Party p) : Records.Typed.Job → Vec 5 Fq
  | .keygen _ => 0 | .sign name .. | .reshare name _ => ((s.stored j name).map (·.2)).getD 0
/-- With its duty the typed process starts: it draws a spare key and a nonce, and signs its hello. -/
theorem start_law (hj : j ∉ p.C) (hn : s.procs.length < p.procs) {job c links D a}
    (he : evC gt z b (enlist enc s.seeds (s.disk.map (·.1)) j job (c.seated z.public) links) = some (D, a)) :
    rc gt (tabSvc z) (Records.Typed.drive enc (mat E) su H E z.public (.start j job c links) s) b =
      (unif Seed).bind fun u => (unif Digest).bind fun n => (unif Seed32).map fun r =>
        let ek := κ.kemKey (List.ofFn u); let y := enc (.hello, gt (.hash (.hello D.task (num D.who.com j) n ek)))
        (({ hello := some (n, ek), sigs := fun _ => some (κ.sign (z.id j).2 y (List.ofFn r)) }, { s with procs := s.procs ++
          [⟨j, D, a, shareOf s j job, n, (ek, List.ofFn u), none, 0, 0, none, 0, ∅, fun _ => none, 0, none, false, [], none⟩] }),
          { b with signed := (j, y) :: b.signed }) := by
  simp only [Records.Typed.drive]
  rw [rc_step (o := false) (calm_enlist ..), he]
  dsimp only
  rw [if_neg (not_not.2 hn)]
  refine congrArg (unif Seed).bind (funext fun u => ?_)
  show rc gt _ (Records.Typed.ask _ >>= _) b = _
  rw [rc_bind, rc_nonce, PMF.bind_map]
  refine congrArg (unif Digest).bind (funext fun n => ?_)
  show rc gt _ (Records.Typed.signOn _ _ _ _ >>= _) b = _
  rw [Records.Typed.signOn, LawfulMonad.bind_assoc, rc_bind, rc_hash, PMF.pure_bind, rc_bind, rc_use, real_sign hj]
  cases job <;> exact PMF.bind_map _ _ _

/-! ## The duty of a task -/
variable (gt gp v z s) in
/-- The typed party finds the duty `D` and the slot `sl` for the task of party `j` in the record `c`. -/
structure Assigned (j : Party p) (c : Committee) (a : ℕ) (held : Option (Entry p Share)) (task : Task) (D : Duty p (primitives p κ K)) (sl : Fin K) : Prop where
  me : c.keys.idxOf (show Bytes from z.public j) + 1 = num D.who.com j ∧ j ∈ D.who.com.members ∧ sl.val = a
  who : Seated gt gp z.public c D.who
  next : D.next = (sheet κ K (task.target.getD c)).seated z.public
  job : D.job = typedJob task
  name : task.name (seen κ gt gp) = digestBytes D.task ∧ c.purpose (seen κ gt gp) = digestBytes D.purpose ∧ c.name (seen κ gt gp) = digestBytes D.committee
  key : ∀ a ∈ task.sharing, a.rho = D.key.1 ∧ a.t = D.key.2.1 ∧ keyName (seen κ gt gp) a.rho a.t = digestBytes D.key.2.2 ∧ a.name.length = 64
  share : (task.sharing.bind fun _ => held.map (·.held)).elim 0 (·.s1) = shareOf s j (typedJob task)
  holds : ∀ h ∈ held, h.held.committee = c.name (seen κ gt gp) ∧ h.held.party = num D.who.com j ∧ h.held.wide = wd
  breaks : Breaks D → ∃ h ∈ held, h.root = digestBytes D.root ∧ ∃ c' ∈ task.target, h.fit ∧ ¬ Fit κ v.ids c'
theorem Mirror.assigned (cd : Coded wd p) (r : Rooted gt gp v z) (m : Mirror H E Ends gt gp v z.toSeeds x d s b) (tw : d.twin = false) {job : Job} {a task}
    (F : Formed p c) (filed : Filed gt gp d.kept c) (ha : x.slot j (c.purpose (seen κ gt gp)) = some a)
    (ht : task = job.task c wd ((x.held a).map (·.held.sharing))) (Ft : ∀ c' ∈ task.target, Formed p c')
    (nm : job.name = (x.held a).map (·.held.sharing.name)) (V : task.Valid (seen κ gt gp))
    (same : ∀ h ∈ x.held a, h.record.name (seen κ gt gp) = c.name (seen κ gt gp)) (mem : c.keys.idxOf (show Bytes from z.public j) + 1 ∈ c.all)
    (ek : ∃ e ∈ d.seeds[a]?, e.2.2 = c.linkKey (c.keys.idxOf (show Bytes from z.public j) + 1)) :
    ∃ D sl, evC gt z b (enlist enc s.seeds (s.disk.map (·.1)) j (typedJob task) ((sheet κ K (task.target.getD c)).seated z.public)
      (linkSigs κ K ((sheet κ K (task.target.getD c)).seated z.public).com (task.target.getD c))) = some (D, sl) ∧
      Assigned gt gp v z s j c a (x.held a) task D sl := by
  have room := cd.2.1
  have S : Seated gt gp z.public c _ := ⟨rfl, by subst ht; cases job <;> exact V.1, F, room⟩
  obtain ⟨e, he, ej, eu, hd⟩ := m.slot_some ha
  have hj : j ∉ p.C := ej ▸ (m.slots.keys ⟨a, (List.getElem?_eq_some_iff.1 he).1.trans_le m.slots.room⟩ e he).1
  obtain ⟨me, nu⟩ := rec_place S.seatable r.apart hj mem
  obtain ⟨_, h', ek⟩ := ek
  cases hd.symm.trans h'
  have pu : e.2.1 = digestOf (c.purpose (seen κ gt gp)) := by rw [← eu, digest_back]
  obtain ⟨lt, slot⟩ := m.slots.find he (P := fun y => y.1 = j ∧ y.2.1 = digestOf (c.purpose (seen κ gt gp)) ∧ y.2.2.2 = ((sheet κ K c).seated z.public).keys j)
    ⟨ej, pu, ek.trans (by rw [S.keys me, nu])⟩ fun y q => ⟨q.1.trans ej.symm, q.2.1.trans pu.symm⟩
  have names : c.purpose (seen κ gt gp) = digestBytes (digestOf (c.purpose (seen κ gt gp))) ∧
      c.name (seen κ gt gp) = digestBytes (digestOf (c.name (seen κ gt gp))) := ⟨(bytes_back (length_digest _ _)).symm, (bytes_back (length_digest _ _)).symm⟩
  -- A share that lies under the slot has a typed twin with the record `c`.
  have twin (h) (hh : x.held a = some h) : ∃ k, find (s.disk.map (·.1)) j (digestOf h.held.sharing.name) = some k ∧ Seated gt gp z.public c k.record ∧
      (c.keys.idxOf (show Bytes from z.public j) + 1 = num k.record.com j ∧ j ∈ k.record.com.members) ∧
      s.seeds.slot (fun y => y.1 = j ∧ y.2.1 = k.purpose ∧ y.2.2.2 = k.record.keys j) = some ⟨a, lt⟩ ∧ k.committee = digestOf (c.name (seen κ gt gp)) ∧
      (c.purpose (seen κ gt gp) = digestBytes k.purpose ∧ c.name (seen κ gt gp) = digestBytes k.committee) ∧
      (h.held.sharing.rho = k.rho ∧ h.held.sharing.t = k.t ∧
        keyName (seen κ gt gp) h.held.sharing.rho h.held.sharing.t = digestBytes (gt (.hash (.key k.rho k.t))) ∧ h.held.sharing.name.length = 64) ∧
      h.held.s1 = ((s.stored j (digestOf h.held.sharing.name)).map (·.2)).getD 0 ∧
      (h.held.committee = c.name (seen κ gt gp) ∧ h.held.party = num k.record.com j ∧ h.held.wide = wd) ∧
      h.root = digestBytes k.root ∧ (h.fit ↔ k.fit) := by
    obtain ⟨i, hi, live, rfl⟩ := held_some hh
    obtain ⟨k, hk, -, -, T⟩ := m.found tw hi live
    obtain ⟨e', he', q₁, q₂⟩ := T.slot
    cases he.symm.trans he'
    obtain rfl : j = h.party := ej.symm.trans q₁
    have q₃ : k.1.record = (sheet κ K c).seated z.public := by
      rw [T.record.eq, sheet_of_name (m.kept.2 tw) (m.filed.1 h (List.mem_of_getElem? hi)) filed T.record.formed F T.record.valid S.valid (same h hh)]
    have q₄ : k.1.committee = digestOf (c.name (seen κ gt gp)) := by rw [← same h hh, T.names.2.1, digest_back]
    refine ⟨k.1, by rw [find, List.find?_map]; exact congrArg (Option.map _) hk, by rw [q₃]; exact S, by rw [q₃]; exact ⟨nu.symm, me⟩,
      by rw [q₃, ← q₂, pu]; exact slot, q₄, by rw [q₄, ← q₂, pu]; exact names, ?_, by rw [hk]; exact T.key.2.1,
      ⟨T.names.2.2.trans (same h hh), T.party.2.2.2, T.key.2.2⟩, T.root⟩
    rw [T.key.1]; exact ⟨rfl, rfl, seen_keyName _ _, length_digestBytes _⟩
  subst ht
  cases job with
  | keygen =>
    rw [Option.map_eq_none_iff.1 nm.symm] at V ⊢
    exact ⟨_, _, enlist_keygen S (V.2.2.2.2.2.1 rfl) me slot, ⟨nu.symm, me, rfl⟩, S, rfl, rfl, ⟨seen_keygen c _ _, names⟩, nofun, rfl, nofun, fun q => nomatch q.1⟩
  | sign name B w =>
    obtain ⟨h, hh, rfl⟩ := Option.map_eq_some_iff.1 nm.symm
    obtain ⟨k, hk, T, q₁, q₂, q₃, q₄, key, q₅, q₆, -⟩ := twin h hh
    have sg := V.2.2.2.2.2.2 rfl
    rw [hh]
    refine ⟨_, _, enlist_sign hk T.ok q₁.2 q₂, ⟨q₁.1, q₁.2, rfl⟩, T, rfl, rfl, ⟨?_, q₄⟩, fun a e => ?_, q₅, fun _ e => ?_, fun q => nomatch q.1⟩
    · rw [q₃, ← key.1, ← key.2.1]; exact seen_sign c _ B w key.2.2.2 sg.2.1 sg.2.2
    · cases e; exact key
    · cases e; exact q₆
  | reshare name next =>
    obtain ⟨h, hh, rfl⟩ := Option.map_eq_some_iff.1 nm.symm
    obtain ⟨k, hk, T, q₁, q₂, q₃, q₄, key, q₅, q₆, q₇⟩ := twin h hh
    rw [hh] at V ⊢
    have S' : Seated gt gp z.public next _ := ⟨rfl, (V.2.2.1 next rfl).1, Ft next rfl, room⟩
    have o₁ : next.origin = h.held.sharing.name := V.2.2.2.2.1 next rfl _ rfl
    have o₂ : next.parent = c.name (seen κ gt gp) := (V.2.2.1 next rfl).2
    have o : ((sheet κ K next).seated z.public).origin = digestOf h.held.sharing.name ∧ ((sheet κ K next).seated z.public).parent = k.committee := by
      rw [← o₁, q₃, ← o₂]; exact ⟨rfl, rfl⟩
    refine ⟨_, _, enlist_reshare S' o hk T.ok q₁.2 q₂, ⟨q₁.1, q₁.2, rfl⟩, T, rfl, rfl, ⟨?_, q₄⟩, fun a e => ?_, q₅, fun _ e => ?_,
      fun q => ⟨h, rfl, q₇.1, next, rfl, q₇.2.2 q.2.1, mt (S'.fit r).2 q.2.2⟩⟩
    · rw [q₃, ← key.1, ← key.2.1]; exact seen_reshare c _ next _ key.2.2.2
    · cases e; exact key
    · cases e; exact q₆
/-- A new process on the three sides. -/
theorem Mirror.born {zs} (m : Mirror H E Ends gt gp v zs x d s b) {lp sh tp br} (n : sh.n = x.procs.length)
    (P : ProcMirror H E gt gp v zs.public s.seeds lp sh tp) {u} (ph : lp.member.1.phase = .hello u)
    (sg : ∀ a ∈ lp.member.1.task.sharing, ∃ h ∈ x.disk, h.held.sharing = a) (old : ∀ r ∈ x.leaving, r ∈ br)
    (new : Breaks tp.duty → (x.procs.length, digestBytes tp.duty.root) ∈ br)
    (filed : Filed gt gp d.kept lp.record ∧ ∀ c ∈ lp.named, ∀ i ∈ c.all, Kept gt gp d.kept 9 (c.linkKey i))
    (known : ∀ c ∈ lp.named, Known K (fun a => (zs.kem a).1) s.seeds.length c) :
    Mirror H E Ends gt gp v zs { x with procs := x.procs ++ [lp], leaving := br } { d with shades := d.shades ++ [sh] }
      { s with procs := s.procs ++ [tp] } b :=
  have all {γ : Type} {l : List γ} {a} {P : γ → Prop} (h : ∀ q ∈ l, P q) (k : P a) : ∀ q ∈ l ++ [a], P q := fun y hy =>
    (List.mem_append.1 hy).elim (h y) fun e => List.mem_singleton.1 e ▸ k
  { m with
    procs := by simpa using m.procs
    each := fun k y hy => by
      rcases lt_or_ge k x.procs.length with e | e
      · simp only [Option.mem_def, List.getElem?_append_left e, List.getElem?_append_left (m.procs.1 ▸ e),
          List.getElem?_append_left (m.procs.2 ▸ e)] at hy ⊢
        exact m.each k y hy
      · rw [Option.mem_def, List.getElem?_append_right e, List.getElem?_singleton] at hy
        split_ifs at hy with e'
        cases hy
        obtain rfl : k = x.procs.length := by omega
        exact ⟨sh, by rw [← m.procs.1]; exact List.getElem?_concat_length, tp, by rw [← m.procs.2]; exact List.getElem?_concat_length, n, P⟩
    signs := all m.signs sg
    first := by
      obtain ⟨q, q1, q2, q3⟩ := m.first
      refine ⟨q, q1, fun e he => ?_, q3⟩
      have := q2 e he
      simp only [State.opened, List.mem_dedup, List.flatMap_append, List.mem_append] at this ⊢
      exact .inl this
    counts := fun e he => (m.counts e he).imp_right fun q k => (q k).mono old fun i y hy ne =>
      ⟨y, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 hy).1).trans hy, ne⟩
    breaks := fun k t ht q => by
      rcases lt_or_ge k s.procs.length with e | e
      · exact old _ (m.breaks k t ((List.getElem?_append_left e).symm.trans ht) q)
      · rw [Option.mem_def, List.getElem?_append_right e, List.getElem?_singleton] at ht
        split_ifs at ht with e'
        cases ht
        obtain rfl : k = x.procs.length := by have := m.procs.2; omega
        exact new q
    opened := fun l w => by
      rw [Drawn.opened, List.findSome?_append, List.findSome?_singleton, ph, Option.or_none]; exact m.opened l w
    filed := ⟨m.filed.1, all m.filed.2 filed⟩
    known := all m.known known }
/-- A join that both sides accept. -/
theorem join_goes (sz : Sizes κ) (r : Rooted gt gp v z) (m : Mirror H E Ends gt gp v z.toSeeds x d s b) (hj : j ∉ p.C) (hn : x.procs.length < p.procs)
    {job : Job} {a : ℕ} {held : Option (Entry p Share)} {task D sl} (ht : task = job.task c wd (held.map (·.held.sharing)))
    (nm : job.name = held.map (·.held.sharing.name)) (Ft : ∀ c' ∈ task.target, Formed p c') (V : task.Valid (seen κ gt gp))
    (hh : ∀ h ∈ held, h ∈ x.disk) (slot : ∃ e ∈ s.seeds[a]?, e.1 = j ∧ digestBytes e.2.1 = c.purpose (seen κ gt gp))
    (filed : Filed gt gp d.kept c ∧ ∀ c' ∈ c :: task.target.toList, ∀ i ∈ c'.all, Kept gt gp d.kept 9 (c'.linkKey i))
    (he : evC gt z b (enlist enc s.seeds (s.disk.map (·.1)) j (typedJob task) ((sheet κ K (task.target.getD c)).seated z.public)
      (linkSigs κ K ((sheet κ K (task.target.getD c)).seated z.public).com (task.target.getD c))) = some (D, sl))
    (A : Assigned gt gp v z s j c a held task D sl)
    (known : ∀ c' ∈ c :: task.target.toList, Known K (fun a => κ.kemKey (List.ofFn (v.kem a))) x.seeds.length c') :
    let i := c.keys.idxOf (show Bytes from z.public j) + 1
    Coupled (fun l r => (r.1.1.2.twin ∨ Twin κ r.1.2) ∨ (l.1 = r.1.1.1 ∧ Mirror H E Ends gt gp v z.toSeeds l.2 r.1.1.2 r.1.2 r.2)) 1 0
      ((unif Seed).bind fun spare => (unif Seed).bind fun nonce => (unif (Seed → Seed32)).map fun R =>
        let O := ora κ gt gp v c a ⟨spare, nonce, 0, 0, 0⟩ R
        let head := List.ofFn nonce ++ κ.kemKey (List.ofFn spare)
        let hello := head ++ ({ identity κ v.ids j [] with coins := [], fresh := [] } : Identity).sign O "gyre/hello" (helloText O (task.name O) i head)
        ((pure hello : Except Abort Bytes), ({ x with
          procs := x.procs ++ [⟨j, a, c, job, ⟨task, i, [], List.ofFn spare, [], hello, (task.sharing.bind fun _ => held.map (·.held)).elim 0 (·.s1), 0, 0,
            zeros 32, ⟨zeros 64, [], [], [], task.who.f, 0⟩, .hello [], none, none, none, none, true, []⟩, ⟨spare, nonce, 0, 0, 0⟩⟩]
          leaving := if ∃ h ∈ held, ∃ d ∈ task.target, h.fit ∧ ¬ Fit κ v.ids d then held.toList.map (x.procs.length, ·.root) ++ x.leaving else x.leaving } : Drawn.State p)))
      (rt H E gt gp z (tabSvc z) (do
        let o ← moveT κ K (.start j (typedJob task) (sheet κ K (task.target.getD c))
          (linkSigs κ K ((sheet κ K (task.target.getD c)).seated z.public).com (task.target.getD c)))
        let some (u, e) := o.hello | pure (throw .outOfTurn)
        let hello := digestBytes u ++ (show Bytes from e)
        let _ ← noteSig κ K wd 12 (task.name (seen κ gt gp) ++ byte i :: hello)
        modify fun s => { s with shades := s.shades ++ [⟨s.shades.length, i, j, a, ((sheet κ K c).seated z.public).com,
          ((sheet κ K (task.target.getD c)).seated z.public).com, job, task, task.name (seen κ gt gp), hello, 0, ⟨zeros 64, [], [], [], c.f, 0⟩, .hello,
          none, zeros 32, none⟩] }
        pure (pure (hello ++ sigBytes' κ K (o.sigs j)))) d s b) := by
  intro i
  have who : task.who = c ∧ task.wide = wd ∧ ∀ a ∈ task.sharing, ∃ h ∈ held, h.held.sharing = a := by
    subst ht
    cases job
    exacts [⟨rfl, rfl, nofun⟩, ⟨rfl, rfl, fun _ => Option.map_eq_some_iff.1⟩, ⟨rfl, rfl, fun _ => Option.map_eq_some_iff.1⟩]
  have ei : i = num D.who.com j := A.me.1
  rw [rt_move, start_law hj (m.procs.2 ▸ hn) he, PMF.bind_bind]
  refine ((Coupled.refl _).bind (k₂ := 1) (ε₂ := 0) ?_).mono (fun _ _ q => q) (by simp) (by simp)
  rintro spare _ rfl
  rw [PMF.bind_bind]
  refine ((Coupled.of_eq (p := unif Seed) (p' := unif Digest) (by congr)).bind (k₂ := 1) (ε₂ := 0) ?_).mono (fun _ _ q => q) (by simp) (by simp)
  rintro nonce _ rfl
  have ek := (sz.kem spare).1
  have dg := seen_hello (gt := gt) (gp := gp) D.task nonce ((A.who.small j).trans_lt (by norm_num)) ek
  rw [PMF.bind_map]
  refine couple_at (k := _ ∘ _) (fun i => (digestBytes (gt (.hash (.hello D.task (num D.who.com j) nonce (κ.kemKey (List.ofFn spare)))))).getD i.val 0)
    fun R => ?_
  dsimp only [Function.comp_apply]
  rw [rt_note]
  refine ⟨_, rfl, .inr ⟨?_, ?_⟩⟩
  · have e₁ : helloText (ora κ gt gp v c a ⟨spare, nonce, 0, 0, 0⟩ R) (task.name (ora κ gt gp v c a ⟨spare, nonce, 0, 0, 0⟩ R)) i
        (List.ofFn nonce ++ κ.kemKey (List.ofFn spare)) = digestBytes (gt (.hash (.hello D.task (num D.who.com j) nonce (κ.kemKey (List.ofFn spare))))) := by
      rw [helloText, task_congr (O := ora κ gt gp v c a ⟨spare, nonce, 0, 0, 0⟩ R) (O' := seen κ gt gp) rfl, A.name.1, ei]
      exact dg
    simp only [Identity.sign, (r.sk j _).1, e₁]
    exact congrArg (fun y => pure (_ ++ y)) (sign_seen (glued κ wd gt gp) _ .hello _ _)
  · have take (σ : Bytes) : (List.ofFn nonce ++ κ.kemKey (List.ofFn spare) ++ σ).take helloHead = digestBytes nonce ++ κ.kemKey (List.ofFn spare) :=
      List.take_left' (by rw [List.length_append, List.length_ofFn, ek]; rfl)
    have g (t y) := grown_noted d t y
    have m' (t y l) := (m.noted t y).signed l
    have kn (c') (q : c' ∈ c :: task.target.toList) : Known K (fun a => (z.kem a).1) s.seeds.length c' := fun a ha i hi e =>
      known c' q a (m.seeds_length.2 ▸ ha) i hi (e.trans (congrArg Prod.fst (r.kem a)))
    obtain ⟨e, he, ej, eu⟩ := slot
    refine (m' _ _ _).born (m' _ _ []).procs.1 ⟨⟨⟨ei, hj, A.me.2⟩, A.who, fun c' hc' => ⟨?_, (V.2.2.1 c' hc').1, Ft c' hc', A.who.room⟩,
      ⟨who.1, who.2.1, A.job, V⟩, A.name, A.key, A.share, ⟨take _, rfl, ek, List.length_ofFn⟩, nofun⟩, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩,
      ⟨⟨rfl, rfl, rfl, rfl, A.name.1, (take _).symm, congrArg (·.com) A.who.eq.symm, congrArg (·.com) A.next.symm, A.me.2.2.symm⟩, ⟨rfl, rfl, rfl, nofun⟩, rfl⟩,
      ⟨e, he, ej, digestBytes_inj.1 (eu.trans A.name.2.1)⟩, ⟨_, ht, nm.trans (Option.map_map ..).symm⟩, ⟨rfl, rfl⟩, rfl, fun _ _ => rfl⟩ rfl
      (fun a ha => let ⟨h, k, e⟩ := who.2.2 a ha; ⟨h, hh h k, e⟩) (fun r hr => ?_) (fun q => ?_)
      ⟨filed.1.imp ((g _ _).kept _) ((g _ _).kept _), fun c' hc' i hi => (g _ _).kept _ (filed.2 c' hc' i hi)⟩ fun c' hc' => kn c' hc'
    · rw [A.next, Option.mem_def.1 hc']; rfl
    · split_ifs
      exacts [List.mem_append_right _ hr, hr]
    · obtain ⟨h, k, e, c', hc', q⟩ := A.breaks q
      rw [if_pos ⟨h, k, c', hc', q⟩]
      exact List.mem_append_left _ (List.mem_map.2 ⟨h, Option.mem_toList.2 k, congrArg _ e⟩)
theorem moves_join (cd : Coded wd p) (sz : Sizes κ) (j c job) : MoveMirrors κ K H E Ends dec (.join j c job : Move p) :=
    moves_of fun gt gp v z x d s b G m ne _ _ _ => by
  have r := G.root
  have stay {d'} (g : Grown d d') : Coupled (fun (l : Except Abort Bytes × Drawn.State p) (r : ((Except Abort Bytes × Desk p) × TState p κ K) × TBook p κ K) =>
      (r.1.1.2.twin ∨ Twin κ r.1.2) ∨ (l.1 = r.1.1.1 ∧ Mirror H E Ends gt gp v z.toSeeds l.2 r.1.1.2 r.1.2 r.2)) 1 0
      (.pure (throw .outOfTurn, x)) (.pure (((throw .outOfTurn, d'), s), b)) := Coupled.pure (.inr ⟨rfl, m.grown g⟩)
  simp only [answerB, Drawn.answer, rt_get, m.slot_eq, m.held_eq, m.procs.1]
  by_cases q₁ : Formed p c ∧ x.procs.length < p.procs
  swap
  · rw [if_pos q₁]
    cases x.slot j _
    · exact stay (.refl d)
    · rw [Option.elim_some, if_neg fun q => q₁ ⟨q.2.1, q.1⟩]; exact stay (.refl d)
  rw [if_neg (not_not.2 q₁)]
  refine (notes_purpose c).next fun d₁ g₁ _ => ?_
  cases ha : x.slot j (c.purpose (seen κ gt gp)) with
  | none => exact stay g₁
  | some a =>
  have e₁ : ((x.held a).map Entry.shade).map (·.held) = (x.held a).map (·.held.sharing) := Option.map_map ..
  have e₂ : ((x.held a).map Entry.shade).map (·.held.name) = (x.held a).map (·.held.sharing.name) := Option.map_map ..
  dsimp only [Option.elim_some]
  rw [e₁, e₂]
  generalize ht : job.task c wd ((x.held a).map (·.held.sharing)) = task
  have tg : (task.target.isSome ↔ task.kind = .reshare) ∧ task.who = c ∧ task.wide = wd := by subst ht; cases job <;> simp [Job.task]
  by_cases q₂ : (∀ d ∈ task.target, Formed p d) ∧ job.name = (x.held a).map (·.held.sharing.name)
  swap
  · rw [if_pos q₂, if_neg fun q => q₂ q.2.2]; exact stay g₁
  rw [if_neg (not_not.2 q₂), if_pos ⟨q₁.2, q₁.1, q₂⟩]
  refine (notes_task tg.1).next fun d₂ g₂ _ => (notes_record c).next fun d₃ g₃ k₃ => ?_
  refine (Notes.elim (φ := fun h : Entry p Sharing => h.record.name (seen κ gt gp) = c.name (seen κ gt gp))
    fun h => (notes_record h.record).map (· = c.name (seen κ gt gp))).next fun d₄ g₄ _ => ?_
  have same : (((x.held a).map Entry.shade).elim True fun h => h.record.name (seen κ gt gp) = c.name (seen κ gt gp)) ↔
      ∀ h ∈ x.held a, h.record.name (seen κ gt gp) = c.name (seen κ gt gp) := by cases x.held a <;> simp [Entry.shade]
  obtain ⟨e, he, ej, eu, hd⟩ := m.slot_some ha
  have lt : a < K := (List.getElem?_eq_some_iff.1 he).1.trans_le m.slots.room
  obtain ⟨hj, ek⟩ := m.slots.keys ⟨a, lt⟩ e he
  rw [ej] at hj
  have own (w R) : (ora κ gt gp v c a w R).kemKey ((ora κ gt gp v c a w R).linkKemSeed []) = e.2.2.2 := by
    simp only [Drawn.oracles, nth, dif_pos lt]; exact (ek.trans (congrArg Prod.fst (r.kem _))).symm
  have pl : place κ v.ids j c = c.keys.idxOf (show Bytes from z.public j) + 1 := by rw [place, (r.sk j []).2]
  have hh (h) (k : h ∈ x.held a) : h ∈ x.disk := let ⟨_, hi, _⟩ := held_some k; List.mem_of_getElem? hi
  have sh : task.sharing = none ∧ x.held a = none ∨ ∃ h, x.held a = some h ∧ task.sharing = some h.held.sharing := by
    subst ht
    rcases k : x.held a with _ | h
    · cases job <;> exact .inl ⟨rfl, rfl⟩
    · cases job
      exacts [(nomatch q₂.2.trans (congrArg (Option.map _) k)), .inr ⟨h, rfl, rfl⟩, .inr ⟨h, rfl, rfl⟩]
  rw [same, pl]
  show Coupled _ _ _ ((unif Seed).bind fun spare => (unif Seed).bind fun nonce => (unif (Seed → Seed32)).map fun R => _) _
  by_cases q₃ : task.Valid (seen κ gt gp) ∧ (∀ h ∈ x.held a, h.record.name (seen κ gt gp) = c.name (seen κ gt gp)) ∧
    c.keys.idxOf (show Bytes from z.public j) + 1 ∈ c.all ∧ ∃ e ∈ d.seeds[a]?, e.2.2 = c.linkKey (c.keys.idxOf (show Bytes from z.public j) + 1)
  swap
  · rw [if_pos q₃]
    have none' {F : Seed → Seed → (Seed → Seed32) → Except Abort Bytes × Drawn.State p} (h : ∀ a u R, F a u R = (throw .outOfTurn, x)) :
        ((unif Seed).bind fun a => (unif Seed).bind fun u => (unif (Seed → Seed32)).map (F a u)) = .pure (throw .outOfTurn, x) := by
      rw [show F = fun _ _ _ => (throw .outOfTurn, x) from funext fun a => funext fun u => funext (h a u)]
      simp only [PMF.map, Function.comp_def, PMF.bind_const]
    refine Eq.mp (congrArg (Coupled _ 1 0 · _) (none' fun a' u R => ?_).symm) (stay (g₁.trans (g₂.trans (g₃.trans g₄))))
    unfold Party.join
    rw [if_neg]; · rfl
    rintro ⟨V, mem, -, k, fit⟩
    rw [tg.2.1] at mem k
    refine q₃ ⟨V, fun h e => ?_, mem, _, hd, (own _ R).symm.trans k⟩
    obtain ⟨_, -, -, T⟩ := m.twin_of (hh h e)
    rcases sh with ⟨-, n⟩ | ⟨h', e', n⟩
    · cases n.symm.trans e
    cases e'.symm.trans e
    rw [n, e', tg.2.1] at fit
    obtain ⟨_, ⟨⟩, -, fit, -⟩ := fit
    exact T.names.2.2.symm.trans (fit.trans (record_congr rfl c))
  rw [if_neg (not_not.2 q₃)]
  refine (notes_links _).next fun d₅ g₅ k₅ => (notes_taskName task).next fun d₆ g₆ _ => ?_
  have g := g₁.trans (g₂.trans (g₃.trans (g₄.trans (g₅.trans g₆))))
  by_cases tw : d₆.twin = true
  · rw [rt_move]
    refine Coupled.of_forall _ fun y hy _ => .inl (.inl ?_)
    obtain ⟨o, -, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
    split at hy
    · rw [rt_note] at hy
      cases (PMF.mem_support_pure_iff _ _).1 hy; exact (grown_noted d₆ _ _).twin tw
    · cases (PMF.mem_support_pure_iff _ _).1 hy; exact tw
  have m₆ := m.grown g
  have filed := k₃ d₆.kept (fun e h => g₆.kept e (g₅.kept e (g₄.kept e h))) q₁.1
  obtain ⟨D, sl, hD, A⟩ := m₆.assigned cd r (Bool.eq_false_iff.2 tw) q₁.1 filed ha ht.symm q₂.1 q₂.2 q₃.1 q₃.2.1 q₃.2.2.1 (by rw [g.same]; exact q₃.2.2.2)
  have known (c') (q : c' ∈ c :: task.target.toList) : Known K (fun a => κ.kemKey (List.ofFn (v.kem a))) x.seeds.length c' := fun a ha i hi e =>
    ne ⟨a, ha, c', List.mem_filter.2 ⟨by subst ht; cases job <;> exact q,
      decide_eq_true ((List.mem_cons.1 q).elim (· ▸ q₁.1) fun q => q₂.1 c' (Option.mem_toList.1 q))⟩, i, hi, e⟩
  refine Eq.mp (congrArg (Coupled _ 1 0 · _) (congrArg _ (funext fun spare => congrArg _ (funext fun nonce => congrArg (PMF.map · _)
    (funext fun R => ?_))))) (join_goes sz r m₆ hj q₁.2 ht.symm q₂.2 q₂.1 q₃.1 hh ⟨e, he, ej, eu⟩ ⟨filed, k₅ d₆.kept g₆.kept⟩ hD A known)
  symm
  unfold Party.join
  dsimp only
  rw [if_pos]; · rfl
  obtain ⟨_, k₁, k₂⟩ := q₃.2.2.2
  cases hd.symm.trans k₁
  refine ⟨q₃.1, by rw [tg.2.1]; exact q₃.2.2.1, ?_, by rw [tg.2.1]; exact (own _ R).trans k₂, ?_⟩
  · rw [tg.2.1, A.me.1]; exact (A.who.honest A.me.2.1 hj).trans (r.sk j []).2.symm
  · rcases sh with ⟨n, n'⟩ | ⟨h, e', n⟩
    · rw [n, n']; rfl
    · obtain ⟨a₁, a₂, a₃⟩ := A.holds h e'
      rw [n, e', tg.2.1, tg.2.2]
      exact ⟨_, rfl, rfl, a₁.trans (record_congr rfl c), a₂.trans A.me.1.symm, a₃⟩
end Gyre.Party.Many
