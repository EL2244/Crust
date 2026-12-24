import Sylvanite.Proof.Math.Passwords.AccountTieRel
/-! The first steps of a call, on both sides. -/
namespace Sylvanite.Pw.Account
open Final Harden Web
open Sylvanite.Comp hiding pure

variable {K St SK τ α β γ : Type} {h : ∀ q : Call K St SK, τ → PMF (q.Ans × τ)} {shape : Bytes → Option Shape}
  {U : List Two} {z₀ z : Both K St} {c : Cfg} {refs : List Bytes} {w : Web K} {name : Bytes} {read : Ref → Option Bytes}
  {kept : Option Bytes} {j : Option ℕ}

/-- The game's state after a first step. -/
def Rear.opened (s : Rear K St) (y : Option (Harden.Job St)) (v : Sides × Bool) (V : List Two) (hu : Bool) : Rear K St :=
  { s with
    back := { s.back with unknown := V, shop.jobs := s.back.shop.jobs ++ [y], jobs := s.back.jobs ++ [v] }
    hushed := if hu then s.back.jobs.length :: s.hushed else s.hushed }

theorem Inv.opened (hz : Inv j U z₀ z) (y v hu) {V} (hV : V ⊆ U) :
    Inv j U z₀ ⟨z.d, (z.l.1, { z.l.2 with calls := z.l.2.calls + 1 }), z.s.opened y v V hu⟩ where
  desk := hz.desk
  global := { hz.global with
    calls := by simp [Rear.opened, ← hz.global.calls.1, ← hz.global.calls.2]
    hushed := fun n x => by
      have := hz.global.hushed n
      cases hu <;> simp [Rear.opened] at x ⊢
      · have := this x; omega
      · rcases x with x | x
        · omega
        · have := this x; omega
    got := fun p x => have := hz.global.got p x
      (List.getElem?_append_left (List.getElem?_eq_some_iff.1 this).1).trans this }
  unknown := hV
  table := hz.table
  stored := hz.stored
  grows := { hz.grows with
    jobs := hz.grows.jobs.trans (List.prefix_append ..)
    live := fun n e x hx => by
      have := hz.grows.live n e x hx
      exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 this).1).trans this
    hushed := fun n l x => hz.grows.hushed n l (by
      have := hz.grows.jobs.length_le
      cases hu <;> simp [Rear.opened] at x
      · exact x
      · exact x.resolve_left (by omega)) }

theorem opens_J (hz : Inv j U z₀ z) (hk : z₀.Kept z) {q : More} (e : q.Ans = Except Err Bytes)
    {X : Party K St SK γ} {P} (hX : Gives h X P) (m : γ → Bytes) (jb : γ → Harden.Job St) (v hu) {V} (hV : V ⊆ U)
    (hB : (fun o => ((e ▸ o.1 : Except Err Bytes), o.2)) <$> Rear.step shape false q z.s =
      (fun r => (r.map m, z.s.opened (r.toOption.map jb) v V hu)) <$> X.run) :
    J h shape false z (Web.plain X) (opens q e) (fun x y z' => P x ∧ y.1 = m x ∧ z₀.s.back.jobs.length ≤ y.2 ∧
      (Inv j U z₀ z' ∧ z₀.Kept z') ∧ z'.s.back.stored = z.s.back.stored ∧ z'.s.back.shop.jobs[y.2]? = some (some (jb x)) ∧
      z'.s.back.jobs[y.2]? = some v ∧ (y.2 ∈ z'.s.hushed → hu)) fun _ z => Inv j U z₀ z ∧ z₀.Kept z := by
  have r : Lay.on (SK := SK) shape false (opens q e) z = (fun r => ((((r.map m).mapError some).map (·, z.l.2.calls),
      z.l.1, { z.l.2 with calls := z.l.2.calls + 1 }), z.s.opened (r.toOption.map jb) v V hu)) <$> X.run := by
    have : Lay.on (SK := SK) shape false (opens q e) z = (fun o => ((((e ▸ o.1 : Except Err Bytes).mapError some).map
        (·, z.l.2.calls), z.l.1, { z.l.2 with calls := z.l.2.calls + 1 }), o.2)) <$> Rear.step shape false q z.s := by
      show Comp.bind (Rear.step shape false q z.s) _ = Comp.bind _ _
      congr 1; funext o
      have k (a : Except Err Bytes) (l : Desk × Table) : (((·, z.l.2.calls) <$> ExceptT.mk (pure (a.mapError some)) : Lay _).run l).sim
          (Rear.step (SK := SK) shape false) o.2 = pure (((a.mapError some).map (·, z.l.2.calls), l), o.2) := by cases a <;> rfl
      exact k _ _
    rw [this]
    have k := congrArg (Functor.map fun o : Except Err Bytes × Rear K St => (((o.1.mapError some).map (·, z.l.2.calls),
      z.l.1, { z.l.2 with calls := z.l.2.calls + 1 }), o.2)) hB
    simp only [Functor.map_map] at k
    exact k
  rw [J, Jg, r]
  refine Cp.same hX.run fun a x _ => ?_
  have g := hz.global.calls
  rcases a with _ | a
  · exact ⟨rfl, hz.opened _ _ _ hV, hk⟩
  · refine ⟨x a rfl, rfl, hz.grows.jobs.length_le.trans g.2.ge, ⟨hz.opened _ _ _ hV, hk⟩, rfl, ?_, ?_, fun y => ?_⟩
    · show (_ ++ _ : List _)[z.l.2.calls]? = _
      rw [g.1]; simp [Except.toOption]
    · show (_ ++ _ : List _)[z.l.2.calls]? = _
      rw [g.2]; simp
    · cases hu
      · exact absurd (hz.global.hushed _ y) (by rw [← g.2]; exact lt_irrefl _)
      · rfl

theorem luck_J (hz : Inv j U z₀ z) (hk : z₀.Kept z) : J h shape false z luckA luck
    (fun _ _ z' => (Inv j U z₀ z' ∧ z₀.Kept z') ∧ z'.s = z.s) fun _ z => Inv j U z₀ z ∧ z₀.Kept z := by
  have e : z.l.1.faults = z.d.faults := by rw [hz.desk]
  have k : Inv j U z₀ ⟨{ z.d with faults := z.d.faults.tail }, ({ z.l.1 with faults := z.l.1.faults.tail }, z.l.2), z.s⟩ :=
    { hz with desk := by have := hz.desk; unfold Both.desk at this ⊢; dsimp only; rw [e]; conv_lhs => rw [this] }
  refine Cp.pure fun _ => ?_
  dsimp only
  rw [e] at k ⊢
  cases z.d.faults.headD false
  exacts [⟨⟨k, hk⟩, rfl⟩, ⟨rfl, k, hk⟩]

theorem fresh_J (hs : Still h) {E} : J h shape false z (Web.plain (rand 32)) fresh (fun x y z' => x = y ∧ x.length = 32 ∧ z' = z) E :=
  fun t => by
  have l : ((Web.plain (rand 32) : Act K St SK _).run z.d).run h t = (bytes 32).map fun x => ((.ok x, z.d), t) := by
    show ((fun x => (Except.ok x, z.d)) <$> Comp.ask (R := Call.Ans) (.rand 32)).run h t = _
    rw [run_map, run_ask, hs.rand, PMF.map_comp]; rfl
  have r : (Lay.on (SK := SK) shape false fresh z).run h t = (bytes 32).map fun x => (((.ok x, z.l), z.s), t) := rfl
  rw [l, r]
  exact Lift.of_map _ _ _ fun x hx => .inr ⟨fun _ => ⟨rfl, mem_bytes.1 hx, rfl⟩, rfl⟩

/-- A coin of the layer alone. -/
theorem fresh_right {p : Act K St SK α} {k : Bytes → Lay β} {Φ} (y : ∀ x, x.length = 32 → Jg h shape false z p (k x) Φ) :
    Jg h shape false z p (fresh >>= k) Φ := fun t => by
  have r : (Lay.on (SK := SK) shape false (fresh >>= k) z).run h t =
      (bytes 32).bind fun x => (Lay.on (SK := SK) shape false (k x) z).run h t := rfl
  rw [r, ← PMF.bind_const (bytes 32) ((p.run z.d).run h t)]
  exact Lift.bind_same _ fun x hx => y x (mem_bytes.1 hx) t

theorem J.maps {p : Act K St SK α} {x : Lay β} {f : α → γ} {δ} {g : β → δ} {Q Q' E} (y : J h shape false z p x Q E)
    (q : ∀ a a' z, Q a a' z → Q' (f a) (g a') z) : J h shape false z (f <$> p) (x >>= fun a => Pure.pure (g a)) Q' E := by
  rw [map_eq_pure_bind]; exact y.bind fun _ _ _ _ e => .pure (q _ _ _ e)

theorem Built.at (hw : Built c refs w z₀.s) (hz : Inv j U z₀ z) :
    ({ c with decoy := z.s.back.decoy }.web z.s.back.shop.keys : Party K St SK _) = pure w := by
  rw [hz.grows.keys, hz.grows.decoy, hw.decoy]; exact hw.web
theorem Built.head {s : Rear K St} (hw : Built c refs w s) : refs.headD [] = w.key.1 := by rw [hw.refs]; rfl

theorem same_record {s s' : Rear K St} (e : s'.back.stored = s.back.stored) : s'.record = s.record := by
  funext x; simp only [Rear.record, e]

theorem mild_eq (hz : Inv j U z₀ z) (q) : Rear.step (SK := SK) shape false q z.s =
    let p := q.fix (z.s.back.stored.map (·.2)) z.s.back.unknown
    (fun o => (p.2 ▸ o.1, o.2)) <$> Rear.act shape false p.1 z.s := by
  simp only [Rear.step, mild, more, Rear.draw, hz.global.drawn.1, if_true, pure_bind]

theorem kept_J (hs : Still h) (hw : Built c refs w z₀.s) (hz : Inv none U z₀ z) (hk : z₀.Kept z) {g r pw old} {k k' : Bytes}
    (hr : read r = some pw) (l : k.length = 32) (l' : k'.length = 32) :
    J h shape false z (set shape w name pw (some k) old) (do
        luck
        let (m, j) ← opens (.call (.enrol c (name, len64 g) (pw, [1]) (k, k')))
        pure (Move.send m (.set j ⟨refs.headD [], c.stretch, r, k⟩ old.isSome)))
      (fun a a' z => Inv none U z₀ z ∧ z₀.Kept z ∧ Sent name read r .seen 0
        (fun j w => ∃ p k n f, j = .set p k old ∧ w = .set n f old.isSome ∧ f.pw = r) z₀ a a' z)
      fun _ z => Inv none U z₀ z ∧ z₀.Kept z := by
  rw [set, party_enrol, map_bind]
  refine (luck_J hz hk).bind fun _ _ z' _ ⟨⟨v, v'⟩, _⟩ => ?_
  refine (opens_J v v' (q := .call (.enrol c (name, len64 g) (pw, [1]) (k, k'))) rfl
    (Gives.enrol shape (hw.ok.1 ▸ hw.ok.2) hs name pw k) (·.1) (fun x => ⟨x.2.1, pw, .inl x.2.2⟩)
    (((name, len64 g), (pw, [1])), true) false v.unknown ?_).maps ?_
  · rw [mild_eq v]
    simp only [More.fix, fixKey, l, l', if_true, Rear.act, Back.step, ne_eq, not_true, if_false, Back.begin, Shop.step,
      Shop.begin, hw.at v, Back.pick, Bool.false_eq_true, check, decide_true, pure_bind, Functor.map_map,
      ← map_eq_pure_bind, ExceptT.run_map]
    congr 1; funext r; cases r <;> rfl
  · rintro x y z'' ⟨⟨y₁, y₂, y₃, y₄, y₅⟩, e, n, ⟨i, i'⟩, -, j₁, j₂, j₃⟩
    refine ⟨i, i', _, _, .set y.2 ⟨refs.headD [], c.stretch, r, k⟩ old.isSome, rfl, by rw [e], ?_, n, _, _, _, _, rfl, rfl, rfl⟩
    rw [y₅] at j₁ ⊢
    exact Waits.set (f := ⟨refs.headD [], c.stretch, r, k⟩) j₁ j₂ y₁ y₂ (fun u => nomatch j₃ u) l
      (y₃.trans hw.head.symm) (y₄.trans hw.ok.1) hr

theorem set_J (hs : Still h) (hw : Built c refs w z₀.s) (hz : Inv none U z₀ z) (hk : z₀.Kept z) {g r pw keep old}
    (hr : read r = some pw) (ho : old.isSome = keep.isSome) (hp : ∀ k ∈ keep, kept = some k ∧ k.length = 32) :
    J h shape false z (set shape w name pw keep old) (setL ⟨some name, read, kept⟩ c refs g r keep.isSome)
      (fun a a' z => Inv none U z₀ z ∧ z₀.Kept z ∧ Sent name read r .seen 0
        (fun j w => ∃ p k n f, j = .set p k old ∧ w = .set n f old.isSome ∧ f.pw = r) z₀ a a' z)
      fun _ z => Inv none U z₀ z ∧ z₀.Kept z := by
  obtain rfl : pw = (read r).getD [1] := by simp [hr]
  let pw := (read r).getD [1]
  let go (k k' : Bytes) : Lay Move := do
    luck
    let (m, j) ← opens (.call (.enrol c (name, len64 g) (pw, [1]) (k, k')))
    pure (Move.send m (.set j ⟨refs.headD [], c.stretch, r, k⟩ old.isSome))
  rcases keep with _ | k
  · have l : set (St := St) (SK := SK) shape w name pw none old = luckA >>= fun _ => Web.plain (rand 32) >>=
        fun k => set shape w name pw (some k) old := by
      have : enrol (St := St) (SK := SK) shape w name pw none = rand 32 >>= fun k => enrol shape w name pw (some k) := rfl
      simp only [set, this, party_rand, map_bind]
    have e : setL ⟨some name, read, kept⟩ c refs g r false = fresh >>= fun k' => luck >>= fun _ => fresh >>= fun k => go k k' := by
      simp only [setL, go, pw, two, Option.getD_some, show old.isSome = false from ho, Bool.false_eq_true, if_false, bind_assoc]
    rw [l, Option.isSome_none, e]
    refine fresh_right fun k' l' => (luck_J hz hk).bind fun _ _ z' _ ⟨⟨v, v'⟩, _⟩ => (fresh_J hs).bind ?_
    rintro _ _ _ _ ⟨rfl, n, rfl⟩
    exact kept_J hs hw v v' hr n l'
  · have e : setL ⟨some name, read, kept⟩ c refs g r true = fresh >>= fun k' => go k k' := by
      simp only [setL, go, pw, two, Option.getD_some, show old.isSome = true from ho, if_true, pure_bind, (hp k rfl).1]
    rw [Option.isSome_some, e]
    exact fresh_right fun k' l' => kept_J hs hw hz hk hr (hp k rfl).2 l'

theorem move_J {l : Shown} {n : Renewal} {hd r} (hw : Built c refs w z₀.s) (hz : Inv none U z₀ z) (hk : z₀.Kept z)
    (hr : read r = some n.pw) (e : n.handle = some hd) (g : Movable z.s name (z.l.2.due l.notes.base) n)
    (hp : n.account = name ∧ kept = some n.secret ∧ n.secret.length = 32) :
    J h shape false z (move shape w n hd) (moveL ⟨some name, read, kept⟩ l c refs r)
      (fun a a' z => Inv none U z₀ z ∧ z₀.Kept z ∧ Sent name read r .seen 0
        (fun j w => ∃ p k m f, j = .set p k (some n.old) ∧ w = .set m f true ∧ f.pw = r) z₀ a a' z)
      fun _ z => Inv none U z₀ z ∧ z₀.Kept z := by
  obtain ⟨i, _, a, b₁, b₂, b₃, b₄, b₅⟩ := g
  cases e.symm.trans b₁
  have cm : Calm (rekey (St := St) (SK := SK) shape w ⟨n.secret, n.account, hd, n.stale⟩) :=
    (Calm.enrolment ..).bind fun _ => (Calm.need ..).bind fun _ => (Calm.start ..).bind fun _ => .pure _
  have gv : Gives h (rekey (St := St) (SK := SK) shape w ⟨n.secret, n.account, hd, n.stale⟩) (Gives.Sets w n.account n.secret) :=
    (Gives.enrolment ..).bind fun _ k => (Gives.any _).bind fun _ _ => (Gives.start ..).bind fun _ y =>
      .pure (Gives.sets (hw.ok.1 ▸ hw.ok.2) b₂ k y)
  rw [move, cm.party, moveL]
  refine Jg.get ?_
  refine (opens_J hz hk (q := .move c (z.l.2.due l.notes.base)) rfl gv (·.1) (fun x => ⟨x.2.1, n.pw, .inl x.2.2⟩)
    (((name, a), (n.pw, [1])), true) false hz.unknown ?_).maps ?_
  · rw [mild_eq hz]
    simp only [More.fix, Rear.act, b₃, Option.elim, Back.step, b₅, Back.begin, Shop.step, Shop.begin, hw.at hz, b₄, need,
      pure_bind, Functor.map_map, ← map_eq_pure_bind, ExceptT.run_map]
    congr 1; funext r; cases r <;> rfl
  · rintro x y z'' ⟨⟨y₁, y₂, y₃, y₄, y₅⟩, e, m, ⟨i, i'⟩, -, j₁, j₂, j₃⟩
    dsimp only [hp.2.1, Option.getD_some]
    rw [y₅] at j₁ ⊢
    refine ⟨i, i', _, _, .set y.2 ⟨refs.headD [], c.stretch, r, n.secret⟩ true, rfl, by rw [e, hp.2.1]; rfl, ?_, m, _, _, _, _, rfl, rfl, rfl⟩
    exact Waits.set (f := ⟨refs.headD [], c.stretch, r, n.secret⟩) (old := some n.old) j₁ j₂ (y₁.trans hp.1) y₂
      (fun u => nomatch j₃ u) hp.2.2 (y₃.trans hw.head.symm) (y₄.trans hw.ok.1) hr

/-! ### Checks -/

theorem look {a} {k : Option Bytes → Act K St SK α} {x : Lay β} {Φ} (q : Jg h shape false z (match z.d.get with
    | .works => k (z.d.records a) | .fails => throw none | .odd => k ((z.d.records a).map fun _ => [])) x Φ) :
    Jg h shape false z (lookup a >>= k) x Φ := by
  obtain ⟨⟨_, _, _, g, _⟩, _, _⟩ := z
  cases g <;> exact q

/-- The post-condition of `test_J`. -/
abbrev Tested (U : List Two) (z₀ : Both K St) (name : Bytes) (read : Ref → Option Bytes) (r' : Ref) (door : Door) (u g : ℕ)
    (a : Next St) (a' : Move) (z : Both K St) : Prop :=
  Inv none U z₀ z ∧ z₀.Kept z ∧ Sent name read r' door u (fun j w => ∃ p x n k i ps mv, j = .check p x n mv ∧
    w = .check k i ps mv r' door u ∧ ∀ y ∈ i, z₀.l.2.cur g = some y ∧ z₀.d.records name ≠ none) z₀ a a' z

variable (hw : Built c refs w z₀.s) (hz : Inv none U z₀ z) (hk : z₀.Kept z) {r' : Ref} {door : Door} {pw : Bytes} {u g : ℕ}
include hw hz hk

/-- A check that opens call `q`, against the bytes `rc`. -/
theorem check_J {q : More} (e : q.Ans = Except Err Bytes) {rc} {i : Option ℕ} {new : Bool → Option Bytes} {passes mv v V} {hu : Bool}
    (hV : V ⊆ U) (hi : z.s.has i ∧ ∀ y ∈ i, z₀.l.2.cur g = some y ∧ z₀.d.records name ≠ none) (hc : i ≠ none → rc = z.s.record i) (hh : hu → door = .quiet)
    (hp : ∀ st, (∀ x ∈ rc, ∀ R, Record.read.all x = .ok R → st = decide (R.kref ≠ w.key.1 ∨ R.stretch ≠ w.stretch)) →
      door ≠ .quiet → passes = (new st).isSome) (hn : ∀ st, ∀ n ∈ new st, read r' = some n)
    (hm : ∀ st, ∀ y ∈ i, door ≠ .quiet → mv = true → ∀ n ∈ new st, st = true ∧ n = pw ∧ Sight z.s name y pw v)
    (hB : (fun o => ((e ▸ o.1 : Except Err Bytes), o.2)) <$> Rear.step (SK := SK) shape false q z.s =
      (fun r => (r.map (·.1), z.s.opened (r.toOption.map fun x => ⟨x.2.1, pw, .inr (rc, x.2.2)⟩) (v, false) V hu)) <$>
        (verify shape w name pw rc).run) :
    J h shape false z ((fun o => Next.send o.1 (.check o.2.1 (z.s.record i) (new o.2.2) mv)) <$> party (verify shape w name pw rc))
      (opens q e >>= fun x => pure (Move.send x.1 (.check x.2 i passes mv r' door u))) (Tested U z₀ name read r' door u g)
      fun _ z => Inv none U z₀ z ∧ z₀.Kept z := by
  rw [(Calm.verify ..).party]
  refine (opens_J hz hk e (Gives.verify shape (hw.ok.1 ▸ hw.ok.2) name pw rc) _ _ _ _ hV hB).maps ?_
  rintro x y z' ⟨⟨y₁, y₂, y₃⟩, e, l, ⟨v, v'⟩, st, j₁, j₂, j₃⟩
  refine ⟨v, v', _, _, .check y.2 i passes mv r' door u, rfl, by rw [e], ?_, l, _, _, _, _, _, _, _, rfl, rfl, hi.2⟩
  rw [← same_record st]
  exact .check j₁ j₂ y₁ y₂ (fun n x => st ▸ hi.1 n x) (same_record st ▸ hc) (fun x => hh (j₃ x)) (hp _ y₃) (hn _)
    fun y a b c n d => have ⟨p, q, t⟩ := hm _ y a b c n d; ⟨p, q, by unfold Sight at t ⊢; rwa [st]⟩

theorem unknown_J {n} (hu : (name, n) ∈ U ∧ ∀ u ∈ U, (u.1 = name) = (u.2 = n)) :
    J h shape false z ((fun o => Next.send o.1 (.check o.2.1 none none false)) <$> party (verify shape w name pw none))
      (opens (.call (.verify c (.inr (name, n)) (pw, []))) >>= fun x => pure (Move.send x.1 (.check x.2 none false false r' door u)))
      (Tested U z₀ name read r' door u g) fun _ z => Inv none U z₀ z ∧ z₀.Kept z := by
  refine check_J hw hz hk (i := none) (new := fun _ => none) (v := ((name, n), (pw, []))) (hu := false) rfl
    (List.cons_subset.2 ⟨hu.1, hz.unknown⟩) ⟨nofun, nofun⟩ (fun x => (x rfl).elim) nofun (fun _ _ _ => rfl) nofun nofun ?_
  have a : ∀ u ∈ z.s.back.unknown, (u.1 = name) = (u.2 = n) := fun u x => hu.2 u (hz.unknown x)
  have b : ¬ ∃ u ∈ z.s.back.unknown, (u.1 = name) ≠ (u.2 = n) := fun ⟨u, x, y⟩ => y (a u x)
  rw [mild_eq hz]
  simp only [More.fix, fixName, if_pos a, Rear.act, Back.step, b, if_false, Back.begin, Shop.step, Shop.begin, hw.at hz,
    Back.pick, Bool.false_eq_true, pure_bind, Functor.map_map, ← map_eq_pure_bind, ExceptT.run_map]
  congr 1; funext r; cases r <;> rfl

theorem stray_J (hs : Still h) {i x v R} (e : z.s.back.stored[i]? = some (x, v)) (hR : Record.read.all x = .ok R) :
    J h shape false z (party (lift (w.blank R.handle).bytes) >>= fun b =>
        (fun o => Next.send o.1 (.check o.2.1 none none false)) <$> party (verify shape w name pw (some b)))
      (opens (.stray c i (name, []) (pw, [])) >>= fun x => pure (Move.send x.1 (.check x.2 none false false r' door u)))
      (Tested U z₀ name read r' door u g) fun _ z => Inv none U z₀ z ∧ z₀.Kept z := by
  have k : (z.s.back.shop.keys.map (·.1))[c.key]? = some w.key.1 := by
    have := hw.at (St := St) (SK := SK) hz
    rw [List.getElem?_map]
    revert this
    simp only [Cfg.web, check]
    split
    · cases z.s.back.shop.keys[c.key]?
      · exact nofun
      · rintro ⟨⟩; rfl
    · exact nofun
  have s : strayed (z.s.back.shop.keys.map (·.1)) c x = (w.blank R.handle).bytes.toOption.getD [] := by
    simp only [strayed, hR, Except.toOption, Option.bind_some, k, Web.blank, hw.ok.1]
  have go := check_J (h := h) (shape := shape) (read := read) (name := name) (r' := r') (door := door) (pw := pw) (u := u) (g := g) hw hz hk
    (q := .stray c i (name, []) (pw, [])) (rc := some ((w.blank R.handle).bytes.toOption.getD []))
    (i := none) (new := fun _ => none) (passes := false) (mv := false) (v := ((name, []), (pw, []))) (hu := false) rfl
    hz.unknown ⟨nofun, nofun⟩ (fun x => (x rfl).elim) nofun (fun _ _ _ => rfl) nofun nofun (by
      rw [mild_eq hz]
      simp only [More.fix, Rear.act, e, Option.elim, s, Back.begin, Shop.step, Shop.begin, hw.at hz,
        Back.pick, Bool.false_eq_true, if_false, pure_bind, Functor.map_map, ← map_eq_pure_bind, ExceptT.run_map]
      congr 1; funext r; cases r <;> rfl)
  rcases g : (w.blank R.handle).bytes with err | b <;> rw [g] at go
  · obtain rfl : err = .malformed := by
      revert g; simp only [Record.bytes, put8]; split
      · exact nofun
      · rintro ⟨⟩; rfl
    refine Cp.left (fun t => ?_) go
    obtain ⟨y, hy⟩ := hs.block (frame "decoy handle" [w.decoy, name])
    rw [(Calm.verify ..).party]
    exact ((run_query ..).trans (by rw [hy, PMF.pure_bind]; rfl)).symm
  · exact go

theorem known_J {i x a e pw₂ passes mv} {new : Bool → Option Bytes} (he : z.s.back.stored[i]? = some (x, (name, a), e))
    (hg : z₀.l.2.cur g = some i ∧ z₀.d.records name ≠ none)
    (hr : door ≠ .quiet → (pw = e.1) = (pw₂ = e.2))
    (hp : ∀ st, (∀ R, Record.read.all x = .ok R → st = decide (R.kref ≠ w.key.1 ∨ R.stretch ≠ w.stretch)) →
      passes = (new st).isSome) (hn : ∀ st, ∀ n ∈ new st, read r' = some n) (hm : ∀ st, mv = true → ∀ n ∈ new st, st = true ∧ n = pw) :
    J h shape false z ((fun o => Next.send o.1 (.check o.2.1 (some x) (new o.2.2) mv)) <$> party (verify shape w name pw (some x)))
      ((if door = .quiet then opens (.quiet c i (pw, [])) else opens (.call (.verify c (.inl i) (pw, pw₂)))) >>=
        fun y => pure (Move.send y.1 (.check y.2 (some i) passes mv r' door u)))
      (Tested U z₀ name read r' door u g) fun _ z => Inv none U z₀ z ∧ z₀.Kept z := by
  have rc : z.s.record (some i) = some x := by simp [Rear.record, he]
  have has : z.s.has (some i) ∧ ∀ y ∈ some i, z₀.l.2.cur g = some y ∧ z₀.d.records name ≠ none :=
    ⟨by rintro _ ⟨⟩; exact (List.getElem?_eq_some_iff.1 he).1, by rintro _ ⟨⟩; exact hg⟩
  rw [← rc]
  split <;> rename_i q
  · refine check_J hw hz hk (v := ((name, a), (pw, []))) (hu := true) rfl hz.unknown has (fun _ => rfl) (fun _ => q)
      (fun _ _ n => (n q).elim) hn (fun _ _ _ n => (n q).elim) ?_
    rw [mild_eq hz, rc]
    simp only [More.fix, Rear.act, he, Option.elim, Back.begin, Shop.step, Shop.begin, hw.at hz,
      Back.pick, Bool.false_eq_true, if_false, pure_bind, Functor.map_map, ← map_eq_pure_bind, ExceptT.run_map]
    congr 1; funext r; cases r <;> rfl
  · refine check_J hw hz hk (v := ((name, a), (pw, pw₂))) (hu := false) rfl hz.unknown has (fun _ => rfl) nofun
      (fun st y _ => hp st (y x rc)) hn
      (by rintro st _ ⟨⟩ _ b n d; exact ⟨(hm st b n d).1, (hm st b n d).2, x, a, e, pw₂, he, rfl, hr q⟩) ?_
    have f : fixPw ((z.s.back.stored.map (·.2))[i]?.map (·.2)) (pw, pw₂) = (pw, pw₂) := by
      simp only [List.getElem?_map, he, Option.map_some, fixPw, Option.elim, if_pos (hr q)]
    rw [mild_eq hz, rc]
    simp only [More.fix, f, Rear.act, Back.step, he, ne_eq, hr q, not_true, Back.begin, Shop.step, Shop.begin, hw.at hz,
      Back.pick, Bool.false_eq_true, if_false, pure_bind, Functor.map_map, ← map_eq_pure_bind, ExceptT.run_map]
    congr 1; funext r; cases r <;> rfl

theorem test_J (hs : Still h) {l : Shown} {r pw'} {changes : Bool}
    (hr : read r = some pw) (hr' : read r' = some pw') (hc : changes = false → r' = r)
    (he : l.notes.record = none ↔ z.d.records name = none)
    (hu : z.d.records name = none → (name, len64 g) ∈ U ∧ ∀ u ∈ U, (u.1 = name) = (u.2 = len64 g))
    (hf : ∀ x ∈ z.d.records name, ∃ i a e f, z.l.2.cur g = some i ∧ z.s.back.stored[i]? = some (x, (name, a), (e, [1])) ∧
      z.l.2.stored[i]? = some f ∧ (door ≠ .quiet → (l.same r f.pw ↔ pw = e))) :
    J h shape false z (test shape w name pw (if changes then some pw' else none))
      (testL ⟨some name, read, kept⟩ l c refs g r r' door changes u)
      (fun a a' z => Inv none U z₀ z ∧ z₀.Kept z ∧ Sent name read r' door u
        (fun j w => ∃ p x n k i ps mv, j = .check p x n mv ∧ w = .check k i ps mv r' door u ∧
          ∀ y ∈ i, z₀.l.2.cur g = some y ∧ z₀.d.records name ≠ none) z₀ a a' z)
      fun _ z => Inv none U z₀ z ∧ z₀.Kept z := by
  classical
  have gt : z.l.1.get = z.d.get := by rw [hz.desk]
  unfold test testL
  refine Jg.get ?_
  dsimp only
  rw [hr, gt]
  dsimp only [two, Option.getD_some]
  refine look ?_
  have E : Inv none U z₀ z ∧ z₀.Kept z := ⟨hz, hk⟩
  by_cases f : z.d.get = .fails
  · rw [if_pos f, f]; exact J.throw E
  rw [if_neg f]
  rcases rc : z.d.records name with _ | x
  · rw [if_pos (he.2 rc)]
    have := unknown_J (h := h) (shape := shape) (read := read) (r' := r') (door := door) (pw := pw) (u := u) (g := g) hw hz hk (hu rc)
    cases g' : z.d.get
    exacts [this, absurd g' f, this]
  rw [if_neg (show ¬ l.notes.record = none from fun n => by rw [he.1 n] at rc; cases rc)]
  by_cases o : z.d.get = .odd
  · rw [if_pos o, o]; exact J.throw E
  rw [if_neg o, show z.d.get = .works by cases g' : z.d.get <;> simp_all]
  obtain ⟨i, a, e, fl, c₁, c₂, c₃, c₄⟩ := hf x rc
  obtain ⟨R, g₁, g₂, g₃⟩ : ∃ R, Record.read.all x = .ok R ∧ R.kref = fl.kref ∧ R.stretch = fl.stretch := by
    have := rel_get hz.global.stored i
    rw [c₂, c₃] at this
    cases this with | some v => exact v.2.2.1
  have k : ((w.key :: w.older).lookup R.kref).isSome = decide (fl.kref ∈ refs) := by
    rw [g₂, hw.refs]
    generalize w.key :: w.older = l
    induction l with
    | nil => rfl
    | cons x l ih =>
      obtain ⟨x, _⟩ := x
      rw [List.lookup_cons]
      by_cases q : fl.kref = x
      · simp [q]
      · simp [beq_eq_false_iff_ne.2 q, q, ih]
  rw [c₁]
  simp only [Option.getD_some, c₃, g₁, k, decide_eq_true_eq]
  by_cases q : fl.kref ∈ refs
  · rw [if_pos q, if_neg (not_not.2 q)]
    have := known_J (h := h) (shape := shape) (read := read) (r' := r') (door := door) (pw := pw) (u := u) (g := g) hw hz hk
      (new := fun st => (if changes then some pw' else none).or (if st then some pw else none))
      (passes := changes || fl.kref ≠ refs.headD [] || fl.stretch ≠ c.stretch) (mv := !changes) (pw₂ := if l.same r fl.pw then [1] else []) c₂
      ⟨hk.2.1 ▸ c₁, by rw [← hk.1, rc]; nofun⟩
      (fun n => by by_cases s : l.same r fl.pw <;> simp [s, ← c₄ n])
      (fun st y => by rw [y R g₁, g₂, g₃, hw.head, hw.ok.1]; cases changes <;> by_cases a : fl.kref = w.key.1 <;>
        by_cases b : fl.stretch = c.stretch <;> simp [a, b])
      (fun st n y => by
        cases changes
        · cases st <;> cases y; exact hc rfl ▸ hr
        · cases y; exact hr')
      (fun st b n y => by
        cases changes
        · cases st <;> cases y; exact ⟨rfl, rfl⟩
        · cases b)
    rw [show (if changes then some pw' else none).isNone = !changes by cases changes <;> rfl]
    by_cases d : door = .quiet
    · rw [if_pos d] at this ⊢; exact this
    · rw [if_neg d] at this ⊢; exact this
  · rw [if_neg q, if_pos q]
    exact stray_J hw hz hk hs c₂ g₁

end Sylvanite.Pw.Account
