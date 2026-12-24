import Graupel.Moves.Proof.MirrorLock
/-! # Across resharing: what steps outside the signing of the key share -/
noncomputable section
namespace Graupel.Reshare.Moves.Mirror
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Falls
open Graupel.Reshare.Moves.Wide (Memory Grows)
variable {E : Evaluator} {L : Line} {kem : Kem} {α β : Type}

/-! ## What a step leaves of the stores -/
namespace Scene
variable {G : World E L kem} (X : Scene G)
theorem key_rest (x v) : (∀ j ≠ X.i, (X.key x v).2.origin j = v.origin j ∧ (X.key x v).2.ring j = v.ring j) ∧
    ((∀ r me k d c, x ≠ .link r me k d c) → (X.key x v).2.link = v.link) := by
  have e := (X.needs_log (store G.F X.i.2 x (v.ring X.i)) v).2
  have o := congrArg (·.origin) e; have r := congrArg (·.ring) e; have l := congrArg (·.link) e
  refine ⟨fun j n => ?_, fun n => ?_⟩
  · cases x
    case link => simp only [key, Vault.after]; split <;> exact ⟨congrFun o j, (update_of_ne n ..).trans (congrFun r j)⟩
    case keep => exact ⟨update_of_ne n .., (update_of_ne n ..).trans (congrFun r j)⟩
    all_goals exact ⟨congrFun o j, (update_of_ne n ..).trans (congrFun r j)⟩
  · cases x
    case link => exact (n _ _ _ _ _ rfl).elim
    all_goals exact l
theorem key_ring (x v) : (X.key x v).2.ring X.i = (go X.need (store G.F X.i.2 x (v.ring X.i)) v).1.2 := by
  cases x
  case link => simp only [key, Vault.after]; split <;> exact update_self ..
  all_goals exact update_self ..
theorem key_held {x} (n : ∀ r d h s k, x ≠ .keep r d h s k) (v) : ((X.key x v).2.ring X.i).held = (v.ring X.i).held := by
  rw [key_ring]
  cases x
  case keep => exact (n _ _ _ _ _ rfl).elim
  case link r _ k _ _ => simp only [store]; cases (v.ring X.i).sent r k <;> simp only [Option.elim, go_bind, go_pure]
  case send => simp only [store, go_bind, go_pure]
  all_goals simp only [store, go_map]
/-- The other machines keep their stores, and nobody is corrupted. -/
theorem go_rest (p : Reshare.Steps E L kem.CT α) (s : Lane E L kem) : (go X.ask p s).2.2.1.fallen = s.2.1.fallen ∧
    ∀ j ≠ X.i, (go X.ask p s).2.2.1.origin j = s.2.1.origin j ∧ (go X.ask p s).2.2.1.ring j = s.2.1.ring j := by
  have one (x) (s : Lane E L kem) : (X.ask x s).2.2.1.fallen = s.2.1.fallen ∧
      ∀ j ≠ X.i, (X.ask x s).2.2.1.origin j = s.2.1.origin j ∧ (X.ask x s).2.2.1.ring j = s.2.1.ring j := by
    cases x with
    | key y =>
      rw [ask_key]; split_ifs
      · obtain ⟨-, a, b, -, c⟩ := ahead_log s.2.1 X.mark y
        exact ⟨(X.key_log ..).2.1.trans c, fun j n => a ▸ b ▸ (X.key_rest ..).1 j n⟩
      · exact ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩
    | _ => exact ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  induction p generalizing s with
  | ret a => exact ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  | draw p k ih => exact ih ..
  | ask x k ih =>
    obtain ⟨a, b⟩ := one x s; obtain ⟨c, d⟩ := ih (X.ask x s).1 (X.ask x s).2
    exact ⟨c.trans a, fun j n => ⟨(d j n).1.trans (b j n).1, (d j n).2.trans (b j n).2⟩⟩
/-- Code that keeps no share leaves the stored keys. -/
theorem go_held {p : Reshare.Steps E L kem.CT α} (e : Every (fun x => ∀ r d h s k, x ≠ .key (.keep r d h s k)) p) (s : Lane E L kem) :
    (go X.ask p s).2.2.1.origin X.i = s.2.1.origin X.i ∧ ((go X.ask p s).2.2.1.ring X.i).held = (s.2.1.ring X.i).held :=
  go_keeps (h := X.ask) (I := fun u => u.2.1.origin X.i = s.2.1.origin X.i ∧ (u.2.1.ring X.i).held = (s.2.1.ring X.i).held) (fun x u q a => by
    cases x with
    | key y =>
      rw [ask_key]; split_ifs
      · obtain ⟨-, c, d, -⟩ := ahead_log u.2.1 X.mark y
        have n (r e h s k) : y ≠ .keep r e h s k := fun z => q r e h s k (z ▸ rfl)
        exact ⟨(congrFun (key_origin n) _).trans (d ▸ a.1), (X.key_held n _).trans (c ▸ a.2)⟩
      · exact a
    | _ => exact a) e s ⟨rfl, rfl⟩
/-- Code that forms no pair key leaves the names of the keys of runs. -/
theorem go_link {p : Reshare.Steps E L kem.CT α} (e : Every (fun x => ∀ r me k d c, x ≠ .key (.link r me k d c)) p) (s : Lane E L kem) :
    (go X.ask p s).2.2.1.link = s.2.1.link :=
  go_keeps (h := X.ask) (I := fun u => u.2.1.link = s.2.1.link) (fun x u q a => by
    cases x with
    | key y =>
      rw [ask_key]; split_ifs
      exacts [((X.key_rest ..).2 fun r me k d c z => q r me k d c (z ▸ rfl)).trans ((ahead_log ..).2.2.2.1.trans a), a]
    | _ => exact a) e s rfl
theorem chore_log (p : Chores E L kem.CT α) (t) : t.1.log ⊆ (go (G.chore X.i X.ek X.mark) p t).2.1.log := by
  have ask (v : Vault L kem) (k x s) : (go G.reply (v.ask relayed k x) s).1.2 = v.note (.asked k x) := by unfold Vault.ask; rw [go_map]
  have read {γ} (v : Vault L kem) (u k x) (f : _ → Lower E L kem γ) (g s) : v.log ⊆ (go G.reply (v.read relayed X.i u k x f g) s).1.2.log := by
    unfold Vault.read; split
    · split_ifs <;> simp only [go_map, Prod.map, ask, id] <;> simp [Vault.note]
    · simp only [go_map, Prod.map, ask, id]; exact List.subset_cons_self ..
  have needs {γ} (p : Prog (Need L kem.CT) Need.Ans γ) (t) : t.1.log ⊆ (go X.need' p t).2.1.log := by
    induction p generalizing t with
    | ret a => exact List.Subset.refl _
    | draw p k ih => exact ih ..
    | ask x k ih =>
      refine List.Subset.trans ?_ (ih ..)
      cases x; exacts [read .., List.subset_cons_self .., List.Subset.refl _]
  induction p generalizing t with
  | ret a => exact List.Subset.refl _
  | draw p k ih => exact ih ..
  | ask x k ih =>
    refine List.Subset.trans ?_ (ih ..)
    rcases x with (z | y | y) | y | ⟨j, y⟩ | _
    · simp only [World.chore, doing, go_map]; exact List.Subset.refl _
    · exact List.Subset.refl _
    · have : doing G.F X.i X.ek X.mark (.own (.key y)) t.1 = stores G.F relayed (.key X.i X.ek y) (ahead t.1 X.mark y) := by cases y <;> rfl
      simp only [World.chore, this]; rw [go_key]
      exact List.Subset.trans ((ahead_log t.1 X.mark y).1 ▸ needs _ (ahead t.1 X.mark y, t.2)) (after_log ..).1.subset
    · simp only [World.chore, doing, go_map]; exact List.Subset.refl _
    · simp only [World.chore, doing]; split
      exacts [List.subset_cons_self .., List.Subset.refl _, by rewrite [go_bind, go_map]; exact List.Subset.refl _]
    · exact read (t.1.join ..) ..
end Scene

/-! ## Marks and stages -/
theorem after_runs (f : Marks L) (c : Core E L) (r) (y : Output ⊕ Reply kem.CT) {d} (h : (f.runs d).isSome) : (f.after c r y).runs d = f.runs d := by
  unfold Marks.after; split <;> try rfl
  all_goals
    rename_i rid _; by_cases e : d = rid
    · subst e; obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 h; simp [Marks.of, e]
    · exact update_of_ne e ..
theorem after_holds (f : Marks L) (c : Core E L) (r) (y : Output ⊕ Reply kem.CT) {j} (h : j ≠ c.seat) : (f.after c r y).holds j = f.holds j := by
  unfold Marks.after; split <;> first | rfl | exact update_of_ne h ..
theorem fillStage_congr {a a' : Digest → Option Bool} {u u' : Digest → Party → Point} {x : Stage L}
    (h : ∀ d ∈ named x, later x = some d.1 → a' d.1 = a d.1 ∧ u' d.1 d.2.party = u d.1 d.2.party) :
    World.fillStage a' u' x = World.fillStage a u x := by
  cases x <;> simp only [World.fillStage] <;> rw [(h _ rfl rfl).1, (h _ rfl rfl).2]
theorem fillStage_named (a u) (x : Stage L) : named (World.fillStage a u x) = named x ∧ later (World.fillStage a u x) = later x := by
  cases x <;> exact ⟨rfl, rfl⟩
theorem fits_named {y : Option (Trail L)} {x : Stage L} (h : Fits y x) {d me} (e : named x = some (d, me)) :
    ∃ u ∈ y, d ∈ u.rid ∧ u.o.me = me := by
  cases x <;> cases e
  exacts [let ⟨_, _, q⟩ := h; ⟨_, q, rfl, rfl⟩, let ⟨_, _, _, q⟩ := h; ⟨_, q, rfl, rfl⟩, let ⟨_, _, _, q⟩ := h; ⟨_, q, rfl, rfl⟩,
    let ⟨_, _, _, q⟩ := h; ⟨_, q, rfl, rfl⟩]
theorem seat_party (q : Request L) (k : Number) : (q.seat k).2 = k.party := rfl

namespace World
variable {G : World E L kem} {Γ : Ghost L} {s : Left G.F} {t : G.Right} {i : Seat L} {run : ℕ} {x : Input' L kem} {z : Seed}
variable (G Γ s t i run x z) in
/-- The data of the step, and the state on the left at its start. -/
def scene (wait : Label L kem.CT → Digest → Number → Number → Prop := fun _ _ _ _ => False) : Scene G :=
  let s' := (G.after s i run x z).2
  ⟨Covered s'.g.log, s'.l, s'.g.trace, attempts s'.g.log, wait, i, (rolled s.g.log s.g.roll x).1, s.g.marks.holds i⟩
variable (s x) in
def lane : Lane E L kem := ({ s.g.trace with
  hashed := (told x).toList.map (fun r => .inr (roster (rolled s.g.log s.g.roll x).1 r)) ++ s.g.trace.hashed }, s.v, s.l)
variable (s t i x) in
/-- The cores with the names of the committees. -/
abbrev coreL : Core E L := knowing G.F (rolled s.g.log s.g.roll x).1 (s.g.core i)
variable (s t i x) in
abbrev coreR : Core E L := knowing G.F (rolled s.g.log s.g.roll x).1 (t.h.core i)
variable (G s i run x z) in
/-- The step on the left. -/
abbrev walk := go (G.scene s i run x z).ask (fed z ((coreL s i x).step run x)) (lane s x)
variable (G s t i run x z) in
abbrev work := go (G.chore i (rolled s.g.log s.g.roll x).1 (s.g.marks.holds i)) (slim G.F (coreR s t i x) s.g.marks t.h.notes run x z)
  (t.h.vault, t.m, t.b)
variable (S : G.Starts Γ s t i run x z)
include S
theorem Starts.after : G.after s i run x z = let y := G.walk s i run x z
    (y.1.1, s.stepped i run x z y.1.1 y.1.2 y.2.1 y.2.2.1 y.2.2.2) := by
  simp only [World.after, go_serve, S.rel.alike.keys.2.1]; rfl
theorem Starts.beyond : G.beyond t i run x z = let y := G.work s t i run x z
    (y.1.1, t.stepped i run x z y.1.1 y.1.2.1 y.1.2.2 y.2.1 y.2.2.1 y.2.2.2) := by
  simp only [World.beyond, S.rel.alike.log, S.rel.alike.roll, S.rel.alike.marks]
theorem Starts.set (wait) : (G.scene s i run x z wait).Set := ⟨S.tools, S.rel.alike.keys.2.1 ▸ S.calm.1, S.calm.2⟩
theorem Starts.top (wait) : (G.scene s i run x z wait).Top (G.walk s i run x z).2 := by
  simp only [Scene.Top, scene, S.after]; exact ⟨List.Subset.refl _, List.suffix_rfl, List.Subset.refl _⟩
omit S in
theorem walk_up : s.g.trace.hashed ⊆ (G.walk s i run x z).2.1.hashed ∧ s.g.trace.strings ⊆ (G.walk s i run x z).2.1.strings ∧
    s.l ⊆ (G.walk s i run x z).2.2.2 :=
  let ⟨a, b, c⟩ := (G.scene s i run x z).go_up _ (lane s x); ⟨List.Subset.trans (List.subset_append_right ..) a, b.subset, c⟩
theorem Starts.lock : (G.scene s i run x z).Lock (lane s x) (t.h.vault, t.m, t.b) := by
  obtain ⟨a, -, c⟩ := walk_up (G := G) (s := s) (i := i) (run := run) (x := x) (z := z)
  have a' : s.g.trace.hashed ⊆ (G.after s i run x z).2.g.trace.hashed := by rw [S.after]; exact a
  exact ⟨fun e u => (S.sane.events e).2 u, S.rel.same, S.tie (by rw [S.after]; exact c) a', S.low a', S.rel.tidy, S.rel.calm,
    fun u => S.honest ((S.sane.fallen i).1 u)⟩
theorem Starts.seatL : (s.g.core i).seat = i := (S.sane.seat i).1
theorem Starts.stage : (s.g.core i).runs run = fillStage s.g.marks.runs t.b.s.sum ((t.h.core i).runs run) := by
  rw [S.core, ← S.rel.alike.marks]; rfl
theorem Starts.heldL : (s.g.core i).held =
    if s.g.marks.holds i then (t.h.core i).held.map fun p => G.fill (t.who i p) p else (t.h.core i).held := by
  rw [S.core, ← S.rel.alike.marks]; rfl
/-- The trails and the stages of all other runs stay. -/
theorem Starts.others {h X} (core : (G.walk s i run x z).1.2 = { coreL s i x with held := h, runs := update (s.g.core i).runs run X }) {j n}
    (e : (j, n) ≠ (i, run)) : G.trails Γ s i run x z j n = Γ j n ∧ ((G.after s i run x z).2.g.core j).runs n = (s.g.core j).runs n := by
  by_cases a : j = i
  · subst a
    have b : n ≠ run := fun b => e (b ▸ rfl)
    refine ⟨by simp only [trails, Ghost.after, update_self, update_of_ne b], ?_⟩
    simp only [S.after, Left.stepped, update_self, core, update_of_ne b]
  · exact ⟨by simp only [trails, Ghost.after, update_of_ne a], by simp only [S.after, Left.stepped, update_of_ne a]⟩
/-- The relation after a step that begins no batch of the key and changes none. -/
theorem Starts.finish {c' w m b h h' X X'} (right : G.work s t i run x z = (((G.walk s i run x z).1.1, c', t.h.notes), w, m, b))
    (lock : (G.scene s i run x z).Lock (G.walk s i run x z).2 (w, m, b))
    (core : (G.walk s i run x z).1.2 = { coreL s i x with held := h, runs := update (s.g.core i).runs run X })
    (core' : c' = { coreR s t i x with held := h', runs := update (t.h.core i).runs run X' })
    (stage : X = fillStage (G.after s i run x z).2.g.marks.runs b.s.sum X')
    (held : h = if (G.after s i run x z).2.g.marks.holds i then h'.map fun p => G.fill ⟨i, p.secrets.handle, b.s.share i⟩ p else h')
    (g : Grows t.m m) (slot : m.slot = t.m.slot) (bound : m.bound = t.m.bound) (tries : m.tries = t.m.tries) (next : m.next = t.m.next)
    (marked : ∀ c, (m.book c).marked = (t.m.book c).marked)
    (share : ∀ j, j ≠ i ∨ j.1 = 0 → b.s.share j = t.b.s.share j)
    (sum : ∀ d k, b.s.sum d k = t.b.s.sum d k ∨ k = i.2 ∧ ∃ o, 128 ≤ o.me.val ∧ (s.g.core i).runs run = .joined o d)
    (keys : s.g.marks.holds i → (G.walk s i run x z).2.2.1.origin i = s.v.origin i ∧ ((G.walk s i run x z).2.2.1.ring i).held = (s.v.ring i).held)
    (link : (G.after s i run x z).2.g.marks.holds i → ∀ p ∈ h', G.Link ⟨i, p.secrets.handle, b.s.share i⟩ (G.after s i run x z).2.g.log
      (G.after s i run x z).2.g.trace.hashed m p (t.h.notes.fixed i))
    (deals : G.Deals (G.trails Γ s i run x z) (G.after s i run x z).2 (G.beyond t i run x z).2) : G.Ends Γ s t i run x z := by
  have hold := lock.hold
  have log : t.h.vault.log ⊆ (G.work s t i run x z).2.1.log := (G.scene s i run x z).chore_log _ (t.h.vault, t.m, t.b)
  obtain ⟨r1, r2⟩ := (G.scene s i run x z).go_rest (fed z ((coreL s i x).step run x)) (lane s x)
  have holds (j) (n : j ≠ i) := after_holds s.g.marks (s.g.core i) run (G.walk s i run x z).1.1 (j := j) (S.seatL.symm ▸ n)
  have keep (j n) (e : (j, n) ≠ (i, run)) (o : ¬ s.g.log.Corrupt j) : fillStage (G.after s i run x z).2.g.marks.runs b.s.sum ((t.h.core j).runs n) =
      (s.g.core j).runs n := by
    have f : (s.g.core j).runs n = fillStage s.g.marks.runs t.b.s.sum ((t.h.core j).runs n) := by rw [S.rel.core j o, ← S.rel.alike.marks]; rfl
    rw [f]
    refine fillStage_congr fun ⟨d, me⟩ u v => ⟨?_, (sum d _).resolve_right fun ⟨a, y, a', c⟩ => e ?_⟩
    · rw [S.after]; exact after_runs _ _ _ _ (S.sane.added j n d (by rw [f, (fillStage_named ..).2]; exact v))
    · obtain ⟨p, p1, p2, p3⟩ := fits_named (S.sane.stage j n) (by rw [f, (fillStage_named ..).1]; exact u)
      obtain ⟨q, q1, q2, q3⟩ := fits_named (S.sane.stage i run) (d := d) (me := y.me) (by rw [c]; rfl)
      have big : 128 ≤ me.val := by
        have := S.sane.stage j n; rw [f] at this
        cases k : (t.h.core j).runs n <;> rw [k] at this u v <;> cases v <;> cases u <;> exact this.1
      have : me.party = y.me.party := a.trans (by rw [(S.sane.began i run q q1).1, q3]; rfl)
      have : p.o.me = q.o.me := by
        rw [p3, q3]; have := congrArg Fin.val this; have := me.2; have := y.me.2
        exact Fin.ext (by simp only [Number.party, Fin.val_ofNat] at *; omega)
      exact let ⟨e1, e2⟩ := (S.sane.one j n i run d p p1 q q1 p2 q2).2 this; e1 ▸ e2 ▸ rfl
  rw [right] at log
  refine ⟨by rw [S.beyond, S.after, right], ?_⟩
  simp only [scene] at hold
  rw [S.beyond, right] at deals ⊢
  rw [S.after] at hold link deals keep stage held ⊢
  refine ⟨S.alike fun j => share _ (.inr rfl), fun j n => ?_, hold.same, hold.tie, hold.low, hold.tidy, hold.calm, S.under marked,
    S.signs g slot bound tries next walk_up.1 walk_up.2.1 log r1 (fun j u => ?_) holds (core' ▸ link), deals⟩
  · have n' : ¬ s.g.log.Corrupt j := mt (corrupt_step ..).2 n
    have mk : t.h.marks.after (t.h.core i) run (G.walk s i run x z).1.1 = s.g.marks.after (s.g.core i) run (G.walk s i run x z).1.1 := by
      rw [S.core, fillStage_marks, S.rel.alike.marks]
    have c := S.rel.core j n'
    simp only [Left.stepped, Right.stepped, Right.core, Right.who, mk] at stage held keep ⊢
    by_cases e : j = i
    · subst e
      have runs : update (s.g.core j).runs run X = fun r => fillStage (s.g.marks.after (s.g.core j) run (G.walk s j run x z).1.1).runs b.s.sum
          (update (t.h.core j).runs run X' r) := funext fun r => by
        by_cases e : r = run
        · rw [e, update_self, update_self, stage]
        · rw [update_of_ne e, update_of_ne e, keep j r (fun q => e (Prod.mk.inj q).2) n']
      simp only [update_self, core, core', ← runs]
      simp only [Core.mk.injEq]
      exact ⟨congrArg (·.seat) c, congrArg (·.table) c, rfl, held, trivial⟩
    · simp only [update_of_ne e, holds j e, share j (.inl e), funext fun r => keep j r (fun q => e (Prod.mk.inj q).1) n']
      rw [c, ← S.rel.alike.marks]; rfl
  · by_cases e : j = i
    exacts [e ▸ keys (e ▸ u), ⟨(r2 j e).1, congrArg _ (r2 j e).2⟩]
/-- The record of runs after a step. Each entry is an old one, or the step of i in its run gives the reason for it. -/
theorem Starts.deals {h X} {t' : G.Right}
    (core : (G.walk s i run x z).1.2 = { coreL s i x with held := h, runs := update (s.g.core i).runs run X })
    (idle : (s.g.core i).runs run = .idle → X = .idle ∨ x.isLeft)
    (joined : ∀ o d, X = .joined o d → (s.g.core i).runs run = X ∨ ∃ o a n, (s.g.core i).runs run = .greeted o a n)
    (up : ∀ d, ∀ y ∈ t.b.r.runs d, ∃ y' ∈ t'.b.r.runs d, y.added ⊆ y'.added)
    (runs : ∀ d, ∀ y' ∈ t'.b.r.runs d, let u := G.trails Γ s i run x z i run
      ((∃ y ∈ t.b.r.runs d, y.q = y'.q) ∨ (G.after s i run x z).2.g.marks.runs d = some true ∧ ∃ a ∈ u, d ∈ a.rid ∧ a.o.q = y'.q) ∧
      (∀ j, (y'.dealt j).isSome → (∃ y ∈ t.b.r.runs d, (y.dealt j).isSome) ∨ X = .idle ∧ ∃ a ∈ u, a.o.me = oldNo j ∧ d ∈ a.rid) ∧
      (∀ j ∈ y'.added, (∃ y ∈ t.b.r.runs d, j ∈ y.added) ∨ (∀ o e, X ≠ .joined o e) ∧ ∃ a ∈ u, a.o.me = newNo j ∧ d ∈ a.rid) ∧
      ∀ v ∈ y'.weights, (∃ y ∈ t.b.r.runs d, v ∈ y.weights ∧ y.q = y'.q) ∨ ∃ c, .inr (.view d c) ∈ s.g.trace.hashed ∧ v = G.D.weights d c ∧
        ∀ k : Party, k.val < L.n y'.q.new → ¬ s.g.log.Corrupt (y'.q.new, k) → ∃ j n, ∃ a ∈ G.trails Γ s i run x z j n,
          a.o.me = newNo k ∧ d ∈ a.rid ∧ G.F.hash (.inr (.view d c)) ∈ a.view)
    (all : ∀ d, (G.after s i run x z).2.g.marks.runs d = some true → s.g.marks.runs d = some true ∨ (t'.b.r.runs d).isSome)
    (lists : ∃ K : List Digest, K.Nodup ∧ K.length = t'.b.r.lists ∧ ∀ rid ∈ K, ∃ y ∈ t'.b.r.runs rid, y.weights.isSome)
    (held : (∀ j ≠ i, t'.b.r.held j = t.b.r.held j ∧ t'.m.held j = t.m.held j) ∧ t'.b.r.held i = (G.after s i run x z).2.g.marks.holds i ∧
      t'.m.held i = if (G.after s i run x z).2.g.marks.holds i then h.map (·.secrets.handle) else none)
    (adds : ∀ a ∈ G.trails Γ s i run x z i run, ∀ d ∈ a.rid, a.view.isSome ∨ (later X).isSome →
      (∃ a' ∈ Γ i run, d ∈ a'.rid ∧ a'.o = a.o ∧ (a'.view.isSome ∨ (later ((s.g.core i).runs run)).isSome)) ∨
      (G.after s i run x z).2.g.marks.runs d = some false ∨ ∃ y ∈ t'.b.r.runs d, a.o.me.party ∈ y.added)
    (weighed : ∀ o d view p v, X = .weighed o d view p v → (s.g.core i).runs run = X ∨
      ∃ c, .inr (.view d c) ∈ (G.walk s i run x z).2.1.hashed ∧ view = G.F.hash (.inr (.view d c)) ∧ v = G.D.weights d c) :
    G.Deals (G.trails Γ s i run x z) (G.after s i run x z).2 t' := by
  have D := S.rel.deals
  have now : ((G.after s i run x z).2.g.core i).runs run = X := by rw [S.after]; simp only [Left.stepped, update_self, core]
  have mark {d a} (e : s.g.marks.runs d = some a) : (G.after s i run x z).2.g.marks.runs d = some a := by
    rw [S.after]; exact (after_runs _ _ _ _ (Option.isSome_of_mem e)).trans e
  have hashed : s.g.trace.hashed ⊆ (G.after s i run x z).2.g.trace.hashed := by rw [S.after]; exact walk_up.1
  have grow {j n u} (e : u ∈ Γ j n) := S.grows j n u e
  have bad (j) : (G.after s i run x z).2.g.log.Corrupt j ↔ s.g.log.Corrupt j := corrupt_step ..
  have cases (j n) : (j = i ∧ n = run) ∨ (j, n) ≠ (i, run) := (Classical.em _).imp_left Prod.mk.inj
  have old {d p} (e : s.g.marks.runs d = some false ∨ ∃ y ∈ t.b.r.runs d, p ∈ y.added) :
      (G.after s i run x z).2.g.marks.runs d = some false ∨ ∃ y ∈ t'.b.r.runs d, p ∈ y.added :=
    e.imp mark fun ⟨y, a, c⟩ => let ⟨y', a', c'⟩ := up d y a; ⟨y', a', c' c⟩
  refine ⟨fun d y' e => ?_, fun d e => ?_, lists, fun j => ?_, fun j => ?_, fun d y' e j q => ?_, fun d y' e j q => ?_,
    fun j n u e d q p => ?_, fun d y' e v q => ?_, fun j n o d view p v e => ?_⟩
  · rcases (runs d y' e).1 with ⟨y, a, c⟩ | ⟨a, u, c⟩
    · obtain ⟨a1, j, n, u, a2, a3, a4⟩ := D.runs d y a
      obtain ⟨u', b1, b2, -, -, b3, -⟩ := grow a2
      exact ⟨mark a1, j, n, u', b1, b3 d a3, b2 ▸ a4.trans c⟩
    · exact ⟨a, i, run, u, c⟩
  · refine (all d e).elim (fun a => ?_) id
    obtain ⟨y, a⟩ := Option.isSome_iff_exists.1 (D.all d a)
    obtain ⟨y', c, -⟩ := up d y a; exact Option.isSome_of_mem c
  · by_cases e : j = i
    exacts [e ▸ held.2.1, (held.1 j e).1.trans ((D.held j).trans (by rw [S.after]; exact (after_holds _ _ _ _ (S.seatL.symm ▸ e)).symm))]
  · by_cases e : j = i
    · subst e; rw [held.2.2, S.after]; simp only [Left.stepped, update_self, core]
    · rw [(held.1 j e).2, D.name j, S.after]
      simp only [Left.stepped, update_of_ne e, after_holds _ _ _ _ (show j ≠ (s.g.core i).seat from S.seatL.symm ▸ e)]
  · rcases (runs d y' e).2.1 j q with ⟨y, a, c⟩ | ⟨a, u, c⟩
    · obtain ⟨k, n, u, a1, a2, a3, a4⟩ := D.dealt d y a j c
      obtain ⟨u', b1, b2, -, -, b3, -⟩ := grow a1
      refine ⟨k, n, u', b1, b2 ▸ a2, b3 d a3, ?_⟩
      rcases cases k n with ⟨rfl, rfl⟩ | f
      exacts [now.trans ((idle a4).resolve_right fun l => S.steps.2.2 l _ (S.sane.began _ _ u a1).2.2.2.2.2), (S.others core f).2.trans a4]
    · exact ⟨i, run, u, c.1, c.2.1, c.2.2, now.trans a⟩
  · rcases (runs d y' e).2.2.1 j q with ⟨y, a, c⟩ | ⟨a, u, c⟩
    · obtain ⟨k, n, u, a1, a2, a3, a4⟩ := D.added d y a j c
      obtain ⟨u', b1, b2, -, -, b3, -⟩ := grow a1
      refine ⟨k, n, u', b1, b2 ▸ a2, b3 d a3, fun o f g => ?_⟩
      rcases cases k n with ⟨rfl, rfl⟩ | r
      · rcases joined o f (now.symm.trans g) with r | ⟨_, _, _, r⟩
        · exact a4 o f (r.trans (now.symm.trans g))
        · have := S.sane.stage k n; rw [r] at this; cases (Option.mem_def.1 a1).symm.trans this; cases a3
      · exact a4 o f ((S.others core r).2.symm.trans g)
    · exact ⟨i, run, u, c.1, c.2.1, c.2.2, now ▸ a⟩
  · rcases cases j n with ⟨rfl, rfl⟩ | f
    · rcases adds u e d q (now ▸ p) with ⟨a, a1, a2, a3, a4⟩ | a
      exacts [a3 ▸ old (D.adds _ _ a a1 d a2 a4), a]
    · exact old (D.adds j n u ((S.others core f).1 ▸ e) d q ((S.others core f).2 ▸ p))
  · rcases (runs d y' e).2.2.2 v q with ⟨y, a, c, f⟩ | ⟨c, a1, a2, a3⟩
    · obtain ⟨w, a1, a2, a3⟩ := D.weights d y a v c
      refine ⟨w, hashed a1, a2, fun k r r' => ?_⟩
      obtain ⟨j, n, u, b1, b2, b3, b4⟩ := a3 k (f ▸ r) (f ▸ mt (bad _).2 r')
      obtain ⟨u', c1, c2, -, -, c3, c4⟩ := grow b1
      exact ⟨j, n, u', c1, c2 ▸ b2, c3 d b3, c4 _ b4⟩
    · exact ⟨c, hashed a1, a2, fun k r r' => a3 k r (mt (bad _).2 r')⟩
  · have back (a : (s.g.core j).runs n = .weighed o d view p v) := (D.weighed j n o d view p v a).imp fun _ c => And.intro (hashed c.1) c.2
    rcases cases j n with ⟨rfl, rfl⟩ | f
    · rcases weighed o d view p v (now.symm.trans e) with a | a
      exacts [back (a.trans (now.symm.trans e)), by rw [S.after]; exact a]
    · exact back ((S.others core f).2.symm.trans e)
end World

/-! ## Streams -/
namespace Scene
variable {G : World E L kem} {X : Scene G} {s : Lane E L kem} {v' : Vault L kem} {m : Memory E L} {b : Base L}
theorem Lock.wait {wait : Label L kem.CT → Digest → Number → Number → Prop} (h : X.Lock s (v', m, b)) (u : ∀ g d lo hi, X.wait g d lo hi → wait g d lo hi) :
    ({ X with wait := wait } : Scene G).Lock s (v', m, b) :=
  ⟨h.logs, { h.hold with tie := { h.hold.tie with
    point := fun g k d lo hi p e => (h.hold.tie.point g k d lo hi p e).imp_right (.imp_left (.imp_left (u _ _ _ _))) } }⟩
theorem key_point (r me k rid pad) (u : Vault L kem) : X.key (.point r me k rid pad) u =
    X.need (.prf (.made r k) ((u.ring X.i).made r k) (.point rid (min me k) (max me k) pad)) u := by
  have e := (X.need_log (.prf (.made r k) ((u.ring X.i).made r k) (.point rid (min me k) (max me k) pad)) u).2
  refine Prod.ext rfl (Eq.trans ?_ e.symm)
  show ({ (X.need _ u).2 with ring := update (X.need _ u).2.ring X.i (u.ring X.i) } : Vault L kem) = _
  rw [e]; simp only [update_eq_self]
/-- The stream of a pair in a run that moves a sharing of the key. Under a hidden key front only notes it, and the party reads
the table of streams. Under a known key both sides read the same value. -/
theorem Lock.known (c : X.Set) (h : X.Lock s (v', m, b)) (r me k rid pad)
    (inner : (s.2.1.inner rid).getD (X.mark ∧ me.val < 128) = true)
    (wait : ∀ g ∈ s.2.1.link X.i r k, X.wait g rid (min me k) (max me k)) (top : X.Top (X.ask (.key (.point r me k rid pad)) s).2) :
    let y := X.ask (.key (.point r me k rid pad)) s
    ∃ w γ a, G.chore X.i X.ek X.mark (.known r me k rid pad) (v', m, b) = (a, w, m, { b with gate := γ }) ∧
      X.Lock y.2 (w, m, { b with gate := γ }) ∧ y.2.2.1.inner rid = some true ∧
      if ∃ g ∈ s.2.1.link X.i r k, s.2.1.Hidden g then a = none ∧ y.1 = G.D.tab (.deal (.inl (rid, (min me k).party, (max me k).party)))
      else a = some y.1 := by
  have e := top.key c
  have logs := h.logs_key (.point r me k rid pad)
  have H := h.ahead (.point r me k rid pad)
  intro y
  have mark : (Mirror.ahead s.2.1 X.mark (.point r me k rid pad)).inner rid = some true := by
    simp only [Mirror.ahead, Vault.join, update_self, inner]
  have lnk : (Mirror.ahead s.2.1 X.mark (.point r me k rid pad)).link = s.2.1.link := rfl
  have hid : (Mirror.ahead s.2.1 X.mark (.point r me k rid pad)).Hidden = s.2.1.Hidden := rfl
  have right : G.chore X.i X.ek X.mark (.known r me k rid pad) (v', m, b) = let u := Mirror.ahead v' X.mark (.point r me k rid pad)
      let a := go G.reply (u.read relayed X.i (.made r k) ((u.ring X.i).made r k) (.point rid (min me k) (max me k) pad)
        (fun _ => pure none) some) (m, b)
      (a.1.1, a.1.2, a.2) := rfl
  simp only [y, right]
  rw [e] at top ⊢
  generalize Mirror.ahead s.2.1 X.mark (.point r me k rid pad) = u at *
  generalize Mirror.ahead v' X.mark (.point r me k rid pad) = u' at *
  simp only [key_point] at top logs ⊢
  have top' e q := top.2.2 (logs e q)
  have keep := congrArg (·.inner rid) (X.need_log (.prf (.made r k) ((u.ring X.i).made r k) (.point rid (min me k) (max me k) pad)) u).2
  rw [← lnk] at wait
  rw [← lnk, ← hid]
  simp only [H.same.ring, need, supply, Vault.read, H.same.label, H.same.hidden] at top' logs keep ⊢
  have l : u.label X.i (.made r k) = u.link X.i r k := rfl
  rw [l] at top' logs keep ⊢
  cases q : u.link X.i r k with
  | none =>
    simp only [q] at top' logs keep ⊢
    obtain ⟨a1, γ, a2, a3⟩ := H.ask c (fun y q => top' y (by simp only [Vault.ask, eval_map, Prod.map, id]; exact List.mem_cons_of_mem _ q))
      ((u.ring X.i).made r k) (.point rid (min me k) (max me k) pad)
    simp only [eval_map, go_map, a1, a2, Prod.map, id] at logs ⊢
    exact ⟨_, γ, _, rfl, ⟨logs, a3⟩, mark, by simp⟩
  | some g =>
    simp only [q] at top' logs keep ⊢
    by_cases o : u.Hidden g
    · simp only [if_pos o, eval_map, go_map, go_pure] at logs ⊢
      refine ⟨_, b.gate, _, rfl, ⟨logs, H.note _ fun _ _ _ a => ?_⟩, mark, ?_⟩
      · cases a; exact .inr ⟨_, _, _, _, rfl, wait g q, o⟩
      · rw [if_pos ⟨g, rfl, o⟩]
        refine ⟨rfl, ?_⟩
        have : u.Inner (some rid) := fun _ a => by cases a; exact mark
        cases g <;> simp only [tabled, means, secret, if_pos this] <;> rfl
    · have n := H.note (.used g ((u.ring X.i).made r k) (.point rid (min me k) (max me k) pad) false) nofun
      simp only [if_neg o] at top' logs ⊢
      obtain ⟨a1, γ, a2, a3⟩ := n.ask c (fun y q => top' y (by simp only [Vault.ask, eval_map, Prod.map, id]; exact List.mem_cons_of_mem _ q))
        ((u.ring X.i).made r k) (.point rid (min me k) (max me k) pad)
      simp only [eval_map, go_map, a1, a2, Prod.map, id] at logs ⊢
      exact ⟨_, γ, _, rfl, ⟨logs, a3⟩, mark, by rw [if_neg fun ⟨_, a, c⟩ => o (by cases a; exact c)]⟩
end Scene
end Graupel.Reshare.Moves.Mirror
