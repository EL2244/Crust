import Refine.MoulinHelpedSealed.Keys.Proof.Plan
import Refine.MoulinHelpedSealed.Keys.Proof.Still
import Refine.MoulinHelpedSealed.Proof.TransferStep
/-! # One step of a machine keeps the mirror -/
noncomputable section
namespace Refine.MoulinHelpedSealed.Keys
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sealed.OnBytes (Bid Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinHelped.Sealed.OnBytes.Keys MoulinHelped.Sealed.OnBytes.Keys.Making
open MoulinHelped.Sealed.OnBytes.Keys.RealKem (Purse decaps encaps)
open MoulinHelped.Sessions (types Shares)
open Refine.Helped (Tables Rest upper slice Laid Formed part ShareIs)
open Moulin.Proof.Box (Ora)
open MoulinHelped.Sessions (Still)
variable {G : Setup} {α : Type}
namespace Machine
variable (M : Machine G) {At : Purse G → moulin_helped.sealed.KeyGen → Bool → Sealed.OnBytes.Keys.Seat G → Prop} {b : Purse G}
/-- The order that a command or a bid gives. -/
def ordered (d' : Desk G) (x : Command (types G Unit) ⊕ Bid) : Command (types G Unit) ⊕ Order G := x.map id (M.order d')
variable {M}
theorem Mirrors.update {d : Bench G} {d' : Desk G} (h : M.Mirrors b At d d') (p : ℕ) {s a} (u : Option.Rel (M.Seated b At) s a) (q) :
    Option.Rel (M.Seated b At) (update d.procs p s q) (update d'.procs p a q) := by
  by_cases e : q = p
  · subst e; simpa only [update_self] using u
  · simpa only [update_of_ne e] using h.procs q
theorem eval_give (g : (x : Wish G) → x.Ans) (d : Desk G) {p a} (h : d.procs p = some a) (x) : Hop.eval g (d.give M.i M.W p x) =
    match Hop.eval g (a.take M.i M.W d.armed x) with
    | none => ({}, d)
    | some (w, c, y) => ({ word := w, mark := if c.proc.depth = 0 then none else some (c.proc.t, c.proc.rid, a.proc.age), stored := y.map (·.1)
                           «name» := y.elim [] fun _ => List.ofFn c.proc.th },
        { d with named := d.named ++ (y.map (List.ofFn c.proc.th, ·)).toList
                 procs := update d.procs p (some { c with proc.age := if c.proc.depth = 0 then 0 else a.proc.age + 1 }) }) := by
  simp only [Desk.give, h, Hop.eval_bind]
  rcases Hop.eval g (a.take M.i M.W d.armed x) with _ | ⟨w, c, y⟩ <;> rfl
theorem step_mirrors (wp : WishPart) (hO : ∀ k, M.Opens At k) (hF : ∀ k, M.Feeds At k) {d : Bench G} {d' : Desk G} (kp : M.Keeps b) (one : Once b)
    (h : M.Mirrors b At d d') (x : Command (types G Unit) ⊕ Bid) (short : MoulinHelpedSealed.Short x) :
    let z := M.runs b (d'.step M.i M.W (M.ordered d' x))
    ∃ w, step M.T M.X M.pk M.i (M.seeds M.i) M.hedge d x = some w ∧ w.1 = z.1.1 ∧ M.Mirrors z.2 At w.2 z.1.2 := by
  rcases x with c | y
  · cases c with
    | sign r => exact ⟨_, rfl, rfl, congrArg (r :: ·) h.armed, h.shares, h.records, h.procs⟩
    | _ => exact ⟨_, rfl, rfl, h⟩
  cases y with
  | «open» p task period seed => exact hO _ b d d' p task period seed short rfl kp h
  | copy p p' =>
    refine ⟨_, rfl, rfl, ?_⟩
    show M.Mirrors b At (if _ then _ else _) (if _ then _ else _)
    have := h.procs p'
    by_cases c : d.procs p' = none
    · rw [c] at this
      rw [if_pos c, if_pos (by generalize d'.procs p' = o at this; cases this; rfl)]
      exact ⟨h.armed, h.shares, h.records, h.update p' (h.procs p)⟩
    · rw [if_neg c, if_neg fun e => by rw [e] at this; generalize d.procs p' = o at this c; cases this; exact c rfl]
      exact h
  | feed p y =>
    have u := h.procs p
    have e : M.runs b (d'.step M.i M.W (M.ordered d' (.inr (.feed p y)))) =
        let x := Hop.eval (M.asks b) ((d'.procs p).elim (pure (.layer .pass)) fun a => a.reads M.i M.W y); let z := Hop.eval (M.asks b) (d'.give M.i M.W p x)
        (({ z.1 with word := printed M.i (formOf M.W) (z.2.face p y) z.1.word },
          if (d'.procs p).any (·.falls M.i M.W x z.1.word) then z.2.erase p else z.2), b) := by
      show M.runs b (d'.step M.i M.W (.inr (.feed p y))) = _
      rw [(wp G M b).1 _ _ (hush_feed ..).both.1 (hush_feed ..).both.2]
      simp only [Desk.step, Hop.eval_bind]; rfl
    rw [e]
    rcases hs : d.procs p with _ | s <;> rcases ha : d'.procs p with _ | a <;> rw [hs, ha] at u <;> cases u
    · refine ⟨({}, d), by simp only [step, hs]; rfl, ?_⟩
      simp only [Desk.give, ha]
      exact ⟨rfl, h⟩
    rename_i u
    have A := hF _ b d p s a y short kp one hs rfl u
    simp only [step, hs, Option.elim_some, eval_give _ d' ha, ← h.armed, Option.any_some]
    unfold takes at A
    rcases ht : Hop.eval (M.asks b) (a.take M.i M.W d.armed (Hop.eval (M.asks b) (a.reads M.i M.W y))) with _ | ⟨w, c, r⟩ <;> rw [ht] at A
    · obtain ⟨s', e', v, nf⟩ := A
      refine ⟨_, e', rfl, ?_⟩
      have this : M.Mirrors b At { d with procs := update d.procs p (some s') } d' := ⟨h.armed, h.shares, h.records, fun q => by
        have := h.update p (s := some s') (.some v) q
        rwa [← ha, update_eq_self] at this⟩
      dsimp only; split_ifs with c
      · have dead : a.proc.live = false := by by_contra l; exact nf (by simpa using l) c
        have e : d'.erase p = d' := by
          unfold Desk.erase; rw [ha]
          have : ({ a with proc.live := false } : Sealed.OnBytes.Keys.Seat G) = a := by
            obtain ⟨⟨⟩, _, _, _⟩ := a; cases dead; rfl
          rw [Option.map_some, this, ← ha, update_eq_self]
        rwa [e]
      · exact this
    · obtain ⟨s', new, e', v, f⟩ := A
      refine ⟨_, e', by simp only [Desk.face, update_self]; rfl, ?_⟩
      have sh := List.rel_append h.shares (show List.Forall₂ (M.Holds b) new (r.map (List.ofFn c.proc.th, ·)).toList by cases r <;> exact f)
      have up := h.update p (s := some s') (.some v)
      dsimp only
      cases u : a.falls M.i M.W (Hop.eval (M.asks b) (a.reads M.i M.W y)) w <;> rw [u] at up
      · rw [if_neg nofun]
        exact ⟨rfl, sh, rfl, by simpa only [Bool.not_false, Bool.and_true] using up⟩
      · rw [if_pos rfl]
        refine ⟨rfl, sh, rfl, ?_⟩
        simp only [Desk.erase, update_self, update_idem, Option.map_some]
        simpa only [Bool.not_true, Bool.and_false] using up
end Machine

theorem still_lifted {p : Sealed.OnBytes.Octets G α} (h : Still p) : Still (Making.lifted p) := h.via fun _ => ⟨fun _ => trivial⟩
theorem still_oracle (T : Site) (pk cx) (z : Oracle G) : Still (T.oracle pk cx z) := by
  rcases z with z | x
  · exact still_lifted (MoulinHelpedSealed.still_oracle _ z)
  have other : Still ((T.input pk cx x).elim (.ask (.inr x) .ret) fun f =>
      Making.lifted ((fun y => x.cut (Sealed.OnBytes.bytesOf f y)) <$> Sealed.OnBytes.fn f) : Making.Octets G x.Ans) := by
    cases T.input pk cx x
    exacts [⟨fun _ => trivial⟩, still_lifted ((still_fn _).map _)]
  cases x with
  | wide => exact still_lifted (.each fun _ => still_fn _)
  | _ => exact other
theorem still_real (i : Party G) (spare hedge) (x : Wish G) : Still (Wish.real i spare hedge x) := by
  have a (x : Point G) : Still (point x) := ⟨fun _ => trivial⟩
  have m (x : More G) : Still (more x) := ⟨fun _ => trivial⟩
  have k (x : Sealed.OnBytes.Keys.Kem G) : Still (kem x) := ⟨fun _ => trivial⟩
  have key (j h) : Still (Sealed.OnBytes.Keys.keyOf i spare j h) := by
    cases h
    exacts [.ret _, (k _).bind fun _ => (m _).bind fun _ => (k _).bind fun _ => (m _).bind fun _ => .ret _]
  have sec (s) : Still (secretOf i hedge s) := (a _).bind fun _ => a _
  cases x with
  | old κ x => exact (Calm.still_mapM (fun j => (key j (κ j)).map _) _).bind fun _ => (MoulinHelpedSealed.still_real _ _ _ x).via fun _ => ⟨fun _ => trivial⟩
  | cts => exact a _
  | send => exact (sec _).bind fun _ => (m _).bind fun _ => k _
  | flow => exact (key ..).bind fun _ => (a _).bind fun _ => (a _).bind fun _ => (a _).bind fun _ => .ret _
  | wide => exact (sec _).bind fun _ => (a _).bind fun _ => (m _).bind fun _ => (m _).map _
theorem still_serve {Z : Type} {W : Z → Type} {Z' : Type} {W' : Z' → Type} {σ : Type} {p : Prog Z W α} {r : (z : Z) → σ → Prog Z' W' (W z × σ)} (h : Still p)
    (h' : ∀ z s, Still (r z s)) (s) : Still (p.serve r s) := by
  induction p generalizing s with
  | ret a => exact .ret _
  | draw q k ih => exact h.1.elim
  | ask z k ih => exact Still.bind (p := r z s) (h' z s) fun v => ih v.1 ⟨h.1 v.1⟩ v.2
theorem still_use (K : MoulinHelped.Kem) (i : Party G) (x b) : Still (Purse.use K i x b) := by
  rcases x with z | _ | _
  exacts [⟨fun _ => trivial⟩, .ret _, .ret _]
theorem still_order (T : Site) (pk : Party G → Bytes) (cx l b) : Still (T.order pk cx l b) := by
  cases b with
  | «open» p task period seed =>
    have key (k) : Still (Sealed.OnBytes.keyHash (G := G) k) := Still.bind (p := (.ask (.inl (.a _)) .ret : Sealed.OnBytes.Octets G Mat)) ⟨fun _ => trivial⟩ fun _ =>
      (still_fn _).bind fun _ => (still_fn _).map _
    rw [Site.order]
    repeat' first | exact .ret _ | exact (key _).map _ | split
  | _ => exact .ret _
end Refine.MoulinHelpedSealed.Keys
