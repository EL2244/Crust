import Refine.MoulinSealedBound.Chosen.Proof.Plan
import Refine.MoulinSealedBound.Chosen.Proof.Still
import Refine.MoulinSealedBound.Proof.TransferStep
/-! # One step of a machine keeps the mirror -/
noncomputable section
namespace Refine.MoulinSealedBound.Chosen
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinMajority.Sealed.OnBytes.Chosen MoulinMajority.Sealed.OnBytes.Chosen.Making
open MoulinMajority.Sealed.OnBytes.Chosen.RealKem (Purse decaps encaps)
open MoulinMajority.Sessions (types Shares)
open Refine.Moulin (Tables Rest upper slice Laid Formed part ShareIs)
open Moulin.Proof.Box (Ora)
open MoulinMajority.Sessions (Still)
variable {G : Setup} {α : Type}
namespace Machine
variable (M : Machine G) {At : Purse G → sealed.party.KeyGen → Bool → Sealed.OnBytes.Chosen.Seat G → Prop} {b : Purse G}
/-- The order that a command or a bid gives. -/
def ordered (l : Making.Kept) (x : Command (types G Unit) ⊕ Bid) : Command (types G Unit) ⊕ Order G := x.map id (M.order l)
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
                           «name» := y.elim [] fun _ => List.ofFn c.proc.th, cohort := y.elim [] fun _ => c.proc.parts.getD 3 [] },
        { d with named := d.named ++ (y.map (List.ofFn c.proc.th, ·)).toList
                 procs := update d.procs p (some { c with proc.age := if c.proc.depth = 0 then 0 else a.proc.age + 1 }) }) := by
  simp only [Desk.give, h, Hop.eval_bind]
  rcases Hop.eval g (a.take M.i M.W d.armed x) with _ | ⟨w, c, y⟩ <;> rfl
theorem step_mirrors (wp : WishPart) (hO : ∀ k, M.Opens At k) (hF : ∀ k, M.Feeds At k) {d : Bench G} {d' : Desk G} (kp : M.Keeps b) (one : Once b)
    (h : M.Mirrors b At d d') (x : Command (types G Unit) ⊕ Bid) (short : Brief x) :
    let z := M.runs b (d'.step M.i M.W (M.ordered (M.kept d) x))
    ∃ w, step M.T M.X M.pk M.i (M.seeds M.i) M.hedge d x = some w ∧ w.1 = z.1.1 ∧ M.Mirrors z.2 At w.2 z.1.2 ∧ M.kept w.2 = (M.kept d).after w.1 := by
  have same : M.kept d = (M.kept d).after ({} : Said G) := (List.append_nil _).symm
  rcases x with c | y
  · cases c with
    | sign r => exact ⟨_, rfl, rfl, ⟨congrArg (r :: ·) h.armed, h.shares, h.records, h.procs⟩, same⟩
    | _ => exact ⟨_, rfl, rfl, h, same⟩
  cases y with
  | «open» p task period seed y =>
    obtain ⟨w, e₁, e₂, m, e₃, e₄⟩ := hO _ b d d' p task period seed y short.1 short.2 rfl kp h
    exact ⟨w, e₁, e₂, m, by rw [kept, e₃, Kept.after, e₄]; exact (List.append_nil _).symm⟩
  | copy p p' =>
    refine ⟨_, rfl, rfl, ?_, by dsimp only; split <;> exact same⟩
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
    have e : M.runs b (d'.step M.i M.W (M.ordered (M.kept d) (.inr (.feed p y)))) =
        let z := Hop.eval (M.asks b) (d'.give M.i M.W p (Hop.eval (M.asks b) ((d'.procs p).elim (pure (.layer .pass)) fun a => a.reads M.i M.W y)))
        (({ z.1 with word := printed M.i (formOf M.W) (z.2.face p y) z.1.word }, z.2), b) := by
      show M.runs b (d'.step M.i M.W (.inr (.feed p y))) = _
      rw [(wp G M b).1 _ _ (hush_feed ..).both.1 (hush_feed ..).both.2]
      simp only [Desk.step, Hop.eval_bind]; rfl
    rw [e]
    rcases hs : d.procs p with _ | s <;> rcases ha : d'.procs p with _ | a <;> rw [hs, ha] at u <;> cases u
    · refine ⟨({}, d), by simp only [step, hs]; rfl, ?_⟩
      simp only [Desk.give, ha]
      exact ⟨rfl, h, same⟩
    rename_i u
    have A := hF _ b d p s a y short kp one hs rfl u
    simp only [step, hs, Option.elim_some, eval_give _ d' ha, ← h.armed]
    unfold takes at A
    rcases ht : Hop.eval (M.asks b) (a.take M.i M.W d.armed (Hop.eval (M.asks b) (a.reads M.i M.W y))) with _ | ⟨w, c, r⟩ <;> rw [ht] at A
    · exact ⟨_, A, rfl, h, same⟩
    · obtain ⟨s', new, e', v, f, cs⟩ := A
      refine ⟨_, e', ?_, ⟨rfl, List.rel_append h.shares (by cases r <;> exact f), rfl, h.update p (.some v)⟩, ?_⟩
      · simp only [Desk.face, update_self]; rfl
      rw [kept, List.map_append]
      refine congrArg (_ ++ ·) ?_
      cases r with
      | none => cases f; rfl
      | some r =>
        cases f with
        | cons u w => cases w; simp only [List.map_cons, List.map_nil, cs _ (List.mem_singleton_self _), ← u.named, ← u.key]; rfl
end Machine

theorem still_lifted {p : Sealed.OnBytes.Octets G α} (h : Still p) : Still (Making.lifted p) := h.via fun _ => ⟨fun _ => trivial⟩
theorem still_oracle (T : Site) (pk) (z : Oracle G) : Still (T.oracle pk z) := by
  rcases z with z | x
  · exact still_lifted (MoulinSealedBound.still_oracle _ z)
  have other : Still ((T.input pk x).elim (.ask (.inr x) .ret) fun f =>
      Making.lifted ((fun y => x.cut (Sealed.OnBytes.bytesOf f y)) <$> Sealed.OnBytes.fn f) : Making.Octets G x.Ans) := by
    cases T.input pk x
    exacts [⟨fun _ => trivial⟩, still_lifted ((still_fn _).map _)]
  cases x with
  | wide => exact still_lifted (.each fun _ => still_fn _)
  | pad =>
    rw [Site.oracle, Site.value]; split_ifs
    exacts [still_lifted ((still_fn _).bind fun _ => (still_fn _).bind fun _ => .ret _), ⟨fun _ => trivial⟩]
  | _ => exact other
theorem still_real (i : Party G) (spare hedge) (x : Wish G) : Still (Wish.real i spare hedge x) := by
  have a (x : Point G) : Still (point x) := ⟨fun _ => trivial⟩
  have m (x : More G) : Still (more x) := ⟨fun _ => trivial⟩
  have k (x : Sealed.OnBytes.Chosen.Kem G) : Still (kem x) := ⟨fun _ => trivial⟩
  have key (j h) : Still (Sealed.OnBytes.Chosen.keyOf i spare j h) := by
    cases h
    · exact .ret _
    rw [Sealed.OnBytes.Chosen.keyOf]; split
    exacts [(m _).bind fun _ => (k _).bind fun _ => (m _).bind fun _ => .ret _, (k _).bind fun _ => (m _).bind fun _ => (k _).bind fun _ => (m _).bind fun _ => .ret _]
  have sec (s) : Still (secretOf i hedge s) := (a _).bind fun _ => a _
  cases x with
  | old κ x => exact (Calm.still_mapM (fun j => (key j (κ j)).map _) _).bind fun _ => (MoulinSealedBound.still_real _ _ _ x).via fun _ => ⟨fun _ => trivial⟩
  | cts => exact a _
  | send => exact (sec _).bind fun _ => (m _).bind fun _ => by split; exacts [.ret _, k _]
  | cohort => exact m _
  | flow => exact (key ..).bind fun _ => (a _).bind fun _ => (a _).bind fun _ => (m _).bind fun _ => .ret _
  | wide => exact (sec _).bind fun _ => (a _).bind fun _ => (m _).bind fun _ => (m _).map _
theorem still_serve {Z : Type} {W : Z → Type} {Z' : Type} {W' : Z' → Type} {σ : Type} {p : Prog Z W α} {r : (z : Z) → σ → Prog Z' W' (W z × σ)} (h : Still p)
    (h' : ∀ z s, Still (r z s)) (s) : Still (p.serve r s) := by
  induction p generalizing s with
  | ret a => exact .ret _
  | draw q k ih => exact h.1.elim
  | ask z k ih => exact Still.bind (p := r z s) (h' z s) fun v => ih v.1 ⟨h.1 v.1⟩ v.2
theorem still_use (K : MoulinMajority.Kem) (i : Party G) (x b) : Still (Purse.use K i x b) := by
  rcases x with z | _ | _
  exacts [⟨fun _ => trivial⟩, .ret _, .ret _]
theorem still_order (T : Site) (pk : Party G → Bytes) (K i l b) : Still (T.order pk K i l b) := by
  cases b with
  | «open» p task period seed y =>
    have key (k) : Still (Sealed.OnBytes.keyHash (G := G) k) := Still.bind (p := (.ask (.inl (.a _)) .ret : Sealed.OnBytes.Octets G Mat)) ⟨fun _ => trivial⟩ fun _ =>
      (still_fn _).bind fun _ => (still_fn _).map _
    rw [Site.order]
    repeat' first | exact .ret _ | exact (key _).map _ | split
  | _ => exact .ret _
end Refine.MoulinSealedBound.Chosen
