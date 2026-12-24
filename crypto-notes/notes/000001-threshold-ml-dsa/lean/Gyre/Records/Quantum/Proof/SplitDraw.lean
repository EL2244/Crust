import Gyre.Records.Quantum.Proof.SplitShape
import Gyre.Records.Quantum.Proof.Count
import Gyre.Records.Proof.ServiceBase
/-! # The real parties with open sources of nonces and keys -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Function Prog Finset
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β X : Type} {Y : X → Type}

theorem service_through {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (z : Seeds p.N π) (f : (x : Q) → Prog Q' R' (R x)) (x bk) :
    (service (Q := Q) (R := R) p.C True True z x bk).via f = service p.C True True z x bk := by
  unfold service
  cases x <;> simp only [serveWith, via_ite, via_pure, via_map, Gyre.Records.via_closed]
  · congr 1
    cases List.find? .. <;> simp only [via_pure, via_map, Gyre.Records.via_closed]
  · congr 2
    cases uniformKey .. <;> rfl
theorem service_closed {Q : Type} {R : Q → Type} (z : Seeds p.N π) (x : Service p.N π) (b) :
    service (Q := Q) (R := R) p.C True True z x b = closed (service (Q := Empty) (R := Nil) p.C True True z x b) :=
  (service_through z _ x b).symm
/-- The encapsulations of a dealer, from its coins and its links. -/
def mended (x : Proc p π) (M : Hellos p π) (o : Party p → Sigs p π) (coins : Party p → Key) (l : Party p) (v : Option (π.kem.CT × Key)) :
    Option (π.kem.CT × Key) := match M l, o l x.party with
  | some m, some _ => some (π.wrap m.2 (coins l)) | some _, none => v | none, _ => none
/-- The dealing after its checks, in the order of `Typed.deal`. -/
def dealRest (enc : Use × Digest → Bytes) (x : Proc p π) (M : Hellos p π) (o : Party p → Sigs p π) (sid : Digest)
    (links : Party p → Option (π.kem.CT × Key)) (k : Pair p) : Code p π (Sent p π × Proc p π) := do
  let j := x.party; let c := x.duty.who; let r := x.duty.rows M
  let κ ← each p.N fun l => if (M l).isSome then ask (.kappa (k.1 l) sid (x.num j) (x.num l)) else pure 0
  let s ← each p.N fun l => if (M l).isSome then spread r <$> ask (.stream (k.1 l) sid (x.num j) (x.num l)) else pure 0
  let q : Rows p (Poly p) := fun t => through c.com (listed M) j (s · t)
  let w ← each p.N fun l => (((M l).filter fun _ => l ≠ j).bind fun _ => mended x M o k.2 l (links l)).elim (pure none) fun e =>
    (fun m => some (⟨e.1, m, κ l, if l ∈ seeded c.com (listed M) j then [] else flat r fun t => c.com.at (q t) l - s l t⟩ : Parcel π)) <$>
      masked (o l j).isSome e sid (x.num j) (x.num l) (κ l) (k.1 l)
  let d ← (roll c.com (listed M)).mapM fun l => hash (.parcel (w l))
  let h : Head p := ⟨d, values c.com (listed M) j (header r q (← gamma sid (x.num j) d)).sigma⟩
  let σ ← signOn enc j .header (.head sid (x.num j) (h.lines c.com))
  pure ({ head := some (h, w), sigs := fun _ => σ }, { x with
    batch := some ⟨sid, M, {y | (o y.1 y.2).isSome}⟩, out := k.1, coins := k.2, own := some (h, w), mine := fun t => c.com.at (q t) j })
variable (z : Seeds p.N π) (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
theorem deal_same (σ : Drawn p π) (x M a o) : (deal enc σ x M a o).Same (checkList enc σ x M a o >>= fun r => r.elim (pure ({}, x)) fun y =>
    sample (unif (Pair p)) >>= dealRest enc x M o y.1 y.2) := by
  simp only [deal, checkList, LawfulMonad.bind_assoc]
  refine .right _ fun v => ?_
  split
  · exact .refl _
  simp only [LawfulMonad.bind_assoc, pure_bind]
  refine .right _ fun sid => ?_
  have lk (coins : Party p → Key) : (each p.N fun l => match M l, o l x.party with
      | some m, some _ => pure (some (π.wrap m.2 (coins l)))
      | some _, none => linkTo σ x.slot x.party x.duty.purpose x.duty.who.com (x.duty.who.keys l)
      | none, _ => pure none) = (fun v l => mended x M o coins l (v l)) <$> each p.N fun l =>
        if (M l).isSome ∧ (o l x.party).isNone then linkTo σ x.slot x.party x.duty.purpose x.duty.who.com (x.duty.who.keys l) else pure none := by
    rw [← each_map]
    refine congrArg _ (funext fun l => ?_)
    unfold mended
    rcases M l with _ | m <;> rcases o l x.party with _ | t <;> simp
  refine .trans (.right _ fun k => .of_eq (by erw [lk k.2, bind_map_left])) ((Same.sample_comm _ _ _).trans (.right _ fun v => ?_))
  have ok (coins : Party p → Key) : (∀ l, (M l).isSome → (mended x M o coins l (v l)).isSome) ↔ ∀ l, (M l).isSome → (o l x.party).isSome ∨ (v l).isSome :=
    forall_congr' fun l => by unfold mended; rcases M l with _ | m <;> rcases o l x.party with _ | t <;> simp
  simp only [ok]
  by_cases c : x.duty.who.com.T ≤ #{i | (M i).isSome} ∧ #{i | (M i).isSome} ≤ x.duty.who.com.T + x.duty.who.com.f ∧
      ∀ l, (M l).isSome → (o l x.party).isSome ∨ (v l).isSome
  · simp only [if_pos c, if_neg (not_not.2 c)]; exact .refl _
  · simp only [if_neg c, if_pos c]; exact .sample_const _ _
theorem calm_check (σ : Drawn p π) (x M a o A) : Mild A (checkList enc σ x M a o) :=
  (Calm.vetted ..).bind fun _ => .ite (.pure trivial) ((Calm.hash _).bind fun _ =>
    (Calm.each fun _ => .ite (Calm.linkTo ..) (.pure trivial)).bind fun _ => .pure trivial)
theorem calm_rest (x : Proc p π) (M o sid links k) : Mild (some {(sid, x.num x.party)}) (dealRest enc x M o sid links k) := by
  refine Calm.bind (Calm.each fun l => .ite (Calm.ask (.kappa (k.1 l) sid (x.num x.party) (x.num l))) (.pure trivial)) fun _ => ?_
  refine Calm.bind (Calm.each fun l => .ite ((Calm.ask (.stream (k.1 l) sid (x.num x.party) (x.num l))).map fun _ => trivial) (.pure trivial)) fun _ => ?_
  refine Calm.bind (Calm.each fun l => Calm.elim _ trivial fun _ => Calm.map (Calm.masked ..) fun _ => trivial) fun _ => ?_
  exact (Calm.mapM (fun _ => Calm.hash _) _).bind fun _ => (Calm.gamma ..).bind fun _ => (Calm.signOn ..).bind fun _ => .pure trivial
theorem deal_cases (mv : Move p π) (s : State p π) : (∃ n M a o x, mv = .deal n M a o ∧ s.procs[n]? = some x) ∨
    ∀ n M a o, mv = .deal n M a o → s.procs[n]? = none := by
  by_contra! h
  obtain ⟨h, n, M, a, o, e, hx⟩ := h
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hx
  exact h n M a o x e hx
/-- The code with a list of its reads. -/
def traced (c : Code p π α) (r : List (In p π)) : Code p π (α × List (In p π)) := c.serve (fun
  | .inl x, r => (·, r) <$> use x
  | .inr x, r => (·, x :: r) <$> ask x) r
theorem fst_traced (c : Code p π α) (r) : Prod.fst <$> traced c r = c := by
  unfold traced
  induction c using Prog.induction_do generalizing r with
  | hp a => rfl
  | hs β q k ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc x k ih => rcases x with x | x <;> simp only [serve_seq, serve_call, bind_map_left, _root_.map_bind, ih] <;> rfl
/-- The addresses that have dealt, and the reads of honest code outside dealings, each with the addresses that had dealt. -/
abbrev Trace (p : Setup) (π : Primitives) := List Address × List (List Address × In p π)
section
variable (rd : (x : In p π) → Prog X Y x.Out) (non : ℕ → Party p → Digest → π.kem.EK → Prog X Y Digest)
  (key : List Address → Proc p π → Digest → Hellos p π → Prog X Y (Pair p))
def hand : (x : Service p.N π ⊕ In p π) → Book p.N π × Log p π → Prog X Y (Two Service.Reply In.Out x × Book p.N π × Log p π)
  | .inl x, s => (fun y => (y.1, y.2, s.2)) <$> service p.C True True z x s.1
  | .inr (.hash x), s => (fun d => (d, s.1, (x, d) :: s.2)) <$> rd (.hash x)
  | .inr (.nonce n i t e), s => (·, s) <$> non n i t e
  | .inr x, s => (·, s) <$> rd x
theorem via_hand {X' : Type} {Y' : X' → Type} (f : (x : X) → Prog X' Y' (Y x)) (c : Code p π α) (s) :
    (c.serve (hand z rd non) s).via f = c.serve (hand z (fun x => (rd x).via f) fun n i t e => (non n i t e).via f) s := by
  rw [via_serve]; congr 1; funext x s
  rcases x with x | x
  · simp only [hand, via_map, service_through]
  · cases x <;> simp only [hand, via_map]
theorem within_hand (c : Code p π α) (b l) : within z c b l = (fun y => ((y.1, y.2.2), y.2.1)) <$>
    c.serve (hand z call fun n i t e => call (In.nonce n i t e)) (b, l) := by
  induction c using Prog.induction_do generalizing b l with
  | hp a => rfl
  | hs β q k ih => exact congrArg (Prog.draw q) (funext fun a => ih a b l)
  | hc x k ih =>
    rcases x with x | x
    · simp only [within, logged] at ih ⊢
      simp only [serve_seq, serve_call, use, serve_map, bind_map_left, hand, _root_.map_bind]
      exact congrArg _ (funext fun r => ih _ _ _)
    · cases x <;> exact congrArg (Prog.ask _) (funext fun a => ih a b _)
variable [Inhabited π.kem.EK]
/-- A move, where a dealing draws its keys after its checks. -/
def moveP (mv : Move p π) (s : Flagged p π) : Code p π (Sent p π × Flagged p π) :=
  match mv, s.procs[mv.proc]? with
  | .deal n M a o, some x => checkList enc s.seeds x M a o >>= fun r => r.elim (pure ({}, s)) fun y => sample (unif (Pair p)) >>= fun k =>
      (fun w => (w.1, { s with procs := s.procs.set n w.2 })) <$> dealRest enc x M o y.1 y.2 k
  | mv, _ => driveM enc mat Γ H E z.public mv s
theorem busy_driveM (keys : Public p.N π) (mv s) : Busy (driveM enc mat Γ H E keys mv s) (busy p) :=
  Calls.of_map (driveM_drive enc mat Γ H E keys mv s ▸ busy_drive enc mat Γ H E keys mv s.toState)
theorem moveP_deal {n M a o x} {s : Flagged p π} (hx : s.procs[n]? = some x) :
    moveP z enc mat Γ H E (.deal n M a o) s = checkList enc s.seeds x M a o >>= fun r => r.elim (pure ({}, s)) fun y =>
      sample (unif (Pair p)) >>= fun k => (fun w => (w.1, { s with procs := s.procs.set n w.2 })) <$> dealRest enc x M o y.1 y.2 k := by
  simp only [moveP, Move.proc, hx]
theorem moveP_other {mv} {s : Flagged p π} (hd : ∀ n M a o, mv = .deal n M a o → s.procs[n]? = none) :
    moveP z enc mat Γ H E mv s = driveM enc mat Γ H E z.public mv s := by
  unfold moveP
  split
  · rename_i hx; simp [Move.proc, hd _ _ _ _ rfl] at hx
  · rfl
theorem drive_same (mv s) : (driveM enc mat Γ H E z.public mv s).Same (moveP z enc mat Γ H E mv s) := by
  rcases deal_cases mv s.toState with ⟨n, M, a, o, x, rfl, hx⟩ | hd
  swap; · rw [moveP_other _ _ _ _ _ _ hd]
  have set : ({ s with procs := s.procs.set n x } : Flagged p π) = s := by
    obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.1 hx
    rw [List.set_getElem_self]
  rw [moveP_deal _ _ _ _ _ _ hx]
  simp only [driveM, Givers.marked, answer, drive, Move.proc, hx, Functor.map_map]
  refine ((deal_same enc s.seeds x M a o).map _).trans (.of_eq ?_)
  rw [_root_.map_bind]
  refine congrArg _ (funext fun r => ?_)
  cases r with
  | none => simp only [Option.elim, map_pure, set]
  | some y => simp only [Option.elim, _root_.map_bind]
def hostD : (x : In p π ⊕ Move p π) → Real p π → Prog X Y (Two In.Out (fun _ => Sent p π) x × Real p π)
  | .inl (.nonce ..), u => pure (0, u)
  | .inl x, u => (·, u) <$> rd x
  | .inr mv, u => (fun y => (y.1.1, y.1.2, y.2)) <$> (moveP z enc mat Γ H E mv u.1).serve (hand z rd non) u.2
theorem real_same (x u) : (realHost z enc mat Γ H E x u).Same (hostD z enc mat Γ H E call (fun n i t e => call (In.nonce n i t e)) x u) := by
  rcases x with x | mv
  · cases x <;> exact .refl _
  simp only [realHost, within_hand, Functor.map_map, hostD]
  exact ((drive_same z enc mat Γ H E mv u.1).serve _ _).map _
def moveG (mv : Move p π) (u : Real p π × Trace p π) : Prog X Y (Sent p π × Real p π × Trace p π) :=
  match mv, u.1.1.procs[mv.proc]? with
  | .deal n M a o, some x => (checkList enc u.1.1.seeds x M a o).serve (hand z rd non) u.1.2 >>= fun r =>
      r.1.elim (pure ({}, (u.1.1, r.2), u.2)) fun y => key u.2.1 x y.1 M >>= fun k =>
        (fun w => (w.1.1, ({ u.1.1 with procs := u.1.1.procs.set n w.1.2 }, w.2), (y.1, x.num x.party) :: u.2.1, u.2.2)) <$>
          (dealRest enc x M o y.1 y.2 k).serve (hand z rd non) r.2
  | mv, _ => (fun y => (y.1.1.1, (y.1.1.2, y.2), u.2.1, y.1.2.map (u.2.1, ·) ++ u.2.2)) <$>
      (traced (driveM enc mat Γ H E z.public mv u.1.1) []).serve (hand z rd non) u.1.2
def hostOpen : (x : In p π ⊕ Move p π) → Real p π × Trace p π → Prog X Y (Two In.Out (fun _ => Sent p π) x × Real p π × Trace p π)
  | .inl (.nonce ..), u => pure (0, u)
  | .inl x, u => (·, u) <$> rd x
  | .inr mv, u => moveG z enc mat Γ H E rd non key mv u
theorem moveG_deal {n M a o x} {u : Real p π × Trace p π} (hx : u.1.1.procs[n]? = some x) :
    moveG z enc mat Γ H E rd non key (.deal n M a o) u =
      (checkList enc u.1.1.seeds x M a o).serve (hand z rd non) u.1.2 >>= fun r =>
      r.1.elim (pure ({}, (u.1.1, r.2), u.2)) fun y => key u.2.1 x y.1 M >>= fun k =>
        (fun w => (w.1.1, ({ u.1.1 with procs := u.1.1.procs.set n w.1.2 }, w.2), (y.1, x.num x.party) :: u.2.1, u.2.2)) <$>
          (dealRest enc x M o y.1 y.2 k).serve (hand z rd non) r.2 := by simp only [moveG, Move.proc, hx]
theorem moveG_other {mv} {u : Real p π × Trace p π} (hd : ∀ n M a o, mv = .deal n M a o → u.1.1.procs[n]? = none) :
    moveG z enc mat Γ H E rd non key mv u = (fun y => (y.1.1.1, (y.1.1.2, y.2), u.2.1, y.1.2.map (u.2.1, ·) ++ u.2.2)) <$>
      (traced (driveM enc mat Γ H E z.public mv u.1.1) []).serve (hand z rd non) u.1.2 := by
  unfold moveG
  split
  · rename_i hx; simp [Move.proc, hd _ _ _ _ rfl] at hx
  · rfl
theorem via_hostOpen {X' : Type} {Y' : X' → Type} (f : (x : X) → Prog X' Y' (Y x)) (x u) : (hostOpen z enc mat Γ H E rd non key x u).via f =
    hostOpen z enc mat Γ H E (fun x => (rd x).via f) (fun n i t e => (non n i t e).via f) (fun D x s M => (key D x s M).via f) x u := by
  rcases x with x | mv
  · cases x <;> simp only [hostOpen, via_map, via_pure]
  · rcases deal_cases mv u.1.1.toState with ⟨n, M, a, o, x, rfl, hx⟩ | hd
    · simp only [hostOpen, moveG_deal _ _ _ _ _ _ _ _ _ hx, via_bind, via_hand]
      congr 1; funext r
      cases r.1 <;> simp only [Option.elim, via_pure, via_bind, via_map, via_hand]
    · simp only [hostOpen, moveG_other _ _ _ _ _ _ _ _ _ hd, via_map, via_hand]
theorem open_abs (x u) : (fun r => (r.1, r.2.1)) <$> hostOpen z enc mat Γ H E rd non (fun _ _ _ _ => sample (unif _)) x u =
    hostD z enc mat Γ H E rd non x u.1 := by
  rcases x with x | mv
  · cases x <;> simp only [hostOpen, hostD, Functor.map_map, map_pure]
  rcases deal_cases mv u.1.1.toState with ⟨n, M, a, o, x, rfl, hx⟩ | hd
  · simp only [hostOpen, hostD, moveG_deal _ _ _ _ _ _ _ _ _ hx, moveP_deal _ _ _ _ _ _ hx, serve_seq, _root_.map_bind]
    congr 1; funext r
    cases r.1 with
    | none => rfl
    | some y => simp only [Option.elim, serve_seq, serve_sample, bind_map_left, _root_.map_bind, serve_map, Functor.map_map]
  · simp only [hostOpen, hostD, moveG_other _ _ _ _ _ _ _ _ _ hd, moveP_other _ _ _ _ _ _ hd]
    rw [← fst_traced (driveM enc mat Γ H E z.public mv u.1.1) [], serve_map, fst_traced, Functor.map_map, Functor.map_map]
end
end Gyre.Records.Typed.Lifted
