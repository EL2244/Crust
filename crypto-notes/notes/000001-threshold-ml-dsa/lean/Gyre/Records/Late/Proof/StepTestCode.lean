import Gyre.Records.Late.Proof.StepDeal
import Gyre.Reshare.Proof.Other
/-! # The code of a test, in both games -/
noncomputable section
namespace Gyre.Records.Late
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask program tape slice pick dealt)
open Gyre.Engine (Twin Valid)
open scoped BigOperators ENNReal
variable {p : Setup} {κ : Kinds p} {F : Format κ} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {Q σ σ' : Type} {R : Q → Type}

/-- The entries that a loop lists, newest first. -/
def stack {β : Type} : (n : ℕ) → (Fin n → List β) → List β | 0, _ => [] | n + 1, e => stack n (fun i => e i.succ) ++ e 0
theorem mem_stack {β : Type} {n : ℕ} (e : Fin n → List β) (i : Fin n) {b : β} (h : b ∈ e i) : b ∈ stack n e := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine List.mem_append.2 (Fin.cases (motive := fun i => b ∈ e i → _) .inr (fun i h => .inl (ih _ i h)) i h)
theorem serve_each {X α β : Type} {Y : X → Type} (K : (x : X) → List β → Prog Q R (Y x × List β)) {n : ℕ} (f : Fin n → Prog X Y α)
    (a : Fin n → α) (e : Fin n → List β) (h : ∀ i l, (f i).serve K l = pure (a i, e i ++ l)) (l : List β) :
    (each n f).serve K l = pure (a, stack n e ++ l) := by
  induction n generalizing l with
  | zero => rw [Subsingleton.elim a Fin.elim0]; rfl
  | succ n ih =>
    rw [each_succ, serve_seq, h, pure_bind, serve_seq, ih _ _ _ fun i => h i.succ, pure_bind, serve_pure, stack,
      List.append_assoc]
    exact congrArg (fun v => (pure (v, _) : Prog Q R _)) (Fin.cons_self_tail a)

variable (F) in
/-- The points of dealer `i` on a fixed table, if they pass. -/
def pt (T : (x : In κ) → x.Out) (ω : Coins p) (s : State κ) (x : Proc κ) (sid : κ.Digest) (M : Hellos κ) (i : Party p)
    (k : Option (Head κ)) (w : Option (κ.Parcel × κ.Key)) : Option (Rows p Fq) := k.bind fun k =>
  let com := x.job.com
  if i ∈ p.C then w.bind fun w =>
    let v : Rows p Fq := κ.spread (rows x.job M) (T (.stream w.2 sid (num com i) (num com x.party))) + κ.item (rows x.job M) w.1
    if κ.pick com (listed M) x.party k.digests = some (digest F T (.parcel w.1)) ∧
      T (.kappa w.2 sid (num com i) (num com x.party)) = κ.kappa w.1 ∧ κ.sized (count M) k.digests ∧ (∀ e, com.f < e.val → k.sums e = 0) ∧
      ∑ e, com.point x.party ^ e.val • k.sigma com M i e = total (T (.challenge (digest F T (.dealt sid (num com i) k.digests)))) v
    then some v else none
  else ((s.member sid i).filter (·.1.own = some k)).map fun y t => com.at (trim (rows x.job M) (dealt ω com y.2) t) x.party
variable (F) in
def ptLog (T : (x : In κ) → x.Out) (c : Committee p) (j : Party p) (sid : κ.Digest) (i : Party p) (k : Option (Head κ))
    (w : Option (κ.Parcel × κ.Key)) : List (Entry κ) := k.elim [] fun k => if i ∈ p.C then w.elim [] fun w =>
  let a := digest F T (.dealt sid (num c i) k.digests)
  [.read (.challenge a) (T (.challenge a)), .datum (.dealt sid (num c i) k.digests) a,
    .read (.stream w.2 sid (num c i) (num c j)) (T (.stream w.2 sid (num c i) (num c j))),
    .read (.kappa w.2 sid (num c i) (num c j)) (T (.kappa w.2 sid (num c i) (num c j))), .datum (.parcel w.1) (digest F T (.parcel w.1))]
  else []
theorem serve_points (T : (x : In κ) → x.Out) (ω : Coins p) (s : State κ) (x : Proc κ) (sid M i) (k : Option (Head κ)) (w l) :
    (k.elim (pure none) fun k => (points ω s x sid M i k w : Act κ Q R _)).serve (resolveT F T) l =
      pure (pt F T ω s x sid M i k w, ptLog F T x.job.com x.party sid i k w ++ l) := by
  cases k with
  | none => rfl
  | some k =>
    simp only [Option.elim, points, pt, ptLog, Option.bind_some]
    split
    · cases w with
      | none => rfl
      | some w => simp only [hash, look, serve_seq, serve_call, resolveT, pure_bind, serve_pure]; rfl
    · rfl
/-- The header of a listed dealer, if it has the right size and degree. -/
def headAt (c : Committee p) (M : Hellos κ) (h : Party p → Option (Head κ)) (i : Party p) : Option (Head κ) :=
  (h i).filter fun k => (M i).isSome ∧ κ.sized (count M) k.digests ∧ ∀ e, c.f < e.val → k.sums e = 0
theorem headAt_some {c : Committee p} {M : Hellos κ} {h : Party p → Option (Head κ)} {i : Party p} {k} (e : headAt c M h i = some k) :
    h i = some k := (Option.filter_eq_some_iff.1 e).1
def TestOk (c : Committee p) (j : Party p) (M : Hellos κ) (D : Finset (Party p)) (h : Party p → Option (Head κ))
    (v : Party p → Option (Rows p Fq)) : Prop :=
  j ∈ D ∧ c.T ≤ #D ∧ ∀ i, if i ∈ D then (M i).isSome ∧ (v i).isSome else h i = none
def tested (x : Proc κ) (D : Finset (Party p)) (V : κ.Digest) (v : Party p → Option (Rows p Fq)) (pads : Party p → κ.Key) : Proc κ :=
  { x with points := fun i => (v i).getD 0, pads, seen := some ⟨D, V, [], V⟩ }
theorem late_test (hook : Hook κ Q R σ) (ω : Draws κ) {n : ℕ} {s : State κ} {x : Proc κ} (hx : s.procs[n]? = some x) {sid M}
    (hb : x.batch = some (sid, M)) (h0 : ¬ (x.halted ∨ x.seen.isSome)) (D h w pads) (z : σ) (T : (x : In κ) → x.Out) (l : List (Entry κ))
    {v L a V} (hv : (fun i => pt F T ω.1 s x sid M i (headAt x.job.com M h i) (w i)) = v)
    (hL : stack p.N (fun i => ptLog F T x.job.com x.party sid i (headAt x.job.com M h i) (w i)) = L)
    (ha : Datum.first sid x.job.com (count M) D h (F.aux x.named) = a) (hV : digest F T a = V) :
    (drive F Γ H E hook ω (.test n D h w pads) s z).serve (resolveT F T) l = pure (if TestOk x.job.com x.party M D h v then
      (([], { s with procs := s.procs.set n (tested x D V v pads) }, z), .datum a V :: (L ++ l))
      else (([], { s with procs := s.procs.set n { x with halted := true } }, z), L ++ l)) := by
  subst hv hL ha hV
  simp only [drive, Move.proc, hx, hb, Option.elim_some, step]
  rw [if_neg h0, serve_seq, serve_each _ _ _ _ fun i => serve_points T ω.1 s x sid M i _ (w i), pure_bind]
  by_cases ok : TestOk x.job.com x.party M D h fun i => pt F T ω.1 s x sid M i (headAt x.job.com M h i) (w i)
  · rw [if_pos ok, if_pos (by exact ok)]
    simp only [hash, serve_map, serve_call, resolveT, map_pure, tested, hb]
    rfl
  · rw [if_neg ok, if_neg (by exact ok)]
    simp only [serve_pure]
    rfl
theorem late_test_no (hook : Hook κ Q R σ) (ω : Draws κ) {n : ℕ} {s : State κ}
    (no : ∀ x, s.procs[n]? = some x → x.batch = none ∨ x.halted ∨ x.seen.isSome) (D h w pads) (z : σ) (T : (x : In κ) → x.Out) (l) :
    (drive F Γ H E hook ω (.test n D h w pads) s z).serve (resolveT F T) l = pure (([], s, z), l) := by
  cases hx : s.procs[n]? with
  | none => simp only [drive, Move.proc, hx]; rfl
  | some x =>
    cases hb : x.batch with
    | none => simp only [drive, Move.proc, hx, hb]; rfl
    | some b =>
      simp only [drive, Move.proc, hx, hb, Option.elim, step]
      rw [if_pos ((no x hx).resolve_left (by rw [hb]; exact Option.some_ne_none _))]; rfl
/-- The test of `Gyre.Reshare` on a fixed table. -/
def EnginePass (g : Tables κ) (ω : Coins p) (s : Reshare.State p) (sid : Sid p) (j : Party p) (D : Finset (Party p))
    (h : Party p → Option (Header p)) : Prop :=
  j ∈ D ∧ sid.1.com.T ≤ #D ∧ ∀ i, if i ∈ D then (sid.2 i).isSome ∧ ∃ k ∈ h i,
    (if i ∈ p.C then k.points.isSome ∧
        k.gamma = (if i ∈ p.C ∩ sid.1.com.members then g.1 (.inl (sid, .inl (i, (h i).bind (·.points)))) else 0) ∧
        sid.1.com.cut k.sigma = k.sigma
      else ∃ m ∈ sid.2 i, ∃ y ∈ s.procs[m]?, y.members = some sid.2 ∧ y.own = some k) ∧
    ∑ e, sid.1.com.point j ^ e.val • k.sigma e = total k.gamma (Reshare.pointsOf ω sid h i j) else h i = none
theorem engine_test (g : Tables κ) (hook' : Reshare.Hook p Q R σ') (ω : Coins p) {n : ℕ} {s : Reshare.State p} {x : Reshare.Proc p}
    (hx : s.procs[n]? = some x) {M : Members p} (hM : x.members = some M) (h0 : ¬ (x.halted ∨ x.view ≠ [])) (D h) (z : σ') :
    engineHost (κ := κ) (Γ := Γ) (H := H) (E := E) g hook' ω (.inl (.test n D h)) (s, z) = pure ([],
      if EnginePass g ω s (x.task, M) x.party D h then { s with procs := s.procs.set n { x with view := x.view ++ [.dealt D h] } }
      else { s with procs := s.procs.set n { x with halted := true } }, z) := by
  simp only [engineHost, Reshare.answer, Reshare.Move.proc, hx, hM, Option.elim, Reshare.step]
  rw [if_neg h0]
  simp only [Reshare.hashG, via_bind, via_each, apply_ite (Prog.via _), via_call, via_pure, ← apply_ite pure, each_pure, pure_bind]
  by_cases ok : EnginePass g ω s (x.task, M) x.party D h
  · rw [if_pos ok, if_pos (by exact ok)]
  · rw [if_neg ok, if_neg (by exact ok)]
end Gyre.Records.Late
