import MoulinCores.Witness.Wire.Built
import MoulinCores.Witness.Wire.Signs

/-! # Honest parties sign on built messages of the second kind -/
noncomputable section
namespace MoulinCores.Wire.Built.Witness
open Common Common.KeyOnly Finset Function Classical Outer Wire.Witness
variable {p : Profile} {R : Rings p} (C' : Finset p.Party) (N : Counts) (key : Key)

def unstrip (q : List (Request p)) (μ : Name → Vec 6 Fq) (x : Call p) : Message R → Message R
  | ⟨.stage a s v, m⟩ => ⟨.stage a s v, m.1 + share R q μ s x, m.2⟩
  | m => m
def back (u : Notes p) (x : Call p) (o : x.Reply × Option (Message R)) :
    (x.Reply × Option (Message R)) × Notes p := ((o.1, o.2.map (unstrip (proposed u.1 x) u.2 x)), proposed u.1 x, moves u.2 x o.1)
/-- The coordinator of the model, which adds each share of the public term and takes the term off each reply. -/
def undo : (x : Bytes ⊕ Move R) → Notes p → Player R (Two (fun _ => Out) Move.Reply x × Notes p)
  | .inr (.call (.act n (.tell i j ψ D)) named marks), u => back u (.act n (.tell i j ψ D)) <$>
      ask (.inr (.call (.act n (.tell i j (ψ - u.2 (n, i)) D)) named marks))
  | .inr (.call x named marks), u => back u x <$> ask (.inr (.call x named marks))
  | x, u => (·, u) <$> ask x
def run (v : Choices p) (named : ℕ → R.Holds) (marks : R.Marks) (msg : Bytes) : With (R := R) Bytes (fun _ => Out) (Option Sig × State (R := R)) :=
  (fun r => (r.1.1, r.2.1)) <$> ((Wire.Witness.onMessages v named marks msg).serve undo ([], 0)).serve (builtHost ∅ C' N key) (({}, {}, 0), 0)
def refit : (x : Bytes ⊕ Move R) → Player R (Two (fun _ => Out) Move.Reply x)
  | .inr (.call x named marks) => ask (.inr (.call x (fun i => inFirst (named i)) marks))
  | x => ask x
theorem refit_clerk (v : Choices p) (named : ℕ → R.Holds) (marks : R.Marks) (msg : Bytes) :
    (Wire.Witness.onMessages v named marks msg).via refit = Wire.Witness.onMessages v (fun i => inFirst (named i)) marks msg := by
  simp only [Wire.Witness.onMessages, via_map, via_serve]
  refine congrArg (fun g => Prod.fst <$> Prog.serve g _ _) (funext₂ ?_)
  rintro (z | x) T
  · rfl
  · cases x with
    | act n x =>
      cases x with
      | ask i => simp only [clerk, takeOff, via_map, via_bind, via_each, play, via_call, via_pure]; rfl
      | _ => rfl
    | _ => rfl
theorem unstrip_strip (q : List (Request p)) (μ x) (m : Option (Message R)) : (m.map (strip q μ x)).map (unstrip q μ x) = m := by
  rcases m with _ | ⟨l, m⟩
  · rfl
  · cases l <;> simp [strip, unstrip]
def Tie (t : Notes p × State (R := R) × (Name → Vec 6 Fq)) : Prop := t.1.1 = t.2.1.1.book.requests ∧ t.1.2 = t.2.2
theorem step (x : Bytes ⊕ Move R) (t : Notes p × State (R := R) × (Name → Vec 6 Fq)) (h : Tie t) :
    let c := (fun r => (r.1.1, r.1.2, r.2)) <$> (undo x t.1).serve (builtHost ∅ C' N key) t.2
    ((fun r => (r.1, r.2.2.1)) <$> c).Same ((refit x).serve (wireHost ∅ C' N key) t.2.1) ∧ Ends (fun r => Tie r.2) c := by
  obtain ⟨⟨q, μ⟩, s, _⟩ := t
  obtain ⟨rfl, rfl⟩ : q = s.1.book.requests ∧ μ = _ := h
  have go (x : Call p) (named : ℕ → R.Holds) (marks : R.Marks) :
      let c := (fun o => ((back (s.1.book.requests, μ) x (o.1.1, o.1.2.map (strip o.2.1.book.requests μ x))).1,
        (back (s.1.book.requests, μ) x (o.1.1, o.1.2.map (strip o.2.1.book.requests μ x))).2, o.2, moves μ x o.1.1)) <$>
        Wire.move ∅ C' N key (.call x (fun i => inFirst (named i)) marks) s
      ((fun r => (r.1, r.2.2.1)) <$> c).Same (Wire.move ∅ C' N key (.call x (fun i => inFirst (named i)) marks) s) ∧ Ends (fun r => Tie r.2) c := by
    have en := move_requests ∅ C' N key x (fun i => inFirst (named i)) marks s
    simp only [Functor.map_map]
    refine ⟨?_, (Ends.map_iff _ _).2 (en.mono fun o e => ⟨e.symm, rfl⟩)⟩
    rw [map_eq_pure_bind]
    conv => enter [2]; rw [← bind_pure (Wire.move ..)]
    exact en.same fun o e => .of_eq (by simp only [back, e, unstrip_strip])
  simp only [Functor.map_map] at go
  rcases x with z | z | ⟨x, named, marks⟩
  · exact ⟨.refl _, fun _ => ⟨rfl, rfl⟩⟩
  · simp only [undo, refit, ask, serve_map, serve_call, wireHost, builtHost, Functor.map_map, move, id_map']
    refine ⟨.refl _, (Ends.map_iff _ _).2 ?_⟩
    simp only [Wire.move]
    split_ifs
    · exact (Ends.map_iff _ _).2 (Ends.all (fun _ => ⟨rfl, rfl⟩) _)
    · exact ⟨rfl, rfl⟩
  · cases x with
    | act n x =>
      cases x with
      | tell i j ψ D =>
        simp only [undo, refit, ask, serve_map, serve_call, builtHost, wireHost, move, Functor.map_map]
        rw [show ψ - μ (n, i) + μ (n, i) = ψ from sub_add_cancel ..]
        simpa only [id_map'] using go (.act n (.tell i j ψ D)) named marks
      | _ =>
        simp only [undo, refit, ask, serve_map, serve_call, builtHost, wireHost, move, Functor.map_map]
        exact go (.act n _) named marks
    | _ =>
      simp only [undo, refit, ask, serve_map, serve_call, builtHost, wireHost, move, Functor.map_map]
      exact go _ named marks
theorem same_run (H : Bytes → Out) (g : (z : Table R) → z.Val) (v : Choices p) (named : ℕ → R.Holds) (marks : R.Marks) (msg : Bytes) :
    fixed (oracles H g) (run C' N key v named marks msg) =
      fixed (oracles H g) (Wire.Witness.played C' N key (Wire.Witness.onMessages v (fun i => inFirst (named i)) marks msg)) := by
  have a := serve_abs_inv (fun t : Notes p × State (R := R) × (Name → Vec 6 Fq) => t.2.1) Tie
    (h := fun x s => (refit x).serve (wireHost ∅ C' N key) s) (step (R := R) C' N key) (Wire.Witness.onMessages v named marks msg) (([], 0), ({}, {}, 0), 0) ⟨rfl, rfl⟩
  have b : Wire.Witness.played C' N key (Wire.Witness.onMessages v (fun i => inFirst (named i)) marks msg) =
      ((Wire.Witness.onMessages v named marks msg).via refit).serve (wireHost ∅ C' N key) ({}, {}, 0) := by
    rw [refit_clerk, Wire.Witness.played]
    refine congrArg (fun g => Prog.serve g _ _) (funext₂ ?_)
    rintro (x | x) s <;> rfl
  rw [b, serve_via, ← a.fixed_eq, run, serve_serve_pair, Functor.map_map]
/-- Honest parties sign on built messages of the second kind. -/
theorem signs (ε : ℝ) (H : Bytes → Out) (g : (z : Table R) → z.Val) (v : Choices p) (named marks) (msg : Bytes) (hv : Runs key N v)
    (hR : R.Ok ε) (hC : #C' = p.f) (h5 : 5 ≤ p.r) (h13 : p.r ≤ 13) : ∀ r ∈ (fixed (oracles H g) (run C' N key v named marks msg)).support,
    let V := r.2.2.1; let t := V.tries (2, 0)
    let ct := commitment H key.pub.pk msg t.arc; let c := sampleInBall (H ct)
    let σ := signature key.pub ct c t.arc (modq (t.noise.1 + scale c key.2.1))
    msg ∈ r.2.1.book.signed ∧ (Admitted c → (∀ i, p.Inside i (V.low key (2, 0) c i)) →
      (V.kits (0, 0)).Passes p.k (V.masked key (2, 0) { msg, chal := c, kit := (0, 0) }) → size (centred σ.z) < 524288 - 196 →
      2 * size (scale c (low key.pub.2) - t.noise.2) + p.cellError < 2 * 261888 → weight σ.h ≤ 55 →
      r.1 = some σ ∧ Valid H key.pub.pk msg σ) := by
  rw [same_run]; exact Wire.Witness.signsOnMessages p R ε C' H g key N v _ marks msg hv hR hC h5 h13

end MoulinCores.Wire.Built.Witness
