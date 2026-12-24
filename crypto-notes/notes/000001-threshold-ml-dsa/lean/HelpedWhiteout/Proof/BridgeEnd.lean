import HelpedWhiteout.Proof.BridgeRun
/-! # The end of the run: the count of the machine gives a win in the sessions -/
noncomputable section
namespace HelpedWhiteout.Bridge
open Common Common.Hop Classical Finset Function Plan
variable {G : Setting} {w : ℕ} {g : Table G} {c : Drawn G} {m : Mem G} {J : Core G} {l : List (Word G)}

theorem Match.complete (h : Match m J) (bi : Book.Inv G.board m) {rq : Request G} (e : J.L.Complete rq) :
    Book.Complete G.board m.log rq := by
  obtain ⟨β, ⟨i, hi⟩, all⟩ := e
  obtain ⟨b, msg, d, rfl⟩ := h.bound i β rq (all i hi)
  obtain ⟨d₁, -, r, -⟩ := bi.bound i b msg rq d
  refine ⟨b, r.symm, ⟨i, hi⟩, fun j hj => ?_⟩
  obtain ⟨b', msg', d', -⟩ := h.bound j _ rq (all j hj)
  obtain ⟨d₂, -, r', -⟩ := bi.bound j b' msg' rq d'
  exact ⟨msg', bi.apart i b j b' d₁ d₂ (r'.symm.trans r) ▸ d'⟩
theorem Match.wins (h : Match m J) (bi : Book.Inv G.board m) {f : Output w} {ok x} (e : Counted f ok x m) : Sessions.Wins f ok x J.L :=
  ⟨e.1, e.2.1, lt_of_le_of_lt (Set.encard_le_encard fun _ r => And.intro (h.complete bi r.1) r.2) e.2.2.1, fun j F v hF hv hc =>
    e.2.2.2 j F v (fun rq r => h.complete bi (hF rq r)) hv fun i rq e r => let ⟨c, d, e⟩ := h.charged i rq e r; e ▸ hc _ d⟩

/-- The hash of the standard, among the oracles of both hosts. -/
def bothH (y : Bytes) : OnBoth G Out := call (Sum.inr (Sessions.Point.h y))
theorem via_verified {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (hash : Bytes → Prog Q R Out) (r : (x : Q) → Prog Q' R' (R x)) (pk)
    (f : Output w) : (verified hash pk f).via r = verified (fun y => (hash y).via r) pk f := by
  simp only [verified, Common.via_bind, via_each, via_verify', via_recompute', Common.via_pure]
theorem left_verified (pk) (f : Output w) (s : Left G) : (verified hashH pk f).serve leftHost s = (·, s) <$> verified bothH pk f := by
  have e : (fun (y : Bytes) (s : Left G) => (hashH y).serve leftHost s) = fun y s => (·, s) <$> bothH y := rfl
  have v (Q : Type) (R : Q → Type) (hash : Bytes → Prog Q R Out) :
      (verified (call : Bytes → Prog Bytes (fun _ => Out) Out) pk f).via hash = verified hash pk f := by
    simp only [via_verified, Common.via_call]
  rw [← v _ _ hashH, serve_via, e, serve_still, v]
/-- The verdict of the sessions. -/
def rightEnd (f : Output w) (s : Inner G) : OnBoth G Bool :=
  second ((fun r => decide (Sessions.Wins f r.1 r.2 s.2.1)) <$> verified (fun y => call (Sessions.Point.h y)) (.of s.1.1 s.1.2.1) f)
theorem rightEnd_eq (f : Output w) (s : Inner G) :
    rightEnd f s = (fun r => decide (Sessions.Wins f r.1 r.2 s.2.1)) <$> verified bothH (.of s.1.1 s.1.2.1) f := by
  rw [rightEnd, second, Common.via_map, via_verified]; rfl
abbrev Implies (a b : Bool) : Prop := a = true → b = true
theorem tied_end (i : Input G) (ha : i.a = c.a) (ht : i.t = c.t) {r : (Output w × Mem G) × Left G} {r' : (Output w × Mem G) × Right G}
    (h : Joined c (fun r => Dead r.2) (fun r J => Match r.2 J ∧ Book.Inv G.board r.2) r r') :
    Tied g Implies (Prod.fst <$> (judge (fun f ok x s => Counted f ok x s ∧ Apart s ∧ Fresh s) i r.1.1 r.1.2).serve leftHost r.2)
      (rightEnd r'.1.1 r'.2.2) := by
  have nd (pk) (f : Output w) : NoDraw (verified (bothH (G := G)) pk f) := noDraw_verified (by exact fun _ _ => trivial) ..
  rw [judge, serve_map, left_verified, rightEnd_eq, Functor.map_map, Functor.map_map]
  refine .eval (noDraw_map _ (nd ..)) (noDraw_map _ (nd ..)) ?_
  simp only [eval_map, Implies, decide_eq_true_eq]
  obtain ⟨⟨f, m⟩, s⟩ := r
  obtain ⟨r', t⟩ := r'
  rcases h with d | ⟨rfl, l, J, ⟨h, bi⟩, -, rfl⟩
  · exact fun e => (d e.2).elim
  · rw [ha, ht]; exact fun e => h.wins bi e.1
end HelpedWhiteout.Bridge
