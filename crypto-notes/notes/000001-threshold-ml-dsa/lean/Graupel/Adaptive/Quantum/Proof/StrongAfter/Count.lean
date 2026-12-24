import Graupel.Adaptive.Quantum.Proof.Strong.SolversBase
import Graupel.Adaptive.Quantum.Proof.StrongAfter.Plan
/-! # The strong form after influenced keys: the counts of the first layers and of the layer that notes points -/
noncomputable section
namespace Graupel.Adaptive.After.Strong
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Falls Graupel.Proof
open Common (Layer Nothing Sends onBelow)
open Graupel.Adaptive.After.Steady.Count (profile_staged Keeps.widen Keeps)
open Graupel.Adaptive.Strong (trueSum)
open Graupel.Adaptive.Strong.Count (trueMove trueWide)
open Graupel.LastMessage (Does sideOk)
open Graupel.Proof.Sign.Low (Gives gives_all yields_exact)
open Graupel.Proof.Whole (Pays byMark sided costs_call costs_map)
open Graupel.Tamper.Strong (okBelow)
open Graupel.Tamper.Strong.Front (Carries Single)
namespace Count
variable (S : Source) {E : Evaluator} (F : Primitives E) (T N : ℕ) {d g e : ℕ}

/-! ## The layer noting -/
theorem pays_noting : Pays (noting S F T N) (rate (byMark Wide.Call.isOra d g) g) e (rate (byMark Wide.Call.isOra d (g + 160 * d)) g) (3 * d) 0 := by
  have p (F : Primitives E) := Adaptive.Strong.Count.pays_noting F T N (d := d) (g := g) (e := e)
  refine pays_staged (fun i => costs_widen (costs_map ((p F).first i))) (fun x s => costs_widen (costs_map ((p _).host x s.2)))
    (fun x t => costs_widen (costs_map (costs_call _ ?_))) (fun _ _ => costs_map (costs_call _ le_rfl))
    (fun _ _ => costs_map (costs_call _ le_rfl)) fun _ _ => trivial
  show byMark _ d g x ≤ byMark _ d _ x
  unfold byMark; split_ifs <;> omega
theorem profile_noting : (noting S F T N).Profile (isOra S) (isOra S) id := by
  refine profile_staged (Keeps.widen (host := fun x (s : Digest × _) => (fun r => (r.1, s.1, r.2)) <$>
    (Adaptive.Strong.noting (named F s.1) T N).host x s.2) ?_) (Keeps.widen (host := fun x t => (·, t) <$> wide x) ?_) <;>
    rintro x s hx <;> cases x <;> try cases hx
  all_goals exact ⟨wide (.ora _), rfl, fun k => Wide.Steady.weigh_below rfl le_rfl⟩

/-! ## The first layers -/
/-- The weight d for an oracle call, and g for another call. -/
abbrev calls (d g : ℕ) : Call S F T N → ℕ := byMark (isOracle F T N) d g
theorem single : Single (isOracle F T N) (hash S F T N) := fun y => ⟨.inl (.inl (.oracle (.inl (.H y)))), id, rfl, rfl⟩
theorem pays_sifting (n) : Pays (sifting S F T N n) (calls S F T N d g) e (calls S F T N d g) 0 (d * (4 * n)) :=
  have p := Tamper.Strong.Front.pays_sifting (E := E) (d := d) (k := g) (e := e) n (single S F T N)
  ⟨fun _ => trivial, p.host, p.last⟩
theorem pays_packing (n) : Pays (packing S F T N n) (calls S F T N d g) e (calls S F T N d g) 0 (d * (7 * 1 * n)) :=
  have p := Tamper.Strong.Front.pays_packing (E := E) (d := d) (k := g) (e := e) n (single S F T N)
  ⟨fun _ => trivial, p.host, p.last⟩
theorem profile_sifting (n) : (sifting S F T N n).Profile (isOracle F T N) (isOracle F T N) id :=
  Tamper.Strong.Front.profile_sifting (E := E) (hash := hash S F T N) n
theorem profile_packing (n) : (packing S F T N n).Profile (isOracle F T N) (isOracle F T N) id :=
  Tamper.Strong.Front.profile_packing (E := E) (hash := hash S F T N) n
theorem pays_sorted (n) : Pays (sorted S F T N n) (calls S F T N d g) e (calls S F T N d g) 0 (d * (11 * n)) :=
  (show d * (4 * n) + d * (7 * 1 * n) = d * (11 * n) by ring) ▸ (pays_sifting S F T N n).comp (pays_packing S F T N n)
theorem profile_sorted (n) : (sorted S F T N n).Profile (isOracle F T N) (isOracle F T N) id :=
  Pass.profile_comp (profile_sifting S F T N n) (profile_packing S F T N n)
theorem run_packing (n) (A : Given E → Prog (Call S F T N) (Reply S F T N) Many) (i) :
    (packing S F T N n).run A i = (Tamper.Strong.packing E (hash S F T N) n).run (fun _ => A i) (i.1, fun _ => none) := rfl

/-! ## Sound lists -/
section
variable {I Q α I' Q' α' C D D' Z σ τ β : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}
  {ok : (x : Q) → R x → Prop} {ok' : (y : Q') → R' y → Prop}
theorem gives_widen {P : β → Prop} {p : Prog (Q' ⊕ Z) (Two R' V) β} (h : Gives (sideOk ok') P p) :
    Gives (sideOk (okBelow (okBelow ok'))) P (p.via (widen (D' := D') (C := C))) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask y k ih => rcases y with x | z <;> exact ⟨trivial, fun r u => ih r (h.2 r u)⟩
theorem carries_through {ν} {host : (x : Q) → σ → Prog (Q' ⊕ Z) (Two R' V) (R x × σ)} {out : α → α'} {lost}
    {first : I' → Prog (Q' ⊕ Z) (Two R' V) (I × τ)} {early : (x : Q) → τ → Prog (Q' ⊕ Z) (Two R' V) (R x × τ)} {store} {down : D → D'} {move}
    {i view} {P : α → Prop} {P' : α' → Prop} (h0 : Gives (sideOk ok') (fun y => view y.1) (first i))
    (h1 : ∀ x s, Gives (sideOk ok') (fun r => ok x r.1) (host x s)) (h2 : ∀ x t, Gives (sideOk ok') (fun r => ok x r.1) (early x t))
    (h3 : ∀ a, P a → P' (out a)) (none : P' lost) :
    Carries (through (C := C) ν host out lost first early store down move) (okBelow (okBelow ok)) (okBelow (okBelow ok')) i view P P' := by
  refine ⟨(gives_widen h0).map fun _ => id, ?_, ?_⟩
  · rintro ((x | _) | _) (s | s)
    exacts [(gives_widen (h2 x s.2)).map fun _ => id, (gives_widen (h1 x s.2)).map fun _ => id, gives_all _ fun _ => trivial,
      gives_all _ fun _ => trivial, gives_all _ fun _ => trivial, gives_all _ fun _ => trivial]
  · rintro a (_ | ⟨_ | _, _⟩) u
    exacts [none, none, h3 a u]
end
variable (v : Bytes → Out) (M : Mat)
theorem sound_packing (n) (B : Given E → Prog (Call S F T N) (Reply S F T N) Many) (i : Given E) :
    Gives (okBelow (okBelow (trueMove F T N v))) (fun f => Sign.Low.Sound v i.1.pk (some (f.msg, f.sig))) ((packing S F T N n).run B i) :=
  Tamper.Strong.Front.sound_packing (E := E) v (hash := hash S F T N) (fun _ => yields_exact fun _ => Iff.rfl) n (fun _ => B i) (i.1, fun _ => none)
theorem carries_front (i : Wide.Public engine) (pk) (e : pk = ⟨i.rho, M, high i.T⟩) :
    Carries (front S F T N) (okBelow (okBelow (trueMove F T N v))) (okBelow (okBelow (trueWide v i.rho M))) i (·.1.pk = pk)
      (fun f => Sign.Low.Sound v pk (some (f.msg, f.sig))) (Sign.Low.Sound v pk) := by
  refine carries_through ⟨trivial, fun A u => ⟨trivial, fun a _ => ⟨trivial, fun a' _ => ?_⟩⟩⟩ (fun x s => ?_) (fun x s => ?_) (fun f u => ?_) nofun
  · obtain rfl : A = M := u rfl
    exact e.symm
  · rcases x with ((_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _) | _ | _ | _ <;>
      first | exact gives_all _ fun _ => trivial | exact ⟨trivial, fun _ => id⟩
  · rcases x with ((_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _) | _ | _ | _ <;>
      first | exact gives_all _ fun _ => trivial | exact ⟨trivial, fun _ => id⟩
  · split_ifs; exacts [u, nofun]
theorem carries_imitate {rho} {P : Wide.Output → Prop} (none : P none) (i : Wide.Public engine) :
    Carries (Steady.imitate S F T N) (okBelow (okBelow (trueWide v rho M))) (okBelow (okBelow (trueSum v rho M))) i (· = i) P P := by
  refine carries_through ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => rfl⟩⟩⟩ (fun x s => ?_) (fun x s => ?_) (fun _ => id) none
  all_goals
    cases x
    case ora z =>
      rcases z with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        first | exact gives_all _ fun _ => trivial | exact ⟨trivial, fun _ => id⟩
    all_goals exact gives_all _ fun _ => trivial
end Count
open Graupel.Adaptive.After.Strong.Count
theorem noted' : Noted := fun S _ F n N _ m sends =>
  ⟨profile_noting S F n N, (pays_noting S F n N (d := 1) (g := 0) (e := 0)).own (k := 160) sends
      (by rintro ((x | _) | _) h; exacts [(if_neg h).le, Nat.zero_le _, Nat.zero_le _])
      (by rintro (((x | _) | _) | ⟨⟨⟩⟩); exacts [by cases x <;> rfl, le_rfl, le_rfl]) (by omega),
    (pays_noting S F n N (d := 0) (g := 1) (e := 0)).own (k := 1) sends
      (by rintro ((x | _) | _) h; exacts [(if_neg h).le, le_rfl, le_rfl])
      (by rintro (((x | _) | _) | ⟨⟨⟩⟩); exacts [by cases x <;> rfl, le_rfl, le_rfl]) (by omega)⟩
attribute [local irreducible] Does Layer.run in
theorem packed : Packed := fun S E F T N k => by
  refine ⟨profile_sorted S F T N k, ⟨(⟨0, 0, 0⟩, ⟨0, 0, 0⟩)⟩, fun A M sends => ⟨?_, ?_, ?_⟩⟩
  · exact (pays_sorted S F T N (d := 1) (g := 0) (e := 0) k).own (k := 0) sends (fun x hx => (if_neg hx).le)
      (by rintro (y | y); exacts [by cases u : isOracle F T N y <;> simp [byMark, u], le_rfl]) (by omega)
  · exact Pass.sends_layer (profile_sorted S F T N k) ((pays_sorted S F T N (d := 0) (g := 1) (e := 0) k).own (k := 1) sends
      (fun x hx => (if_neg hx).le) (by rintro (y | y); exacts [by cases u : isOracle F T N y <;> simp [byMark, u], le_rfl]) (by omega))
  rw [sorted, composes]
  refine ⟨fun x => (run_packing S F T N k _ x).symm ▸ Tamper.Strong.Front.packed_light k _ _, fun v B i =>
    (carries_imitate S F T N v B nofun i).run fun y u => ?_⟩
  subst u
  exact (carries_front S F T N v B y _ rfl).run fun x e => e ▸ sound_packing S F T N v k _ x
end Graupel.Adaptive.After.Strong
