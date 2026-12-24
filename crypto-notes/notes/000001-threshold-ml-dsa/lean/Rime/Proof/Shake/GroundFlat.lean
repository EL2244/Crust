import Rime.Proof.ExpandA.Exact
import Rime.Proof.HashBytes.Table
import Rime.Proof.Shake.GroundMark
import Rime.Proof.Shake.SwingChain
import Rime.Proof.Tools.All
open Common.Hop Rime.Model
noncomputable section
namespace Rime.Shake.Grounding
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool Rime.Keygen
variable {I Q α β Z τ : Type} {R : Q → Type} {V : Z → Type}
theorem serve_unit {h : (x : Q) → Unit → Prog Z V (R x × Unit)} {a : (x : Q) → Prog Z V (R x)} (e : ∀ x, h x () = (·, ()) <$> a x)
    (p : Prog Q R α) : p.serve h () = (·, ()) <$> p.via a := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih =>
    refine (congrArg (Prog.bind · _) (e x)).trans ((Law.map_bind ..).trans ?_)
    exact (congrArg (Prog.bind _) (funext ih)).trans (Law.bind_assoc ..).symm
section
variable {n : ℕ} {VK : Type} (σ : Type) (lab : Key ↪ VK) {P : Fin n → Prop} (i : {j // P j})
  (L : Layer I R α ({j // P j} → VK) (Signing (marks lab σ) {j // P j}) (Option ({j // P j} × Rime.Signed × Mark σ)))
def stamped : (c : ({j // P j} × Rime.Signed × Key) ⊕ L.Z) → Prog L.Z L.V (Two (Signing (marks lab σ) {j // P j}) L.V c)
  | .inl c => .ret (some (c.2, none)) | .inr z => .ask z .ret
theorem marking_run (A : I → Prog Q R α) : (marking σ lab i).chance (L.run A) = (lazy L.ν (play
    (sample (unif (Fin n → Key)) >>= fun xi => (L.first fun j => lab (xi j.1)).via (stamped σ lab L))
    (fun x s => (L.host x s).via (stamped σ lab L))
    (fun a s => (fun o => decide (∃ y ∈ o, y.1 = i)) <$> (L.last a s).via (stamped σ lab L)) A) (fun _ => none) true).toReal := by
  let r : (z : L.Z) → Prog (L.Z ⊕ _root_.Empty) (Two L.V Nothing) (L.V z) := fun z => id <$> call (Sum.inl z)
  have u {γ : Type} (p : Prog (({j // P j} × Rime.Signed × Key) ⊕ L.Z) (Two (Signing (marks lab σ) {j // P j}) L.V) γ) :
      p.serve (Hop.under (Z := _root_.Empty) (V := Nothing) L.V fun c s => .ret (some (c.2, none), s)) () =
        (·, ()) <$> (p.via (stamped σ lab L)).via r := by
    rw [Whole.via_twice]; exact serve_unit (fun x => by rcases x with x | x <;> rfl) p
  rw [marking, comp_on, chance_on, ← tools.tables.1 L.Z (L.Z ⊕ _root_.Empty) Bool L.V (Two L.V Nothing) L.ν
    (laws L.ν fun e => e.elim) Sum.inl (fun _ => id) _ Sum.inl_injective fun _ => PMF.map_id _, via_play]
  congr 3
  refine Wide.Swap.play_sim (fun s => (s, ())) (fun _ => True) ?_ (leaves_true _) (fun x s _ => ?_) (fun _ _ _ => leaves_true _)
    (fun a s _ => ?_) A
  · refine congrArg (Prog.draw _) (funext fun xi => ?_)
    exact (congrArg _ (u _)).trans (Functor.map_map ..)
  · exact (congrArg _ (u _)).trans (Functor.map_map ..)
  · refine (congrArg (Prog.bind · _) (u _)).trans ((Law.map_bind ..).trans ?_)
    exact (Hop.via_map ..).symm
end

def Each (P : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True | .draw _ k => ∀ b, Each P (k b) | .ask x k => P x ∧ ∀ r, Each P (k r)
theorem Each.bind {P : Q → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (h : Each P p) (h' : ∀ a, Each P (f a)) : Each P (p >>= f) := by
  induction p with
  | ret a => exact h' a
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Each.serve {P : Q → Prop} {h h' : (x : Q) → τ → Prog Z V (R x × τ)} (e : ∀ x s, P x → h x s = h' x s) {p : Prog Q R α}
    (u : Each P p) : ∀ s, p.serve h s = p.serve h' s := by
  induction p with
  | ret a => exact fun _ => rfl
  | draw q k ih => exact fun s => congrArg (Prog.draw q) (funext fun b => ih b (u b) s)
  | ask x k ih => exact fun s => congrArg₂ Prog.bind (e x s u.1) (funext fun r => ih r.1 (u.2 _) r.2)
variable {ρ : Row} {W : World ρ.n} {O : Type} {Rep : O → Type}
def Sent (c : (O ⊕ Send ρ W) ⊕ _root_.Empty) : Prop := ∃ y, c = .inl (.inr y)
theorem sent_send (y : Send ρ W) : Each Sent (send (Rep := Rep) y) := ⟨⟨y, rfl⟩, fun _ => trivial⟩
theorem sent_map {p : Model.Below ρ W Rep α} (f : α → β) (h : Each Sent p) : Each Sent (f <$> p) := h.bind fun _ => trivial
theorem sent_fresh (m s) : Each Sent (fresh (ρ := ρ) (W := W) (Rep := Rep) m s) := (sent_send _).bind fun _ => trivial
theorem sent_relay (y : Model.Move ρ W) (s) : Each Sent (Model.relay (Rep := Rep) y s) := by
  rcases y with p | j | ⟨m, r⟩ | ⟨j, r⟩ | ⟨j, gid⟩ | ⟨m, _ | _ | _ | _⟩ <;> simp only [Model.relay]
  · split_ifs
    · exact sent_map _ (sent_send _)
    · trivial
  · exact sent_map _ (sent_send _)
  · exact sent_map _ (sent_send _)
  · exact sent_map _ (sent_send _)
  · exact fun _ => sent_map _ (sent_send _)
  · exact sent_fresh ..
  · split
    · refine (sent_send _).bind fun r => ?_
      cases r
      · trivial
      · exact (sent_fresh ..).bind fun _ => trivial
    · trivial
  · split
    · exact sent_map _ (sent_send _)
    · trivial
  · split
    · exact sent_map _ (sent_send _)
    · trivial
open Rime.Shake.Swing
theorem right_congr {G Z₁ Z₀ : Type} {RG : G → Type} {V₁ : Z₁ → Type} {V₀ : Z₀ → Type}
    {g g' : (c : G ⊕ Z₀ ⊕ Z₁) → Prog Z V (Two RG (Two V₀ V₁) c)} {p : Prog (G ⊕ Z₁) (Two RG V₁) β}
    (e : p.via (shift g) = p.via (shift g')) : (right p).via g = (right p).via g' :=
  (via_right ..).trans (e.trans (via_right ..).symm)
theorem forward_congr {I' Q' α' I'' Q'' α'' : Type} {R' : Q' → Type} {R'' : Q'' → Type}
    (L : Layer I R α I' R' α') (L' : Layer I' R' α' I'' R'' α'') {g g' : (c : Q'' ⊕ L.Z ⊕ L'.Z) → Prog Z V (Two R'' (Two L.V L'.V) c)}
    (x : Q) (s : L.σ × L'.σ) (c : Q') (back : R' c → R x × L.σ) (h : L.host x s.1 = .ask (.inl c) fun r => .ret (back r))
    (e : (L'.host c s.2).via (shift g) = (L'.host c s.2).via (shift g')) :
    ((L.comp L').host x s).via g = ((L.comp L').host x s).via g' :=
  (via_forward _ _ _ _ _ _ _ h).trans ((congrArg _ e).trans (via_forward _ _ _ _ _ _ _ h).symm)
theorem chain_congr (C : Whole.Coding (signer ρ W)) (use : Bool)
    {g g' : (c : Shell.Sg (setting ρ W) ⊕ (chain C use).Z) → Prog Z V (Two (Signing W.identity (HonestParty (setting ρ W))) (chain C use).V c)}
    (e : shift (shift (shift (shift g))) = shift (shift (shift (shift g')))) :
    (∀ y s, ((chain C use).host (.inr y) s).via g = ((chain C use).host (.inr y) s).via g') ∧
    ∀ f s, ((chain C use).last f s).via g = ((chain C use).last f s).via g' := by
  refine ⟨fun y s => (Hop.via_map ..).trans (Eq.trans (congrArg _ ?_) (Hop.via_map ..).symm), fun f s => ?_⟩
  · refine (Hop.via_serve ..).trans (Eq.trans (Each.serve ?_ (sent_relay y s.1) _) (Hop.via_serve ..).symm)
    rintro _ t ⟨y, rfl⟩
    refine right_congr (forward_congr _ _ _ _ _ _ rfl (forward_congr _ _ _ _ _ _ rfl
      (forward_congr _ _ _ _ y.call (fun r => (r, kept y r t.2.2.1)) (by cases y <;> rfl) ?_)))
    exact congrArg (Prog.via · _) e
  · have u (p : Shell.Full (signer ρ W) (Option (Shell.Forged (setting ρ W)))) :
        (right (right (right (right p)))).via g = (right (right (right (right p)))).via g' :=
      right_congr (right_congr (right_congr (right_congr (congrArg (Prog.via · _) e))))
    cases use <;> exact u _
end Rime.Shake.Grounding
