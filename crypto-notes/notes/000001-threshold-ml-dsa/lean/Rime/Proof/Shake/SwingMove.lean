import Rime.Proof.HashBytes.CleanRare
import Rime.Proof.Shake.SwingRead
open Rime.Model
noncomputable section
namespace Rime.Shake.Swing
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen
variable {ρ : Row} {σ α β VK Q Z S S' : Type} {R : Q → Type} {V : Z → Type} {W₀ : World ρ.n} {lab : Key ↪ VK}
def Asks (ok : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True | .draw _ k => ∀ b, Asks ok (k b) | .ask x k => ok x ∧ ∀ r, Asks ok (k r)
theorem Asks.bind {ok : Q → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (h : Asks ok p) (h' : ∀ a, Asks ok (f a)) : Asks ok (p >>= f) := by
  induction p with
  | ret a => exact h' a
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem serve_move {ok : Q → Prop} {h : (x : Q) → S → Prog Z V (R x × S)} {h' : (x : Q) → S' → Prog Z V (R x × S')} {f : S → S'}
    (e : ∀ x s, ok x → h' x (f s) = (fun r => (r.1, f r.2)) <$> h x s) {p : Prog Q R α} (a : Asks ok p) (s : S) :
    p.serve h' (f s) = (fun r => (r.1, f r.2)) <$> p.serve h s := by
  induction p generalizing s with
  | ret _ => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b (a b) s)
  | ask x k ih =>
    show (h' x (f s) >>= fun r => (k r.1).serve h' r.2) = _ <$> (h x s >>= fun r => (k r.1).serve h r.2)
    rw [e x s a.1, _root_.map_bind, bind_map_left]
    exact congrArg _ (funext fun r => ih r.1 (a.2 _) r.2)
theorem leaves_bind {A : α → Prop} {B : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (h : Leaves A p) (h' : ∀ a, A a → Leaves B (f a)) :
    Leaves B (p >>= f) := by
  induction p with
  | ret a => exact h' a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem leaves_all (p : Prog Q R α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask x k ih => exact ih
theorem serve_keeps {ok : Q → Prop} {h : (x : Q) → S → Prog Z V (R x × S)} {D : S → Prop}
    (e : ∀ x s, ok x → D s → Leaves (D ·.2) (h x s)) {p : Prog Q R α} (a : Asks ok p) (s : S) (d : D s) : Leaves (D ·.2) (p.serve h s) := by
  induction p generalizing s with
  | ret _ => exact d
  | draw q k ih => exact fun b => ih b (a b) s d
  | ask x k ih => exact leaves_bind (e x s a.1 d) fun r c => ih r.1 (a.2 _) r.2 c
def Unnamed {W : World ρ.n} {O : Type} : (O ⊕ Send ρ W) ⊕ _root_.Empty → Prop
  | .inl (.inr (.name ..)) => False | .inl (.inr _) => True | _ => False
theorem relay_asks {W : World ρ.n} {O : Type} {Rep : O → Type} (y : Model.Move ρ W) (n : ∀ p, y ≠ .name p) (L : Links) :
    Asks Unnamed (Model.relay (Rep := Rep) y L) := by
  have f (m s) : Asks Unnamed (fresh (ρ := ρ) (W := W) (Rep := Rep) m s) := ⟨trivial, fun _ => trivial⟩
  rcases y with p | j | ⟨m, r⟩ | ⟨j, r⟩ | ⟨j, gid⟩ | ⟨m, _ | ⟨hd, salt⟩ | _ | _⟩
  · exact (n p rfl).elim
  iterate 3 exact ⟨trivial, fun _ => trivial⟩
  · exact fun _ => ⟨trivial, fun _ => trivial⟩
  · exact ⟨trivial, fun _ => trivial⟩
  · rw [Model.relay]; split
    · refine ⟨trivial, fun r => ?_⟩
      cases r with
      | none => trivial
      | some y => exact (f ..).bind fun _ => trivial
    · trivial
  all_goals rw [Model.relay]; split; exacts [⟨trivial, fun _ => trivial⟩, trivial]
theorem other_of {W : World ρ.n} {O : Type} {y : Send ρ W} (h : Unnamed (O := O) (.inl (.inr y))) : Other y.call := by
  cases y <;> first | exact h.elim | trivial | exact ⟨_, _, rfl⟩
variable {C : Whole.Coding (signer ρ (marked W₀ lab σ))} (use : Bool) (τ : Equiv.Perm VK)
def moveRest (s : Rest ρ (marked W₀ lab σ)) : Rest ρ (marked W₀ lab σ) :=
  ((), (), s.2.2.1, moveNow (G := setting ρ (marked W₀ lab σ)) τ s.2.2.2)
abbrev All (ρ : Row) (W : World ρ.n) := Links × Rest ρ W
def moveAll (s : All ρ (marked W₀ lab σ)) : All ρ (marked W₀ lab σ) := (s.1, moveRest τ s.2)
variable (C) in
def low' (c : (Whole.Hash ⊕ Send ρ (marked W₀ lab σ)) ⊕ _root_.Empty) (s : Rest ρ (marked W₀ lab σ)) :
    Prog Ground (GroundAns C) (Two (Lower ρ (marked W₀ lab σ) (Whole.Hash.Ans C.L)) Nothing c × Rest ρ (marked W₀ lab σ)) := lowHost C use c s
theorem low_send (y : Send ρ (marked W₀ lab σ)) (s) : low' C use (.inl (.inr y)) s = step C y s := lowHost_send ..
variable (C) in
def flat (y : Model.Move ρ (marked W₀ lab σ)) (s : All ρ (marked W₀ lab σ)) : Prog Ground (GroundAns C) (y.Reply × All ρ (marked W₀ lab σ)) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (Model.relay (Rep := Whole.Hash.Ans C.L) y s.1).serve (low' C use) s.2
theorem chain_flat (y s) : grounded C use ((chain C use).host (.inr y) s) = flat C use y s := chain_host ..
variable (C) in
def ends (i : HonestParty (setting ρ (marked W₀ lab σ))) (f : Model.Output ρ (marked W₀ lab σ)) (s : All ρ (marked W₀ lab σ)) :
    Prog Ground (GroundAns C) Bool :=
  (fun o => decide (∃ y ∈ o, y.1 = i)) <$> (Shell.low (Shell.found (handed use f s.2.2.2.1) s.2.2.2.2)).via (reading C)
theorem found_ends (i f s) : found C use i f s = ends C use i f s := congrArg _ (chain_last ..)
variable (h : Pair (G := setting ρ (marked W₀ lab σ)) τ (fun c => (reading C c).via (ren C τ)) (reading C))
include h
theorem host_move (y : Model.Move ρ (marked W₀ lab σ)) (n : ∀ p, y ≠ .name p) (s) :
    flat C use y (moveAll τ s) = (fun r => (r.1, moveAll τ r.2)) <$> (flat C use y s).via (ren C τ) := by
  rw [flat, flat, via_map, via_serve, Functor.map_map]
  refine (congrArg _ (serve_move (f := moveRest τ) (h := fun x s => (low' C use x s).via (ren C τ)) (fun x s o => ?_)
    (relay_asks y n s.1) s.2)).trans (Functor.map_map ..)
  rcases x with (_ | x) | _
  · exact o.elim
  · rw [low_send, low_send, step, step, via_map, via_via, Functor.map_map]
    exact (congrArg _ (h.serve s.2.2.2 x.call (other_of o))).trans (Functor.map_map ..)
  · exact o.elim
omit h in
theorem name_move (p : Description (setting ρ (marked W₀ lab σ))) (s) : flat C use (.name (turn (G := setting ρ (marked W₀ lab σ)) τ p)) (moveAll τ s) =
    (fun r => (r.1, moveAll τ r.2)) <$> (flat C use (.name p) s).via (ren C τ) := by
  rw [flat, flat, Model.relay, Model.relay]
  by_cases l : p.name.length < 256
  · rw [dif_pos l, dif_pos (show (turn (G := setting ρ (marked W₀ lab σ)) τ p).name.length < 256 from l), serve_map, serve_map, send, send,
      serve_call, serve_call, low_send, low_send, step, step]
    simp only [via_map, via_via, Functor.map_map]
    exact (congrArg _ (serve_name (K := fun c => (reading C c).via (ren C τ)) s.2.2.2.2 p)).trans (Functor.map_map ..)
  · rw [dif_neg l, dif_neg (show ¬ (turn (G := setting ρ (marked W₀ lab σ)) τ p).name.length < 256 from l)]; rfl
theorem ends_move (i f s) : ends C use i f (moveAll τ s) = (ends C use i f s).via (ren C τ) := by
  rw [ends, ends, via_map, via_via]
  exact congrArg _ (h.found ..)
omit h
def Dead {G : Setting} {T : Signer G} (s : Shell.Now T) : Prop := s.1.description = none ∧ s.1.runs = [] ∧ s.2.forged = none
theorem serve_dead {G : Setting} {T : Signer G} (s : Shell.Now T) (d : Dead s) (x : Call T) (o : Other x) :
    Leaves (Dead ·.2) (Shell.serve x s) := by
  obtain ⟨⟨a, b, c, e, f, g, k, l⟩, u, v, y⟩ := s
  obtain ⟨rfl, rfl, rfl⟩ := d
  cases x with
  | ora _ => exact o.elim
  | name _ => exact o.elim
  | start i => exact ⟨rfl, rfl, rfl⟩
  | recover i r => exact ⟨rfl, rfl, rfl⟩
  | step m r => cases r <;> exact ⟨rfl, rfl, rfl⟩
  | request n j x =>
    refine Whole.leaves_fmap (A := fun r => r.2.description = none ∧ r.2.runs = []) (Whole.leaves_through (Whole.leaves_through ?_ _) _)
      fun r c => ⟨c.1, c.2, rfl⟩
    simp only [Rime.answer]
    split
    · exact Whole.leaves_fmap (leaves_all _) fun _ _ => ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  | away i x =>
    obtain ⟨gid, rnd, rfl⟩ := o
    show Leaves _ (Shell.work' _ _)
    simp only [Shell.work']
    split_ifs
    · exact leaves_bind (leaves_all _) fun _ _ => leaves_bind (leaves_all _) fun _ _ => ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
theorem host_dead (y : Model.Move ρ (marked W₀ lab σ)) (n : ∀ p, y ≠ .name p) (s) (d : Dead s.2.2.2.2) :
    Leaves (fun r => Dead r.2.2.2.2.2) (flat C use y s) := by
  refine Whole.leaves_fmap (serve_keeps (D := fun s : Rest ρ (marked W₀ lab σ) => Dead s.2.2.2) (fun x s o d => ?_)
    (relay_asks y n s.1) s.2 d) fun _ c => c
  rcases x with (_ | x) | _
  · exact o.elim
  · rw [low_send]
    exact Whole.leaves_fmap (Whole.leaves_through (serve_dead _ d _ (other_of o)) _) fun _ c => c
  · exact o.elim
theorem ends_dead (i f) (s : All ρ (marked W₀ lab σ)) (d : Dead s.2.2.2.2) : ends C use i f s = pure false := by
  rw [ends, Shell.found, d.2.2, d.1]
  exact congrArg Prog.ret (decide_eq_false nofun)
end Rime.Shake.Swing
