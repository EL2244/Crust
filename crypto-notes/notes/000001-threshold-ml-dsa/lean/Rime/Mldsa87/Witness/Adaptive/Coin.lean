import Rime.Mldsa87.Proof.Adaptive.GuessBase
import Rime.Mldsa87.Witness.Adaptive.Spec
open Rime.Mldsa87.MaskedForm.Model Rime.Mldsa87.MaskedForm.Model.Adaptive
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Witness.Adaptive
open Classical Finset Function Shared.Games Shared.GamesRime Common

theorem bytes_inj {n m : ℕ} (e : B n = B m) : n = m := by
  have := Fintype.card_congr (Equiv.cast e)
  simpa using this
theorem cast_bytes {n m : ℕ} (e : B n = B m) (b : B n) : B.bytes (cast e b) = b.bytes := by
  obtain rfl := bytes_inj e; rfl
theorem coins : Coins := fun n b => by
  unfold coin; rw [dif_pos ⟨n, rfl⟩]; exact cast_bytes _ b

section
variable {Q Q' α β ι : Type} {R : Q → Type} {R' : Q' → Type}
def Draws (P : Type → Prop) : Prog Q R α → Prop
  | .ret _ => True
  | .draw (β := γ) _ k => P γ ∧ ∀ b, Draws P (k b)
  | .ask _ k => ∀ r, Draws P (k r)
theorem Draws.onBytes {p : Prog Q R α} (h : Draws (fun γ => ∃ n, γ = B n) p) : OnBytes p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ⟨h.1, fun b => ih b (h.2 b)⟩
  | ask y k ih => exact fun r => ih r (h r)
theorem drawn_none {p : Prog Q R α} (h : Draws (fun _ => False) p) : drawn p = (·, []) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact h.1.elim
  | ask y k ih => exact congrArg _ (funext fun r => ih r (h r))
variable {P : Type → Prop}
theorem d_pure (a : α) : Draws P (pure a : Prog Q R α) := trivial
theorem d_call (y : Q) : Draws P (call y : Prog Q R _) := fun _ => trivial
theorem d_bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Draws P p) (h' : ∀ a, Draws P (f a)) : Draws P (p >>= f) := by
  show Draws P (p.bind f)
  induction p with
  | ret a => exact h' a
  | draw q k ih => exact ⟨h.1, fun b => ih b (h.2 b)⟩
  | ask y k ih => exact fun r => ih r (h r)
theorem d_map {p : Prog Q R α} (f : α → β) (h : Draws P p) : Draws P (f <$> p) := d_bind h fun _ => trivial
theorem d_each {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, Draws P (f i)) : Draws P (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact d_bind (h 0) fun _ => d_bind (ih fun _ => h _) fun _ => trivial
theorem d_via {p : Prog Q R α} {g : (y : Q) → Prog Q' R' (R y)} (h : Draws P p) (h' : ∀ y, Draws P (g y)) : Draws P (p.via g) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ⟨h.1, fun b => ih b (h.2 b)⟩
  | ask y k ih => exact d_bind (h' y) fun r => ih r (h r)
theorem d_ite (c : Prop) [Decidable c] {p q : Prog Q R α} (h : Draws P p) (h' : Draws P q) : Draws P (if c then p else q) := by
  split <;> assumption
theorem d_elim (o : Option ι) {p : Prog Q R α} {f : ι → Prog Q R α} (h : Draws P p) (h' : ∀ a, Draws P (f a)) :
    Draws P (o.elim p f) := by cases o <;> simp only [Option.elim] <;> first | exact h | exact h' _
end

section
variable {G : Setting} {T : Signer G} {P : Type → Prop} {α β ι : Type}
structure Step (P : Type → Prop) (p : Y T α) : Prop where d : Draws P p.run
theorem s_pure (a : α) : Step P (pure a : Y T α) := ⟨trivial⟩
theorem s_failure : Step P (failure : Y T α) := ⟨trivial⟩
theorem s_H (y : Point G) : Step P (H (T := T) y) := ⟨fun _ => trivial⟩
theorem s_expand (r : Key) : Step P (expandA (T := T) r) := ⟨fun _ => trivial⟩
theorem s_need (o : Option α) : Step P (need (T := T) o) := ⟨trivial⟩
theorem s_bind {p : Y T α} {f : α → Y T β} (h : Step P p) (h' : ∀ a, Step P (f a)) : Step P (p >>= f) :=
  ⟨d_bind (p := p.run) h.d fun | some a => (h' a).d | none => trivial⟩
theorem s_map {p : Y T α} (f : α → β) (h : Step P p) : Step P (f <$> p) := by
  rw [map_eq_pure_bind]; exact s_bind h fun _ => s_pure _
theorem s_discard {p : Y T α} (h : Step P p) : Step P (discard p) := s_map _ h
theorem s_ite (c : Prop) [Decidable c] {p q : Y T α} (h : Step P p) (h' : Step P q) : Step P (if c then p else q) := by
  split <;> assumption
theorem s_test (c : Prop) : Step P (test (T := T) c) := s_ite _ (s_pure _) s_failure
theorem s_elim (o : Option ι) {p : Y T α} {f : ι → Y T α} (h : Step P p) (h' : ∀ a, Step P (f a)) : Step P (o.elim p f) := by
  cases o <;> simp only [Option.elim] <;> first | exact h | exact h' _
theorem s_mapM (l : List ι) {f : ι → Y T α} (h : ∀ a, Step P (f a)) : Step P (l.mapM f) := by
  induction l with
  | nil => exact s_pure _
  | cons a l ih => rw [List.mapM_cons]; exact s_bind (h a) fun _ => s_bind ih fun _ => s_pure _
theorem s_all (l : List ι) {f : ι → Y T Unit} (h : ∀ a, Step P (f a)) : Step P (all l f) := by
  induction l with
  | nil => exact s_pure _
  | cons a l ih => exact s_bind (h a) fun _ => ih
theorem s_tries (k : Key) (sid : Dig) (C : PieceSet G) (l : List (Fin 64)) : Step P (pieceTries (T := T) k sid C l) := by
  induction l with
  | nil => exact s_failure
  | cons r l ih => exact s_bind (s_H _) fun _ => s_bind (s_need _) fun _ => s_ite _ (s_pure _) ih
theorem s_piece (k : Key) (sid : Dig) (C : PieceSet G) : Step P (piece (T := T) k sid C) := s_bind (s_H _) fun _ => s_tries ..
theorem s_keyId (k : Key) (sid : Dig) (i j : Party G) : Step P (keyId (T := T) k sid i j) := s_bind (s_H _) fun _ => s_pure _
theorem s_payload (rs : Dig) (i j : Party G) : Step P (dealSeeds (T := T) rs i j) := s_mapM _ fun _ => s_H _
theorem s_view (V : Dig) (k : ℕ) (es : Party G → Entry G) : Step P (view (T := T) V k es) :=
  s_bind (s_mapM _ fun _ => s_H _) fun _ => s_H _
theorem s_unbox (s : Key) (g : Dig) (i : ℕ) (b : Box) : Step P (unbox (T := T) s g i b) :=
  s_bind (s_H _) fun _ => s_bind (s_H _) fun _ => s_bind (s_test _) fun _ => s_pure _
theorem s_load (p : Public G) (i : Party G) (l : List Key) : Step P (load (T := T) p i l) := by
  unfold load
  refine s_bind (s_H _) fun ⟨K, ks⟩ => ?_
  dsimp only
  repeat' with_reducible first
    | exact s_pure _ | exact s_failure | exact s_H _ | exact s_expand _ | exact s_need _ | exact s_test _
    | exact s_piece .. | exact s_keyId .. | exact s_payload .. | exact s_view .. | exact s_unbox ..
    | refine s_bind ?_ fun _ => ?_ | refine s_mapM _ fun _ => ?_ | refine s_all _ fun _ => ?_ | refine s_ite _ ?_ ?_
    | refine s_discard ?_ | refine s_map _ ?_ | refine s_elim _ ?_ fun _ => ?_ | split
theorem s_check (p : Description G) (r : RecoveryData G) : Step P (check (T := T) p r) := by
  unfold check
  repeat' with_reducible first
    | exact s_pure _ | exact s_failure | exact s_H _ | exact s_expand _ | exact s_need _ | exact s_test _
    | exact s_piece .. | exact s_keyId .. | exact s_payload .. | exact s_view .. | exact s_unbox ..
    | refine s_bind ?_ fun _ => ?_ | refine s_mapM _ fun _ => ?_ | refine s_all _ fun _ => ?_ | refine s_ite _ ?_ ?_
    | refine s_discard ?_ | refine s_map _ ?_ | refine s_elim _ ?_ fun _ => ?_ | split
theorem s_recover (p : Description G) (s : Key) (i : Party G) (r : RecoveryData G) : Step P (recover (T := T) p s i r) :=
  s_bind (s_check ..) fun _ => s_bind (s_unbox ..) fun _ => s_bind (s_load ..) fun _ => s_pure _
end
variable {ρ : Row} {W : World ρ.n} {P : Type → Prop}
theorem s_sign (s : Key) (c : String) (m : Dig) (r : Key) : Step P (Model.identitySign (W := W) s c m r) := s_bind (s_H _) fun _ => s_need _
theorem s_round1With (p : Description (setting ρ W)) (s : Key) (i : Fin ρ.n) (pid : Dig) (r : Key) : Step P (round1With p s i pid r) := by
  unfold round1With
  repeat' with_reducible first
    | exact s_pure _ | exact s_failure | exact s_H _ | exact s_expand _ | exact s_need _ | exact s_test _
    | exact s_piece .. | exact s_keyId .. | exact s_payload .. | exact s_view .. | exact s_unbox ..
    | refine s_bind ?_ fun _ => ?_ | refine s_mapM _ fun _ => ?_ | refine s_all _ fun _ => ?_ | refine s_ite _ ?_ ?_
    | refine s_discard ?_ | refine s_map _ ?_ | refine s_elim _ ?_ fun _ => ?_ | split
theorem s_round (x : Tests) (p : Description (setting ρ W)) (s : Key) (i : Fin ρ.n) (a r) : Step P (Model.round x p s i a r) := by
  cases a <;> cases r <;> simp only [Model.round] <;> repeat' with_reducible first
    | exact s_pure _ | exact s_failure | exact s_H _ | exact s_expand _ | exact s_need _ | exact s_test _
    | exact s_piece .. | exact s_keyId .. | exact s_payload .. | exact s_view .. | exact s_unbox .. | exact s_load .. | exact s_sign ..
    | refine s_bind ?_ fun _ => ?_ | refine s_mapM _ fun _ => ?_ | refine s_all _ fun _ => ?_ | refine s_ite _ ?_ ?_
    | refine s_discard ?_ | refine s_map _ ?_ | refine s_elim _ ?_ fun _ => ?_ | split
theorem round1_eq (p : Description (setting ρ W)) (s : Key) (i : Fin ρ.n) : (round1 p s i).run =
    .ask (.h (.description p)) fun pid => .draw (unif Key) fun r => (round1With p s i pid r).run := rfl

section
open Rime.Mldsa87.MaskedForm.Masked
variable (g : Group (Model.setting ρ W)) (a : Share (Model.setting ρ W))
theorem d_steer {Q : Type} {R : Q → Type} {hash : Bytes → Prog Q R Out} (h : ∀ y, Draws P (hash y)) (A t n mu V) :
    Draws P (steer hash A t n mu V) :=
  d_bind (d_each fun _ => d_map _ (h _)) fun _ => d_bind (d_each fun _ => d_map _ (h _)) fun _ => d_pure _
theorem d_values (u salt) : Draws P (values g a u salt) :=
  d_bind (d_call _) fun _ => d_bind (d_each fun _ => d_bind (d_call _) fun _ => d_map _ (d_call _)) fun _ =>
    d_bind (d_call _) fun _ => d_bind (d_call _) fun _ => d_pure _
theorem d_masks (S l) : Draws P (masks a S l) :=
  d_bind (d_each fun _ => d_ite _ (d_map _ (d_call _)) (d_pure _)) fun _ => d_pure _
theorem d_share (S v lb k c) : Draws P (share a S v lb k c) := by
  unfold share Masked.H Masked.own
  with_reducible refine d_bind (d_call _) fun _ => d_bind (d_call _) fun _ => d_ite _ ?_ (d_pure _)
  with_reducible exact d_bind (d_call _) fun _ => d_bind (d_masks a _ _) fun _ => d_pure _
theorem d_offer (h : P Seed) : Draws P (offer (W := W)) := ⟨h, fun _ _ => trivial⟩
theorem d_session (h : P Seed) (y s) : Draws P (session g a y s) := by
  cases y with
  | offer => exact d_bind (d_offer h) fun _ => d_pure _
  | commit u salt =>
    exact d_ite _ (d_bind (d_values g a _ _) fun _ => d_ite _ (d_bind (d_offer h) fun _ => d_pure _) (d_pure _)) (d_pure _)
  | reveal u S cms sum ctx msg =>
    simp only [session]
    split
    · exact d_ite _ (d_ite _ (d_bind (d_bind (d_call _) fun _ => d_bind (d_call _) fun _ => d_pure _) fun _ =>
        d_bind (d_call _) fun _ => d_pure _) (d_pure _)) (d_pure _)
    · exact d_pure _
  | sign u sd =>
    simp only [session]
    split
    · unfold picks Masked.H
      with_reducible refine d_bind (d_each fun _ => d_ite _ (d_call _) (d_pure _)) fun _ => d_ite _ ?_ (d_pure _)
      with_reducible refine d_bind (d_each fun _ => d_steer ?_ _ _ _ _ _) fun _ => d_ite _ ?_ (d_pure _)
      · exact fun _ => d_call _
      with_reducible refine d_bind (d_call _) fun _ => d_bind (d_each fun _ => ?_) fun _ => d_pure _
      with_reducible exact d_elim _ (d_pure _) fun _ => d_share a _ _ _ _ _
    · exact d_pure _
end

theorem bytewise : Bytewise := fun ρ W x p seed j =>
  ⟨Draws.onBytes (by rw [round1_eq]; exact fun _ => ⟨⟨32, rfl⟩, fun _ => (s_round1With ..).d⟩),
    fun _ _ => Draws.onBytes (s_round ..).d, fun _ => Draws.onBytes (s_recover ..).d,
    fun _ => Draws.onBytes ⟨⟨32, rfl⟩, fun _ => (s_sign ..).d⟩,
    fun g a y s => Draws.onBytes (d_via (d_session g _ ⟨48, rfl⟩ y s) fun
      | .h _ => d_call _ | .f _ => d_call _ | .own _ => d_pure _ | .pair .. => d_pure _)⟩
theorem shown : Shown := fun ρ W x p j => ⟨fun seed => by
    rw [round1_eq]
    refine congrArg (Prog.ask _) (funext fun pid => congrArg (Prog.draw _) (funext fun r => ?_))
    rw [drawn_none (s_round1With p seed j pid r).d, map_map', coins 32 r],
  fun ⟨s, B⟩ hp hj => by
    dsimp only at hp hj
    simp only [Adaptive.answer, hp, if_pos hj, map_bind', bind_map']
    refine congrArg _ (funext fun o => ?_)
    show Prog.ret (update B.past j (o.2 ++ B.past j) j) = _
    rw [update_self]; rfl⟩
end Rime.Mldsa87.MaskedForm.Witness.Adaptive
