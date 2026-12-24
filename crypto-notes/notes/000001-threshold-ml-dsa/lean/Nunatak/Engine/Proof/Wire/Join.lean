import Nunatak.Engine.Proof.Wire.Top
import Nunatak.Engine.Proof.Join
/-! # The counts of the forger of the ideal link, and the claims joined -/
noncomputable section
namespace Nunatak.Engine.Wire
open Classical Function Common Nunatak.Protocol
variable {W : World} {F : Field₂} {M : EtaMac} {L : ℕ}

section Counts
variable {o : FAsk F M W → Bool}
/-- The class on the calls of the layer: its asks of the real game. -/
def above (o : FAsk F M W → Bool) : FAsk F M W ⊕ Hash → Bool | .inl y => o y | .inr _ => false
theorem calls_hash (y : Hash) : (askHash (W := W) (F := F) (M := M) y).Calls (above o) 0 := Prog.Calls.call_zero rfl 0
theorem calls_real (x : RAsk F M) : (askReal (W := W) x).Calls (above o) (o (.inr x)).toNat := Prog.Calls.call (o := above o) _
variable (C : Code F M L) (c : Corruption) (Fw : PairKey → Sid → Record F M L) (keys : Party → PairKey)
theorem calls_wrap (k) (P : Sid → Signer → Fin 1025 → Fin L → Fin 256) (v b) :
    (wrap C (askHash (W := W)) k (fun nm i j => pure (P nm i j)) v b).Calls (above o) 0 :=
  (calls_hash _).bind fun _ => (calls_hash _).bind fun _ => Prog.Calls.pure _ 0
theorem calls_unwrap (k) (P : Sid → Signer → Fin 1025 → Fin L → Fin 256) (v x) :
    (unwrap C (askHash (W := W)) k (fun nm i j => pure (P nm i j)) v x).Calls (above o) 0 :=
  .ite ((calls_hash _).bind fun _ => (calls_hash _).bind fun _ => Prog.Calls.pure _ 0) (.pure _ 0)
variable (hv : ∀ i, o (.inr (.view i)) = false) (hs : ∀ i, o (.inr (.spoil i)) = false)
include hv in
theorem calls_answer (i y S) : (shownAnswer (W := W) c C Fw keys i y S).Calls (above o) 0 := by
  refine Prog.Calls.bind_le (b := 0) (calls_real (.view i)) (fun _ => ?_) (by simp [hv])
  split
  · exact .ite ((calls_wrap C _ _ _ _).bind fun _ => .pure _ 0) fun _ => trivial
  · trivial
include hv hs in
theorem calls_layer (x S) : (layer (W := W) c C Fw keys x S).Calls (above o) (1 * (back o x).toNat) := by
  rw [one_mul]
  have sp : ∀ i m, (do askReal (.spoil i); pure (none, S) : LinkProg W F M (Option (Option Bytes × Bool) × Shown)).Calls (above o) m :=
    fun i m => Prog.Calls.bind_le (b := 0) (calls_real (.spoil i)) (fun _ => .pure _ 0) (by simp [hs])
  rcases x with y | (⟨sd, T⟩ | ⟨k, i, x⟩) | ⟨y, hy⟩ | ⟨i, x, mac⟩ | ⟨i, x⟩
  · exact (Prog.Calls.call (o := above o) _).map
  · exact (calls_hash _).map
  · exact (Prog.Calls.call (o := above o) _).bind fun _ => (calls_hash _).map
  · exact (calls_real y).map
  · exact (calls_real _).bind fun _ => calls_answer C c Fw keys hv ..
  refine Prog.Calls.bind_le (calls_real (.view i)) (fun v => ?_) (by rw [hv]; exact (Nat.zero_add _).le)
  cases v with
  | none => trivial
  | some v =>
    refine .ite (.ite (Prog.Calls.bind_le (calls_unwrap C _ _ _ _) (fun r => ?_) (Nat.zero_add _).le) (.ite ?_ (sp ..))) (.pure _ _)
    · cases r with
      | none => exact sp ..
      | some b =>
        refine Prog.Calls.bind_le (calls_real (.body i b)) (fun _ => calls_answer C c Fw keys hv ..) ?_
        cases e : o (.inr (.body i b))
        · simp
        · simp [back, show ∃ b, o (.inr (.body i b)) = true from ⟨b, e⟩]
    · refine Prog.Calls.bind_le (calls_real (.relay i)) (fun _ => calls_answer C c Fw keys hv ..) ?_
      cases e : o (.inr (.relay i)) <;> simp [back, e]
end Counts
theorem passes : Passes := by
  intro W F M L C Fw c B o m hv hs h y
  have h1 := ((h y.2).serve (calls_layer C c Fw y.1 hv hs) fun _ => none).map (f := Prod.fst)
  have h2 := (h1.serve (o' := o) (k := 1) (h := keeps Hash.ν) (fun x T => by
    rcases x with x | x
    · rw [one_mul]; exact (Prog.Calls.call (o := o) x).map
    · simp only [keeps]; split
      · trivial
      · exact fun _ => trivial) fun _ => none).map (f := Prod.fst)
  rw [one_mul, one_mul] at h2
  exact h2
theorem joined_of (core : Core) : Joined := by
  intro _ H expandA F M L C Fw strong c B n q h
  have h1 := realizes (.plain H expandA) F M L C Fw strong c B n q h
  have h2 := core H expandA F M (seeds Fw) strong c (toLink c C Fw B)
  simp only [badGame] at h2 ⊢
  linarith
theorem bounded_of (j : Joined) (bb : BadBound) : Bounded := by
  intro _ H expandA F M L C Fw strong c B n q b h w
  have p := fun o m hv hs hx => passes _ F M L C Fw c B o m hv hs hx
  have h1 := j H expandA F M L C Fw strong c B n q h
  have h2 := bb H expandA F M (seeds Fw) strong c (toLink c C Fw B) b fun y =>
    ⟨p _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (w x).1) y, p _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (w x).2.1) y,
      p _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (w x).2.2.1) y, p _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (w x).2.2.2.1) y,
      p _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (w x).2.2.2.2.1) y,
      p _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (w x).2.2.2.2.2.1) y,
      p _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (w x).2.2.2.2.2.2.1) y,
      p _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (w x).2.2.2.2.2.2.2.1) y,
      p _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (w x).2.2.2.2.2.2.2.2.1) y,
      p _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (w x).2.2.2.2.2.2.2.2.2) y⟩
  simp only at h1 h2 ⊢
  linarith
theorem toLink_requests {C : Code F M L} {Fw : PairKey → Sid → Record F M L} {c : Corruption} {B : Forger F M W} {N : ℕ}
    (h : B.Requests N) : (toLink c C Fw B).Requests N :=
  passes W F M L C Fw c B _ N (fun _ => rfl) (fun _ => rfl) fun x => (h x).of_le fun q hq => by
    rcases q with y | (_ | _) | ⟨y, hy⟩ | _ | _
    all_goals first | cases hq | (cases y <;> first | exact hq | cases hq) | simp [back] at hq
theorem unforgeable_of (j : Joined) (pu : Protocol.Unforgeable) : Unforgeable := by
  intro _ H expandA F M L C Fw c N Lp n q B h hN hL
  have h1 := j H expandA F M L C Fw false c B n q h
  have h2 := pu H expandA M c N Lp _ (sim_requests (c := c) (Fpr := seeds Fw) (toLink_requests (C := C) (Fw := Fw) (c := c) hN)) hL
  simp only at h1 h2 ⊢
  linarith
theorem strongUnforgeable_of (j : Joined) (pu : Protocol.StrongUnforgeable) : StrongUnforgeable := by
  intro _ H expandA F M L C Fw c N Lp n q B h hN hL
  have h1 := j H expandA F M L C Fw true c B n q h
  have h2 := pu H expandA M c N Lp _ (sim_requests (c := c) (Fpr := seeds Fw) (toLink_requests (C := C) (Fw := Fw) (c := c) hN)) hL
  simp only at h1 h2 ⊢
  linarith
end Nunatak.Engine.Wire
