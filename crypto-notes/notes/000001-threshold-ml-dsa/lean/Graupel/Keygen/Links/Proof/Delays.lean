import Graupel.Keygen.Links.Proof.Plan
import Common.Channels.Proof.LayerBase
/-! # An ideal commitment may get its value at the opening -/
noncomputable section
namespace Graupel.Keygen.Links
open Classical Function Common Whole
open Common.Channels (Cp Only)
open MoulinUnaided (Bits shareBits)

theorem cp_serve {Q Q' α ω σ : Type} {R : Q → Type} {R' : Q' → Type} {h : Hosting R' σ} {k k' : (x : Q) → ω → Prog Q' R' (R x × ω)}
    {I : ω → σ → σ → Prop} (hk : ∀ x w s s', I w s s' →
      Cp (fun r r' => r.1 = r'.1 ∧ I r.1.2 r.2 r'.2) (lawWith h (k x w) s) (lawWith h (k' x w) s')) (p : Prog Q R α) {w s s'} (i : I w s s') :
    Cp (fun r r' => r.1 = r'.1 ∧ I r.1.2 r.2 r'.2) (lawWith h (p.serve k w) s) (lawWith h (p.serve k' w) s') := by
  induction p generalizing w s s' with
  | ret a => exact Coupled.pure ⟨rfl, i⟩
  | draw p f ih => exact Cp.same p fun b => ih b i
  | ask x f ih => exact (hk x w s s' i).seq fun a b e => e.1 ▸ ih a.1.1 e.2

namespace Named
variable {Id Nm M : Type} [LinearOrder Id] [AddCommGroup M] [Fintype M] {H : Finset Id} {s : Real Id Nm M}
/-- The message of i in round ι does not change any more. -/
def Settled (H : Finset Id) (s : Real Id Nm M) (ι : ℕ) (i : Id) : Prop := ¬ (i ∈ H ∧ s.2 ι i = none)
theorem Settled.keeps {ι i} (h : Settled H s ι i) {x r} (hr : r ∈ (real H x s).support) : r.2.2 ι i = s.2 ι i := by
  cases x with
  | reveal => cases (PMF.mem_support_pure_iff _ _).1 hr; rfl
  | fix ι' j n x =>
    rw [real] at hr; split_ifs at hr with c
    · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      by_cases e : ι = ι'
      · subst e; simp only [update_self]; exact update_of_ne (by rintro rfl; exact h c) ..
      · simp only [update_of_ne e]
    · cases (PMF.mem_support_pure_iff _ _).1 hr; rfl
theorem settles {ι i n x r} (hr : r ∈ (real H (.fix ι i n x) s).support) : Settled H r.2 ι i := by
  rw [real] at hr; split_ifs at hr with c
  · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    simp [Settled]
  · cases (PMF.mem_support_pure_iff _ _).1 hr; exact c
end Named

namespace Vows
variable {Cx Id Rnd Fp W : Type} [Fintype Rnd] [Inhabited Rnd] [Fintype Fp] [Inhabited Fp] [AddCommGroup W] [Fintype W]
  (v : State Cx Id Rnd Fp W)
/-- The state with no values of commitments, and the value of the commitment of i. -/
def forget : State Cx Id Rnd Fp W := (v.1, fun i => (v.2 i).map fun y => (y.1, y.2.1, none, y.2.2.2))
def held (i : Id) : Option W := (v.2 i).bind (·.2.2.1)
omit [Fintype Rnd] [Inhabited Rnd] [Fintype Fp] [Inhabited Fp] [AddCommGroup W] [Fintype W] in
theorem forget_update (t i c y x o) : (t, update (forget v).2 i (some (c, y, none, o))) = forget (t, update v.2 i (some (c, y, x, o))) :=
  Prod.ext rfl (funext fun j => by by_cases e : j = i <;> simp [forget, e])
omit [Fintype Rnd] [Inhabited Rnd] [Fintype Fp] [Inhabited Fp] [AddCommGroup W] [Fintype W] in
theorem held_update (t i c y x o j) : held (t, update v.2 i (some (c, y, x, o))) j = if j = i then x else held v j := by
  by_cases e : j = i <;> simp [held, e]
theorem vow_late (c i x) : Cp (fun r r' => r.1 = r'.1 ∧ r'.2 = forget r.2 ∧ ∀ j, held r.2 j = held v j ∨ j = i ∧ held r.2 j = x)
    (host false (.vow c i x) v) (host false (.vow c i none) (forget v)) := by
  cases e : v.2 i with
  | none =>
    simp only [host, e, show (forget v).2 i = none by simp [forget, e]]
    exact Cp.maps _ fun y _ => ⟨rfl, forget_update .., fun j => by by_cases e : j = i <;> simp [held_update, e]⟩
  | some y =>
    simp only [host, e, show (forget v).2 i = some (y.1, y.2.1, none, y.2.2.2) by simp [forget, e]]
    exact Coupled.pure ⟨rfl, rfl, fun _ => .inl rfl⟩
theorem reveal_late (i x) (hx : ∀ x' ∈ held v i, x' = x) : Cp (fun r r' => r.1 = r'.1 ∧ r'.2 = forget r.2 ∧ held r.2 = held v)
    (host false (.reveal i x) v) (host false (.reveal i x) (forget v)) := by
  rcases e : v.2 i with _ | ⟨c, y, x', _ | r⟩
  · simp only [host, e, show (forget v).2 i = none by simp [forget, e]]
    exact Coupled.pure ⟨rfl, rfl, rfl⟩
  · have k : held v i = x' := by simp [held, e]
    have : x'.getD x = x := by cases x'; exacts [rfl, hx _ k]
    simp only [host, e, this, show (forget v).2 i = some (c, y, none, none) by simp [forget, e]]
    exact Cp.maps _ fun r _ => ⟨rfl, forget_update .., funext fun j => by by_cases e : j = i <;> simp [held_update, e, k]⟩
  · simp only [host, e, show (forget v).2 i = some (c, y, none, some r) by simp [forget, e]]
    exact Coupled.pure ⟨rfl, rfl, rfl⟩
end Vows

namespace Late
variable {Λ : Tools} {N : ℕ} {C : Finset Party}
abbrev Pads (Λ : Tools) := Named.Real Party (Λ.KeyName × Λ.Hist) Padded
abbrev Coms := Vows.State Digest Party Digest Digest Bits
abbrev State (Λ : Tools) := Tab (Two Oracle.Ans Stream.Ans) × (Λ.Paired Λ.Name Λ.Hist → Option Key) × Pads Λ × Coms ×
  (Digest × Party × Digest → Option Vow) × Tab (Tools.Secret.Ans Λ (S := Λ.Name) (D := Λ.Hist))
variable (N C) in
def hosts : Hosting (Piece.Ans Λ) (State Λ) := parts false false (Named.real (honest N C)) Prints.real Plant.real
variable (N C) in
/-- The value of a commitment is the one that the opening computes. -/
def Pend (z : Party → Option Padded) (p : Pads Λ) (v : Party → Option Bits) : Prop := ∀ i, ∀ x ∈ v i, ∃ y ∈ z i,
  x = shareBits ((p.2 31 i).getD 0 + y).2.2.2 ∧ Named.Settled (honest N C) p 31 i
variable (N C) in
def Inv (z : Party → Option Padded) (s s' : State Λ) : Prop :=
  s' = (s.1, s.2.1, s.2.2.1, Vows.forget s.2.2.2.1, s.2.2.2.2) ∧ Pend N C z s.2.2.1 (Vows.held s.2.2.2.1)
/-- Calls that neither commit nor open. -/
def Safe : Piece Λ → Prop
  | .inr (.inr (.inr (.inl (.vow ..)))) | .inr (.inr (.inr (.inl (.reveal ..)))) => False
  | _ => True
variable {z : Party → Option Padded} {s s' : State Λ} {w : Lay Λ} {α β : Type}
theorem safe (x : Piece Λ) (s s' : State Λ) (hx : Safe x) (i : Inv N C z s s') :
    Cp (fun r r' => r.1 = r'.1 ∧ Inv N C z r.2 r'.2) (hosts N C x s) (hosts N C x s') := by
  obtain ⟨rfl, i⟩ := i
  rcases x with x | x | x | (x | _ | _) | x <;> try exact hx.elim
  all_goals simp only [hosts, parts, both, Vows.host, PMF.map_comp]
  case inr.inr.inl =>
    exact Cp.maps _ fun r hr => ⟨rfl, rfl, fun j x hx => let ⟨y, a, b, c⟩ := i j x hx
      ⟨y, a, c.keeps hr ▸ b, fun k => c ⟨k.1, (c.keeps hr).symm.trans k.2⟩⟩⟩
  all_goals exact Cp.maps _ fun r _ => ⟨rfl, rfl, i⟩
theorem run {p : Pieces Λ α} (hp : Only Safe p) (i : Inv N C z s s') :
    Cp (fun r r' => r.1 = r'.1 ∧ Inv N C z r.2 r'.2) (lawWith (hosts N C) p s) (lawWith (hosts N C) p s') := Cp.run safe hp i
variable (N C) in
abbrev Out (r r' : (β × Lay Λ) × State Λ) : Prop := r.1 = r'.1 ∧ Inv N C r.1.2.vowed r.2 r'.2
theorem kept {p : Pieces Λ α} {f : α → β} (i : Inv N C w.vowed s s') (hp : Only Safe p) :
    Cp (Out N C) (lawWith (hosts N C) ((fun y => (f y, w)) <$> p) s) (lawWith (hosts N C) ((fun y => (f y, w)) <$> p) s') := by
  rw [lawWith_map, lawWith_map]
  exact Coupled.map ((run hp i).imp fun _ _ h => ⟨by rw [h.1], h.2⟩)
theorem law_vowing (x) (f : _ → β) : lawWith (hosts N C) (f <$> vowing x) s =
    (Vows.host false x s.2.2.2.1).map fun r => (f r.1, s.1, s.2.1, s.2.2.1, r.2, s.2.2.2.2) := by
  rw [lawWith_map, show vowing x = call (R := Piece.Ans Λ) (.inr (.inr (.inr (.inl x)))) from rfl, lawWith_call]
  simp only [hosts, parts, both, PMF.map_comp]; rfl
theorem both_vow {x x'} {f : _ → β × Lay Λ} {f' : _ → β × Lay Λ} (c : Cp (fun r r' => Out N C (f r.1, s.1, s.2.1, s.2.2.1, r.2, s.2.2.2.2)
    (f' r'.1, s'.1, s'.2.1, s'.2.2.1, r'.2, s'.2.2.2.2)) (Vows.host false x s.2.2.2.1) (Vows.host false x' s'.2.2.2.1)) :
    Cp (Out N C) (lawWith (hosts N C) (f <$> vowing x) s) (lawWith (hosts N C) (f' <$> vowing x') s') := by
  rw [law_vowing, law_vowing]; exact Coupled.map c
theorem law_reveal (ι i) (f : Padded → Pieces Λ β) : lawWith (hosts N C) (padding (.reveal ι i) >>= f) s =
    lawWith (hosts N C) (f ((s.2.2.1.2 ι i).getD 0)) s := by
  rw [show padding (.reveal ι i) = call (R := Piece.Ans Λ) (.inr (.inr (.inl (.reveal ι i)))) from rfl, lawWith_call_seq]
  simp only [hosts, parts, both, Named.real, PMF.pure_map, PMF.pure_bind]
theorem settles {ι i n x} : ∀ r ∈ (lawWith (hosts N C) (padding (.fix ι i n x)) s).support, Named.Settled (honest N C) r.2.2.2.1 ι i := by
  rw [show padding (.fix ι i n x) = call (R := Piece.Ans Λ) (.inr (.inr (.inl (.fix ι i n x)))) from rfl, lawWith_call]
  simp only [hosts, parts, both, PMF.map_comp, PMF.mem_support_map_iff]
  rintro _ ⟨r, hr, rfl⟩; exact Named.settles hr

theorem answer (x : (Oracle ⊕ Stream) ⊕ Prim Λ) (w : Lay Λ) (s s' : State Λ) (I : Inv N C w.vowed s s') :
    Cp (Out N C) (lawWith (hosts N C) (Lay.answer N C false x w) s) (lawWith (hosts N C) (Lay.answer N C true x w) s') := by
  have one (y : Piece Λ) (h : Safe y) : Only Safe (call y : Pieces Λ _) := ⟨h, fun _ => trivial⟩
  have ite {γ : Type} {c : Prop} {_ : Decidable c} {p p' : Pieces Λ γ} (h : Only Safe p) (h' : Only Safe p') : Only Safe (if c then p else p') := by
    split <;> assumption
  have st (i j y o) : Only Safe (w.stream C i j y o) := ite trivial (one _ trivial)
  rcases x with y | x
  · exact kept (f := id) I (one (.inl y) trivial)
  cases x with
  | link => exact Coupled.pure ⟨rfl, I⟩
  | pad => exact (run (p := padding _) (one _ trivial) I).seq fun _ _ e => kept e.2 (one _ trivial)
  | tag => exact kept I (ite trivial (one _ trivial))
  | test i j e h t =>
    refine kept I (ite (.map _ ?_) (one _ trivial))
    cases e
    exacts [trivial, one _ trivial, trivial, trivial]
  | point i j sends => cases sends <;> exact kept I (st ..)
  | encrypt | decrypt | stored => exact kept I (st ..)
  | masks | errors | coinKey => exact kept I (one _ trivial)
  | G => exact kept I (ite (one _ trivial) (one _ trivial))
  | reveal i =>
    simp only [Lay.answer]; split
    · exact Coupled.pure ⟨rfl, I⟩
    rename_i y hy
    obtain ⟨rfl, I⟩ := I
    rw [law_reveal, law_reveal]
    refine both_vow ((Vows.reveal_late _ i _ fun x hx => ?_).imp fun r r' e => ⟨by rw [e.1], by rw [e.2.1], e.2.2 ▸ I⟩)
    obtain ⟨y', a, b, -⟩ := I i x hx
    cases hy.symm.trans a; exact b
  | vow i h x =>
    simp only [Lay.answer]; split
    · obtain ⟨rfl, I⟩ := I
      refine both_vow ((Vows.vow_late _ _ i none).imp fun r r' e => ⟨by rw [e.1], by rw [e.2.1], fun j x hx => ?_⟩)
      rcases e.2.2 j with k | k
      exacts [I j x (k ▸ hx), nomatch k.2.symm.trans hx]
    rename_i hw
    refine ((run (p := padding _) (one _ trivial) I).left settles).seq ?_
    rintro ⟨_, s⟩ ⟨_, _⟩ ⟨⟨-, rfl, I⟩, k⟩
    simp only [Bool.false_eq_true, if_false, if_true, pure_bind, bind_map_left]
    rw [law_reveal]
    refine both_vow ((Vows.vow_late _ _ i _).imp fun r r' e => ⟨by rw [e.1], by rw [e.2.1], fun j x hx => ?_⟩)
    rcases e.2.2 j with m | ⟨rfl, m⟩
    · obtain ⟨y, a, b⟩ := I j x (m ▸ hx)
      exact ⟨y, (update_of_ne (by rintro rfl; exact hw (Option.isSome_of_mem a)) ..).trans a, b⟩
    · exact ⟨_, update_self .., Option.some.inj (hx.symm.trans m), k⟩
theorem laid (Z : Steps Λ Prop) (i : Inv N C (fun _ => none) s s') :
    Cp (fun r r' => r.1 = r'.1) (lawWith (hosts N C) (laid N C false Z) s) (lawWith (hosts N C) (laid N C true Z) s') :=
  (cp_serve (I := fun w : Lay Λ => Inv N C w.vowed) answer Z (by exact i)).seq fun _ _ e =>
    e.1 ▸ (run (by exact ⟨trivial, fun _ => trivial⟩) e.2).imp fun _ _ h => h.1
end Late

theorem delays : Delays := fun Λ N C Z => by
  have := (Late.laid (N := N) (C := C) Z (s := (fun _ => none, fun _ => none, (fun _ => none, fun _ _ => none),
    (fun _ => none, fun _ => none), fun _ => none, fun _ => none)) ⟨rfl, fun _ _ h => nomatch h⟩).mean_fst_le (fun _ _ e => e) ind_le_one
  rwa [one_mul, add_zero] at this
end Graupel.Keygen.Links
