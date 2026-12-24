import Gyre.Records.Quantum.Proof.FollowSim
import Gyre.Records.Quantum.Proof.Facts
/-! # Step.Reads: a read of the oracle by the adversary

The simulator reads as game 3 does, on its shadow. The shadow shows the same dealers and opened addresses, and the streams
that the adversary may read are the same. A pad of an honest pair reaches the adversary only once both ends have opened, and
then the late game has it disclosed. -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid)
variable {p : Setup} {π : Primitives} {α β : Type}

theorem forall₂_left {γ δ : Type} {R : γ → δ → Prop} {l₁ : List γ} {l₂ : List δ} (h : List.Forall₂ R l₁ l₂) {a : γ} (ha : a ∈ l₁) :
    ∃ b ∈ l₂, R a b := by
  induction h with
  | nil => simp at ha
  | cons r _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, by simp, r⟩
    · obtain ⟨b, hb, r'⟩ := ih ha; exact ⟨b, by simp [hb], r'⟩
theorem forall₂_right {γ δ : Type} {R : γ → δ → Prop} {l₁ : List γ} {l₂ : List δ} (h : List.Forall₂ R l₁ l₂) {b : δ} (hb : b ∈ l₂) :
    ∃ a ∈ l₁, R a b := by
  induction h with
  | nil => simp at hb
  | cons r _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, by simp, r⟩
    · obtain ⟨a, ha, r'⟩ := ih hb; exact ⟨a, by simp [ha], r'⟩
theorem fixed_map_T (T : Table p π) (f : α → β) (c : Tabs p π α) : fixed T (f <$> c) = (fixed T c).map f := by
  induction c with
  | ret a => exact (PMF.pure_map f a).symm
  | draw l k ih => show l.bind (fun b => fixed T (f <$> k b)) = _; simp only [ih, fixed, PMF.map_bind]
  | ask x k ih => exact ih (T x)
theorem Calls.bind0 {Q : Type} {R : Q → Type} {o : Q → Bool} {c : Prog Q R α} {f : α → Prog Q R β} (hc : c.Calls o 0)
    (hf : ∀ a, (f a).Calls o 0) : (c >>= f).Calls o 0 := (Prog.Calls.bind hc hf).mono (by simp)

variable {T : Table p π} {z : Seeds p.N π} {ω : Late.Draws (kinds p π)}
/-- The shadow shows what game 3 shows. -/
theorem Rel.shown_iff {u : Mem p π × Log p π} {v : Mem p π × Late.State (kinds p π)} (hR : Rel T z ω u v) (sid : Digest) (i l : ℕ) :
    v.1.Shown sid i l ↔ u.1.Shown sid i l := by
  unfold Mem.Shown
  rw [hR.opened, hR.dealt]

theorem calls_pub (s : Late.State (kinds p π)) (x : In p π) : (pub x).Calls (shut s) 0 := by
  cases x
  case pad k sid i l d b =>
    simp only [pub]; split
    · refine (Prog.Calls.each (a := 0) fun _ => ?_).mono (by simp)
      exact Prog.Calls.call_zero rfl 0
    · exact Prog.Calls.call_zero rfl 0
  all_goals exact Prog.Calls.call_zero rfl 0
/-- A read of the adversary reaches an honest pad only where an end has opened. -/
theorem calls_look {s : Late.State (kinds p π)} (ν : ℕ → Digest) (inlaid : Prop) {m : Mem p π}
    (hd : ∀ sid i l, m.Shown sid i l → m.Shown sid l i → (i, sid) ∈ s.disclosed) (x : In p π) :
    (look z ν False False inlaid m x).Calls (shut s) 0 := by
  have cp := calls_pub (π := π) s
  have cc (y : In p π) : (priv (π := π) y).Calls (shut s) 0 := Prog.Calls.call_zero rfl 0
  have cd (a : Address) : (drawn (p := p) (π := π) a).Calls (shut s) 0 := Prog.Calls.map (Prog.Calls.call_zero rfl 0)
  cases x
  case pad k sid i l d b =>
    simp only [look, if_false, false_or]; split
    · next h =>
      have hi : (i, sid) ∈ s.disclosed := hd sid i l h.2.2.1.2 h.2.2.2.2
      have cn : ∀ bb, (column (π := π) none sid d bb i l).Calls (shut s) 0 := fun bb => by
        refine (Prog.Calls.each (a := 0) fun _ => ?_).mono (by simp)
        exact Prog.Calls.call_zero (by simp [shut, hi]) 0
      repeat (first | exact cn _ | exact cp _ | exact cc _ | exact cd _ | refine Calls.bind0 ?_ fun _ => ?_ | split)
    · exact cp _
  case nonce => exact Prog.Calls.pure _ _
  all_goals unfold look; dsimp only
  all_goals repeat (first | exact cp _ | exact cc _ | exact cd _ | exact Prog.Calls.map (cc _) | refine Calls.bind0 ?_ fun _ => ?_ | split)

/-- A read of the adversary on the shadow is the read on game 3. -/
theorem look_shadow (ν : ℕ → Digest) (inlaid : Prop) {m m' : Mem p π} (hS : ∀ sid i l, m'.Shown sid i l ↔ m.Shown sid i l)
    (hs : ∀ sid i l, m.Shown sid i l → (m'.streams (sid, i)).1 = (m.streams (sid, i)).1 ∧ (m'.streams (sid, i)).2 l = (m.streams (sid, i)).2 l)
    (x : In p π) : look z ν False False inlaid m' x = look z ν False False inlaid m x := by
  cases x
  case stream k sid i l =>
    simp only [look, hS, false_or, if_false]
    by_cases hc : l ≤ p.T ∧ m.Shown sid i l
    · rw [if_pos hc, if_pos hc, (hs sid i l hc.2).1, (hs sid i l hc.2).2]
    · rw [if_neg hc, if_neg hc]
  all_goals simp only [look, hS, or_self, false_and, if_false]

variable [Inhabited π.kem.EK] (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
theorem host_inl (x : In p π) (u : Mem p π × Log p π) :
    host 3 z ω enc mat Γ H E (.inl x) u = (·, u) <$> look z 0 False ((3 : Stage) = 0) ((3 : Stage) = 3) u.1 x := by
  cases x <;> rfl
theorem simHost_inl (x : In p π) (v : Mem p π × Late.State (kinds p π)) (h : (look z 0 False False True v.1 x).Calls (shut v.2) 0) :
    simHost z ω enc mat Γ H E (.inl x) v = (·, v) <$> look z 0 False False True v.1 x := by
  show (fun y => (y.1.1, y.1.2, y.2)) <$> ((·, v.1) <$> lift (look z 0 False False True v.1 x)).serve (lateHost z ω mat Γ H E) v.2 = _
  rw [serve_map, serve_lift z ω mat Γ H E h]
  simp only [Prog.map_eq, Prog.bind_assoc, Prog.bind_ret_left]
variable {enc} in
/-- If two dealers of a batch show their keys for each other, both have opened, since neither number is that of a corrupt member. -/
theorem Sound.shown_both {ν inlaid} {m : Mem p π} {l : Log p π} (S : Sound T z ν inlaid enc m l) (hc : ¬ Clash l) {sid i j}
    (h : m.Shown sid i j) (h' : m.Shown sid j i) : (sid, i) ∈ m.opened := by
  obtain ⟨a, ha, e, h | h⟩ := h
  swap; · exact h
  obtain ⟨x, hx, q⟩ := S.dealt a ha
  rw [e] at hx; rw [q] at h
  obtain ⟨k, hk, rfl⟩ := mem_image.1 h
  obtain ⟨b, hb, rfl⟩ := hx.1.batch
  exact (S.not_dealt hc hx.1.1 hb (mem_inter.1 hk).2 (mem_inter.1 hk).1 (h'.imp fun _ q => ⟨q.1, q.2.1⟩)).elim

omit [Inhabited π.kem.EK] in
theorem step_reads : Step.Reads := by
  intro p π _ T z ω enc mat Γ _ H E _ _ _ x u v hc _ S hR
  have e0 : ((3 : Stage) = 0) = False := eq_false (by decide)
  have e3 : ((3 : Stage) = 3) = True := eq_true rfl
  have hL : look z 0 False False True v.1 x = look z 0 False False True u.1 x :=
    look_shadow 0 True (fun sid i l => hR.shown_iff sid i l) (fun sid i l h => hR.shown (sid, i) l h) x
  have hd : ∀ sid i l, v.1.Shown sid i l → v.1.Shown sid l i → (i, sid) ∈ v.2.disclosed := fun sid i l h h' =>
    hR.disclosed (sid, i) (S.shown_both hc ((hR.shown_iff sid i l).1 h) ((hR.shown_iff sid l i).1 h'))
  rw [host_inl, e0, e3, simHost_inl enc mat Γ H E x v (calls_look 0 True hd x), hL, fixed_map_T, fixed_map_T]
  exact Coupled.map ((Coupled.refl _).mono (fun a b e => .inr ⟨e, hR⟩) le_rfl le_rfl)
end Gyre.Records.Typed.Lifted
