import Freshet.Dealing.Proof.CostsMove
import Freshet.Dealing.Proof.VouchEuf
/-! # What the forger of an identity key asks (proof of `EufCounts`)

The count goes move by move of the adversary, for a mark of the forger's calls with at most `eH` for a call of `H` and `eS` for
a request for a signature. A call costs `eH`, a request to a process `4 eH`, and a signature `eS` under the challenged key
or `w eH` under another. The private tables make no call. -/
noncomputable section
namespace Freshet.Dealing
open Common Common.Hop ShortLived Classical Finset Function

variable {G : Setting} {α : Type}
/-- A mark of the forger's calls, on its code before the private tables are put in: they count nothing. -/
def outer (G : Setting) (o : Bytes ⊕ Bytes → Bool) : (Bytes ⊕ Bytes) ⊕ Point G → Bool | .inl y => o y | .inr _ => false

section
variable {o : Bytes ⊕ Bytes → Bool} {eH eS : ℕ}
theorem aside_calls {p : Prog ((Bytes ⊕ Bytes) ⊕ Point G)
    (Two (Two (fun _ => Out) fun _ : Bytes => Option G.Γ.Sig) Point.Ans) α} {n : ℕ} (hp : p.Calls (outer G o) n) :
    (aside Point.law p).Calls o n := by
  have := Prog.Calls.serve (o' := o) (k := 1) (h := keeps Point.law) (fun c T => ?_) hp fun _ => none
  · rw [Nat.one_mul] at this; exact this.map
  · rcases c with y | z
    · exact Prog.Calls.map ((Prog.Calls.call _).mono (by simp [outer]))
    · simp only [keeps]
      split
      · exact Prog.Calls.pure _ _
      · exact Prog.Calls.map (Prog.Calls.sample _ _)
variable (hH : ∀ x, (o (.inl x)).toNat ≤ eH) (hS : ∀ m, (o (.inr m)).toNat ≤ eS)
include hH
theorem apart_calls (z : Point G) : (apart (forgerH G) z).Calls (outer G o) (eH * z.isH.toNat) := by
  cases z
  case h x => exact (Prog.Calls.call (Sum.inl (Sum.inl x))).mono (by simpa [outer, Point.isH] using hH x)
  all_goals exact Prog.Calls.call_zero rfl _
theorem code_calls {p : O G α} {n : ℕ} (hp : p.Calls Point.isH n) : (p.via (apart (forgerH G))).Calls (outer G o) (eH * n) :=
  Prog.Calls.via (apart_calls hH) hp
omit hH in
theorem hash_calls {p : P α} {n : ℕ} (hp : p.Calls (fun _ => true) n) :
    (p.via fun x => (read (.h x) : O G Out)).Calls Point.isH n := by
  have := Prog.Calls.via (o' := Point.isH) (k := 1) (g := fun x => (read (.h x) : O G Out))
    (fun _ => Prog.Calls.call_one _) hp
  rwa [Nat.one_mul] at this
include hS
/-- One move of the adversary, under the forger's handler. -/
theorem asking_move {w : ℕ} (hw : G.SchemeCalls w) (i : Party G) (k : Pairs G) (a : Rho × Mat) (x : Move G) (s : State G) :
    ((host a x s).via (asking i k)).Calls (outer G o) (if x.isHash then eH else max (eH * max w 4) eS) := by
  have one : ∀ z : Point G, (asking i k (.inl z)).Calls (outer G o) (eH * z.isH.toNat) := fun z =>
    code_calls hH (Prog.Calls.call z)
  have one' : ∀ z : Point G, (asking i k (.inl z)).Calls (outer G o) eH := fun z =>
    (one z).mono (by simpa using Nat.mul_le_mul_left eH (Bool.toNat_le z.isH))
  cases x with
  | call z =>
    cases z
    case coins => exact Prog.Calls.pure _ _
    case salt =>
      simp only [host, Move.isHash, if_true]
      split
      · rw [Common.via_map, Common.via_call]; exact Prog.Calls.map (one' _)
      · exact Prog.Calls.pure _ _
    all_goals
      simp only [host, Move.isHash, if_true]
      rw [Common.via_map, Common.via_call]; exact Prog.Calls.map (one' _)
  | submit κ j sub => exact Prog.Calls.pure _ _
  | ask κ l x =>
    simp only [host, Move.isHash, Bool.false_eq_true, if_false]
    split
    · exact Prog.Calls.pure _ _
    · rw [via_via]
      refine (Prog.Calls.via (k := eH) (fun z => ?_) (act_H s κ l a x)).mono
        ((Nat.mul_le_mul_left _ (le_max_right _ _)).trans (le_max_left _ _))
      rw [Common.via_call]; exact one z
  | sign j m =>
    simp only [host, Move.isHash, Bool.false_eq_true, if_false]
    split
    · rw [Common.via_map, Common.via_call]
      refine Prog.Calls.map ?_
      simp only [asking]
      split
      · exact (Prog.Calls.call _).mono ((hS m).trans (le_max_right _ _))
      · exact (code_calls hH (hash_calls (hw.2 _ m))).mono
          ((Nat.mul_le_mul_left _ (le_max_left _ _)).trans (le_max_left _ _))
    · exact Prog.Calls.pure _ _
theorem toEuf_le {w : ℕ} (hw : G.SchemeCalls w) (𝒜 : Adversary G) {qh qm : ℕ} (h1 : ∀ i, (𝒜 i).Calls Move.isHash qh)
    (h2 : ∀ i, (𝒜 i).Calls (fun x => !Move.isHash x) qm) (i : Party G) (pk : G.Γ.PK) :
    (toEuf 𝒜 i pk).Calls o (eH * (G.N * w) + (eH * qh + max (eH * max w 4) eS * qm)) := by
  refine aside_calls (Prog.Calls.sample_bind fun a => Prog.Calls.bind
    (code_calls hH (Prog.Calls.each fun _ => hash_calls hw.1)) fun k => ?_)
  refine Prog.Calls.bind_le (b := 0) (p := ((𝒜 (a, update (fun j => (k j).1) i pk)).serve (host a) .empty).via (asking i k))
    ?_ (fun _ => Prog.Calls.pure _ 0) (Nat.add_zero _).le
  rw [Common.via_serve]
  exact Prog.Calls.serve_two (asking_move hH hS hw i k a) (h1 _) (h2 _) _
end

theorem eufCounts : EufCounts := fun G w hw 𝒜 qh qm h1 h2 => by
  refine ⟨fun i pk => ⟨?_, ?_⟩, fun a pub => ?_⟩
  · refine (toEuf_le (o := Sum.isLeft) (eH := 1) (eS := 0) (fun _ => le_rfl) (fun _ => le_rfl) hw 𝒜 h1 h2 i pk).mono ?_
    simp only [one_mul, Nat.zero_le, max_eq_left]
    exact le_of_eq (by ring)
  · refine (toEuf_le (o := Sum.isRight) (eH := 0) (eS := 1) (fun _ => le_rfl) (fun _ => le_rfl) hw 𝒜 h1 h2 i pk).mono ?_
    simp
  · exact (Prog.Calls.serve_two (host_other a) (h1 _) (h2 _) _).mono (le_of_eq (by ring))
end Freshet.Dealing
