import Graupel.Adaptive.Keygen.Proof.RoundsBack.Plan
import Graupel.Adaptive.Keygen.Proof.Back.Hosts
import Graupel.Adaptive.Keygen.Proof.Plays.Moves
/-! # Part (b) on real messages: the lower layers keep their answers -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack
open Classical Finset Function Common Common.Threshold Graupel.Falls Graupel.Proof
namespace Retain
open Common (Layer)
open Common.Hop (leaves_map)
open Back (Floor exactly plant known)
section
variable {I Q α I' Q' α' Z σ τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}
/-- No call of the host H takes back an entry of the table seen. -/
def Holds (H : (x : Q) → σ → PMF (R x × σ)) (seen : σ → Tab V) : Prop :=
  ∀ x u, ∀ r ∈ (H x u).support, ∀ z a, seen u z = some a → seen r.2 z = some a
theorem Holds.under {g : (y : Q') → τ → PMF (R' y × τ)} {seen : τ → Tab V} (e : Holds g seen) (k : (x : Q) → σ → Prog Q' R' (R x × σ)) :
    Holds (under g k) fun u => seen u.2 := fun x u r hr z a q => by
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact lawWith_inv (Inv := fun t => seen t z = some a) (fun y t q r hr => e y t r hr z a q) _ q w hw
theorem Holds.bear {G : Floor R' α'} {seen : G.σ → Tab V} (e : Holds G.law seen) (L : Layer I R α I' R' α') :
    Holds (G.bear L).law fun u => seen u.2.2 := (e.under (keeps L.ν)).under L.host
theorem side_holds (G : Floor R' α') (ν : (z : Z) → PMF (V z)) : Holds (G.side ν) (·.1) := by
  rintro (y | y) ⟨t, u⟩ r hr z a q
  · have side : G.side ν (.inl y) (t, u) = (G.law y u).map fun r => (r.1, t, r.2) :=
      Back.under_ask (k := keeps ν) (x := .inl y) (y := y) (f := (·, t)) rfl u
    rw [side, PMF.mem_support_map_iff] at hr
    obtain ⟨w, -, rfl⟩ := hr
    exact q
  · rw [G.side_private] at hr
    cases e : t y <;> rw [e] at hr
    · obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact (update_of_ne (f := t) (by rintro rfl; exact nomatch e.symm.trans q) _).trans q
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
      exact q
end
theorem signer_plant (x) (s : (Tamper.wider (Signer.toCore caps Graupel.engine) (Fin 128 → ℝ)).σ) :
    Leaves (fun r => r.2 = s) ((Tamper.wider (Signer.toCore caps Graupel.engine) (Fin 128 → ℝ)).host x s) := by
  refine Plays.leaves_via _ ?_
  rcases x with (z | z) | x | x | x
  exacts [fun _ => rfl, leaves_map _ fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl]
theorem core_plant (x s) : Leaves (fun r => plant r.2 = plant s) ((After.toCore exactly).host x s) := by
  have early (b : Bool) {w P x} : Leaves (fun r => plant r.2 = P) ((After.toCore exactly).host (.inl (.inl x)) (.inl (b, w, P))) := by
    refine Common.Hop.leaves_bind (P := fun r : _ × _ × Sign.Plant _ => r.2.2 = P) ?_ fun _ e => by exact e
    unfold After.oracles
    split_ifs
    exacts [Common.Hop.leaves_bind (signer_plant x P) fun _ e => e, rfl]
  rcases x with (x | d) | c <;> rcases s with ⟨_ | _, w, P⟩ | ⟨b, P⟩
  all_goals first | rfl | skip
  · exact early _
  · exact early _
  · exact Common.Hop.leaves_bind (signer_plant x P) fun _ e => e
  · refine Common.Hop.leaves_bind (P := fun r : _ × Sign.Plant _ => r.2 = P) ?_ fun _ e => by exact e
    obtain ⟨_, _ | _⟩ := w
    exacts [rfl, fun _ => rfl]
theorem core_holds (J : Floor (Tamper.Named (Signer.MidReply caps) (Fin 128 → ℝ)) Sign.Output) :
    Holds (J.bear (After.toCore exactly)).law (known J) := fun x u r hr z a q => by
  have t := (side_holds J (After.toCore exactly).ν).under (After.toCore exactly).host x u r hr z
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  have p := lawWith_leaves (core_plant x u.1) _ w hw
  unfold known at q ⊢
  dsimp only at p t ⊢
  rw [p]
  cases e : Back.written (plant u.1) z <;> rw [e] at q
  exacts [t a q, q]
variable {E : Evaluator} {F : Primitives E} {T N : ℕ}
theorem recalled_keeps {σ : Type} {seen : σ → Tab (Sign.Fixed.Ans Graupel.engine.toEngine)} {k : Key × Table} {b b' : After.Bodies} {u u' : σ}
    (t : ∀ z a, seen u z = some a → seen u' z = some a) (z a) (q : Back.recalled seen ((k, b), u) z = some a) :
    Back.recalled seen ((k, b'), u') z = some a := by
  cases z <;> first | exact t _ _ q | cases q
theorem swapping_keeps (y k) : Leaves (fun r => r.2.1 = k.1) (Back.swapping F T N y k) := leaves_map _ fun _ => rfl
theorem swapped {σ : Type} {g : (y : After.Call After.ideal F T N) → σ → PMF (After.Reply After.ideal F T N y × σ)}
    {seen : σ → Tab (Sign.Fixed.Ans Graupel.engine.toEngine)} (e : Holds g seen) (y u) :
    ∀ r ∈ (under g (Back.swapping F T N) y u).support, ∀ z a, Back.recalled seen u z = some a → Back.recalled seen r.2 z = some a := by
  intro r hr
  have t := e.under (Back.swapping F T N) y u r hr
  obtain ⟨⟨⟨_, _, _⟩, _⟩, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨⟨_, _⟩, _⟩ := u
  obtain rfl := lawWith_leaves (swapping_keeps y _) _ _ hw
  exact recalled_keeps t
theorem hosting_retains (x : Party → RQ) {J : Floor (After.Signing After.ideal) Sign.Output} (one v) {seen} (m) (e : Holds J.law seen) :
    Retains (Back.hosting F T N x J one v (seen := seen) m) :=
  swapped (g := (Back.stack F T N x J).law) (seen := fun u => seen u.2.2.2.2.2.2)
    (((e.bear (Back.toSign E T x)).bear (After.imitate After.ideal F T N)).bear (After.front After.ideal F T N))
end Retain
theorem hosts : Hosts := fun T N E F c κ => by
  obtain ⟨μ, e⟩ := Back.judged_floor c.late
  refine ⟨Back.hosting F T N (fun _ => ringElement κ.ok) _ (Back.Floor.bear_le _ _ (Back.Floor.bear_le _ _ (Back.Floor.bear_le _ _
      fun _ _ => PMF.coe_le_one ..))) ((Back.void_base c.late).bear _ fun _ s e => Back.staged_blank (fun _ => by exact e) s) (Back.core_memo _),
    Back.opening F T N _ _ (Back.Floor.begin _ (After.toCore Back.exactly) μ), Retain.hosting_retains _ _ _ _ (Retain.core_holds _),
    Back.opening_fallen F T N, fun B => ?_⟩
  exact (e _).trans ((Back.Floor.mean_begin _ (After.toCore Back.exactly) μ _).trans (Back.mean_opening F T N _ _ _ B))
end Graupel.Adaptive.Keygen.RoundsBack
