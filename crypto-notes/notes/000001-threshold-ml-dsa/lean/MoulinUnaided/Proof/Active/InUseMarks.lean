import MoulinUnaided.Proof.Active.InUseCopy
import MoulinUnaided.Proof.WireKeys.Streams
/-! # Keys, hosts and ciphertexts in use are at most as many as the calls to the exchange -/
noncomputable section
namespace MoulinUnaided.InUse
open Classical Function Common Common.Channels Finset Suite
open KeyChain (Plan Context Inner InnerAns Marks Among)
open Crossed (Reader Side Use gate gated net network_eq Holds held gate_cases held_get toSession toStored)
variable {O K₀ K X Y Z α H : Type} {RO : O → Type} {π : Plan} {κ : Capsule K₀} {σ : Slots}

theorem marks_calls {Q Q' τ : Type} {R : Q → Type} {R' : Q' → Type} {f : Q → Finset H} {h : (x : Q) → τ → Prog Q' R' (R x × τ)} {dom : τ → H → Prop}
    {o : Q' → Bool} (hh : ∀ y s, (h y s).Calls o (if ∀ x ∈ f y, dom s x then 0 else 1) ∧ Leaves (fun r => ∀ x, dom s x ∨ x ∈ f y → dom r.2 x) (h y s))
    {p : Prog Q R α} {S n s} (m : Marks f n p S) (d : ∀ x ∈ S, dom s x) : (p.serve h s).Calls o (n - #S) := by
  induction p generalizing S s with
  | ret => trivial
  | draw l k ih => exact fun b => ih b (m b) d
  | ask y k ih =>
    refine (WireKeys.calls_then (hh y s).1 (hh y s).2 fun r hr => ih r.1 (m.2 r.1) fun x hx => hr x ((mem_union.1 hx).imp_left (d x))).mono ?_
    have a := m.1
    have b := card_le_card (subset_union_left (s₁ := S) (s₂ := f y))
    split_ifs with c
    · omega
    · push Not at c
      obtain ⟨x, hx, n⟩ := c
      have := card_lt_card ((ssubset_iff_of_subset (subset_union_left (s₁ := S) (s₂ := f y))).2 ⟨x, mem_union_right _ hx, fun e => n (d x e)⟩)
      omega
variable [Inhabited Y] (party : Fin σ.U → π.Id) (D : Reader π κ σ O RO Z K Y)
section
variable (g : Side π → Crossed.Held κ σ → Finset H) (f : Fin σ.U → κ.CT → Finset H)
def markOf : Inner κ σ O Z (Use π κ σ) → Finset H | .inr (s, p, _) => g s p | .inl (.inr (.half j c _)) => f j c | _ => ∅
theorem gate_marks {a t m} (hg : ∀ s p, #(g s p) ≤ a) (hf : ∀ j c, #(f j c) ≤ a)
    (h : D.Calls (Sum.elim (Sum.elim (fun _ => false) opens) fun _ => false) m) (T : Holds π κ σ × Prop) {S S₀ : Finset H}
    (i : ∀ s p, T.1 s = some p → g s p ⊆ S) (c : #S + a * m ≤ t) (le : S₀ ⊆ S) : Marks (markOf g f) t (D.serve (gate party) T) S₀ := by
  induction D generalizing m T S S₀ with
  | ret => trivial
  | draw d k ih => exact fun b => ih b (h b) T i c le
  | ask y k ih =>
    have same {S : Finset H} {x : Finset H} (le : S₀ ⊆ S) (e : x ⊆ S) (c : #S ≤ t) : #(S₀ ∪ x) ≤ t ∧ S₀ ∪ x ⊆ S :=
      ⟨(card_le_card (union_subset le e)).trans c, union_subset le e⟩
    have old := @same S ∅ le (empty_subset _) (by omega)
    have more {x : Finset H} (one : 1 ≤ m) (e : #x ≤ a) : #(S ∪ x) + a * (m - 1) ≤ t := by
      have := card_union_le S x
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' one
      rw [Nat.add_sub_cancel]; rw [mul_add] at c; omega
    rcases y with (y | (_ | b | ⟨j, x, z⟩) | ⟨s, b, u, e⟩) | ⟨d, x⟩
    · exact ⟨old.1, fun r => ih r (h.2 r) T i c old.2⟩
    · exact ⟨old.1, fun r => ih r (h.2 r) T i c old.2⟩
    · exact ⟨old.1, fun r => ih r (h.2 r) T i c old.2⟩
    · have q := more h.1 (hf j x)
      have new := @same (S ∪ f j x) (f j x) (le.trans subset_union_left) subset_union_right (by omega)
      exact ⟨new.1, fun r => ih r (h.2 r) T (fun s p e => (i s p e).trans subset_union_left) q new.2⟩
    · have one : 1 ≤ m := h.1
      simp only [Prog.serve, gate]; split_ifs with fr
      swap; · exact ih () (m := m - 1) (h.2 ()) T i ((add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le ..)) _).trans c) le
      refine ⟨old.1, fun r => ih () (m := m - 1) (h.2 ()) _ (S := S ∪ g s (held s b u r e)) (fun s' p q => ?_) (more one (hg ..))
        (old.2.trans subset_union_left)⟩
      rcases held_get q with ⟨rfl, rfl⟩ | ⟨-, q⟩
      exacts [subset_union_right, (i _ _ q).trans subset_union_left]
    · simp only [Prog.serve]
      rcases gate_cases (RO := RO) (Z := Z) (K := K) (Y := Y) (party := party) T d x with e | ⟨z, p, -, e', e⟩ <;> rw [e]
      · exact ih _ (h.2 _) _ i c le
      · have new := @same S _ le (i _ _ e') (by omega)
        exact ⟨new.1, fun r => ih r (h.2 r) _ i c new.2⟩
theorem gated_marks {a t} (hg : ∀ s p, #(g s p) ≤ a) (hf : ∀ j c, #(f j c) ≤ a) (h : Uses D t) : Marks (markOf g f) (a * t) (gated party D) ∅ :=
  (gate_marks party D g f hg hf h.2 (fun _ => none, False) (S := ∅) (fun _ _ e => nomatch e) (by simp) subset_rfl).map _
end
variable [AddCommGroup K] (F : K → X ⊕ π.Lab → Y × K) (hashed : π.H → X)
def halfMark (f : Fin σ.U → κ.CT → Finset H) : O ⊕ Exchange κ σ X → Finset H | .inr (.half j c _) => f j c | _ => ∅
/-- The network asks halves for at most `2 t` pairs of a host and a ciphertext. -/
theorem network_marks (f : Fin σ.U → κ.CT → Finset H) (hf : ∀ j c, #(f j c) ≤ 1) {t} (h : Uses D t) (ek) :
    Marks (halfMark f) (2 * t) (Crossed.network party F hashed D ek) ∅ := by
  rw [network_eq]
  refine (gated_marks party D (fun s p => f (σ.host p.slot) (p.from s.2) ∪ f p.host (p.from !s.2)) f
    (fun _ _ => (card_union_le ..).trans (add_le_add (hf ..) (hf ..))) (fun _ _ => (hf ..).trans one_le_two) h).via fun y => ?_
  rcases y with (y | _ | _ | _) | ⟨⟨s, b⟩, p, d, x⟩
  exacts [⟨subset_rfl, fun _ => trivial⟩, trivial, ⟨subset_rfl, fun _ => trivial⟩, ⟨subset_rfl, fun _ => trivial⟩,
    ⟨subset_union_left, fun _ => ⟨subset_union_right, fun _ => trivial⟩⟩]
def isDerive {X : Type} : O ⊕ Exchange κ σ X → Bool | .inr (.derive ..) => true | _ => false
theorem network_quiet (ek) : (Crossed.network party F hashed D ek).Calls isDerive 0 := by
  rw [network_eq]
  refine Prog.Calls.via (o := fun _ => false) (k := 0) (fun y => ?_) (.none _ 0)
  rcases y with (y | _ | _ | _) | ⟨⟨s, b⟩, p, d, x⟩
  exacts [⟨le_rfl, fun _ => trivial⟩, trivial, ⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩]
omit [Inhabited Y] in
theorem via_quiet {X Q β : Type} {R : Q → Type} (g : (y : O ⊕ Exchange κ σ X) → Prog Q R (Two RO (Exchange.Ans κ σ K) y))
    {p : Prog (O ⊕ Exchange κ σ X) (Two RO (Exchange.Ans κ σ K)) β} (c : p.Calls isDerive 0) :
    p.via g = p.via fun | .inr (.derive ..) => pure 0 | .inl y => g (.inl y) | .inr (.send a) => g (.inr (.send a)) | .inr (.half j c x) => g (.inr (.half j c x)) := by
  induction p with
  | ret => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext fun b => ih b (c b))
  | ask y k ih =>
    rcases y with y | a | _ | ⟨j, x, z⟩
    case inr.derive => exact absurd c.1 (show ¬ 1 ≤ 0 by decide)
    all_goals exact congrArg (Prog.bind _) (funext fun r => ih r (c.2 r))
variable [Fintype K] [Fintype K₀] [Inhabited K₀] (F₀ : K₀ → Half κ σ (Context π κ σ Z) → K) {t : ℕ} (h : Uses D t)
include h
theorem slots_handles : Handles (2 * t) (toPrfOfSlots F₀ (Crossed.network party F hashed D)) ∅ := fun w => by
  show Handles _ (Prog.via _ _) _
  rw [via_quiet _ (network_quiet party D F hashed _)]
  refine Marks.handles ((network_marks party D F hashed (fun j c => (Channels.slotOf (fun s => (w.2 s).1) j c none).toFinset)
    (fun j c => by cases Channels.slotOf (fun s => (w.2 s).1) j c none <;> simp) h _).via fun y => ?_) subset_rfl
  rcases y with y | a | _ | ⟨j, c, x⟩
  · exact ⟨subset_rfl, fun _ => trivial⟩
  · trivial
  · trivial
  · simp only [exchange, spared, halfMark]
    cases Channels.slotOf (fun s => (w.2 s).1) j c none
    exacts [trivial, ⟨by simp, fun _ => trivial⟩]
theorem sided_marks (g : π.S → Crossed.Held κ σ → H) :
    Marks (Sum.elim (fun _ => ∅) fun y => {g y.1.1 y.2.1}) t (KeyChain.sided F₀ (gated party D)) ∅ := fun w => by
  have := gated_marks party D (fun s p => {g s.1 p}) (fun _ _ => ∅) (a := 1) (by simp) (by simp) h
  rw [one_mul] at this
  refine Marks.map (this.serve (fun y U => ?_) subset_rfl _) _
  rcases y with (y | _ | _ | ⟨j, c, z⟩) | y
  · exact ⟨subset_rfl, fun _ => trivial⟩
  · trivial
  · trivial
  · simp only [KeyChain.siding, KeyChain.publicSide, byOrigin, lookup]
    cases Channels.slotOf (fun s => (w.2 s).1) j c none; · trivial
    simp only [Option.elim]; split; exacts [trivial, fun _ => trivial]
  · exact ⟨subset_rfl, fun _ => trivial⟩
theorem session_handles : Handles t (toSession party F₀ F hashed D) ∅ := by
  refine Marks.handles ((sided_marks party D F₀ h fun s p => (π.origin s, p.both)).via fun y => ?_) subset_rfl
  rcases y with y | ⟨⟨s, b⟩, p, _ | _, x⟩ <;> exact ⟨subset_rfl, fun _ => trivial⟩
theorem stored_handles [Fintype Y] : Handles t (toStored (K := K) party F₀ hashed D) ∅ := by
  refine Marks.handles (Marks.map (Marks.serve (f := Sum.elim (Sum.elim (fun _ => ∅) fun y => {y.1}) fun _ => ∅) (fun y U => ?_)
    ((sided_marks party D F₀ h fun s p => ((π.origin s, p.both), π.label s)).via fun y => ?_) subset_rfl _) _) subset_rfl
  · rcases y with y | y
    · exact ⟨subset_rfl, fun _ => trivial⟩
    · simp only [keeps]; split; exacts [trivial, fun _ => trivial]
  · rcases y with y | ⟨⟨s, b⟩, p, _ | _, x⟩ <;> first | exact ⟨subset_rfl, fun _ => trivial⟩ | exact ⟨empty_subset _, fun _ => trivial⟩
end MoulinUnaided.InUse
