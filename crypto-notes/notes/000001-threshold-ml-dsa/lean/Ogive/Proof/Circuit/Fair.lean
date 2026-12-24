import Ogive.Proof.Circuit.Views
/-! # A faithful run: pieces are uniform given their sum -/
noncomputable section
namespace Ogive.Wires
open Classical Finset Function Common
variable {J : ℕ} {C : Circuit}

/-- A change of the values η at gates that no gate reads moves the strings of these gates alone. -/
theorem shifted (ord : C.Ordered) {first : ℕ} (unread : ∀ G ∈ C.gates, G.most (· + 1) ≤ first) (s : Fin 3 → C.Streams J) (δ : Fin 3 → C.Strings J)
    (hδ : ∀ g, ∀ t < first, ext (δ g) t = 0) (t : ℕ) : ∀ i,
    (C.run faithful (s + fun g => (0, δ g)) i).1.z t = (C.run faithful s i).1.z t + (ext (δ i) t + ext (δ (i + 2)) t) := by
  have h := settles C ord J faithful s
  have h' := settles C ord J faithful (s + fun g => (0, δ g))
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro i
    rw [h.sent, h'.sent]; split_ifs with ht
    · have same (u) (hu : u + 1 ≤ min t first) (i) : (C.run faithful (s + fun g => (0, δ g)) i).1.z u = (C.run faithful s i).1.z u := by
        rw [ih u (by omega), hδ _ u (by omega), hδ _ u (by omega), add_zero, add_zero]
      rw [Circuit.term_eq, Circuit.term_eq, h.ledBlind, h'.ledBlind, h.heldBlind, h'.heldBlind,
        Circuit.cross_congr (led' := (C.run faithful s i).1) (held' := (C.run faithful s i).2) (by simp [h.ledBit, h'.ledBit]) (by simp [h.heldBit, h'.heldBit])
          (Gate.reads_of_most (fun u hu => ⟨same u hu i, by rw [h.faithful_held, h'.faithful_held, same u hu]⟩)
            (le_min (ord.below t ht) (unread _ (by rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht))))]
      simp only [Pi.add_apply, Prod.snd_add, ext_add]; abel
    · simp [ext, ht]
attribute [local irreducible] made
/-- Values for the verdict bits, placed at their gates. -/
def placed (ρ : Row) (v : Fin J → ρ.Circle → ZMod 2) : (circuit ρ).Strings J := fun t n =>
  if (circuit ρ).size - ρ.G ≤ t then v n (t - ((circuit ρ).size - ρ.G) : ℕ) else 0
theorem pieces_shifted {ρ : Row} (h : Shaped ρ) (s : Fin 3 → (circuit ρ).Streams J) (v : Fin 3 → Fin J → ρ.Circle → ZMod 2) (i : Fin 3) :
    pieces ρ i ((circuit ρ).run faithful (s + fun g => (0, placed ρ (v g))) i).1 = pieces ρ i ((circuit ρ).run faithful s i).1 + (v i + v (i + 2)) := by
  have f := forms ρ h
  have ord := (counts ρ h).1
  have low (g) : ∀ t < (circuit ρ).size - ρ.G, ext (placed ρ (v g)) t = 0 := fun t ht => by
    unfold ext; split_ifs
    exacts [funext fun n => if_neg ht.not_ge, rfl]
  have z := shifted ord f.unread s _ low
  funext n u
  have lt : u.val < ρ.G := ZMod.val_lt u
  obtain ⟨w, hw, e⟩ := f.last u.val lt
  have top (g) : ext (placed ρ (v g)) ((circuit ρ).size - ρ.G + u.val) n = v g n u := by
    rw [ext, dif_pos (by have := f.room; omega), placed, if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left, ZMod.natCast_zmod_val]
  simp only [pieces, e, Pi.add_apply]
  show w.piece i _ n + Store.z _ _ n = w.piece i _ n + Store.z _ _ n + _
  rw [Wire.piece_congr (s' := ((circuit ρ).run faithful s i).1) (by simp [(settles _ ord J _ _).ledBit])
    (Wire.reads_of_most (fun t ht => by rw [z, low _ t ht, low _ t ht, add_zero, add_zero]) hw), z, Pi.add_apply, Pi.add_apply, top, top, add_assoc]
theorem mean_masks {ρ : Row} (h : Shaped ρ) (φ : (Fin J → ℕ) → (Fin 3 → Fin J → ρ.Circle) → ENNReal) :
    mean (unif (Fin 3 → (circuit ρ).Streams J)) (fun s => φ (drawn ρ fun g => ext (s g).1) fun g => mask ρ (ext (s g).1)) =
      mean (each J fun _ => ρ.kitLaw) fun E => mean (unif _) (φ E) := by
  have d (R g) (ψ : _ → _ → ENNReal) := congrArg (mean · fun p => ψ p.1 p.2) (draws ρ h J R g)
  simp only [mean_map', mean_bind', mean_pure'] at d
  have one (ψ : (Fin J → ρ.Circle) → ENNReal) : mean (unif ((circuit ρ).Streams J)) (fun a => ψ (mask ρ (ext a.1))) = mean (unif _) ψ := by
    simpa only [mean_unif_prod, mean_const] using d 0 0 fun _ => ψ
  have fst (s : Fin 3 → (circuit ρ).Streams J) (a) : (fun g => ext (update s 0 a g).1) = fun g => ext (update (fun g => (s g).1) 0 a.1 g) :=
    funext fun g => by rw [apply_update (fun _ => Prod.fst)]
  have upd (s : Fin 3 → (circuit ρ).Streams J) (g a) : (fun g' => mask ρ (ext (update s g a g').1)) = update (fun g' => mask ρ (ext (s g').1)) g (mask ρ (ext a.1)) :=
    funext fun g' => apply_update (fun _ (a : (circuit ρ).Streams J) => mask ρ (ext a.1)) ..
  have step (g) (ψ : (Fin 3 → Fin J → ρ.Circle) → ENNReal) : mean (unif (Fin 3 → (circuit ρ).Streams J)) (fun s => ψ fun g => mask ρ (ext (s g).1)) =
      mean (unif _) fun s : Fin 3 → (circuit ρ).Streams J => mean (unif _) fun r => ψ (update (fun g => mask ρ (ext (s g).1)) g r) := by
    rw [mean_entry g, mean_comm]; simp only [upd]
    exact congrArg _ (funext fun s => one fun r => ψ (update _ g r))
  have full (f : Fin 3 → Fin J → ρ.Circle) (a b c) : update (update (update f 2 c) 1 b) 0 a = ![a, b, c] := by funext g; fin_cases g <;> rfl
  rw [mean_entry 0, mean_comm]
  simp only [fst, upd, mean_unif_prod, mean_const]
  rw [funext fun s : Fin 3 → (circuit ρ).Streams J => d (fun g => (s g).1) 0 fun E r => φ E (update (fun g => mask ρ (ext (s g).1)) 0 r), mean_comm]
  refine congrArg _ (funext fun E => ?_)
  rw [step 1 fun r => mean (unif _) fun a => φ E (update r 0 a), step 2 fun r => mean (unif _) fun b => mean (unif _) fun a => φ E (update (update r 1 b) 0 a), mean_three (φ E)]
  simp only [full, mean_const]
theorem spreads : Spreads := fun ρ h J => ext_mean fun φ => by
  simp only [mean_map', mean_bind', mean_pure']
  rw [mean_shift (f := fun s => (pieces ρ 1 ((circuit ρ).run faithful s 1).1, pieces ρ 2 ((circuit ρ).run faithful s 2).1))
    (G := fun s : Fin 3 → (circuit ρ).Streams J => (drawn ρ fun g => ext (s g).1, fun g => mask ρ (ext (s g).1)))
    (fun v => ⟨Equiv.addRight fun g => (0, placed ρ (![v.1, 0, v.2] g)), fun s => ⟨?_, by simp⟩⟩) fun a b => φ (a.1, a.2, b)]
  · simp only [mean_unif_prod]
    exact mean_masks h fun E r => mean (unif _) fun a => mean (unif _) fun b => φ (E, r, a, b)
  · simp only [Equiv.coe_addRight, pieces_shifted h, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
    exact ⟨congrArg _ (zero_add _), congrArg _ (add_zero _)⟩
end Ogive.Wires
