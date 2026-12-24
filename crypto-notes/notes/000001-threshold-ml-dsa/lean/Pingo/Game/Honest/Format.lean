import Pingo.Game.Honest.Acts
import Common.Tools.Verify

/-! # Pingo, an honest run: steering, the sums that open, and Combine -/
noncomputable section
namespace Pingo.Honest
open Classical Finset Function Common
open JointTest (Rules seedOf parts summed)
variable {Γ : Family} {ι : Type}

/-! ## Steering at a fixed hash -/
section Steer
variable (H : Bytes → Out) (ρ : Rules) (k : KeyOnly.Public) (mu : Bytes) (x : Pad 10)
def muOf (k : PK) (msg : Bytes) : Bytes := take 64 (H (take 64 (H k.encode) ++ msg))
theorem gives_digest (k : PK) (msg : Bytes) : Gives (fix H) (digest call k msg) () (muOf H k msg) :=
  (Gives.call _).bind ((Gives.call _).bind (.pure _))
def chooseOf : Option (Fin 64 × Pick) :=
  let y j := H (mu ++ w1Encode (ρ.high k x j)); let c j := sampleInBall (H (List.ofFn (seedOf (y j))))
  (ρ.pick k x c).map fun j => (j, ⟨seedOf (y j), c j⟩)
theorem gives_candidates : Gives (fix H) (each 64 fun j => call (mu ++ w1Encode (ρ.high k x j))) ()
    fun j => H (mu ++ w1Encode (ρ.high k x j)) := .each fun _ => .call _
theorem gives_challenges (y : Fin 64 → Out) : Gives (fix H) (JointTest.challenges (fun ct => call (List.ofFn ct)) y) ()
    fun j => sampleInBall (H (List.ofFn (seedOf (y j)))) := .each fun _ => (Gives.call _).map _
theorem gives_choose : Gives (fix H) (choose ρ k mu x) () (chooseOf H ρ k mu x) :=
  (gives_candidates H ρ k mu x).bind ((gives_challenges H _).bind (.pure _))
theorem gives_steer : Gives (fix H) (steer ρ k mu x) () ((chooseOf H ρ k mu x).map (·.2)) :=
  (gives_candidates H ρ k mu x).bind ((gives_challenges H _).bind (Gives.as (.pure _) (by rw [chooseOf, Option.map_map]; rfl)))
theorem ofFn_seedOf (o : Out) : List.ofFn (seedOf o) = take 48 o :=
  List.ext_getElem (by rw [take, List.length_take, List.length_ofFn, List.length_ofFn]; rfl) fun i _ _ => by
    simp only [take, List.getElem_take, List.getElem_ofFn]; rfl
variable {H ρ k mu x}
theorem pick_fit {c : Fin 64 → JointTest.Chal} {j : Fin 64} (h : ρ.pick k x c = some j) : JointTest.Fit (c j) := by
  rw [Rules.pick] at h
  generalize List.finRange 64 = l at h
  split_ifs at h
  · simpa using (List.mem_filter.1 (List.mem_of_mem_head? h)).2
  · simpa using (List.mem_filter.1 (List.argmin_mem h)).2
theorem chooseOf_some {c : Fin 64 × Pick} (h : chooseOf H ρ k mu x = some c) : JointTest.Fit c.2.c ∧
    c.2.c = sampleInBall (H (List.ofFn c.2.ct)) ∧ List.ofFn c.2.ct = take 48 (H (mu ++ w1Encode (ρ.high k x c.1))) := by
  rw [chooseOf, Option.map_eq_some_iff] at h
  obtain ⟨j, hj, e⟩ := h
  subst e
  have f := pick_fit hj
  dsimp only at f ⊢
  exact ⟨f, Eq.refl _, ofFn_seedOf _⟩
end Steer

/-! ## Cells -/
theorem cells_near (s : Finset ι) (w : ι → Vec 6 Fq) : ∃ δ : Vec 6 ℤ, size δ ≤ 4093 * #s ∧
    ∑ a ∈ s, w a = summed #s (∑ a ∈ s, JointTest.cells (w a)) + modq δ := by
  have one (i) : ∃ d : ℤ, |d| ≤ 4093 * #s ∧ (∑ a ∈ s, w a) i = summed #s (∑ a ∈ s, JointTest.cells (w a)) i + d := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp, by simp [summed]⟩
    | insert a s ha ih =>
      obtain ⟨d, hd, e⟩ := ih
      simp only [sum_insert ha, card_insert_of_notMem ha, Pi.add_apply, e, summed] at *
      generalize (∑ a ∈ s, JointTest.cells (w a)) i = X
      have hX : X.val < 1024 := ZMod.val_lt X
      have hw : (w a i).val < 8380417 := ZMod.val_lt _
      have c : (JointTest.cells (w a) i).val = (w a i).val / 8184 % 1024 := ZMod.val_natCast _ _
      have v : (JointTest.cells (w a) i + X).val = ((w a i).val / 8184 % 1024 + X.val) % 1024 := by rw [ZMod.val_add, c]; rfl
      obtain ⟨m, hm⟩ : ∃ m : ℤ, m = ((w a i).val / 8184 % 1024 + X.val) / 1024 + (w a i).val / 8184 / 1024 := ⟨_, rfl⟩
      refine ⟨d + (w a i).val % 8184 - 4092 - m, by rw [abs_le] at *; push_cast; omega, ?_⟩
      have q0 : (8380417 : Fq) = 0 := by exact_mod_cast ZMod.natCast_self q
      have z : (((w a i).val : ℤ) + 8184 * X.val : ℤ) =
        8184 * ((JointTest.cells (w a) i + X).val : ℤ) + (w a i).val % 8184 - m + 8380417 * m := by rw [v]; push_cast; omega
      have z' := congrArg (Int.cast : ℤ → Fq) z
      push_cast at z' ⊢
      rw [q0, ZMod.natCast_zmod_val] at z'
      linear_combination z'
  choose d hd e using one
  exact ⟨d, size_le_iff_abs.2 fun i => by exact_mod_cast hd i, funext e⟩

/-! ## The window -/
theorem window_total (h : Γ.row.active ≤ Γ.row.T) (j : Place Γ) (b : ℕ) (E : ℤ) (ρ : Place Γ → Coin.Score) (n : Slot Γ → ℤ) :
    Coin.total (Coin.masked E (Γ.actives b) ρ) univ (fun a => Coin.shown (n a) (ρ (Γ.seat j b a))) = (E + ∑ a, n a : ℤ) := by
  simp only [Coin.total, Coin.masked, Coin.shown, sum_actives h j, sum_sub_distrib]; push_cast; ring
theorem mask_sums (T : Tapes Γ) (L : Layout Γ) (n : Name Γ) (j : Place Γ) (x : Part) (a : Secret Γ) (ϱ : ℤ) :
    ((secrets x a ϱ (Relation.masks j (masksAt T L n j))).mask : Coin.Score) = Coin.mask j (bitsAt T L n.pid n.b n.k j) := by
  have e l : (Relation.masks j (masksAt T L n j)).sums l = Coin.bitSum j (bitsAt T L n.pid n.b n.k j l) := by
    simp only [Relation.masks, Relation.Shared.map, masksAt, Coin.bitSum, value, without]; push_cast; rfl
  have : (secrets x a ϱ (Relation.masks j (masksAt T L n j))).mask = (Coin.mask j (bitsAt T L n.pid n.b n.k j) : ℕ) := by
    simp only [Squares.Secrets.mask, secrets, e, Coin.mask, Coin.maskBit]; push_cast; rfl
  rw [this, Int.cast_natCast]

/-! ## Responses and Combine -/
theorem responses_sum (h : Γ.row.active ≤ Γ.row.T) (j : Place Γ) (b : ℕ) (m : Place Γ → Place Γ → Vec 5 Fq) (lock y : Slot Γ → Vec 5 Fq) :
    ∑ a, (Seeds.response (Γ.actives b) (Γ.keepers b) m (lock a) (y a) (Γ.seat j b a) - if Keeps a then lock a else 0) = ∑ a, y a := by
  simp only [Seeds.response, keepers_seat h, add_sub_cancel_right, sum_add_distrib]
  rw [← sum_actives h j b (Seeds.pads (Γ.actives b) m), sum_pads, add_zero]
theorem rounded_eq (a : Rho × Mat) (s : Pair) (c : Challenge) (U : Vec 5 ℤ) (y : Pair) :
    rounded (KeyOnly.Public.pk (a, image a.2 s)) c (modq (U + y.1 + scale c s.1)) =
      image a.2 y + a.2.app (modq U) + modq (-(y.2 + scale c s.2) + scale c (low (image a.2 s))) := by
  have := gap_of_response a.2 c y s
  rw [rounded, add_assoc U, modq_add, app_add]
  simp only [KeyOnly.Public.pk, PK.of, modq_add, neg_add_eq_sub, modq_sub, modq_scale] at this ⊢
  linear_combination -this
theorem combine_some {k : PK} {w : KeyOnly.High} {c : Pick} {z : Vec 5 Fq} (h₁ : size (centred z) < 524288 - 196)
    (h₂ : size (centred (rounded k c.c z - fun i => 523776 * ((w i).val : Fq))) < 523776) (h₃ : weight (hints (rounded k c.c z) w) ≤ 55) :
    combine k w c z = some ⟨List.ofFn c.ct, z, hints (rounded k c.c z) w⟩ := by
  have e := useHint_of_near h₂
  unfold combine
  dsimp only
  rw [if_pos ⟨h₁, fun i => congrFun e i, h₃⟩]
theorem gives_accepts {Q : Type} {R : Q → Type} {g : (x : Q) → R x} {hash : Bytes → Prog Q R Out} {H : Bytes → Out}
    (h : ∀ y, Gives (fix g) (hash y) () (H y)) (k : PK) (msg : Bytes) (σ : Sig) : Gives (fix g) (accepts hash 55 k msg σ) ()
      ((size (centred σ.z) < 524288 - 196 ∧ σ.ct = take 48 (H (muOf H k msg ++ w1Encode (w1At k σ (H σ.ct))))) ∧ weight σ.h ≤ 55) := by
  have d : Gives (fix g) (digest hash k msg) () (muOf H k msg) := (h _).bind ((h _).bind (.pure _))
  have r : Gives (fix g) (recompute hash k msg σ) () (muOf H k msg, w1At k σ (H σ.ct), sampleInBall (H σ.ct)) :=
    d.bind ((h _).bind (.pure _))
  have v : Gives (fix g) (verify hash k msg σ) () (size (centred σ.z) < 524288 - 196 ∧
    σ.ct = take 48 (H (muOf H k msg ++ w1Encode (w1At k σ (H σ.ct))))) := r.bind ((h _).bind (.pure _))
  exact v.bind (.pure _)
theorem combine_accepts {g : Table Γ} {p : Public Γ.X} {msg : Bytes × Bytes} {x : Pad 10} {c : Fin 64 × Pick} {z : Vec 5 Fq} {σ : Sig}
    (len : msg.1.length < 256) (hc : chooseOf (hashOf g) Γ.rules p.key (muOf (hashOf g) p.key.pk (format msg)) x = some c)
    (h : combine p.key.pk (Γ.rules.high p.key x c.1) c.2 z = some σ) :
    Gives (fix g) ((scheme Γ).verify p p.key.pk msg σ) () True := by
  obtain ⟨-, e₁, e₂⟩ := chooseOf_some hc
  unfold combine at h
  dsimp only at h
  split_ifs at h with t
  obtain rfl := Option.some.inj h
  have w : (fun i => useHint (hints (rounded p.key.pk c.2.c z) (Γ.rules.high p.key x c.1) i) (rounded p.key.pk c.2.c z i)) = _ :=
    funext t.2.1
  refine Gives.as (Gives.map (gives_accepts (H := hashOf g) (fun _ => Gives.call _) _ _ _) _) (eq_true ?_)
  dsimp only
  refine ⟨len, ⟨t.1, ?_⟩, t.2.2⟩
  rw [w1At_eq]
  dsimp only
  rw [← e₁]
  exact e₂.trans (congrArg (fun w => take 48 (hashOf g (_ ++ w1Encode w))) w.symm)
end Pingo.Honest
