import Nunatak.Engine.Keygen.Proof.Bind.Rare
/-! # The asks of the reduction

The adversary of the byte game for one pair starts its run and takes both broadcasts of round 0 at one start of the game, and
the list of runs only grows. So these three asks are a budget that is spent once. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Bind
open Classical Function Common Nunatak.Protocol Nunatak.Whole
variable {G : FieldQ} {κ : Kem} {Yb X α : Type} {RX : X → Type} {L : ℕ}

/-- A host that makes `k₁` and `k₂` marked calls for the calls of two classes, and further ones out of a budget `b`
of its state. -/
theorem serve_budget {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {o₁ o₂ : Q → Bool} {o' : Q' → Bool} {k₁ k₂ : ℕ}
    {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (b : σ → ℕ)
    (hh : ∀ x s, ∃ a ≤ b s, (h x s).Calls o' (k₁ * (o₁ x).toNat + k₂ * (o₂ x).toNat + a) ∧
      Leaves (fun r => a + b r.2 ≤ b s) (h x s))
    {p : Prog Q R α} {m₁ m₂ : ℕ} (h₁ : p.Calls o₁ m₁) (h₂ : p.Calls o₂ m₂) (s : σ) :
    (p.serve h s).Calls o' (k₁ * m₁ + k₂ * m₂ + b s) := by
  induction p generalizing m₁ m₂ s with
  | ret a => trivial
  | draw l f ih => exact fun y => ih y (h₁ y) (h₂ y) s
  | ask x f ih =>
    obtain ⟨a, le, calls, left⟩ := hh x s
    obtain ⟨n₁, rfl⟩ := Nat.exists_eq_add_of_le h₁.1
    obtain ⟨n₂, rfl⟩ := Nat.exists_eq_add_of_le h₂.1
    refine (calls_bind_leaves (b := k₁ * n₁ + k₂ * n₂ + (b s - a)) calls left fun r hr =>
      (ih r.1 (h₁.2 r.1) (h₂.2 r.1) r.2).mono ?_).mono ?_
    · rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]; omega
    · rw [mul_add, mul_add]; omega
theorem oracle_calls {o : Call G κ ⊕ X → Bool} {l m : ℕ} (hl : ∀ x, (o (.inl x)).toNat ≤ l) {p : OProg G κ α}
    (hp : p.Calls (fun _ => true) m) : (p.via (oracle (X := X) (RX := RX))).Calls o (l * m) :=
  hp.via fun x => (Prog.Calls.call _).mono ((hl x).trans_eq (mul_one l).symm)

variable (c : Party) (C : Wire.Code G L) (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Wire.Tag)
  (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (dg : Digest G κ) (K : Party → ℕ)
variable [Fintype Yb] [Nonempty Yb]
theorem others_length (x s z) :
    Leaves (fun y => y.2.1.length = s.length + (isStart x).toNat) (others c C nm Mac F expandA dg K x (s, z)) := by
  have own (x) (z : Party → Option (Sent G κ)) : Leaves (fun y => y.2.1.length = s.length + (isStart x).toNat)
      ((fun y => (y.1, y.2, z)) <$> host (X := Wire.Ask G κ Yb) (RX := Wire.Ask.Reply) c C nm Mac F expandA dg x s) := by
    rw [host_eq]
    exact leaves_map _ (leaves_via (host_length c C nm Mac F expandA dg _ x s) _)
  have any {β γ : Type} {P : γ → Prop} (p : GProg G κ (Wire.Ask G κ Yb) Wire.Ask.Reply β) {f} (h : ∀ y, Leaves P (f y)) :
      Leaves P (p >>= f) := leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun y _ => h y
  rcases x with x | ρ | ⟨k, i, bad, peer, d, src, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩ | ⟨k, i⟩ <;> simp only [others]
  · exact own _ z
  · split
    · exact any _ fun _ => any _ fun _ => any _ fun _ => leaves_map _ (own _ z)
    · exact own _ z
  · split
    · rfl
    split
    · exact own _ z
    split <;> exact any _ fun _ => leaves_map _ (leaves_all (fun _ => List.length_set) _)
  iterate 3
    split
    · exact leaves_map _ (leaves_all (fun _ => rfl) _)
    · exact own _ z
  exact own _ z
/-- The marked calls of one answer, if a call of an oracle counts at most `l`, a start `a`, a delivery `b` and a read nothing. -/
theorem others_calls {o : Call G κ ⊕ Wire.Ask G κ Yb → Bool} {l a b : ℕ} (one : ∀ ρ hs, (dg ρ hs).Calls (fun _ => true) 1)
    (hl : ∀ x, (o (.inl x)).toNat ≤ l) (ha : ∀ ρ, (o (.inr (.start ρ))).toNat ≤ a)
    (hb : ∀ k i bad h xs, (o (.inr (.deliver k i bad h xs))).toNat ≤ b) (h₁ : ∀ k i, o (.inr (.share k i)) = false)
    (h₂ : ∀ k i p x, o (.inr (.batch k i p x)) = false) (h₃ : ∀ k i, o (.inr (.link k i)) = false) (x s z) :
    (others c C nm Mac F expandA dg K x (s, z)).Calls o (l * x.isLeft.toNat + (301 * l + b) * (isDeliver x).toNat +
      if isStart x ∧ s.length = min (K (c + 1)) (K (c + 2)) then a + 2 * b else 0) := by
  have own (x) (z : Party → Option (Sent G κ)) (m : ℕ) : ((fun y => (y.1, y.2, z)) <$>
      host (X := Wire.Ask G κ Yb) (RX := Wire.Ask.Reply) c C nm Mac F expandA dg x s).Calls o
      (l * x.isLeft.toNat + (301 * l + b) * (isDeliver x).toNat + m) := by
    rw [host_eq]
    refine (oracle_calls hl (host_calls c C nm Mac F expandA dg one x s)).map.mono ?_
    rw [mul_add, add_mul, add_assoc, add_assoc, ← mul_assoc, mul_comm l 301]
    exact Nat.add_le_add_left (Nat.le_add_right _ _) _
  rcases x with x | ρ | ⟨k, i, bad, peer, d, src, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩ | ⟨k, i⟩ <;> simp only [others]
  · exact own _ z _
  · split
    next e =>
      refine Prog.Calls.bind_le ((Prog.Calls.call _).mono (ha ρ)) (fun _ => Prog.Calls.bind ((Prog.Calls.call _).mono (hb ..))
        fun _ => Prog.Calls.bind ((Prog.Calls.call _).mono (hb ..)) fun _ => (own (.inr (.start ρ)) z 0).map) ?_
      simp [e]; omega
    · exact own _ z _
  · split
    · trivial
    next r _ =>
    split
    · exact own _ z _
    have last (y) : ((fun y => (y.1, s.set k y.2, z)) <$> (mark c dg s r i bad peer d src y (shadow r.run i y)).via
        (oracle (X := Wire.Ask G κ Yb) (RX := Wire.Ask.Reply))).Calls o (l * 1) := by
      rw [mark_eq]
      exact (oracle_calls hl (digest_calls c dg one ..).map).map
    split
    · exact Prog.Calls.bind_le (Prog.Calls.pure _ 0) last (by simp; omega)
    · exact Prog.Calls.bind_le ((Prog.Calls.call _).mono (hb ..)) last (by simp; omega)
  · split
    exacts [(Prog.Calls.call_zero (h₁ ..) _).map, own _ z _]
  · split
    exacts [(Prog.Calls.call_zero (h₂ ..) _).map, own _ z _]
  · split
    exacts [(Prog.Calls.call_zero (h₃ ..) _).map, own _ z _]
  · exact own _ z _
/-- The marked calls of a whole run. -/
theorem onePair_calls {o : Call G κ ⊕ Wire.Ask G κ Yb → Bool} {l a b d q : ℕ} (one : ∀ ρ hs, (dg ρ hs).Calls (fun _ => true) 1)
    (hl : ∀ x, (o (.inl x)).toNat ≤ l) (ha : ∀ ρ, (o (.inr (.start ρ))).toNat ≤ a)
    (hb : ∀ k i bad h xs, (o (.inr (.deliver k i bad h xs))).toNat ≤ b) (h₁ : ∀ k i, o (.inr (.share k i)) = false)
    (h₂ : ∀ k i p x, o (.inr (.batch k i p x)) = false) (h₃ : ∀ k i, o (.inr (.link k i)) = false)
    {B : Adversary G κ Yb Prop} (hd : B.Calls isDeliver d) (hq : B.Calls Sum.isLeft q) :
    (onePair c C nm Mac F expandA dg K B).Calls o (l * q + (301 * l + b) * d + (a + 2 * b)) := by
  have := serve_budget (h := others c C nm Mac F expandA dg K) (o' := o) (k₁ := l) (k₂ := 301 * l + b)
    (fun u => if u.1.length ≤ min (K (c + 1)) (K (c + 2)) then a + 2 * b else 0) (fun x (s, z) => ⟨_, ?_,
      others_calls c C nm Mac F expandA dg K one hl ha hb h₁ h₂ h₃ x s z,
      leaves_mono (others_length c C nm Mac F expandA dg K x s z) fun y hy => ?_⟩) hq hd ([], fun _ => none)
  · exact (this.mono (Nat.add_le_add_left (if_pos (Nat.zero_le _)).le _)).map
  · dsimp only
    split_ifs <;> omega
  · dsimp only
    rw [hy]
    cases isStart x <;> simp only [Bool.toNat_true, Bool.toNat_false, Bool.false_eq_true, true_and, false_and, if_false] <;>
      split_ifs <;> omega
theorem counts : Counts := by
  intro G κ Yb _ _ L C nm Mac F expandA c dg B K d q one hd hq
  replace hd : B.Calls isDeliver d := .of_le (by rintro (_ | _ | _ | _ | _ | _ | _) h <;> exact h) hd
  refine ⟨(onePair_calls c C nm Mac F expandA dg K (l := 0) (a := 1) (b := 0) one ?_ ?_ ?_ ?_ ?_ ?_ hd hq).mono (by omega),
    (onePair_calls c C nm Mac F expandA dg K (l := 0) (a := 0) (b := 1) one ?_ ?_ ?_ ?_ ?_ ?_ hd hq).mono (by omega),
    (onePair_calls c C nm Mac F expandA dg K (l := 1) (a := 0) (b := 0) one ?_ ?_ ?_ ?_ ?_ ?_ hd hq).mono (by omega)⟩
  all_goals intros; first | rfl | exact le_rfl
end Nunatak.Engine.Keygen.Bind
