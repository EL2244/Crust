import Glaze.Game.Quantum.Proof.Tosses.Plan
/-! # The pad of a commitment becomes a function of its fingerprint -/
noncomputable section
namespace Glaze.Game.Quantum.Tossing.Printing
open Common hiding box
open Common.Hop Classical Function Finset
open MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Tosses Sessions.Desks
variable {P : Plan} {Z : Type} {V : Z → Type} {σ σ' : Source P V}

/-! ## The flagged host reads no pad by a fingerprint -/
section
variable (e₁ : σ.com = σ'.com) (e₂ : σ.toss = σ'.toss) (e₃ : σ.crs = σ'.crs)
include e₁ e₂ e₃
theorem answer_congr : answer σ = answer σ' := by
  funext z x; cases x <;> simp only [answer, e₁, e₂, e₃]
theorem total_congr (z : State P) (s k r) : ∀ l m, total σ z s k r l m = total σ' z s k r l m
  | [], _ => rfl
  | j :: l, m => by simp only [total, answer_congr e₁ e₂ e₃, total_congr z s k r l]
omit e₂ e₃ in
theorem twice_congr (z : State P) (s r) : ∀ l, twice σ z s r l = twice σ' z s r l
  | [] => rfl
  | j :: l => by
    unfold twice
    rcases z.vowed (s, j) with _ | ⟨c, _ | r'⟩
    iterate 2 exact twice_congr z s r l
    simp only [e₁, twice_congr z s r l]
theorem veiled_congr (x : Call P) (z : State P) : veiled σ x z = veiled σ' x z := by
  rcases x with x | ⟨s, j⟩ | ⟨s, j, k⟩ | ⟨s, k, r⟩
  · simp only [veiled, host, answer_congr e₁ e₂ e₃]
  · simp only [veiled, host, Tossing.vow, answer_congr e₁ e₂ e₃]
  · rfl
  · simp only [veiled, host, Tossing.expand, answer_congr e₁ e₂ e₃, total_congr e₁ e₂ e₃]
theorem flagged_congr (x : Call P) (z : State P × Prop) : flagged σ x z = flagged σ' x z := by
  cases x <;> simp only [flagged, veiled_congr e₁ e₂ e₃, twice_congr e₁]
end

/-! ## The calls of a step -/
section
variable {c : Z → Bool} (h₁ : ∀ a r, Law.Calls c (σ.com a r) 1) (h₂ : ∀ s m, Law.Calls c (σ.toss s m) 1) (h₃ : ∀ m, Law.Calls c (σ.crs m) 1)
include h₁ h₂ h₃
theorem calls_answer (z : State P) (x : Hash P) : Law.Calls c (answer σ z x) 1 := by
  cases x <;> simp only [answer]
  · cases z.com _; exacts [h₁ .., trivial]
  · cases z.toss _; exacts [h₂ .., trivial]
  · cases z.crs _; exacts [h₃ .., trivial]
theorem calls_total (z : State P) (s k r) : ∀ l m, Law.Calls c (total σ z s k r l m) l.length
  | [], _ => trivial
  | j :: l, m => calls_le (calls_answer h₁ h₂ h₃ z (.commit s j (r j))) (fun _ => calls_ite (calls_total z s k r l _) trivial)
      (by simp [Nat.add_comm])
theorem calls_expand (z : State P) (s m) : Law.Calls c (Tossing.expand σ z s m) 2 :=
  calls_le (calls_answer h₁ h₂ h₃ z (.toss s m)) (fun _ => calls_ite (Law.calls_map.2 (calls_answer h₁ h₂ h₃ z (.crs m))) trivial) le_rfl
omit h₂ h₃ in
theorem calls_twice (z : State P) (s r) : ∀ l, Law.Calls c (twice σ z s r l) l.length
  | [] => trivial
  | j :: l => by
    have ih := calls_twice z s r l
    unfold twice
    rcases z.vowed (s, j) with _ | ⟨c, _ | r'⟩
    iterate 2 exact Law.calls_mono ih (Nat.le_succ _)
    exact calls_ite (calls_le (h₁ ..) (fun _ => Law.calls_map.2 ih) (by simp [Nat.add_comm])) (Law.calls_mono ih (Nat.le_succ _))
theorem calls_veiled (x : Call P) (z : State P) : Law.Calls c (veiled σ x z) (P.N + 2) := by
  rcases x with x | ⟨s, j⟩ | ⟨s, j, k⟩ | ⟨s, k, r⟩
  · exact Law.calls_map.2 (Law.calls_mono (calls_answer h₁ h₂ h₃ z x) (by omega))
  · simp only [veiled, host]
    rcases z.vowed (s, j) with _ | c
    · refine calls_ite (calls_le (n := 0) (calls_sample _) (fun _ => calls_le (n := 0) (calls_sample _) (fun r => calls_le (m := 0) (k := 1)
        (calls_answer h₁ h₂ h₃ z (.commit s j r)) (fun _ => trivial) le_rfl) le_rfl) (by omega)) fun _ _ => trivial
    · trivial
  · simp only [veiled]
    rcases z.vowed (s, j) with _ | ⟨c, _ | r⟩
    exacts [trivial, fun _ _ _ _ => trivial, trivial]
  · refine Law.calls_map.2 (calls_le (m := 2) (calls_total h₁ h₂ h₃ z s k r _ 0) (fun y => ?_) ?_)
    · rcases y with _ | m
      · trivial
      rcases z.done s with _ | ⟨k', v⟩
      exacts [Law.calls_map.2 (calls_expand h₁ h₂ h₃ z s m), calls_ite trivial (Law.calls_map.2 (calls_expand h₁ h₂ h₃ z s m))]
    · rw [length_sort]; have := P.few s; omega
theorem calls_flagged (x : Call P) (z : State P × Prop) : Law.Calls c (flagged σ x z) (2 * (P.N + 1)) := by
  rcases x with x | ⟨s, j⟩ | ⟨s, j, k⟩ | ⟨s, k, r⟩
  iterate 3 exact Law.calls_map.2 (Law.calls_mono (calls_veiled h₁ h₂ h₃ _ z.1) (by omega))
  refine calls_le (calls_twice h₁ z.1 s r _) (fun _ => Law.calls_map.2 (calls_veiled h₁ h₂ h₃ _ z.1)) ?_
  rw [length_sort]; have := P.few s; omega
end
theorem costs_of_sends {Q α : Type} {R : Q → Type} {o : Q → Bool} (b : ℕ) {p : Prog Q R α} : ∀ {n w : ℕ}, Law.Calls (!o ·) p n → b * n ≤ w →
    Sess.Costs (fun x => if o x then 0 else b) p w := by
  induction p with
  | ret a => exact fun _ _ => trivial
  | draw q k ih => exact fun h l y hy => ih y (h y hy) l
  | ask x k ih =>
    intro n w h l
    have h1 := h.1; have h2 := h.2
    cases e : o x <;> simp only [e, Bool.not_false, Bool.not_true, Bool.toNat_true, Bool.toNat_false] at h1 h2
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h1
      rw [Nat.mul_succ] at l
      exact ⟨by simp only [e]; simp; omega, fun r => ih r (h2 r) (by simp only [e]; simp; omega)⟩
    · exact ⟨by simp [e], fun r => ih r (h2 r) (by simpa [e] using l)⟩

/-! ## The step -/
abbrev Secret (P : Plan) := (P.S × P.Id) × P.Rnd
abbrev Pairs (P : Plan) : Secret P → Type := fun _ => P.Fp × P.W
/-- Commitments go to the box, and tosses and matrices are private. -/
def toPairs : (z : Hash P) → Prog (Secret P ⊕ Hash P) (Two (Pairs P) (Hash.Ans P)) z.Ans
  | .commit s j r => call (R := Two (Pairs P) (Hash.Ans P)) (.inl ((s, j), r))
  | z => call (R := Two (Pairs P) (Hash.Ans P)) (.inr z)
def pairOff : Hash P → Hash P ⊕ Secret P | .commit s j r => .inr ((s, j), r) | z => .inl z
def pairOff' : (z : Hash P) → Two (Hash.Ans P) (Pairs P) (pairOff z) → z.Ans | .commit .., y | .toss .., y | .crs _, y => y
def pairOn : Point P → Hash P ⊕ Secret P ⊕ (P.S × P.Id) × P.Fp
  | .print a r => .inr (.inl (a, r)) | .pad a fp => .inr (.inr (a, fp)) | .toss s m => .inl (.toss s m) | .crs m => .inl (.crs m)
def pairOn' : (z : Point P) → Two (Hash.Ans P) (SmallRange.Cell (Secret P) P.Fp fun _ : P.S × P.Id => P.W) (pairOn z) → z.Ans
  | .print .., y | .pad .., y | .toss .., y | .crs _, y => y
/-- A call of the hash, on the private points. -/
def onPoints : (z : Hash P) → Prog (Point P) (Point.Ans P) z.Ans
  | .commit s j r => (points P).com (s, j) r | .toss s m => (points P).toss s m | .crs m => (points P).crs m
theorem flagged_points (x : Call P) (z : State P × Prop) : (flagged (direct P) x z).via onPoints = flagged (points P) x z :=
  (via_flagged ..).trans (flagged_congr (funext₂ fun a r => via_call onPoints (.commit a.1 a.2 r)) (funext₂ fun s m => via_call onPoints (.toss s m))
    (funext fun m => via_call onPoints (.crs m)) x z)
theorem forwards_flagged : JointTest.Quantum.Proof.Forwards isG (fun _ => true) (flagged (direct P)) := by
  rintro (x | _ | _ | _) z hx <;> try cases hx
  rcases x with ⟨s, j, r⟩ | ⟨s, m⟩ | m <;> simp only [flagged, veiled, host, answer]
  · cases z.1.com (s, j, r)
    exacts [.inr ⟨.commit s j r, id, trivial, rfl⟩, .inl ⟨_, rfl⟩]
  · cases z.1.toss (s, m)
    exacts [.inr ⟨.toss s m, id, trivial, rfl⟩, .inl ⟨_, rfl⟩]
  · cases z.1.crs m
    exacts [.inr ⟨.crs m, id, trivial, rfl⟩, .inl ⟨_, rfl⟩]
end Printing
open Common hiding box
open Common.Hop Printing Sessions.Desks
theorem prints : Prints := fun P _ _ B v n b c => by
  have := factors (Printing.Secret P) (P.S × P.Id) P.Fp (fun _ => P.W) Prod.fst _ _ (Fintype.card P.Fp) false Fintype.card_pos le_rfl <|
    bounds_layer (ν₀ := hashLaw P) (s := (.init P, False)) (ok := (¬ ·.2)) (h := flagged (direct P)) (r := toPairs) (a := fun _ => true)
      (k := fun _ => true) (w := 2 * (P.N + 1) * (n + 2)) forwards_flagged
      (by
        rintro (⟨s, j, r⟩ | ⟨s, m⟩ | m) _
        exacts [⟨.inl ((s, j), r), id, fun _ _ => rfl, rfl⟩, ⟨.inr (.toss s m), id, fun _ _ => rfl, rfl⟩, ⟨.inr (.crs m), id, fun _ _ => rfl, rfl⟩])
      (fun x s hx => by rw [if_neg hx]; exact calls_flagged (fun _ _ => calls_one _) (fun _ _ => calls_one _) (fun _ => calls_one _) x s)
      (by rintro (_ | _ | _) <;> exact ⟨Bool.toNat_le _, fun _ => trivial⟩)
      (costs_of_sends (o := isG) (2 * (P.N + 1)) (c ()) (Nat.mul_le_mul_left _ (by omega))) b
  rw [factoring, Bool.not_false, factoring,
    through_still (ν₁ := hashLaw P) (e := pairOff) (m := pairOff') ⟨by
      rintro (_ | _ | _) (_ | _ | _) e <;> simp_all [pairOff], by
      rintro (_ | _ | _) <;> exact PMF.map_id _⟩ call (by rintro (_ | _ | _) <;> rfl) trivial,
    through_still (ν₁ := Point.law P) (e := pairOn) (m := pairOn') ⟨by
      rintro (_ | _ | _ | _) (_ | _ | _ | _) e <;> simp_all [pairOn], by
      rintro (_ | _ | _ | _) <;> exact PMF.map_id _⟩ onPoints (by rintro (_ | _ | _) <;> rfl) trivial] at this
  simp only [via_self, flagged_points, Gains.under, max_self, zero_add, one_mul] at this
  exact (Moment.chance_box ..).trans_le (this.trans_eq (congrArg (· + _) (Moment.chance_box ..).symm))
end Glaze.Game.Quantum.Tossing
