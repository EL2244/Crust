import Ml87.Glaze.Centred.Proof.Service.Step
-- A copy of `Glaze.Centred.Proof.Service.Count` at the constants of ML-DSA-87.
/-! # The budget of one party over the whole game -/
noncomputable section
namespace Glaze.Game.Generated.Serves
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
variable {Γ : Setting} {π : Primitives} {α : Type} {D : Draws Γ.Δ Γ.R} {test : ℕ → Pair → Prop} {own binds : Prop}
  {O : Type} {RO : O → Type} {ora : (z : Hash₅ Γ π) → Prog O RO (Hashes₅ Γ π z)}
  {use : Party Γ.ρ → π.sig.SK × π.kem.DK → (x : Crypt Γ π) → Prog O RO x.Ans} {list : Party Γ.ρ → π.sig.PK × π.kem.EK → π.sig.PK × π.kem.EK}

theorem register₀ {o : O → Bool} (bad c) (x : Ask₅ Γ π) (z) {n} : (register (R := RO) bad c x z).Calls o n := by
  cases x with
  | coins x y => exact (Prog.Calls.sample _ _).map
  | _ => trivial
/-- The party and the list of a step that opens a coin. -/
def opening : Event (schemeOn (π := π) D test own binds ora use list) → Option (Party Γ.ρ × (Party Γ.ρ → Dig))
  | .step i _ (.inr (.two cms _)) (.two ..) _ => some (i, cms) | _ => none
variable (i : Party Γ.ρ) (w : Log (schemeOn (π := π) D test own binds ora use list))
/-- The coins that `i` opened, and the runs of key generation that it started. -/
def opens : ℕ := (w.events.filterMap opening).countP (·.1 = i)
def starts : ℕ := w.events.countP fun | .step l _ (.inl (.keygen ..)) _ _ => l = i | _ => false
theorem numbered_eq : numbered w = {v ∈ ((w.events.filterMap opening).map (·.2)).toFinset | ∀ i, ¬ w.Corrupt i → (i, v) ∈ w.events.filterMap opening} := rfl
theorem numbered_le (h : ¬ w.Corrupt i) : #(numbered w) ≤ opens i w := by
  rw [numbered_eq, opens]
  generalize w.events.filterMap opening = L
  calc _ ≤ #((L.filter (·.1 = i)).map (·.2)).toFinset := card_le_card fun v hv => by simpa using (mem_filter.1 hv).2 i h
    _ ≤ _ := (List.toFinset_card_le _).trans (by rw [List.length_map, List.countP_eq_length_filter])
theorem opens_add (F : Fee) (l run x y notes) : F.d * opens i (w.add (.step l run x y notes)) ≤ F.d * opens i w + if l = i then F.said y else 0 := by
  simp only [opens, Log.add, List.filterMap_cons]
  split
  · exact Nat.le_add_right _ _
  next v e =>
    unfold opening at e
    split at e <;> cases e
    next e => cases e; by_cases h : l = i <;> simp [h, Fee.said, Opens, Nat.mul_succ]
theorem starts_add (l run x y notes) : starts i (w.add (.step l run x y notes)) = starts i w + if l = i ∧ Starts x then 1 else 0 := by
  unfold starts Log.add
  rcases x with (_ | _ | _ | _ | _) | _ <;> simp [List.countP_cons, Starts]

variable {i} {o : O → Bool} {κ : Crypt Γ π → Bool} {F : Fee} {C : Finset (Party Γ.ρ)} {R₀ : ℕ} (pays : ∀ keys, F.Pays κ keys) (free : ∀ z, (ora z).Calls o 0)
  (mine : ∀ k y, (use i k y).Calls o (κ y).toNat) (other : ∀ l ≠ i, ∀ k y, (use l k y).Calls o 0)
variable (i F C R₀) in
/-- The budget covers the runs of the party, its reserve, the coins that it opened and the runs that it may still start. -/
def Covers (g : Config (schemeOn (π := π) D test own binds ora use list)) (m : ℕ) : Prop := (g.log.Corrupt i → i ∈ C) ∧
  ∃ P : Finset ℕ, (∀ n ∉ P, F.run ((g.state i).2.1 n).1 = 0) ∧
    ∑ n ∈ P, F.run ((g.state i).2.1 n).1 + F.ψ (g.state i).2.2.1.count + F.d * opens i g.log + F.start Γ * (R₀ - starts i g.log) ≤ m
/-- Marks the oracle moves that `o` marks. -/
def direct (o : O → Bool) : Move (schemeOn (π := π) D test own binds ora use list) → Bool | .oracle z => o z | _ => false
include free in
theorem host_calls {κ : Crypt Γ π → Bool} {u : (x : Crypt Γ π) → Prog O RO x.Ans} (h : ∀ y, (u y).Calls o (κ y).toNat) (bad l y z) :
    (host ora u bad l y z).Calls o (uses κ y).toNat := by
  rcases y with (y | y) | y
  exacts [(free y).map, register₀ .., (h y).map]
include pays free mine other in
theorem answer_owes (Qa Qs Qr : ℕ) (x) (g : Config (schemeOn (π := π) D test own binds ora use list)) (m : ℕ) (hx : direct o x = false)
    (h : Covers i F C R₀ g m) : Owes o ((modelOn D test own binds ora use list R₀ Qa Qs Qr).answer x g) m fun r => Covers i F C R₀ r.2 := by
  rcases x with z | ⟨l, run, x⟩ | l | ⟨d, x⟩ <;> rw [Model.answer]
  · exact .mapped (Prog.Calls.call_zero (o := o) hx _) le_rfl fun _ => h
  · refine .branch (fun ok => .free (Prog.Calls.sample _ _) fun u => ?_) fun _ => .ret h le_rfl
    obtain ⟨bad, P, out, sum⟩ := h
    have bad' (y notes) : (g.log.add (.step l run x y notes)).Corrupt i → i ∈ C := fun c => bad (by simpa [Log.Corrupt, Log.add] using c)
    erw [step_host (u := u), bind_map_left]
    by_cases e : l = i
    · subst e
      have lt : Starts x → starts l g.log < R₀ := fun s => by
        rcases x with (_ | _ | _ | _ | _) | _
        exacts [ok.2.1, s.elim, s.elim, s.elim, s.elim, s.elim]
      have cut : F.run ((g.state l).2.1 run).1 + ∑ n ∈ P.erase run, F.run ((g.state l).2.1 n).1 = ∑ n ∈ P, F.run ((g.state l).2.1 n).1 := by
        by_cases r : run ∈ P
        · exact add_sum_erase P (fun n => F.run ((g.state l).2.1 n).1) r
        · rw [out run r, erase_eq_of_notMem r, Nat.zero_add]
      set k := ∑ n ∈ P.erase run, F.run ((g.state l).2.1 n).1 + F.d * opens l g.log + F.start Γ * (R₀ - (starts l g.log + if Starts x then 1 else 0)) with hk
      refine (((wired_pays l test pays run x (g.state l).2).serve (host_calls free (mine _) _ _) _).frame (k := k) ?_
        (P' := fun r m => ∃ m', F.Left run (g.state l).2 r.1 m' ∧ m' + k ≤ m) fun r m a => ⟨_, le_rfl, m, a, le_rfl⟩).seq fun r m ⟨m', a, b⟩ =>
        .ret ⟨bad' _ _, insert run (P.erase run), fun n hn => ?_, ?_⟩ le_rfl
      · split at hk
        next s =>
          have e : R₀ - starts l g.log = R₀ - (starts l g.log + 1) + 1 := by have := lt s; omega
          rw [e, Nat.mul_succ] at sum; rw [if_pos s]; omega
        next s => rw [if_neg s]; rw [Nat.add_zero] at hk; omega
      · have ne : n ≠ run := fun c => hn (c ▸ mem_insert_self _ _)
        simp only [update_self, a.2 n ne]; exact out n fun c => hn (mem_insert_of_mem (mem_erase.2 ⟨ne, c⟩))
      · have := opens_add l g.log F l run x r.1.1.1 r.1.1.2
        have a₁ := a.1
        simp only [update_self, starts_add, true_and, if_true, sum_insert (notMem_erase _ _)] at this ⊢
        rw [sum_congr rfl fun n hn => by rw [a.2 n (mem_erase.1 hn).1]]
        omega
    · refine .free (serve₀ (fun y z => ?_) _ _) fun r => .ret ⟨bad' _ _, P, ?_⟩ le_rfl
      · rcases y with (y | y) | y
        exacts [(free y).map, register₀ .., (other l e _ y).map]
      · have := opens_add i g.log F l run x r.1.1.1 r.1.1.2
        simp only [@update_of_ne _ _ (_) _ _ (Ne.symm e), starts_add, e, false_and, if_false, Nat.add_zero] at this ⊢
        exact ⟨out, by omega⟩
  · split
    next k => exact k.1.elim
    next => exact .ret h le_rfl
  · split
    exacts [.mapped (register₀ ..) le_rfl fun _ => h, .ret h le_rfl]
include pays free mine other in
theorem play_owes (Qa Qs Qr : ℕ) {A : Adversary (schemeOn (π := π) D test own binds ora use list) α} (hA : ∀ x, (A x).Calls (direct o) 0) :
    Owes o ((modelOn D test own binds ora use list R₀ Qa Qs Qr).play C A) (F.ψ 0 + F.start Γ * R₀)
      fun r m => (r.2.log.Corrupt i → i ∈ C) ∧ F.d * opens i r.2.log ≤ m := by
  simp only [Model.play, bind_assoc, pure_bind]
  refine .free (each₀ fun _ => closed₀ _) fun id => .free (each₀ fun _ => closed₀ _) fun kem =>
    (Owes.kept (I := Covers i F C R₀) (answer_owes pays free mine other _ _ _) (hA _) ⟨?_, ∅, fun _ _ => rfl, ?_⟩).within
      fun r m ⟨a, _, _, b⟩ => ⟨a, by omega⟩
  · simp [Log.Corrupt]
  · simp [starts, opens, opening, List.countP_map, List.filterMap_map, Function.comp_def]

end Glaze.Game.Generated.Serves
