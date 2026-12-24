import Ml87.Glaze.Centred.Game.Proof.Fixed.FactorUnits
-- A copy of `Glaze.Centred.Game.Proof.Fixed.FactorControl` at the constants of ML-DSA-87.
/-! # The checks of a party use each unit in order -/
noncomputable section
namespace Glaze.Game.Fixed.Factor
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest
open Finset hiding image
open Argument.Host (Tied Only Wp)
variable {Γ : Setting} {i : Party Γ.ρ} {J : Finset (B32 × Order Γ)} {Qa run : ℕ} {k : Public} {G : Claims Γ} {l : Ledger Γ}

theorem only_members {Q α : Type} {R : Q → Type} {A : Q → Prop} {S : Finset (Party Γ.ρ)} {d : α} {f : Party Γ.ρ → Prog Q R α}
    (h : ∀ l, Only A (f l)) : Only A (forMembers S d f) := Only.each fun l => by split; exacts [h l, trivial]
theorem number_div (B : Order Γ) (b : ℕ) (n : Fin B.K) : B.number b n / B.K = b := by
  rw [Order.number, add_comm, Nat.add_mul_div_right _ _ n.pos, Nat.div_eq_of_lt n.2, zero_add]
theorem pick_fit {R : Rules} {x c j} (h : R.pick k x c = some j) : Fit (c j) := by
  have : j ∈ (List.finRange 64).filter fun j => decide (Fit (c j)) := by
    simp only [Rules.pick] at h
    split_ifs at h <;> first | exact List.mem_of_mem_head? h | exact List.argmin_mem h
  exact of_decide_eq_true (List.mem_filter.1 this).2

/-- Before Commit the unit is listed, and before Score it is drawn. -/
def phase : Stage Γ → Option Bool | .fresh => some false | .committed _ | .bound .. => some true | _ => none
def claims (l : Ledger Γ) : Claims Γ := fun id n S w => ∃ (h : Held Γ) (b : ℕ) (m : Fin h.order.K),
  l.pools id = some h ∧ S = (h.set, h.order.row) ∧ n = h.order.number b m ∧ phase (h.stage b) = some w ∧ (w = false → b < h.order.blocks)
theorem claims_update {id id' h n S w} (c : claims { l with pools := update l.pools id (some h) } id' n S w) :
    id' ≠ id ∧ claims l id' n S w ∨ id' = id ∧ ∃ b, ∃ m : Fin h.order.K, S = (h.set, h.order.row) ∧ n = h.order.number b m ∧ phase (h.stage b) = some w ∧ (w = false → b < h.order.blocks) := by
  obtain ⟨h', b, m, e, c⟩ := c
  by_cases q : id' = id
  · subst q; obtain rfl := Option.some_inj.1 ((update_self id' _ l.pools).symm.trans e); exact .inr ⟨rfl, b, m, c⟩
  · exact .inl ⟨q, h', b, m, (update_of_ne q ..).symm.trans e, c⟩
theorem claims_staged {id id' h b s n S w} (e : l.pools id = some h) (c : claims (l.staged id h b s) id' n S w) :
    ¬ (id' = id ∧ ∃ m : Fin h.order.K, n = h.order.number b m) ∧ claims l id' n S w ∨
      (id' = id ∧ ∃ m : Fin h.order.K, n = h.order.number b m) ∧ S = (h.set, h.order.row) ∧ phase s = some w := by
  obtain ⟨q, c⟩ | ⟨rfl, b', m, rfl, rfl, p, c⟩ := claims_update c
  · exact .inl ⟨fun x => q x.1, c⟩
  by_cases q : b' = b
  · subst q; exact .inr ⟨⟨rfl, m, rfl⟩, rfl, by simpa only [update_self] using p⟩
  · refine .inl ⟨fun ⟨_, m', x⟩ => q ?_, h, b', m, e, rfl, rfl, by simpa only [update_of_ne q] using p, c⟩
    rw [← number_div _ b' m, x, number_div]

abbrev Moves (x : Op Γ) (G : Claims Γ) (r : x.Ans) (G' : Claims Γ) : Prop := G' = after x r G
def Light : Op Γ → Prop | .join .. | .commit .. | .score .. => False | _ => True
theorem wp_light {α β : Type} {p : Code Γ α} (o : Only Light p) {f : α → Code Γ β} {P} (w : ∀ a, Wp (Ready J Qa) Moves (f a) G P) :
    Wp (Ready J Qa) Moves (p >>= f) G P :=
  (wp_only o fun x h => by cases x <;> first | exact h.elim | exact ⟨trivial, fun _ _ e => e⟩).bind fun a _ e => e ▸ w a
theorem wp_steer {β : Type} {t mu x} {f : Option Chal → Code Γ β} {P} (w : ∀ a, (∀ c, a = some c → Fit c) → Wp (Ready J Qa) Moves (f a) G P) :
    Wp (Ready J Qa) Moves (steer t k mu x >>= f) G P := by
  rw [steer, LawfulMonad.bind_assoc]
  refine wp_light ?_ fun y => ?_
  · exact Only.each fun _ => .call trivial
  rw [LawfulMonad.bind_assoc]
  refine wp_light (p := challenges _ y) (Only.each (n := 64) fun _ => .map (.call trivial)) fun c => w _ fun _ e => ?_
  obtain ⟨j, e', rfl⟩ := Option.map_eq_some_iff.1 e
  exact pick_fit e'

/-- A request to join lies within the caps. -/
def Room (J : Finset (B32 × Order Γ)) (Qa : ℕ) (x : Command (types Γ) ⊕ In Γ) : Prop :=
  ∀ id S B, x = .inr (.join id S B) → (id, B) ∈ J ∧ ∑ p ∈ J, p.2.size ≤ Qa
theorem wp_control {x} (room : Room J Qa x) : Wp (Ready J Qa) Moves (control k i run x l) (claims l)
    fun r G => ∀ id n S w, claims r.2 id n S w → G id n S w := by
  have still {y} : Wp (Ready J Qa) Moves (pure (y, l) : Code Γ (Said Γ × Ledger Γ)) (claims l)
    fun r G => ∀ id n S w, claims r.2 id n S w → G id n S w := fun _ _ _ _ c => c
  have spent {y id h b s} (e : l.pools id = some h) (q : phase s = none) : Wp (Ready J Qa) Moves
      (pure (y, l.staged id h b s) : Code Γ (Said Γ × Ledger Γ)) (claims l) fun r G => ∀ id n S w, claims r.2 id n S w → G id n S w :=
    fun _ _ _ _ c => (claims_staged e c).elim (·.2) fun c => by rw [q] at c; cases c.2.2
  have dig (pk m) : Only Light (digest (fun x => op (Γ := Γ) (.hash x)) pk m) :=
    (Only.call trivial).bind fun _ => (Only.call trivial).bind fun _ => trivial
  rcases x with x | x
  · cases x <;> try exact still
    rw [control]; split <;> exact fun _ _ _ _ c => c
  cases x with
  | join id S B =>
    rw [control]; split
    · rename_i m
      refine ⟨⟨(room _ _ _ rfl).1, (room _ _ _ rfl).2, m.2.2⟩, ?_⟩
      rintro (_ | _) _ rfl id' n S' w c
      · exact (if_neg fun e => by obtain ⟨h, _, _, e', -⟩ := c; rw [e, m.1] at e'; cases e').mpr c
      obtain ⟨q, c⟩ | ⟨rfl, b, j, rfl, rfl, p, lt⟩ := claims_update c
      · exact (if_neg q).mpr c
      · cases p
        exact (if_pos rfl).mpr ⟨rfl, lt_of_lt_of_le (Nat.add_lt_add_left j.2 _) ((Nat.succ_mul ..).symm.trans_le (Nat.mul_le_mul_right _ (lt rfl))), rfl, rfl⟩
    · exact still
  | ready id =>
    rw [control]; split
    · rename_i h e
      refine wp_light (.call (by trivial)) fun t => ?_
      split
      · exact fun _ _ _ _ c => (claims_update c).elim (·.2) fun ⟨q, b, m, c⟩ => ⟨h, b, m, q ▸ e, c⟩
      · exact still
    · exact still
  | commit id b =>
    rw [control]; split
    · rename_i h e
      split
      · rename_i m
        refine ⟨fun n => ⟨h, b, n, e, rfl, rfl, by rw [m.2.2]; rfl, fun _ => m.2.1⟩, ?_⟩
        rintro r _ rfl id' n S' w c
        obtain ⟨q, c⟩ | ⟨q, rfl, p⟩ := claims_staged e c
        · exact (if_neg q).mpr c
        · cases p; exact (if_pos q).mpr ⟨rfl, rfl⟩
      · exact still
    · exact still
  | reveal id b cms sums =>
    rw [control]; split
    · rename_i h M e _
      split
      · rename_i m
        refine wp_light (dig ..) fun _ => wp_light (.call (by trivial)) fun _ => wp_light (.call (by trivial)) fun _ id' n S' w c => ?_
        obtain ⟨-, c⟩ | ⟨⟨rfl, n, rfl⟩, rfl, p⟩ := claims_staged e c
        · exact c
        · cases p; exact ⟨h, b, n, e, rfl, rfl, by rw [m]; rfl, nofun⟩
      · exact still
    · exact still
  | score id b seeds =>
    rw [control]; split
    · rename_i h e
      split
      · rename_i v ct st
        refine wp_light ?_ fun _ => ?_
        · exact only_members fun _ => .call (by trivial)
        split
        · refine wp_light (dig ..) fun mu => (Wp.each (I := fun j G => ∀ id' n S w, claims l id' n S w →
            (∀ m : Fin h.order.K, m < j → ¬ (id' = id ∧ n = h.order.number b m)) → G id' n S w) (fun n G s => ?_) fun _ _ _ _ c _ => c).bind
            fun r G s id' n S w c => ?_
          · refine wp_light ?_ fun _ => wp_steer ?_
            · exact only_members fun _ => .call (by trivial)
            rintro (_ | c) fit
            · exact fun id' n' S w c q => s _ _ _ _ c fun m lt => q m (by omega)
            refine wp_map (wp_call ⟨s _ _ _ _ ⟨h, b, n, e, rfl, rfl, by rw [st]; rfl, nofun⟩ fun m lt q => ?_, fit c rfl⟩ ?_)
            · have := Nat.add_left_cancel q.2; omega
            · rintro _ _ rfl id' n' S w c q
              exact ⟨q n (by omega), s _ _ _ _ c fun m lt => q m (by omega)⟩
          · obtain ⟨q, c⟩ | ⟨-, -, c⟩ := claims_staged e c
            · exact s _ _ _ _ c fun m _ x => q ⟨x.1, m, x.2⟩
            · cases c
        · exact still
      · exact still
    · exact still
  | prove id b n os =>
    rw [control]; split
    · rename_i h e
      split
      · split
        · split
          · exact wp_light (.call (by trivial)) fun _ => by split <;> exact spent e rfl
          · exact spent e rfl
        · exact spent e rfl
      · exact still
    · exact still
  | answer id b =>
    rw [control]; split
    · rename_i h e
      split
      · refine wp_light ?_ fun _ => ?_
        · exact only_members fun _ => .call (by trivial)
        split
        · exact wp_light (.call (by trivial)) fun _ => spent e rfl
        · exact spent e rfl
      · exact still
    · exact still

/-! ## The steps of the pool -/
/-- A call of a step over the check starts from the state `c`. -/
def Begins (J : Finset (B32 × Order Γ)) (Qa : ℕ) : ((Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ) ⊕ Inner Γ → (scheme Γ).State → Prop
  | .inl _, _ => True | .inr y, c => y.2.2.1 = c ∧ Room J Qa y.2.1
def Ends : (y : ((Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ) ⊕ Inner Γ) → (scheme Γ).State → Steps.Ans Γ y → (scheme Γ).State → Prop
  | .inl _, c, _, c' => c' = c | .inr _, _, r, c' => c' = r.2.1
theorem wp_outer {x} {s : State₂ Γ} (room : ∀ id S B, x = .inr (.pool1 id S B) → (id, B) ∈ J ∧ ∑ p ∈ J, p.2.size ≤ Qa) :
    Wp (Begins J Qa) Ends (outer i x s) s.1 fun r c => c = r.2.1 := by
  have pool (id : B32) (x : In₂ Γ) : Wp (Begins J Qa) Ends (Prog.via (fun y => call (R := Steps.Ans Γ) (.inl y)) <|
      (s.2 id).elim (pure (Said₂.inner .refused, s)) fun p => do
        let tr ← take 64 <$> call (R := Two (Hashes₂ Γ) Ask₂.Ans) (.inl (.inl s.1.1.pk.encode))
        (·.elim (.inner .refused, s) fun r => (r.1, s.1, update s.2 id (some r.2))) <$> p.next tr s.1.2.2.pair i x) s.1 fun r c => c = r.2.1 := by
    cases s.2 id
    · rfl
    simp only [Option.elim_some, via_bind, via_map]
    have v {α : Type} (p : Calls₂ Γ α) := wp_via (Ready := Begins J Qa) (Goes := Ends) (G := s.1)
      (e := fun y => call (R := Steps.Ans Γ) (.inl y)) (fun y => wp_call trivial fun _ _ e => e) p
    refine (wp_map (P := fun _ c => c = s.1) (v _)).bind ?_
    rintro tr _ rfl
    exact wp_map ((v _).mono fun r c e => by cases r <;> exact e)
  rcases x with x | x
  · exact wp_map (wp_call ⟨rfl, nofun⟩ fun _ _ e => e)
  cases x with
  | pool1 id S B => exact wp_map (wp_call ⟨rfl, fun _ _ _ e => by cases e; exact room _ _ _ rfl⟩ fun _ _ e => e)
  | pool7 id x => exact (pool ..).bind fun r c e => wp_map (wp_call ⟨e.symm, nofun⟩ fun _ _ e => e)
  | pool2 | pool3 | pool4 | pool5 | pool6 => exact pool ..
  | _ => exact wp_map (wp_call ⟨rfl, nofun⟩ fun _ _ e => e)

end Glaze.Game.Fixed.Factor
