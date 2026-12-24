import Ml87.Glaze.Groups.Proof.Draws.Units
-- A copy of `Ml87.Glaze.Joined.Proof.Draws.Control` for keys on small groups.
/-! # The checks of a party use each unit in order -/
noncomputable section
namespace Glaze.Game.Joined.Redraw
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest
open Finset hiding image
open Argument.Host (Tied Only Wp)
open Glaze.Game.Fixed.Factor (drawing Sim wp_only wp_call wp_map wp_via)
variable {Γ : Setting} {i : Party Γ.ρ} {U : Finset Sid} {N run : ℕ} {k : Public} {G : Claims Γ × Orders Γ} {l : Ledger Γ}

theorem only_members {Q α : Type} {R : Q → Type} {A : Q → Prop} {S : Finset (Party Γ.ρ)} {d : α} {f : Party Γ.ρ → Prog Q R α}
    (h : ∀ l, Only A (f l)) : Only A (forMembers S d f) := Only.each fun l => by split; exacts [h l, trivial]
theorem only_climb {Q δ : Type} {R : Q → Type} {A : Q → Prop} {node : δ → δ → Prog Q R δ} (h : ∀ l r, Only A (node l r)) : ∀ d p x s, Only A (HashTree.climb node d p x s)
  | 0, _, _, _ => trivial
  | _ + 1, _, _, [] => trivial
  | d + 1, p, x, y :: s => (only_climb h d _ x s).bind fun z => by
    cases z
    · trivial
    · exact Only.map (by split <;> exact h ..)
theorem number_div (B : Order Γ) (b : ℕ) (n : Fin B.K) : B.number b n / B.K = b := by
  rw [Order.number, add_comm, Nat.add_mul_div_right _ _ n.pos, Nat.div_eq_of_lt n.2, zero_add]

/-- Before Commit the unit is listed, and before Score it is drawn. -/
def phase : Stage Γ → Option Bool | .fresh => some false | .committed | .bound .. => some true | _ => none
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

def orders (l : Ledger Γ) : Orders Γ := fun id => (l.pools id).map (·.order)
theorem orders_update {id h h'} (e : l.pools id = some h) (o : h'.order = h.order) : orders { l with pools := update l.pools id (some h') } = orders l := funext fun id' => by
  by_cases q : id' = id
  · subst q; simp only [orders, update_self, e, Option.map_some, o]
  · simp only [orders, update_of_ne q]

abbrev Goes (x : Op Γ) (G : Claims Γ × Orders Γ) (r : x.Ans) (G' : Claims Γ × Orders Γ) : Prop := G' = after x r G
def Light : Op Γ → Prop | .join .. | .commit .. | .score .. => False | _ => True
theorem wp_light {α β : Type} {p : Code Γ α} (o : Only Light p) {f : α → Code Γ β} {P} (w : ∀ a, Wp (Ready U N i) Goes (f a) G P) :
    Wp (Ready U N i) Goes (p >>= f) G P :=
  (wp_only o fun x h => by cases x <;> first | exact h.elim | exact ⟨trivial, fun _ _ e => e⟩).bind fun a _ e => e ▸ w a
theorem light {y : Op Γ} (h : Light y) : Only Light (op y) := .call h
theorem only_digest (pk m) : Only Light (digest (fun x => op (Γ := Γ) (.hash x)) pk m) := (Only.call trivial).bind fun _ => (Only.call trivial).bind fun _ => trivial
theorem only_rebound (id p b n sum path seeds) : Only Light (rebound (Γ := Γ) id p b n sum path seeds) := by
  refine (only_members fun l => light (y := .ora (.padCommit id l b (seeds l))) trivial).bind fun _ => (light (by trivial)).bind fun _ => (light (by trivial)).bind fun _ =>
    (only_climb (fun l r => light (y := .ora (.sumTree l r)) trivial) ..).bind fun r => ?_
  cases r
  · trivial
  · exact (light (by trivial)).map
theorem only_steer (R mu x) : Only Light (steer (Γ := Γ) R k mu x) := by
  rw [steer]
  refine Only.bind (Only.each fun _ => light (by trivial)) fun y => Only.bind (p := challenges _ y) (Only.each (n := 1024) fun _ => .map (light (by trivial))) fun _ => trivial
/-- A request to join lies within the caps. -/
def Room (U : Finset Sid) (N : ℕ) (l : Ledger Γ) (x : Command (types Γ) ⊕ In Γ) : Prop :=
  ∀ id S B, x = .inr (.join id S B) → l.pools id = none → used U (orders l) + B.size ≤ N ∧ #S = B.line.T' ∧ B.size < 2 ^ 17
def Post (r : Said Γ × Ledger Γ) (G : Claims Γ × Orders Γ) : Prop := (∀ id n S w, claims r.2 id n S w → G.1 id n S w) ∧ G.2 = orders r.2
attribute [local irreducible] forMembers steer rebound digest in
theorem wp_control {x} (room : Room U N l x) : Wp (Ready U N i) Goes (control k i run x l) (claims l, orders l) Post := by
  have still {y} : Wp (Ready U N i) Goes (pure (y, l) : Code Γ (Said Γ × Ledger Γ)) (claims l, orders l) Post := ⟨fun _ _ _ _ c => c, rfl⟩
  have spent {y id h b s} (e : l.pools id = some h) (q : phase s = none) : Wp (Ready U N i) Goes (pure (y, l.staged id h b s) : Code Γ (Said Γ × Ledger Γ)) (claims l, orders l) Post :=
    ⟨fun _ _ _ _ c => (claims_staged e c).elim (·.2) fun c => (by rw [q] at c; cases c.2.2), (orders_update e (by rfl)).symm⟩
  have one {y : Op Γ} (h : Light y) : Only Light (op y) := .call h
  rcases x with x | x
  · cases x <;> try exact still
    rw [control]; split <;> exact ⟨fun _ _ _ _ c => c, rfl⟩
  cases x with
  | join id S B =>
    rw [control]; split
    · rename_i m
      obtain ⟨a, b, c⟩ := room _ _ _ rfl m.1
      refine ⟨⟨by simp only [orders, m.1, Option.map_none], a, m.2.2, b, c, m.2.1⟩, ?_⟩
      rintro (_ | _) _ rfl
      · exact ⟨fun id' n S' w c => (if_neg fun e => by obtain ⟨h, _, _, e', -⟩ := c; rw [e, m.1] at e'; cases e').mpr c, rfl⟩
      refine ⟨fun id' n S' w c => ?_, funext fun id' => ?_⟩
      · obtain ⟨q, c⟩ | ⟨rfl, b, j, rfl, rfl, p, lt⟩ := claims_update c
        · exact (if_neg q).mpr c
        · cases p
          exact (if_pos rfl).mpr ⟨rfl, lt_of_lt_of_le (Nat.add_lt_add_left j.2 _) ((Nat.succ_mul ..).symm.trans_le (Nat.mul_le_mul_right _ (lt rfl))), rfl, rfl⟩
      · by_cases q : id' = id
        · subst q; simp only [after, if_true, orders, update_self, Option.map_some]
        · simp only [after, if_true, orders, update_of_ne q]
    · exact still
  | ready id =>
    rw [control]; split
    · rename_i h e
      refine wp_light (one (by trivial)) fun t => ?_
      show Post (ite _ _ _) _
      split
      · exact ⟨fun _ _ _ _ c => (claims_update c).elim (·.2) fun ⟨q, b, m, c⟩ => ⟨h, b, m, q ▸ e, c⟩, (orders_update e (by rfl)).symm⟩
      · exact still
    · exact still
  | commit id b =>
    rw [control]; split
    · rename_i h e
      split
      · rename_i m
        refine ⟨fun n => ⟨h, b, n, e, rfl, rfl, by rw [m.2.2]; rfl, fun _ => m.2.1⟩, ?_⟩
        rintro r _ rfl
        refine ⟨fun id' n S' w c => ?_, (orders_update e (by rfl)).symm⟩
        obtain ⟨q, c⟩ | ⟨q, rfl, p⟩ := claims_staged e c
        · exact (if_neg q).mpr c
        · cases p; exact (if_pos q).mpr ⟨rfl, rfl⟩
      · exact still
    · exact still
  | reveal id b e' =>
    rw [control]; split
    · rename_i h M e _
      split
      · rename_i m
        refine wp_light (only_digest ..) fun _ => wp_light (one (by trivial)) fun _ => wp_light (one (by trivial)) fun _ =>
          ⟨fun id' n S' w c => ?_, (orders_update e (by rfl)).symm⟩
        obtain ⟨-, c⟩ | ⟨⟨rfl, n, rfl⟩, rfl, p⟩ := claims_staged e c
        · exact c
        · cases p; exact ⟨h, b, n, e, rfl, rfl, by rw [m]; rfl, nofun⟩
      · exact still
    · exact still
  | score id b picks =>
    rw [control]; split
    · rename_i h e
      split
      · rename_i v st
        refine (Wp.each (I := fun j G => G.2 = orders l ∧ ∀ id' n S w, claims l id' n S w →
            (∀ m : Fin h.order.K, m < j → ¬ (id' = id ∧ n = h.order.number b m)) → G.1 id' n S w) (fun n G s => ?_) ⟨rfl, fun _ _ _ _ c _ => c⟩).bind
            fun r G s => ⟨fun id' n S w c => ?_, s.1.trans (orders_update e (by rfl)).symm⟩
        · refine wp_light (one (by trivial)) fun y => ?_
          dsimp only
          split
          · rename_i fit
            refine wp_map (wp_call ⟨s.2 _ _ _ _ ⟨h, b, n, e, rfl, rfl, by rw [st]; rfl, nofun⟩ fun m lt q => ?_, fit⟩ ?_)
            · have := Nat.add_left_cancel q.2; omega
            · rintro _ _ rfl
              exact ⟨s.1, fun id' n' S' w c q => ⟨q n (by omega), s.2 _ _ _ _ c fun m lt => q m (by omega)⟩⟩
          · exact ⟨s.1, fun id' n' S w c q => s.2 _ _ _ _ c fun m lt => q m (by omega)⟩
        · obtain ⟨q, c⟩ | ⟨-, -, c⟩ := claims_staged e c
          · exact s.2 _ _ _ _ c fun m _ x => q ⟨x.1, m, x.2⟩
          · cases c
      · exact still
    · exact still
  | prove id b n sum path seeds os =>
    rw [control]; split
    · rename_i h e
      split
      · rename_i v kept o m
        split
        · refine wp_light (only_rebound ..) fun _ => wp_light ?_ fun _ => wp_light (only_steer ..) fun _ => ?_
          · exact only_members fun _ => one (by trivial)
          · cases kept n with
            | none => exact spent e rfl
            | some x =>
              rw [Option.elim_some]; split
              · exact wp_light (one (by trivial)) fun y => by cases y <;> exact spent e rfl
              · exact spent e rfl
        · exact still
      · exact still
    · exact still
  | answer id b ls =>
    rw [control]; split
    · rename_i h e
      split
      · refine wp_light (one (by trivial)) fun _ => wp_light ?_ fun _ => ?_
        · exact only_members fun _ => one (by trivial)
        split
        · exact wp_light (one (by trivial)) fun _ => wp_light (one (by trivial)) fun _ => spent e rfl
        · exact spent e rfl
      · exact still
    · exact still

/-! ## The steps of the pool -/
/-- A call of a step over the check starts from the state `c`. -/
def Begins (J : Finset (Sid × Order Γ)) (U : Finset Sid) (N : ℕ) : ((Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ) ⊕ Inner Γ → (scheme Γ).State → Prop
  | .inl _, _ => True | .inr y, c => y.2.2.1 = c ∧ Room U N c.2.1 y.2.1 ∧ ∀ id S B, y.2.1 = .inr (.join id S B) → (id, B) ∈ J
def Ends : (y : ((Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ) ⊕ Inner Γ) → (scheme Γ).State → Steps.Ans Γ y → (scheme Γ).State → Prop
  | .inl _, c, _, c' => c' = c | .inr _, _, r, c' => c' = r.2.1
theorem wp_outer {J x} {s : State₂ Γ} (room : ∀ id S B, x = .inr (.list id S B) → (id, B) ∈ J ∧ (s.1.2.1.pools id = none → used U (orders s.1.2.1) + B.size ≤ N)) :
    Wp (Begins J U N) Ends (outer i x s) s.1 fun r c => c = r.2.1 := by
  have pool (id : Sid) (x : In₂ Γ) : Wp (Begins J U N) Ends (Prog.via (fun y => call (R := Steps.Ans Γ) (.inl y)) <|
      (s.2 id).elim (pure (Said₂.inner .refused, s)) fun p => do
        let tr ← take 64 <$> call (R := Two (Hashes₂ Γ) Ask₂.Ans) (.inl (.inl s.1.1.pk.encode))
        (·.elim (.inner .refused, s) fun r => (r.1, s.1, update s.2 id (some r.2))) <$> p.next tr i x) s.1 fun r c => c = r.2.1 := by
    cases s.2 id
    · rfl
    simp only [Option.elim_some, via_bind, via_map]
    have v {α : Type} (p : Calls₂ Γ α) := wp_via (Ready := Begins J U N) (Goes := Ends) (G := s.1)
      (e := fun y => call (R := Steps.Ans Γ) (.inl y)) (fun y => wp_call trivial fun _ _ e => e) p
    refine (wp_map (P := fun _ c => c = s.1) (v _)).bind ?_
    rintro tr _ rfl
    exact wp_map ((v _).mono fun r c e => by cases r <;> exact e)
  rcases x with x | x
  · exact wp_map (wp_call ⟨rfl, nofun, nofun⟩ fun _ _ e => e)
  cases x with
  | list id S B =>
    rw [outer]; dsimp only; split
    · rfl
    · rename_i m
      simp only [not_or, not_not, not_le] at m
      exact wp_map (wp_call ⟨rfl, fun _ _ _ e n => by cases e; exact ⟨(room _ _ _ rfl).2 n, m.2⟩, fun _ _ _ e => by cases e; exact (room _ _ _ rfl).1⟩ fun _ _ e => e)
  | ready id => exact (pool ..).bind fun r c e => wp_map (wp_call ⟨e.symm, nofun, nofun⟩ fun _ _ e => e)
  | toss | link | check => exact pool ..
  | _ => exact wp_map (wp_call ⟨rfl, nofun, nofun⟩ fun _ _ e => e)

end Glaze.Game.Joined.Redraw
