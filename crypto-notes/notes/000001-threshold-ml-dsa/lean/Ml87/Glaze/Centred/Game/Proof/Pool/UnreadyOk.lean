import Ml87.Glaze.Centred.Game.Proof.Pool.UnreadyCalls
-- A copy of `Glaze.Centred.Game.Proof.Pool.UnreadyOk` at the constants of ML-DSA-87.
/-! # The calls of a step fit and are paid for -/
noncomputable section
namespace Glaze.Game.Hybrid.Links
open Common hiding Vec
open Common.Threshold Function Classical
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {α β : Type} (C : Finset (Party Γ.ρ))
variable {C} {t : LowSt Γ} {p q : Low Γ α} {m n : ℕ}

theorem Ok.mono (h : Ok C p t m) (le : m ≤ n) : Ok C p t n := by
  induction p generalizing t m n with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (h b hb) le
  | ask x k ih => exact ⟨h.1, h.2.1.trans le, fun r hr => ih r.1 (h.2.2 r hr) (by omega)⟩
theorem Ok.bind {f : α → Low Γ β} (h : Ok C p t m) (hf : ∀ r ∈ (lawWith (low C) p t).support, Ok C (f r.1) r.2 n) :
    Ok C (p >>= f) t (m + n) := by
  induction p generalizing t m with
  | ret a => exact (hf (a, t) (mem_lawWith_pure.2 rfl)).mono (Nat.le_add_left ..)
  | draw l k ih => exact fun b hb => ih b (h b hb) fun r hr => hf r ((PMF.mem_support_bind_iff ..).2 ⟨b, hb, hr⟩)
  | ask x k ih =>
    have := h.2.1
    exact ⟨h.1, by omega, fun w hw =>
      (ih w.1 (h.2.2 w hw) fun r hr => hf r ((PMF.mem_support_bind_iff ..).2 ⟨w, hw, hr⟩)).mono (by omega)⟩
theorem Ok.map {f : α → β} (h : Ok C p t n) : Ok C (f <$> p) t n := h.bind (n := 0) (f := fun a => pure (f a)) fun _ _ => trivial
theorem Ok.call {y : LowOp Γ} (h : Fits y t) (le : price y t ≤ n) : Ok C (call y) t n := ⟨h, le, fun _ _ => trivial⟩
theorem Ok.ite {b : Prop} [Decidable b] (h : b → Ok C p t n) (h' : Ok C q t n) : Ok C (if b then p else q) t n := by
  split; exacts [h ‹_›, h']
theorem Ok.each {k : ℕ} {f : Fin k → Low Γ α} {I : LowSt Γ → Prop} (hf : ∀ i t, I t → Ok C (f i) t 0)
    (keep : ∀ i t, I t → ∀ r ∈ (lawWith (low C) (f i) t).support, I r.2) (h : I t) : Ok C (each k f) t 0 := by
  induction k generalizing t with
  | zero => trivial
  | succ k ih =>
    exact (hf 0 t h).bind (n := 0) fun r hr =>
      (ih (fun i => hf i.succ) (fun i => keep i.succ) (keep 0 t h r hr)).bind (n := 0) fun _ _ => trivial
/-- The most that a call costs. Calls that must fit are priced out. -/
def ceiling : LowOp Γ → ℕ
  | .inr (.inr (.inl (.make ..))) | .inr (.inr (.inl (.show _))) => 65
  | .inr (.inr (.inl (.ask _))) | .inr (.inr (.inr (.fix ..))) | .inr (.inr (.inr (.ask _))) => 1
  | _ => 0
theorem Ok.of_paid (h : Paid ceiling p n) (le : n ≤ 64) : Ok C p t n := by
  induction p generalizing t n with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (h b hb) le
  | ask y k ih =>
    have c := h.1.trans le
    have : Fits y t ∧ price y t ≤ ceiling y := by
      rcases y with x | x | x | x
      · exact ⟨trivial, le_rfl⟩
      · exact ⟨trivial, le_rfl⟩
      · cases x <;> first | exact ⟨trivial, le_rfl⟩ | exact absurd c (by simp [ceiling])
      · rcases x with z | _ | _
        · cases z <;> simp only [Fits, price, ceiling, true_and] <;> (try split_ifs) <;> omega
        all_goals exact ⟨trivial, le_rfl⟩
    exact ⟨this.1, this.2.trans h.1, fun r _ => (ih r.1 (h.2 r.1) (by omega)).mono (by omega)⟩
open Late
theorem paid_oracle' (z : Ora₂ Γ) : Paid ceiling (oracle z) 1 := by cases z <;> exact paid_call (by simp [ceiling])
theorem ok_completing (tr : Bytes) (id : B32) (p : Seat Γ) (s : Up Γ) : Ok C (completing C tr id p s) t 1 := by
  refine .of_paid (paid_then (paid_call le_rfl) fun seen => ?_) (by omega)
  split
  · exact paid_then (paid_call le_rfl) fun _ => .bind (n := 0) (paid_call le_rfl) fun _ => trivial
  · trivial
theorem ok_make {h : Name Γ} {x : Ext} (h₁ : t.sec.names h = none) (h₂ : t.sec.made h = none) : Ok C (sec (.make h x)) t 1 :=
  ⟨⟨h₁, h₂⟩, le_rfl, fun _ _ => trivial⟩
theorem ok_show {h : Name Γ} {v} (h₁ : t.sec.names h = none) (h₂ : t.sec.made h = some v) : Ok C (sec (.show h)) t n :=
  ⟨⟨h₁, h₂ ▸ nofun⟩, Nat.zero_le _, fun _ _ => trivial⟩
theorem ok_weights {k : ℕ} {id : B32} {seed d : Dig} {L} (e : t.toss.table (.checkSeed id seed L) = some d) :
    Ok C (each k fun n => oracle (.weights d n)) t 0 :=
  .each (I := Reads t) (fun _ _ r => .call trivial (le_of_eq (if_pos (.inr (.inr (.inl ⟨_, _, r.toss _ _ e, rfl⟩))))))
    (fun _ _ r _ hc => r.trans (mem_oracle hc)) (.refl _)
theorem reads_weights {k : ℕ} {z : Fin k → Dig × ℕ} {r} (hr : r ∈ (lawWith (low C) (each k fun n => oracle (.weights (z n).1 (z n).2)) t).support) :
    Reads t r.2 :=
  (mem_each Reads.refl Reads.trans (Post := fun _ _ _ => True) (fun _ _ _ _ _ _ => trivial) (fun _ _ _ hr => ⟨by exact mem_oracle hr, trivial⟩) t r hr).1
theorem reads_checks {S : Finset (Party Γ.ρ)} {id : B32} {v : Dig} {i : Party Γ.ρ} {r}
    (hr : r ∈ (lawWith (low C) (forMembers S 0 fun l => keyed (.check id v i l)) t).support) : Reads t r.2 :=
  (mem_members Reads.refl Reads.trans (Post := fun _ _ _ => True) (fun _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ hr => ⟨by exact mem_keyed hr, trivial⟩) t r hr).1
theorem ok_pooling (N : Γ.ρ.N ≤ 25) {i : Party Γ.ρ} (tr : Bytes) {id : B32} {p : Seat Γ} {u : Up Γ} {P : Coins Γ}
    (S : Sits C (u, t) i id p P) (s : Up Γ) (x : In₂ Γ) : Ok C (pooling C i tr id p s x) t 64 := by
  cases x
  case pool2 =>
    refine .mono (n := 64) (m := 0 + 1) (.ite (fun h => ?_) (ok_completing ..).map) (by omega)
    refine .bind (ok_show (S.names₀.2 (by omega)) (S.made₀.trans (if_pos h.1.ge))) fun _ _ => ?_
    exact (ok_completing ..).map
  case pool3 =>
    refine .of_paid (.mono (.bind (n := 1 + (1 + 0)) (paid_members fun _ => paid_oracle' _) fun _ => paid_ite
      (.bind (paid_oracle' _) fun _ => .bind (paid_oracle' _) fun _ => ?_) trivial) (by omega)) le_rfl
    exact paid_then (paid_call le_rfl) fun _ => trivial
  case pool4 => exact .ite (fun h => .map (ok_show (S.names₁.2 (by omega)) (S.made₁.trans (if_pos (by omega))))) trivial
  case pool5 =>
    refine .mono (.bind (n := 1 + (0 + (1 + (0 + (1 + 0))))) (.of_paid (paid_members fun _ => paid_oracle' _) (by omega)) fun a ha =>
      .ite (fun h => .bind (.of_paid (paid_oracle' _) (by omega)) fun b hb => ?_) trivial) (by omega)
    refine .bind (ok_weights ((mem_toss hb).2 nofun)) fun c hc => .bind (.of_paid (paid_oracle' _) (by omega)) fun d hd =>
      .bind (.of_paid (paid_members0 fun _ => paid_call le_rfl) (by omega)) fun e he => ?_
    have k := ((((mem_asks ha).1.trans (mem_toss hb).1).trans (reads_weights (z := fun n => (b.1, n)) hc)).trans (mem_oracle hd)).trans
      (reads_checks he)
    exact .bind (ok_make ((congrFun k.names _).trans (S.names₂.2 (by omega)))
      ((congrFun k.made _).trans (S.made₂.trans (if_neg (by omega))))) fun _ _ => trivial
  case pool6 => exact .ite (fun h => .map (ok_show (S.names₂.2 (by omega)) (S.made₂.trans (if_pos h.1.ge)))) trivial
  case pool7 =>
    refine .of_paid (.mono (.bind (n := 0) (paid_members fun _ => paid_oracle' _) fun _ => paid_ite (paid_ite ?_ trivial) trivial)
      (by omega)) le_rfl
    exact paid_then (paid_call le_rfl) fun _ => paid_then (paid_call le_rfl) fun _ => trivial
  all_goals trivial
theorem ok_asking (Qa Qr : ℕ) (i : Party Γ.ρ) (sent : Party Γ.ρ → Option Four) (x : Ask Γ) {u : Up Γ} (hs : Seated C (u, t)) :
    Ok C (asking C Qa Qr i sent x u) t (cost (.ask i sent x)) := by
  unfold asking
  split
  on_goal 2 => rcases e : u.seats i x.pool with _ | p <;> cases x <;> dsimp only
  case h_2.some.enter id _ _ =>
    obtain ⟨P, -, S⟩ := hs.seat i id p e
    refine .ite (fun h => fun w _ => ?_) trivial
    have a := S.names₀.2 (by omega)
    have b := S.made₀.trans (if_neg (by omega))
    show Ok C (sec (.make (0, id, i) 0) >>= _) _ _
    refine .mono (m := 1 + (1 + 0)) (Ok.bind (ok_make a b) fun r hr => .bind (ok_make ?_ ?_) fun _ _ => trivial) (by simp [cost])
    · rw [mem_made a b hr]; exact S.names₁.2 (by omega)
    · rw [mem_made a b hr]; simpa [LowSt.withMade, LowSt.sec] using S.made₁.trans (if_neg (by omega))
  case h_2.some.twist => exact .of_paid (paid_ite (paid_map (paid_oracle' _)) trivial) (by simp [cost])
  case h_2.some.prove =>
    exact .of_paid (paid_ite (.bind (n := 0) (paid_oracle' _) fun _ => paid_then (paid_call le_rfl) fun _ => trivial) trivial) (by simp [cost])
  case h_2.some.check =>
    exact .of_paid (paid_ite (paid_elim trivial fun _ => .bind (n := 0) (paid_oracle' _) fun _ => trivial) trivial) (by simp [cost])
  all_goals refine .mono (.of_paid ?_ (Nat.zero_le _)) (Nat.zero_le _)
  all_goals repeat' first
    | exact paid_pure _ _ | exact paid_call le_rfl | exact paid_sample _ _
    | refine paid_ite ?_ ?_ | refine paid_members0 fun _ => ?_ | refine paid_each0 fun _ => ?_ | refine paid_map ?_
    | refine paid_elim ?_ fun _ => ?_ | refine paid_then ?_ fun _ => ?_ | split
variable (C) in
theorem ok_upper (N : Γ.ρ.N ≤ 25) (Qa Qr : ℕ) (x : Mid Γ) {s : St Γ} (hs : Seated C s) : Ok C (upper C Qa Qr x s.1) s.2 (cost x) := by
  cases x with
  | ora z => exact .mono (.of_paid (paid_map (paid_call le_rfl)) (Nat.zero_le _)) (Nat.zero_le _)
  | key a b => exact .of_paid (paid_map (paid_call le_rfl)) (Nat.zero_le _)
  | mask a b ct n => exact .of_paid (paid_map (paid_call (Nat.zero_le _))) (by simp [cost])
  | ora₂ z => exact .of_paid (paid_map (paid_oracle' z)) (by simp [cost])
  | ideal c x =>
    refine .mono (.of_paid ?_ (Nat.zero_le _)) (Nat.zero_le _)
    unfold upper
    repeat' first | exact paid_pure _ _ | exact paid_call le_rfl | exact paid_sample _ _ | refine paid_ite ?_ ?_ | refine paid_map ?_ | split
  | ask i sent x => exact .ite (fun _ => ok_asking Qa Qr i sent x hs) trivial
  | pool i tr id x =>
    refine .ite (fun _ => ?_) trivial
    rcases e : s.1.seats i id with _ | p
    · trivial
    · obtain ⟨P, -, S⟩ := hs.seat i id p e; exact ok_pooling N _ S _ x
  | _ => trivial

end Glaze.Game.Hybrid.Links
