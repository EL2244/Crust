import Rime.Estimates.Repair.Proof.Costs.KeyMove
open Rime.Estimates.Repair.Still.Keygen
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Rime.Estimates.Repair.Costs
open Rime.Estimates.Costs
variable [Caps]
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Keygen
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {r : ℕ} {cost : T.Req → ℕ} {α β : Type} {wd : ℕ}
abbrev upWeight (wd : ℕ) : Still.Keygen.Op T ⊕ Moves.Spot G ⊕ Empty → ℕ := Sum.elim (weight wd) fun _ => 1
theorem weighs_alone {p : Still.Keygen.Mid T α} {n : ℕ} (h : Weighs (weight wd) p n) :
    Weighs (Sum.elim (weight wd) fun e : Empty => e.elim) (Still.Keygen.alone p) n :=
  h.via fun _ => weighs_call _ le_rfl
theorem weighs_right {p : Prog (Still.Keygen.Op T ⊕ Empty) (Two Op.Reply Nothing) β} {n : ℕ}
    (h : Weighs (Sum.elim (weight wd) fun e : Empty => e.elim) p n) : Weighs (upWeight (T := T) wd) (right (V₀ := Moves.Spot.Ans) p) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b (h b hb)
  | ask y f ih =>
    rcases y with x | e
    · exact ⟨h.1, fun r => ih r (h.2 r)⟩
    · exact e.elim
theorem weighs_refused (x : Call T) (hx : x.isOra = false) : Weighs (moved (T := T) wd cost) (Moves.refused x) 0 := by
  cases x <;> first | trivial | simp [Call.isOra] at hx
variable (hw : 1 ≤ wd ∧ wd ≤ G.width + 2) (hc : ∀ g a room x l, Law.Calls (fun _ => true) (T.step g a room x l) (cost x))
include hw hc
theorem weighs_inner (y : Still.Call T ⊕ Moves.Spot G) (u : Still.Keygen.Up T) :
    Weighs (upWeight wd) ((Still.Keygen.upper C' ld T r).inner Moves.Spot.Ans y u) (moved wd cost y) := by
  rcases y with y | z
  · exact weighs_right (weighs_alone (weighs_serve hw hc y u))
  · exact ⟨le_rfl, fun _ => trivial⟩
theorem weighs_request0 (u : Still.Keygen.Up T) (m : ℕ) (l : ℕ) (y : T.Req) (h : ¬ ∃ z, u.signers[m]? = some (.inl z)) :
    Weighs (weight wd) (Still.Keygen.serve C' ld r (.request m l y) u) 0 := by
  rw [Still.Keygen.serve]; split
  · rename_i g a e; exact absurd ⟨_, e⟩ h
  · exact Weighs.map _ (weighs_call _ (Nat.zero_le _))
  · trivial
theorem weighs_upper (x : Call T) (s : Moves.Over G × Still.Keygen.Up T) :
    Weighs (upWeight wd) ((Repair.Keygen.upper C' ld T r).host x s) (price wd C' ld r cost x s) := by
  have one := hw.1
  have l := Still.Keygen.n_le (G := G)
  have key : wd ≤ keyed G := by unfold keyed; nlinarith [Nat.zero_le G.width]
  unfold price
  split_ifs with e
  · obtain ⟨y, e⟩ := e; rw [e]; trivial
  change Weighs _ ((fun r => (r.1.1, r.1.2, r.2)) <$>
    ((Moves.moves 7 T).host x s.1).serve ((Still.Keygen.upper C' ld T r).inner Moves.Spot.Ans) s.2) _
  by_cases hr : ∃ n l' y, x = .request n l' y
  · obtain ⟨n, l', y, rfl⟩ := hr
    refine Weighs.map _ ?_
    change Weighs _ ((if s.1.lost then (·, s.1) <$> Moves.refused (.request n l' y) else Moves.act 7 (.request n l' y) s.1).serve
      ((Still.Keygen.upper C' ld T r).inner Moves.Spot.Ans) s.2)
      (if ∃ a z, s.1.signers[n]? = some a ∧ s.2.signers[a.1]? = some (.inl z) then cost y else 0)
    by_cases hl : s.1.lost
    · rw [if_pos hl]; exact (weighs_serve' (Weighs.map _ (weighs_refused _ rfl)) (weighs_inner hw hc) s.2).mono (Nat.zero_le _)
    rw [if_neg hl]
    change Weighs _ (((·, s.1) <$> (s.1.signers[n]?).elim (pure none) fun a => Moves.below (.request a.1 l' y)).serve
      ((Still.Keygen.upper C' ld T r).inner Moves.Spot.Ans) s.2) _
    cases hs : s.1.signers[n]? with
    | none => exact (weighs_serve' (ω := moved wd cost) (n := 0) (Weighs.map _ (weighs_pure _)) (weighs_inner hw hc) s.2).mono (Nat.zero_le _)
    | some a =>
      split_ifs with h
      · exact weighs_serve' (Weighs.map _ (weighs_below one _)) (weighs_inner hw hc) s.2
      · have h' : ¬ ∃ z, s.2.signers[a.1]? = some (.inl z) := fun ⟨z, e⟩ => h ⟨a, z, rfl, e⟩
        exact weighs_then (n := 0) (m := 0) (weighs_right (weighs_alone (weighs_request0 hw hc s.2 a.1 l' y h'))) (fun _ => trivial) le_rfl
  refine Weighs.map _ (weighs_serve' ?_ (weighs_inner hw hc) s.2)
  change Weighs _ (if s.1.lost then (·, s.1) <$> Moves.refused x else Moves.act 7 x s.1) _
  cases x with
  | ora z => exact weighs_ite (fun _ => Weighs.map _ ((weighs_below one _).mono key)) fun _ => Weighs.map _ ((weighs_below one _).mono key)
  | name p => exact weighs_ite (fun _ => Weighs.map _ ((weighs_refused _ rfl).mono (Nat.zero_le _))) fun _ => (weighs_name one 7 s.1 p).mono (Nat.zero_le _)
  | start i => exact weighs_ite (fun _ => Weighs.map _ ((weighs_refused _ rfl).mono (Nat.zero_le _))) fun _ => weighs_start one 7 s.1 i
  | step m y => exact weighs_ite (fun _ => Weighs.map _ ((weighs_refused _ rfl).mono (Nat.zero_le _))) fun _ => weighs_move_step one 7 s.1 m y
  | recover i y =>
    refine weighs_ite (fun _ => Weighs.map _ ((weighs_refused _ rfl).mono (Nat.zero_le _))) fun _ => (weighs_recover one 7 s.1 i y).mono ?_
    unfold loadPrice; nlinarith
  | request n l' y => exact absurd ⟨n, l', y, rfl⟩ hr
  | away i y =>
    refine weighs_ite (fun _ => Weighs.map _ ((weighs_refused _ rfl).mono (Nat.zero_le _))) fun _ => (weighs_away one 7 s.1 i y).mono ?_
    unfold workPrice; nlinarith
  | publish k y q =>
    refine weighs_ite (fun _ => Weighs.map _ ((weighs_refused _ rfl).mono (Nat.zero_le _))) fun _ => (weighs_publish one 7 s.1 k y q).mono ?_
    unfold workPrice; nlinarith
  | give n q ek =>
    refine weighs_ite (fun _ => Weighs.map _ ((weighs_refused _ rfl).mono (Nat.zero_le _))) fun _ => (weighs_give one 7 s.1 n q ek).mono ?_
    unfold workPrice; nlinarith
  | take k y q l' =>
    refine weighs_ite (fun _ => Weighs.map _ ((weighs_refused _ rfl).mono (Nat.zero_le _))) fun _ => (weighs_take one 7 s.1 (by omega) k y q l').mono ?_
    unfold takePrice; nlinarith
  | reload k y q b =>
    refine weighs_ite (fun _ => Weighs.map _ ((weighs_refused _ rfl).mono (Nat.zero_le _))) fun _ => (weighs_reload one 7 s.1 k y q b).mono ?_
    unfold loadPrice; nlinarith
  | other h w y =>
    refine weighs_ite (fun _ => Weighs.map _ ((weighs_refused _ rfl).mono (Nat.zero_le _))) fun _ => (weighs_other one 7 s.1 h w y).mono ?_
    unfold workPrice; nlinarith
  | bare k y =>
    refine weighs_ite (fun _ => Weighs.map _ ((weighs_refused _ rfl).mono (Nat.zero_le _))) fun _ => (weighs_bare one 7 s.1 k y).mono ?_
    unfold workPrice; nlinarith
end Rime.Estimates.Repair.Costs
