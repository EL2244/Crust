import Glaze.Game.Quantum.Proof.Pool.Foyer
/-! # The gains of the caller of the desk -/
noncomputable section
namespace Glaze.Game.Quantum.Pool.Foyer
open Common hiding Vec box
open Common.Threshold Common.KeyOnly Function Classical JointTest _root_.Quantum
open _root_.Quantum.Extract (Call)
open Finset hiding image
open Hybrid (Mid KeyOp SecOp TossOp PadOp CoinOp Rest Up CoinSt Seat upper coinLayer calling Point)
open Sessions.Desks (Hid hid won)
open scoped ENNReal
variable {Γ : Setting} {α Z : Type} {V : Z → Type} {C : Finset (Party Γ.ρ)}
open Hybrid (Paid)
open Hybrid.Count Tally
open JointTest.Quantum.Proof (Forwards profile_plain steps_plain plain_run)
variable {Qa Qs Qr : ℕ} (K : Keys Γ)

section
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {k : Q → ℕ} {k' : Q' → ℕ} {p : Prog Q R α} {n : ℕ} {P : α → Prop}
theorem both_via {g : (x : Q) → Prog Q' R' (R x)} (hg : ∀ x, Paid k' (g x) (k x)) (h : Both k p n P) : Both k' (p.via g) n P := by
  refine ⟨via hg h.1, ?_⟩
  replace h := h.2
  induction p with
  | ret a => exact h
  | draw l f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih => exact Hybrid.Ends.skip fun r => ih r (h r)
theorem spends_of_both {m : Q → Bool} (h : Both (fun x => (m x).toNat) p n P) : Law.Spends m p n fun a _ => P a := by
  induction p generalizing n with
  | ret a => exact h.2
  | draw l f ih => exact fun b hb => ih b ⟨h.1 b hb, h.2 b hb⟩
  | ask x f ih => exact ⟨h.1.1, fun r => ih r ⟨h.1.2 r, h.2 r⟩⟩
theorem quiet_of_plain {o : Q → Bool} (h : Law.Plain o p n) : Law.Calls (!o ·) p 0 := by
  induction p generalizing n with
  | ret a => trivial
  | draw l f ih => exact h.elim
  | ask x f ih => exact ⟨by simp [h.1], fun r => by simpa using ih r (h.2.2 r)⟩
end

abbrev reads : Desk C Z → ℕ := fun x => x.isRead.toNat
theorem paid_pub (z : Ora₂ Γ) : Paid reads (pub (V := V) (C := C) z) (readCost 1 1 z) := by cases z <;> exact one _ le_rfl
theorem paid_pair (a b y zero) : Paid reads (pair (V := V) (C := C) K a b y zero) 1 := by
  unfold pair; split_ifs
  exacts [trivial, one _ (Nat.zero_le _), map (one _ le_rfl)]
theorem paid_route (x) : Paid reads (route (V := V) (C := C) K x) (baseCost (fun _ => 1) 1 1 x) := by
  rcases x with ⟨id, a, b, n⟩ | x | x | x
  · exact paid_pair ..
  · cases x with
    | ora z => cases z <;> exact one _ le_rfl
    | pub z => exact paid_pub z
    | key => trivial
    | _ => exact paid_pair ..
  · cases x
    exacts [one _ le_rfl, one _ (Nat.zero_le _), one _ le_rfl, trivial]
  · cases x
    exacts [paid_pub _, trivial, trivial]
def Tidy (s : Up Γ × CoinSt Γ) : Prop := Seats 1 s.1 ∧ Few 1 s.2
theorem both_lobby (hN : Γ.ρ.N ≤ 20) (x) (s) (h : Tidy s) :
    Both reads (lobby (V := V) (C := C) K Qa Qr x s) (Tally.topCost 1 0 1 x) fun r => Tidy r.2 := by
  have pass (x) : Both reads (passed (V := V) (C := C) K Qa Qr x s) (midCost 1 0 1 x) fun r => Tidy r.2 :=
    .map (both_via (paid_route K) (both_upper hN x h.1 h.2))
  rcases x with x | y
  swap
  · exact .map (anyway (one _ le_rfl) fun _ => h)
  cases x with
  | ora₂ z => exact .map (anyway (paid_pub z) fun _ => h)
  | pool i tr id x =>
    rw [lobby]
    rcases s.1.seats i id with _ | p
    · exact ⟨trivial, h⟩
    · rw [Option.elim_some]; split
      exacts [pass _, ⟨trivial, h⟩]
  | _ => exact pass _
theorem forwards : Forwards isCall Desk.isRead (above V C Qa Qs Qr).host := by
  rintro ((y | _ | _ | _) | z) s hx <;> try cases hx
  · rcases y with y | z | z
    · exact .inr ⟨.read (.inl (.inl (.inl y))), id, rfl, rfl⟩
    · cases z
      case mask key ct n => exact .inr ⟨.read (.inl (.inr (.inr (.inl (.inl (.mask key ct n)))))), id, rfl, rfl⟩
      all_goals exact .inr ⟨.read (.inl (.inl (.inr _))), id, rfl, rfl⟩
    · have other (e : pub (V := V) (C := C) z = tell (.read (.inl (.inr (.inr (.inl (.inr z))))))) : ∃ (y : Desk C Z) (m : y.Ans V → z.Ans), y.isRead ∧
          (above V C Qa Qs Qr).host (.inl (.oracle (.inr (.inr z)))) s = (fun v => (m v, s)) <$> call y := ⟨.read (.inl (.inr (.inr (.inl (.inr z))))), id, rfl, by
        simp only [above, hosting, calling, Hybrid.oracles, Hybrid.mid, Common.serve_map, serve_call, lobby, e]; rfl⟩
      cases z
      case tossCommit id i x => exact .inr ⟨.read (.inr ((0, id, i), 0, x)), fun v => v, rfl, rfl⟩
      case checkCommit id i x => exact .inr ⟨.read (.inr ((1, id, i), 0, x)), fun v => v, rfl, rfl⟩
      case shareCommit id i x salt => exact .inr ⟨.read (.inr ((2, id, i), x, salt)), fun v => v, rfl, rfl⟩
      all_goals exact .inr (other rfl)
  · exact .inr ⟨.read (.inl (.inr (.inl z))), id, rfl, rfl⟩
/-- Behind the code above the desk, the adversary keeps its gains, with at most 2²² more reads a step. -/
theorem gains (row : Γ.ρ ∈ rows) {𝒜 : Quantal (scheme₂ Γ) V} {q d h M} (cnt : 𝒜.Counts q d h M) :
    ((Gains.quantum q d h).under id (2 ^ 22 * (M + 2))).Bounds Desk.isRead ((above V C Qa Qs Qr).run 𝒜.shadow) := by
  obtain ⟨hN, hK⟩ := rows_le row
  obtain ⟨u, -⟩ := (setup Γ).support_nonempty
  have sends : Sends isCall 𝒜.shadow M := fun i => calls_shadow_skel (cnt.1.2 i) (fun _ => quiet_of_plain) (cnt.2 i) _
  have st := steps_plain (c := above V C Qa Qs Qr) (o := isCall) (m := Desk.isRead) (Inv := fun s => Tidy s.2.2) (w := 2 ^ 22)
    (fun _ _ _ => ⟨.inr fun _ _ _ e => (Option.some_ne_none _ e.symm).elim, .inr fun _ _ e => (Option.some_ne_none _ e.symm).elim⟩)
    (fun x s hx i => by
      rcases x with x | z
      · exact spends_of_both (.map (.map (((Both.serve (both_lobby _ hN) (anyway (paid_calling hN hK _ x _ hx) fun _ => trivial) i).imp
          fun _ e => e.2).mono (by norm_num))))
      · exact absurd rfl hx)
    fun f s i => calls (c := reads) (fun _ => rfl)
      ((map (Both.serve (both_lobby _ hN) (anyway (paid_verdict ..) fun _ => trivial) i).1).mono (by norm_num))
  rw [← plain_run]
  exact (Hop.passes _ _ _ _ _ _ _ _ _ _ _ id (profile_plain forwards)).1 ⟨(u, opening C u)⟩ _ _ _
    ((Hop.owns _ _ _ _ _ _ _ _ _ _ _ _ _ sends).1 _ _ st) ((Hop.meets _ _ _ _ isCall).2 𝒜 q d h cnt.1)

end Glaze.Game.Quantum.Pool.Foyer
