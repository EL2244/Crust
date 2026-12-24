import Rime.Mldsa87.Proof.Game.MassWorkBase
import Rime.Mldsa87.Proof.KeyGeneration.ShellRunList
import Rime.Mldsa87.Witness.GameControlsStatement
open Common.Hop Rime.Mldsa87.MaskedForm.Model
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Witness.Controls
open Classical Finset Function Shared.Games Shared.GamesRime Common
attribute [local irreducible] keyCheck gaussianSample
variable {ρ : Row} {W : World ρ.n} {α β : Type} {c : Ora (signer ρ W) ⊕ Move ρ W → Bool} {a b n m : ℕ}
def Weighs (c : Ora (signer ρ W) ⊕ Move ρ W → Bool) (a b : ℕ) : Prop := (∀ z, (c (.inl z)).toNat ≤ a) ∧ ∀ y, (c (.inr y)).toNat ≤ b
def Cp (c : Ora (signer ρ W) ⊕ Move ρ W → Bool) (p : Play ρ W α) (n : ℕ) : Prop := Law.Calls c p.run n
theorem Cp.mono {p : Play ρ W α} (h : Cp c p n) (l : n ≤ m) : Cp c p m := Law.calls_mono h l
theorem cp_bind {p : Play ρ W α} {f : α → Play ρ W β} (h : Cp c p n) (h' : ∀ x, Cp c (f x) m) : Cp c (p >>= f) (n + m) :=
  calls_add (f := ExceptT.bindCont f) h fun | .ok x => h' x | .error _ => trivial
theorem cp_go (h : Weighs c a b) {y : Move ρ W} {f : y.Reply → Play ρ W β} (h' : ∀ x, Cp c (f x) m) : Cp c (go y >>= f) (b + m) :=
  cp_bind ⟨h.2 y, fun _ => trivial⟩ h'
theorem calls_own (h : Weighs c a b) {p : X (signer ρ W) α} (e : Law.Calls (fun _ => true) p n) :
    Law.Calls c (p.via fun z => (call (Sum.inl z) : Prog _ (Two Ora.Ans Move.Reply) _)) (a * n) := by
  induction p generalizing n with
  | ret x => trivial
  | draw q k ih => exact fun x hx => ih x (e x hx)
  | ask z k ih =>
    obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by have : 1 ≤ n := e.1; omega⟩
    have := h.1 z
    exact ⟨by rw [Nat.mul_succ]; omega, fun r => Law.calls_mono (ih r (e.2 r)) (by simp only [Nat.mul_succ, Bool.toNat_true, Nat.add_sub_cancel]; omega)⟩
theorem cp_run (h : Weighs c a b) {s} {p : Y (signer ρ W) α} {f : α → Play ρ W β} (e : Cost n p) (h' : ∀ x, Cp c (f x) m) :
    Cp c (run s p >>= f) (a * n + m) :=
  cp_bind (cp_bind (m := 0) (calls_add (m := 0) (calls_own h e) fun _ => trivial) fun o => by cases o <;> trivial) h'
theorem cost_each {G : Setting} {T : Signer G} : ∀ (k : ℕ) (f : Fin k → Y T α), (∀ i, Cost n (f i)) → Cost (k * n) (each k f)
  | 0, _, _ => trivial
  | k + 1, _, h => ((h 0).bind fun _ => (cost_each k _ fun _ => h _).bind (m := 0) fun _ => .pure0 _).mono (by rw [Nat.succ_mul]; omega)
theorem cost_eight (few : ρ.n ≤ 8) {f : Fin ρ.n → Y (signer ρ W) α} (h : ∀ i, Cost n (f i)) : Cost (8 * n) (each ρ.n f) :=
  (cost_each _ _ h).mono (Nat.mul_le_mul_right _ few)
theorem cost_third (ek vw₂ sid im j) : Cost 7 (third (W := W) ek vw₂ sid im j) :=
  ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ =>
    ⟨by simp, fun _ => trivial⟩⟩⟩⟩⟩⟩⟩
theorem width_le (few : ρ.n ≤ 8) (one : ρ.n = ρ.t + 1) (pos : 1 ≤ ρ.t) : (Masked.setting ρ W).width ≤ 37 := by
  have l : (pieceSets (Masked.setting ρ W)).length ≤ ρ.n.choose (ρ.t - 1) := by
    refine (Keygen.Shell.On.nodup_parts _).length_le_card.trans (le_of_eq ?_)
    show Fintype.card {C : Finset (Fin ρ.n) // #C = ρ.t - 1} = _
    rw [Fintype.card_finset_len, Fintype.card_fin]
  have c : ρ.n.choose (ρ.t - 1) ≤ 28 := by
    obtain ⟨s, e⟩ : ∃ s, ρ.t = s + 1 := ⟨ρ.t - 1, by omega⟩
    rw [one, e, Nat.add_sub_cancel]
    have : s ≤ 6 := by omega
    interval_cases s <;> decide
  show ρ.n + (pieceSets (Masked.setting ρ W)).length ≤ 37
  omega
def Bud (c : Ora (signer ρ W) ⊕ Move ρ W → Bool) (a b : ℕ) (p : Play ρ W α) (i j : ℕ) : Prop := Cp c p (i * b + j * a)
theorem bud_throw (s i j) : Bud c a b (throw s : Play ρ W α) i j := trivial
theorem bud_go (h : Weighs c a b) {y : Move ρ W} {f : y.Reply → Play ρ W β} {i j} (h' : ∀ x, Bud c a b (f x) i j) :
    Bud c a b (go y >>= f) (i + 1) j := (cp_go h h').mono (by rw [Nat.succ_mul]; omega)
theorem bud_run (h : Weighs c a b) {s} {p : Y (signer ρ W) α} {f : α → Play ρ W β} {i j} (e : Cost n p) (h' : ∀ x, Bud c a b (f x) i (j - n))
    (l : n ≤ j := by decide) : Bud c a b (run s p >>= f) i j := (cp_run h e h').mono (by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Nat.add_sub_cancel_left, Nat.add_mul, Nat.mul_comm a]; omega)
attribute [local irreducible] Cost Bud in
theorem seized_calls (few : ρ.n ≤ 8) (wd : (Masked.setting ρ W).width ≤ 37) (h : Weighs c a b) (D vk) :
    Bud c a b (seized D vk) 6 3000 := by
  have vw (V k es) : Cost 38 (view (T := signer ρ W) V k es) := (cost_view V k es).mono (by omega)
  have pc (sid) : Cost 2405 (pieces (W := W) sid) := by
    unfold pieces
    exact (Cost.bind (Cost.mapM (len_held _) fun _ => cost_piece ..) fun _ => Cost.bind (cost_test _) fun _ => .pure0 _).mono (by omega)
  have sg (y j c m) : Cost 0 (signed (W := W) y j c m) := cost_need _
  have dl (pid) (j : Party (setting ρ W)) : Cost 37 ((above j).mapM fun k => H (T := signer ρ W) (.dealDigest pid j k (zeros (W := W) j k))) :=
    Cost.mono (Cost.mapM (G := Masked.setting ρ W) (n := 1) (len_above _) fun _ => cost_H _) (by omega)
  unfold seized
  dsimp only
  split
  swap; · exact bud_throw ..
  refine bud_go h fun _ => bud_go h fun r => ?_
  split
  swap; · exact bud_throw ..
  refine bud_run h (cost_H _) fun pid => bud_run h (cost_eight few fun j => Cost.bind (cost_H _) fun _ =>
    Cost.bind (dl ..) fun _ => .pure0 _) fun e₁ => bud_go h fun r => ?_
  split
  swap; · exact bud_throw ..
  refine bud_run h (vw ..) fun vw₁ => bud_run h (cost_eight few fun j => Cost.bind (cost_H _) fun _ => Cost.bind (cost_H _) fun _ =>
    Cost.bind (sg ..) fun _ => .pure0 _) fun e₂ => bud_go h fun r => ?_
  split
  swap; · exact bud_throw ..
  refine bud_run h (vw ..) fun vw₂ => bud_run h (cost_H _) fun r => bud_run h (cost_expand _) fun A => bud_run h (pc _) fun E =>
    bud_run h (cost_eight few fun j => cost_third ..) fun e₃ => bud_go h fun r => ?_
  split
  swap; · exact bud_throw ..
  refine bud_go h fun r => ?_
  split
  swap; · exact bud_throw ..
  refine bud_run h (Cost.bind (cost_H _) fun _ => cost_H _) fun gid => bud_run h (cost_eight few fun j => Cost.bind (cost_H _) fun _ =>
    Cost.bind (sg ..) fun _ => .pure0 _) fun seals => bud_run h (n := 3) ?_ fun ct => ?_
  · unfold Cost; exact ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩
  · unfold Bud; trivial
theorem winner_calls (few : ρ.n ≤ 8) (wd : (Masked.setting ρ W).width ≤ 37) (h : Weighs c a b) (D d vk) :
    Law.Calls c (winner D d vk) (6 * b + 3000 * a) :=
  calls_add (m := 0) (seized_calls few wd h D vk) fun _ => trivial
end Rime.Mldsa87.MaskedForm.Witness.Controls
