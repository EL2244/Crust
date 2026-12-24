import Rime.Mldsa87.Masked.Statement.Recorded
import Rime.Mldsa87.Proof.HashBytes.WideCarry
import Rime.Mldsa87.Witness.Live.KeyWin
open Common.Hop Rime.Mldsa87.MaskedForm.Recorded
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Joined
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Encoding Rime.Mldsa87.Whole Rime.Mldsa87.Wide
open Rime.Live (Play Goes ev ev_mem ev_bind)
open Rime.Mldsa87.Live (Toy toyTable forged keyState keyPlay play1 play2 play3 play4 play5 starts recovers rec0 p0 group0 goes_key first_mem last_mem ev_last ev_pointOf val_check Requests)
attribute [local irreducible] gaussianSample
variable {y : Toy} {T : Signer y.G} (C : Coding T)
theorem fair_key : ∀ x ∈ keyPlay T, C.Fair x.1 := by
  simp only [keyPlay, play5, play4, play3, play2, play1, starts, Live.steps, recovers, List.mem_append, List.mem_cons, List.mem_map]
  rintro x (((((((rfl | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩)) | ⟨_, -, rfl⟩) <;>
    first | trivial | exact Nat.zero_lt_succ _
theorem fair_more {l} (h : Requests l) : ∀ x ∈ keyPlay T ++ l, C.Fair x.1 := fun x m =>
  (List.mem_append.1 m).elim (fair_key C x) fun m => by obtain ⟨_, _, _, e⟩ := h x m; rw [e]; trivial
theorem free_key : ¬ Marked (keyState T) := fun ⟨a, ha, h⟩ => by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha; exact Carry.zero_plain.1 h
theorem same_signers {τ : (z : Ora T) → z.Ans} {s l s'} (go : Goes τ answer s l s') (h : Requests l) : s'.signers = s.signers := by
  induction go with
  | nil => rfl
  | @cons s s₁ _ x r l m _ ih =>
    obtain ⟨n, k, q, e⟩ := h ⟨x, r⟩ List.mem_cons_self
    obtain rfl : x = .request n k q := e
    refine (ih fun c hc => h c (List.mem_cons_of_mem _ hc)).trans (leaves_at τ (P := fun a => a.2.signers = s.signers) ?_ _ m)
    simp only [answer]; split
    exacts [leaves_map _ fun _ => rfl, rfl]
attribute [local irreducible] verdict check Recorded.verdict in
theorem four_mem (sess) (E : Notion y.G) : true ∈ (fixed (toyTable T sess fun _ => 0)
    (raise ((Recorded.game T E).last ⟨rec0 y, [], [], forged 0, forged 0⟩ (keyState T)))).support := by
  refine Carry.raise_mem ((congrArg PMF.support (Rime.Live.fixed_lower _ _)).symm ▸ Set.mem_of_eq_of_mem (Eq.symm ?_) (ev_mem _ _))
  have := val_check (y := y) (T := T) (sess := sess) (fips := fun _ => 0)
  rw [Live.val] at this
  refine (ev_bind _ (check (p0 y) (rec0 y)).run _).trans ?_
  rw [this]
  obtain ⟨x, hx⟩ := ev_pointOf (toyTable T sess fun _ => 0) (hash := fun y => call (Ora.f y)) (o := 0) (fun _ => rfl) (group0 y).pk
    (format [] [])
  have nz : (forged 0).take 64 = zero := by
    have e : Strong.sigDecode (forged 0) = _ := (Live.forged_exists 0).choose_spec
    (rewrite [Strong.sigDecode_fun] at e; beta_reduce at e)
    split_ifs at e
    obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 e
    exact (congrArg Sig.ct e).trans (by decide)
  show ev _ (Recorded.verdict E _ (group0 y).pk [] [] [] (forged 0)) = true
  unfold Recorded.verdict
  simp [nz, Recorded.points, Recorded.heads]; exact Option.isSome_iff_exists.2 ⟨x, hx⟩
variable {C} (hy : y.Fit) (S : C.Sound) {e : Whole.Last T} {Inv} (O : Orderly C e Inv) (whole : Bool)
include hy S O
theorem plays_at {sess fips} (hR : ∀ z, ¬ Headed (B.bytes (fips z))) {l s} (go : Goes (toyTable T sess fips) answer (keyState T) l s)
    (req : Requests l) : Rime.Live.Plays (both C whole e) (Wide.sent C (keyPlay T ++ l) (fair_more C req)) :=
  Carry.plays_both (τ := toyTable T sess fips) whole S (fun _ => rfl) (fun | .f z => hR z | .h _ | .a _ | .s _ => id) O
    (Carry.raise_mem (first_mem .weak)) ((goes_key hy).append go) _ fun ⟨a, m, b⟩ => free_key ⟨a, same_signers go req ▸ m, b⟩
attribute [local irreducible] verdict check Recorded.verdict in
theorem wins_at (hT : ∀ msg x, ¬ T.Released [] msg x) (he : (∃ c, e = (game T c).last) ∨ ∃ E, e = (Recorded.game T E).last) :
    ∃ (A : Quantum.Attacker _ (Wide.Ask (Bare C)) _ _) (h N : ℕ), A.Caps (hashes C) 1 1 1 h ∧
      (∀ i, Law.Calls (hashes C) (A.shadow i) (h + 1)) ∧ Sends (hashes C) A.shadow N ∧ 0 < (both C whole e).chance A.shadow := by
  let sess := fun x => (T.law x).support_nonempty.some
  let g : Forgery y.G := ⟨rec0 y, [], [], forged 0, forged 0⟩
  have last : true ∈ (fixed (toyTable T sess fun _ => 0) (raise (e g (keyState T)))).support := by
    obtain ⟨c, rfl⟩ | ⟨E, rfl⟩ := he
    · exact Carry.raise_mem (last_mem T c _ _ (keyState T) (p0 y) rfl (ev_last (sess := sess) T hT c))
    · exact four_mem sess E
  have c := Carry.foe_caps (C := C) (keyPlay T) (fair_key C) g
  exact ⟨_, _, _, c.1, c.2.1, c.2.2, Carry.foe_wins (τ := toyTable T sess fun _ => 0) whole S (fun _ => rfl)
    (fun | .f _ => Carry.zero_plain.2 | .h _ | .a _ | .s _ => id) O (Carry.raise_mem (first_mem .weak)) (goes_key hy) _
    free_key Carry.zero_plain.1 last⟩
end Rime.Mldsa87.MaskedForm.Joined
