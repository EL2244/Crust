import Rime.Estimates.Proof.JoinWit
import Rime.Estimates.Proof.KeyGeneration.KemGen
import Rime.Estimates.Repair.Proof.Bound.Wit
import Rime.Estimates.Repair.Proof.HashBytes.Order
import Rime.Estimates.Repair.Proof.HashBytes.Read
import Rime.Estimates.Repair.Proof.HashBytes.Stray
import Rime.Estimates.Repair.Proof.JoinClean
import Rime.Estimates.Repair.Proof.JoinWitSpec
open Common.Hop Rime.Estimates.Bound Rime.Estimates.Recorded Rime.Estimates.Repair.Live
noncomputable section
namespace Rime.Estimates.Repair.Join
open Rime.Estimates.Join
variable [Caps]
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Live Rime.Estimates.Repair.Whole
open Rime.Estimates.Live (row row_mem row_hinted row_good sess0 wins_by plays_of mem_honest)
open Rime.Estimates.Whole (leaves_at)
open Rime.Live (Goes Toy ev ev_bind ev_mem ev_pointOf fixed_lower forged forged_exists lead_some mem_bind onGame p0 rec0)
section
export Rime.Estimates.Join (proper_carry)
end
variable {G : Setting} {T : Signer G} (C : Coding T) (τ : (z : Ora T) → z.Ans)
def table : (z : Wide.Spot ⊕ Hash) → Wide.With (Hash.Ans C.L) z
  | .inl _ => (0 : Wide.Stream) | .inr (.o y) => C.fill (C.sort y) (τ (C.sort y)) 0 | .inr (.a _) => (0 : Mat)
def route (z : Ora T) := (C.text z).via (Wide.bytes C)
export Rime.Estimates.Join (rej_zero)
variable {C τ}
theorem good_read (s : C.Sound) (hA : ∀ rho, τ (.a rho) = 0) (z : Ora T) (h : Good C z) :
    fixed (table C τ) (route C z) = .pure (τ z) := by
  have k (z : Ora T) (n : ∀ rho, z ≠ .a rho) (h : Good C z) : C.reading (Whole.stream (table C τ (.inr (.o (C.code z))))) z = τ z := by
    obtain ⟨rho, e⟩ | e := h
    · exact (n rho e).elim
    · show C.reading (Whole.stream (C.fill (C.sort (C.code z)) (τ (C.sort (C.code z))) 0)) z = τ z
      rw [e]; exact s.fill z _ _ n
  cases z with
  | a rho =>
    have one {n : ℕ} {β : Type} (f : Fin n → Prog (Wide.Spot ⊕ Hash) (Wide.With (Hash.Ans C.L)) β) (v : Fin n → β)
        (e : ∀ i, fixed (table C τ) (f i) = .pure (v i)) : fixed (table C τ) (each n f) = .pure v := by
      induction n with
      | zero => exact congrArg PMF.pure (funext fun i => i.elim0)
      | succ n ih =>
        simp only [each, Rime.Live.fixed_bind, e, ih _ _ fun i => e i.succ, PMF.pure_bind]
        exact congrArg PMF.pure (funext fun i => i.cases rfl fun _ => rfl)
    refine (Rime.Live.fixed_bind _ (Wide.expandA Wide.shake rho) _).trans ?_
    have z (p : Wide.Spot) : fixed (table C τ) ((fun x => Wide.intt (Wide.rej x)) <$> Wide.shake p) = .pure 0 := congrArg PMF.pure rej_zero
    rw [hA, Wide.expandA, one _ 0 fun r => one _ 0 fun s => z _, PMF.pure_bind]; rfl
  | h x => exact congrArg PMF.pure (k (.h x) nofun h)
  | s x => exact congrArg PMF.pure (k (.s x) nofun h)
  | f y => exact congrArg PMF.pure (k (.f y) nofun h)
theorem mem_both {α : Type} {p : X T α} {a} (h : a ∈ (fixed (table C τ) (p.via (route C))).support) :
    a ∈ (fixed (onGame (table C τ)) (lower ((raise (lower (p.via C.text))).via (Wide.bytes C)))).support := by
  rw [fixed_lower, raise_lower, Keygen.Kem.via_via]; exact h
theorem free_before {s l s'} (go : Goes τ answer s l s') (h : ¬ Marked s') : ¬ Marked s := by
  induction go with
  | nil => exact h
  | @cons s _ _ x _ _ m _ ih => exact fun ⟨a, ha, e⟩ => ih h ⟨a, leaves_at τ (marked_stays x s) _ m ha, e⟩
variable (S : C.Sound) (hA : ∀ rho, τ (.a rho) = 0) (hR : ∀ z, ¬ Rare z (τ z)) {e : Last T} {Inv} (O : Orderly C e Inv)
include S hA hR O
theorem goes_both {s l s'} (go : Goes τ answer s l s') (ok) (h : ¬ Marked s') (i : Inv s) :
    Goes (onGame (table C τ)) (Wide.both C e).host s (sent C l ok) s' ∧ Inv s' := by
  induction go with
  | nil s => exact ⟨.nil s, i⟩
  | @cons s s₁ _ x r l m go ih =>
    have k := proper_carry (good_read S hA) hR (O.host x s (ok ⟨x, r⟩ List.mem_cons_self) i) _ m
    have t := ih (fun y hy => ok y (List.mem_cons_of_mem _ hy)) h (k.2.resolve_right (free_before go h))
    exact ⟨.cons (mem_both k.1) t.1, t.2⟩
theorem lives_of {y s l f} (h₀ : y ∈ (fixed τ (raise ((game T .weak).first ()))).support) (go : Goes τ answer y.2 l s) (ok)
    (h : ¬ Marked s) (hf : ¬ Half f.recoveryData.publicValues.rho) (h₁ : true ∈ (fixed τ (raise (e f s))).support) :
    Live.Plays (Wide.both C e) (sent C l ok) ∧ 0 < (Wide.both C e).chance fun _ => (fun _ => f) <$> script (sent C l ok) := by
  have a := proper_carry (good_read S hA) hR O.first _ h₀
  have b := goes_both S hA hR O go ok h a.2
  have c := proper_carry (good_read S hA) hR (O.last f s b.2 hf) _ h₁
  have d : ∀ z, table C τ z ∈ ((Wide.both C e).ν z).support := fun
    | .inl _ | .inr (.o _) | .inr (.a _) => PMF.mem_support_uniformOfFintype _
  exact ⟨plays_of _ _ d (mem_both a.1) b.1, wins_by _ _ d f (mem_both a.1) b.1 (mem_both c.1)⟩
omit S hA hR O
export Rime.Estimates.Join (raise_mem)
theorem zero_plain : (¬ Half 0) ∧ ¬ Headed (B.bytes (0 : Out)) := by unfold Half Headed; decide +kernel
attribute [local irreducible] verdict check Recorded.verdict in
theorem lives {y : Toy} (hy : y.Fit) {T : Signer y.G} (hT : ∀ msg x, ¬ T.Released [] msg x) {C : Coding T} (s : C.Sound) (z : Sizes C.w)
    (cl : Clean C) (E : Notion y.G) (sess : (x : T.P) → T.A x) (hr : ∀ i, Honest i → Ready T sess i) :
    Lives C E := fun e he => by
  obtain ⟨Inv, O⟩ := orders _ T C e s z cl (he.imp id fun h => ⟨E, h⟩)
  have ok : ∀ x ∈ keyPlay T, C.Fair x.1 := by
    simp only [keyPlay, play5, play4, play3, play2, play1, starts, steps, recovers, List.mem_append, List.mem_cons, List.mem_map]
    rintro x (((((((rfl | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩)) | ⟨_, -, rfl⟩) <;>
      first | trivial | exact Nat.zero_lt_succ _
  have last : true ∈ (fixed (toyTable T sess fun _ => 0) (raise (e ⟨Live.rec0 y, [], [], forged 0, forged 0⟩ (keyState T)))).support := by
    obtain ⟨c, rfl⟩ | rfl := he
    · exact raise_mem (last_mem T c _ _ (keyState T) (p0 y) rfl (ev_last (sess := sess) T hT c))
    · refine raise_mem ((congrArg PMF.support (fixed_lower _ _)).symm ▸ Set.mem_of_eq_of_mem (Eq.symm ?_) (ev_mem _ _))
      have := val_check (y := y) (T := T) (cd := fun _ _ _ => 0) (sess := sess) (fips := fun _ => 0)
      rw [Live.val] at this
      refine (ev_bind _ (check (p0 y) (Live.rec0 y)).run _).trans ?_
      rw [this]
      obtain ⟨x, hx⟩ := ev_pointOf (toyTable T sess fun _ => 0) (hash := fun y => call (Ora.f y)) (o := 0) (fun _ => rfl) (group0 y).pk (format [] [])
      have nz : (forged 0).take 48 = zero := by
        have e : Strong.sigDecode (forged 0) = _ := (forged_exists 0).choose_spec
        (rewrite [Strong.sigDecode_fun] at e; beta_reduce at e)
        split_ifs at e
        obtain ⟨x, -, e⟩ := Option.map_eq_some_iff.1 e
        exact (congrArg Sig.ct e).trans (by change take 48 (0 : Out) = _; decide)
      show ev _ (Recorded.verdict E _ (group0 y).pk [] [] [] (forged 0)) = true
      unfold Recorded.verdict
      simp [nz, points, heads]; exact Option.isSome_iff_exists.2 ⟨x, hx⟩
  have k := lives_of (τ := toyTable T sess fun _ => 0) s (fun _ => rfl) (fun | .f _ => zero_plain.2 | .h _ | .a _ | .s _ => id) O
    (raise_mem (first_mem .weak)) (goes_key hy hr) ok (fun ⟨a, ha, h⟩ => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha; exact zero_plain.1 h) zero_plain.1 last
  exact ⟨_, ok, _, ⟨_, keyed_key (T := T)⟩, k.1,
    fun i hi => List.mem_append_right _ (List.mem_map.2 ⟨i, mem_honest.2 hi, rfl⟩),
    fun o => List.length_pmap (H := ok) ▸ script_calls o _ (sent C _ ok), k.2⟩
export Rime.Estimates.Join (wire wired fit_toy)
attribute [local irreducible] gaussianSample keyCheck in
theorem runs_at {ρ : Row} (m : ρ ∈ rows) (hρ : Live.Good ρ) (l : ℕ) (a : l < ρ.t) : ∃ W C' ld w, Live.Fair W ρ.t l ∧ Live.Sound W ∧
    Fit (G := Masked.setting ρ W) C' ld ∧ Wired w "rime/flags-65/" ∧
    Lives (T := Strict.Masked.signer ρ W) (again (codeFlags w)) Released := by
  have z := rows_sized ρ m
  have hl : l < ρ.n := a.trans (row_sizes ρ m).2.1
  have c : #(Iio (⟨l, hl⟩ : Fin ρ.n)) = l := Fin.card_Iio _
  have f := hρ.fit (Iio ⟨l, hl⟩) ⟨l, hl⟩ fun _ => 0
  obtain ⟨C', ld, g⟩ := fit_toy f notMem_Iio_self (c.trans_le (Nat.le_sub_one_of_lt a))
  have w := wired (rowToy ρ (Iio ⟨l, hl⟩) ⟨l, hl⟩ (rowF ρ fun _ => 0)) 7 "rime/flags-65/"
  exact ⟨_, C', ld, _, ⟨c, a, notMem_Iio_self, Live.toyScheme_binds⟩, fun _ _ => rfl, g, w,
    lives f (T := Strict.Masked.signer ρ _) (masked_given ρ _) (sound_again (sounds ρ m _ _ w.1 rfl))
      ⟨w.1, w.2.1, z.1, (by decide : "rime/flags-65/".length ≤ 16)⟩ (cleanFlags _ z.1 z.2) _ sess0 fun i _ => Live.passes hρ sess0 rfl i⟩
theorem runs : Runs := fun z hz => by
  have : z.1 = 5 ∧ z.2.1 = 7 ∧ z.2.2 < 5 := by revert z; decide
  have e := Live.row_sizes.1.trans this.1.symm
  exact ⟨row, row_mem, e, Live.row_sizes.2.1.trans this.2.1.symm, row_hinted,
    runs_at row_mem row_good _ (this.2.2.trans_eq Live.row_sizes.1.symm)⟩
end Rime.Estimates.Repair.Join
