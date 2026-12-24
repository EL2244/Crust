import Rime.Mldsa87.Witness.Live.Fine
import Rime.Mldsa87.Witness.Live.KeyRun
open Common.Hop Rime.Mldsa87.Stamped
noncomputable section
namespace Rime.Mldsa87.Live
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Live
attribute [local irreducible] keyCheckOne gaussianSample
set_option maxRecDepth 100000
def zeroZ : Bytes := (List.replicate 896 [0, 0, 8, 0, 128]).flatten
theorem zeroZ_value : Nat.ofDigits 256 (zeroZ.map Fin.val) = (2 ^ 35840 - 1) / (2 ^ 20 - 1) * 2 ^ 19 := by decide +kernel
theorem zeroZ_fields : ∀ i < 1792, (2 ^ 35840 - 1) / (2 ^ 20 - 1) * 2 ^ 19 / 2 ^ (20 * i) % 2 ^ 20 = 524288 := by decide +kernel
theorem zeroZ_length : zeroZ.length = 4480 := by decide +kernel
theorem unpack_zeroZ : Strong.unpackZ zeroZ = 0 := funext fun i => by
  rw [Strong.unpackZ, zeroZ_value, zeroZ_fields i i.2]; exact sub_self _
theorem forged_exists (o : Out) : ∃ y, Strong.sigDecode y = some ⟨take 64 o, 0, fun _ => false⟩ := by
  have hc : (take 64 o).length = 64 := by rw [take, List.length_take, List.length_ofFn]; rfl
  have d : (take 64 o ++ (zeroZ ++ List.replicate 83 0)).drop 4544 = List.replicate 83 0 := by
    rw [← List.append_assoc]; exact List.drop_left' (by rw [List.length_append, hc, zeroZ_length])
  have e : Strong.unpackH (List.replicate 83 0) = some fun _ => false := by
    simp [-List.reduceReplicate, Strong.unpackH]
  refine ⟨take 64 o ++ (zeroZ ++ List.replicate 83 0), ?_⟩
  rw [Strong.sigDecode_form, if_pos (by simp [hc, zeroZ_length]), d, e, List.take_left' hc, List.drop_left' hc,
    List.take_left' zeroZ_length, unpack_zeroZ]; rfl
def forged (o : Out) : Bytes := (forged_exists o).choose
variable {Z : Type} {V : Z → Type} (g : (z : Z) → V z) {hash : Bytes → Prog Z V Out} {o : Out}
theorem ev_pointOf (h : ∀ y, ev g (hash y) = o) (k : PK) (msg : Bytes) : ∃ x, ev g (pointOf hash k msg (forged o)) = some x := by
  simp [pointOf, forged, (forged_exists o).choose_spec, verify, recompute, digest, h, size, centred]
theorem ev_verdict {G : Setting} (T : Signer G) (hT : ∀ msg x, ¬ T.Released [] msg x) (c : Win) (h : ∀ y, ev g (hash y) = o)
    (k : PK) : ev g (verdict T c hash k [] [] [] (forged o) (forged o)) = true := by
  obtain ⟨x, e⟩ := ev_pointOf g h k (format [] [])
  cases c <;> simp [verdict, e, hT]
theorem salted_given (ρ W msg x) : ¬ (signer ρ W).Released [] msg x := fun ⟨_, _, _, ⟨_, h⟩, _⟩ => by simp at h
theorem last_eq {G : Setting} (T : Signer G) (c o s p) (h : s.description = some p) : (game T c).last o s = lower (do
    (← (check p o.recoveryData).run).elim (pure false) fun g =>
      verdict T c (fun y => call (Ora.f y)) g.pk (under s.log g.gid) o.ctx o.msg o.first o.second) := by
  simp only [game, h]; rfl
theorem last_mem {G : Setting} (T : Signer G) (c) (g : (z : Ora T) → z.Ans) (o s p) (h : s.description = some p) (e : ev g (do
    (← (check p o.recoveryData).run).elim (pure false) fun g =>
      verdict T c (fun y => call (Ora.f y)) g.pk (under s.log g.gid) o.ctx o.msg o.first o.second) = true) :
    true ∈ (fixed (onGame g) ((game T c).last o s)).support :=
  ((congrArg (fun q => (fixed (onGame g) q).support) (last_eq T c o s p h)).trans
    (congrArg PMF.support (fixed_lower g _))).ge (Set.mem_of_eq_of_mem e.symm (ev_mem _ _))
theorem ev_last {y : Toy} (T : Signer y.G) (hT : ∀ msg x, ¬ T.Released [] msg x) (c : Win) {sess} :
    ev (toyTable T sess fun _ => 0) (do
      (← (check (p0 y) (rec0 y)).run).elim (pure false) fun g =>
        verdict T c (fun y => call (Ora.f y)) g.pk [] [] [] (forged 0) (forged 0)) = true := by
  have := val_check (T := T) (sess := sess) (fips := fun _ => 0)
  rw [val] at this; rw [ev_bind, this]
  exact ev_verdict (toyTable T sess fun _ => 0) (hash := fun y => call (Ora.f y)) (o := 0) T hT c (fun _ => rfl) (group0 y).pk
attribute [local irreducible] verdict check in
theorem game_wins {y : Toy} (hy : y.Fit) (T : Signer y.G) (hT : ∀ msg x, ¬ T.Released [] msg x) (c : Win) :
    ∃ A, 0 < (game T c).chance A := by
  let sess := fun x => (T.law x).support_nonempty.some
  have h₀ := first_mem (T := T) (sess := sess) (fips := fun _ => 0) c
  have h₁ := Goes.game c (goes_key (T := T) (sess := sess) (fips := fun _ => 0) hy)
  have h₂ := last_mem T c _ ⟨rec0 y, [], [], forged 0, forged 0⟩ (keyState T) (p0 y) rfl (ev_last (sess := sess) T hT c)
  have h₃ := toyTable_support T sess (fun _ => 0) fun x => (T.law x).support_nonempty.some_mem
  exact wins_of (game T c) _ h₃ _ h₀ h₁ h₂
abbrev rowToy (ρ : Row) (C : Finset (Fin ρ.n)) (h : Fin ρ.n) (F : Prf) : Toy :=
  ⟨ρ.n, ρ.t, ρ.dist, true, fun i S C => if i ∉ C then ρ.L / #(S \ C) else 0,
    fun _ _ => keyCheckOne ρ.nb ρ.nom ρ.off ρ.filt, ρ.keeps, C, h, F⟩
theorem rowToy_fit : ∀ e ∈ Num.table.take 2, ∀ C h (F : Prf), (∀ K lab, F.use K (.piece lab) = zeroStr (pieceWidth e.row)) →
    (∀ K c lab, F.use K (.id c lab) = (0 : Dig)) → (rowToy e.row C h F).Fit := by
  intro e he C h F h₁ h₂
  obtain ⟨-, x, -, a, b, c⟩ := first_rows e he
  exact ⟨fun K lab => (by rw [h₁, draw_gauss (gauss_rows e (List.mem_of_mem_take he))]; exact samp_zeroStr _ (piece_mem e (List.mem_of_mem_take he) (.inl he))), h₂, a, b, c,
    fun _ _ => check_zero _ _ _ x, by simp only [Row.keeps, check_zero _ _ _ x, Bool.or_true]⟩
def bare0 (y : Toy) : Forgery y.G := ⟨rec0 y, .replicate 66 0, [], forged 0, forged 0⟩
theorem zero_eq (ρ W o s p) (h : s.description = some p) : (zero ρ W).last o s = lower (do
    (← (check p o.recoveryData).run).elim (pure false) fun g => do
      let x ← pointOf (fun y => call (Ora.f y)) g.pk (format o.ctx o.msg) o.first
      pure (decide (66 ≤ o.ctx.length ∧ o.ctx.length < 256 ∧ x.isSome ∧
        ¬ Answered (under s.log g.gid) (o.ctx.drop 66) o.msg))) := by
  simp only [zero, h]; rfl
attribute [local irreducible] check pointOf in
theorem zero_mem {ρ W} (g : (z : Ora (signer ρ W)) → z.Ans) (o s p k) (h : s.description = some p) (l : s.log = [])
    (c : ev g (check p o.recoveryData).run = some k) (e : ∀ msg, ∃ x, ev g (pointOf (fun y => call (Ora.f y)) k.pk msg o.first) = some x)
    (n : o.ctx.length = 66) : true ∈ (fixed (onGame g) ((zero ρ W).last o s)).support := by
  obtain ⟨x, e⟩ := e (format o.ctx o.msg)
  refine ((congrArg (fun q => (fixed (onGame g) q).support) (zero_eq ρ W o s p h)).trans
    (congrArg PMF.support (fixed_lower g _))).ge (Set.mem_of_eq_of_mem (Eq.symm ?_) (ev_mem _ _))
  rw [ev_bind, c, Option.elim_some, ev_bind, e, ev_pure, decide_eq_true_eq, l]
  exact ⟨n.ge, by omega, rfl, fun ⟨_, _, _, _, m⟩ => nomatch m⟩
theorem ev_forged {G : Setting} (T : Signer G) (sess k msg) :
    ∃ x, ev (toyTable T sess fun _ => 0) (pointOf (fun y => call (Ora.f y)) k msg (forged 0)) = some x :=
  ev_pointOf (toyTable T sess fun _ => 0) (hash := fun y => call (Ora.f y)) (o := 0) (fun _ => rfl) k msg
attribute [local irreducible] check pointOf forged fixed toyTable ev in
theorem zero_last {ρ : Row} {C h F} (sess) :
    true ∈ (fixed (onGame (toyTable (signer ρ (toyWorld ρ.n C h F)) sess fun _ => 0)) ((zero ρ _).last
      (bare0 (rowToy ρ C h F)) (keyState (y := rowToy ρ C h F) (signer ρ _)))).support := by
  have k := val_check (y := rowToy ρ C h F) (T := signer ρ _) (sess := sess) (fips := fun _ => 0)
  rw [val] at k
  exact zero_mem _ (bare0 (rowToy ρ C h F)) _ (p0 (rowToy ρ C h F)) (group0 (rowToy ρ C h F)) rfl rfl k (ev_forged _ sess _)
    List.length_replicate
theorem zero_wins {ρ : Row} {C h F} (hy : (rowToy ρ C h F).Fit) : ∃ A, 0 < (zero ρ (toyWorld ρ.n C h F)).chance A := by
  let T := signer ρ (toyWorld ρ.n C h F)
  let sess := fun x => (T.law x).support_nonempty.some
  exact wins_of (zero ρ _) _ (toyTable_support T sess (fun _ => 0) fun x => (T.law x).support_nonempty.some_mem) (bare0 (rowToy ρ C h F))
    (first_mem (y := rowToy ρ C h F) (T := T) (sess := sess) (fips := fun _ => 0) .released)
    (Goes.game (y := rowToy ρ C h F) (T := T) .released (goes_key (y := rowToy ρ C h F) (T := T) (sess := sess) (fips := fun _ => 0) hy)) (zero_last sess)
end Rime.Mldsa87.Live
