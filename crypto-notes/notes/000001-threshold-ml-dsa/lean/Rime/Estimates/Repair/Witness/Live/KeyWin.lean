import Rime.Estimates.Repair.Witness.Live.KeyRun
import Rime.Estimates.Witness.Live.KeyRest
import Rime.Estimates.Witness.Live.KeyWin
import Rime.Witness.Live.KeyWin
open Rime.Estimates.Masked
noncomputable section
namespace Rime.Estimates.Repair.Live
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live
open Rime.Estimates.Live (wins_by rowW noiseStr Good sess0 sess_support)
attribute [local irreducible] keyCheck gaussianSample
section
variable {Z : Type} {V : Z → Type} (g : (z : Z) → V z) {hash : Bytes → Prog Z V Out} {o : Out}
theorem ev_verdict {G : Setting} (T : Signer G) (hT : ∀ msg x, ¬ T.Released [] msg x) (c : Win) (h : ∀ y, ev g (hash y) = o)
    (k : PK) : ev g (verdict T c hash k [] [] [] (forged o) (forged o)) = true := by
  obtain ⟨x, e⟩ := ev_pointOf g h k (format [] [])
  cases c <;> simp [verdict, e, hT]
end
theorem masked_given (ρ W msg x) : ¬ (Masked.signer ρ W).Released [] msg x := fun ⟨_, _, _, ⟨_, h⟩, _⟩ => by simp at h
theorem ev_last {y : Toy} (T : Signer y.G) (hT : ∀ msg x, ¬ T.Released [] msg x) (c : Win) {sess} :
    ev (toyTable T sess fun _ => 0) (do
      (← (check (p0 y) (rec0 y)).run).elim (pure false) fun g =>
        verdict T c (fun y => call (Ora.f y)) g.pk [] [] [] (forged 0) (forged 0)) = true := by
  have := val_check (T := T) (cd := fun _ _ _ => 0) (sess := sess) (fips := fun _ => 0)
  rw [val] at this; rw [ev_bind, this]
  exact ev_verdict (toyTable T sess fun _ => 0) (hash := fun y => call (Ora.f y)) (o := 0) T hT c (fun _ => rfl) (group0 y).pk
variable {ρ : Row} {C : Finset (Fin ρ.n)} {h : Fin ρ.n} {coin : ℕ → B 8}
theorem blocks_row (a : Held (Masked.setting ρ (rowW ρ C h coin))) (lab : Dig) : blocks a lab = fun _ => noiseStr ρ lab := by
  funext j; unfold blocks; split
  · exact use_dither ..
  · exact (if_pos rfl).trans (use_dither ρ coin (a.pairKeys j) lab)
theorem ready_iff (sess : (x : Masked.Point ρ (rowW ρ C h coin)) → x.Ans) (i : Fin ρ.n) :
    Ready (y := rowToy ρ C h (rowF ρ coin)) (Masked.signer ρ (rowW ρ C h coin)) sess i ↔
      Masked.ready (W := rowW ρ C h coin) i (fun _ => 0) (fun _ => noiseStr ρ (sess (.estimate 0))) = true :=
  iff_of_eq (congrArg (fun X => Masked.ready (W := rowW ρ C h coin) i (fun _ => 0) X = true)
    (blocks_row (held0 (rowToy ρ C h (rowF ρ coin)) i) (sess (.estimate 0))))
theorem passes (hρ : Good ρ) (sess : (x : Masked.Point ρ (rowW ρ C h coin)) → x.Ans) (e : sess (.estimate 0) = (0 : Dig)) (i : Fin ρ.n) :
    Ready (y := rowToy ρ C h (rowF ρ coin)) (Masked.signer ρ (rowW ρ C h coin)) sess i := by
  rw [ready_iff, e]; exact hρ.ready i
variable [M : Caps]
theorem last_eq {G : Setting} (T : Signer G) (c o s p) (h : s.description = some p) : (game T c).last o s = Hop.lower (do
    (← (check p o.recoveryData).run).elim (pure false) fun g =>
      verdict T c (fun y => call (Ora.f y)) g.pk (under s.log g.gid) o.ctx o.msg o.first o.second) := by
  simp only [game, h]; rfl
theorem last_mem {G : Setting} (T : Signer G) (c) (g : (z : Ora T) → z.Ans) (o s p) (h : s.description = some p) (e : ev g (do
    (← (check p o.recoveryData).run).elim (pure false) fun g =>
      verdict T c (fun y => call (Ora.f y)) g.pk (under s.log g.gid) o.ctx o.msg o.first o.second) = true) :
    true ∈ (fixed (onGame g) ((game T c).last o s)).support :=
  ((congrArg (fun q => (fixed (onGame g) q).support) (last_eq T c o s p h)).trans
    (congrArg PMF.support (fixed_lower g _))).ge (Set.mem_of_eq_of_mem e.symm (ev_mem _ _))
attribute [local irreducible] verdict check in
theorem game_wins {y : Toy} (hy : y.Fit) (T : Signer y.G) (hT : ∀ msg x, ¬ T.Released [] msg x) {sess : (x : T.P) → T.A x}
    (hs : ∀ x, sess x ∈ (T.law x).support) (hr : ∀ i, Honest i → Ready T sess i) (c : Win) :
    0 < (game T c).chance fun _ => (fun _ => (⟨rec0 y, [], [], forged 0, forged 0⟩ : Forgery y.G)) <$>
      script (⟨.ora (.f []), (0 : Out)⟩ :: keyPlay T) :=
  wins_by (game T c) _ (toyTable_support T sess (fun _ => 0) hs) _ (first_mem c)
    (goes_game c (.cons (x := .ora (.f [])) (r := (0 : Out)) (s' := st0 T) (mem_pure (toyTable T sess fun _ => 0) _) (goes_key hy hr)))
    (last_mem T c _ ⟨rec0 y, [], [], forged 0, forged 0⟩ (keyState T) (p0 y) rfl (ev_last (sess := sess) T hT c))
theorem good_wins (hρ : Good ρ) (C h coin) (c : Win) :
    0 < (game (Masked.signer ρ (rowW ρ C h coin)) c).chance fun _ =>
      (fun _ => (⟨rec0 (rowToy ρ C h (rowF ρ coin)), [], [], forged 0, forged 0⟩ : Forgery _)) <$>
        script (⟨.ora (.f []), (0 : Out)⟩ :: keyPlay (y := rowToy ρ C h (rowF ρ coin)) (Masked.signer ρ (rowW ρ C h coin))) :=
  game_wins (y := rowToy ρ C h (rowF ρ coin)) (hρ.fit C h coin) _ (masked_given ρ _) (sess_support sess0)
    (fun i _ => passes hρ sess0 rfl i) c
end Rime.Estimates.Repair.Live
