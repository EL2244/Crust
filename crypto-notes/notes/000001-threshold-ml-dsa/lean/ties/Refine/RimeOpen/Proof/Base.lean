import Refine.RimeOpen.Statement.Calls
import Refine.Rime.Proof.Accept.Tables
import Refine.Rime.Proof.Keycheck.Base
import Refine.Rime.Proof.Frame
/-! # The rows of the open form, its frame, and the table of the rule -/
noncomputable section
namespace Rime.Tie
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding
open Common hiding fixed
variable [Form]
open Rime.Tie.Kern Powers in
theorem exps_spec (z : U64) (h0 : 2 ^ 30 ≤ z.val) (h1 : z.val < 2 ^ 60) : accept.exps z ⦃ t => ExpsAre t z.val ⦄ := by
  unfold accept.exps accept.exps_loop
  step as ⟨unit, hu⟩
  replace hu : unit.val = 2 ^ 32 := by rw [hu]; simp [Nat.shiftLeft_eq, U64.size, U64.numBits]
  refine spec_bind (first_power_spec z unit h0 h1 (by omega)) fun p hp => ?_
  rw [hu] at hp
  refine range_loop _ 80 (fun i (s : Array U64 5#usize × Array U128 80#usize) => Holds (2 ^ 32 * z.val) i s.1 ∧
    ∀ j < i, ((s.2.val[j]!).val : ℤ) = power (2 ^ 32 * z.val) j / 2 ^ 160 ∧ (s.2.val[j]!).val < 2 ^ 96) _ _ _ rfl (by simp)
    ⟨hp, by simp⟩ ?_ ?_
  · rintro i it it' ⟨p, t⟩ hi e ⟨g1, g2⟩
    unfold accept.exps_loop.body
    dsimp only at g1 g2 ⊢; rw [e]; simp only [bind_tc_ok]
    have := wd_lt p 3
    have := wd_lt p 2
    step with index_wd as ⟨a, ha⟩
    step with up_spec as ⟨a', ha'⟩
    step with one_shl as ⟨s, hs⟩
    have hm : a'.val * s.val = wd p 3 * 2 ^ 64 := by rw [ha', ha, hs]; rfl
    step as ⟨m, hm'⟩
    step with index_wd as ⟨b, hb⟩
    step with up_spec as ⟨b', hb'⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    step as ⟨t', ht⟩
    rw [Nat.shiftRight_eq_div_pow, hc, hm', hm, hb', hb] at hd
    refine spec_bind g1.square fun p' hp' => (spec_ok _).2 ⟨_, rfl, hp', fun j hj => ?_⟩
    dsimp only
    rw [ht, Kern.get_set _ _ _ (by simpa using hi)]
    split_ifs with h
    · rw [h, ← g1.words.2, hd]; exact ⟨rfl, by omega⟩
    · exact g2 j (by omega)
  · rintro it ⟨p, t⟩ e ⟨-, g2⟩
    unfold accept.exps_loop.body
    dsimp only at g2 ⊢; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun j => by rw [powers_getD _ _ _ _ j.isLt]; exact g2 j j.isLt⟩

namespace OpenTie
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n}
/-- The code's place holds the model's. -/
structure IsPlace (p : params.Place) (P : Place) : Prop where
  (v : p.v.val = P.V) (lnMZ : p.ln_m.val = P.lnMZ) (nom : p.nom.val = P.nom) (nb : p.nb.val = P.nb)
  (ceiling : p.ceiling.val = P.Qb) (forcing : p.forcing.val = P.Phi)
/-- The code's row holds the model's line of the open form. -/
structure IsRowOpen (r : params.Row) (ℓ : Line) : Prop where
  (mem : ℓ ∈ lines) (suite : r.suite = .Open65) (bound : r.bound = false) (wanted : r.wanted = false)
  (level : Is65 r.level) (t : r.t.val = ℓ.t) (n : r.n.val = ℓ.n)
  (piece : nats r.piece.val = match ℓ.dist with | .gauss a b => [a, b] | .uniform => [0, 0])
  (attempts : r.attempts.val = ℓ.K) (hidden : r.hidden.val = ℓ.hidden) (tilt : r.tilt.val = ℓ.tilt) (off : r.off.val = ℓ.off)
  (places : List.Forall₂ IsPlace r.places.val ℓ.places)
  (bases : r.bases.val = []) (filter : r.filter.val = 2048) (d : r.d.val = 1)
omit [Form] in
theorem IsRowOpen.form {r : params.Row} (hr : IsRowOpen r ℓ) : params.Row.form r = ok .Open := by
  unfold params.Row.form; rw [hr.suite]; rfl
omit [Form] in
theorem IsRowOpen.shaped {r : params.Row} (hr : IsRowOpen r ℓ) : params.Suite.shaped r.suite = ok false := by rw [hr.suite]; rfl
@[step] theorem h_open (nm : String) {row : params.Row} (hr : IsRowOpen row ℓ) (tag : Slice U8) (h : bytes tag.val = ascii nm)
    (hl : nm.length ≤ 40) : frame.h row tag ⦃ f => IsFrame f ("rime/open-65/" ++ nm) [] ∧ f.input.val.length = 64 ⦄ := by
  have hs : params.Suite.set row.suite = ok 65#u8 := by rw [hr.suite]; rfl
  unfold frame.h
  simp only [hr.form, hs, hr.shaped, Bool.false_eq_true, if_false, bind_tc_ok]
  exact new_frame "rime/open-65/" nm _ tag (by rw [Array.val_to_slice]; decide) h (by
    have : "rime/open-65/".length = 13 := by decide
    omega)
end OpenTie
end Rime.Tie
