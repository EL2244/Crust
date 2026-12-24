import Refine.Glaze.Proof.Game.Twist
import Refine.Glaze.Proof.Game.Base
/-! # Tables exist -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical
open Common (Bytes Fq q Prog Two Out Dig Pad Pair call sample each)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal cells)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting

theorem draws_prefix {α : Type} {d : ℕ → Option (α × ℕ)} {a i : ℕ} : ∀ {b p}, draws d (a + b) i = some p →
    ∃ p' ∈ draws d a i, p'.1 <+: p.1
  | 0, p, h => ⟨p, h, List.prefix_rfl⟩
  | b + 1, p, h => by
    rw [← Nat.add_assoc, draws] at h
    obtain ⟨⟨xs, j⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨x, k⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain rfl := Option.some.inj h
    obtain ⟨p', e, u⟩ := draws_prefix h1
    exact ⟨p', e, u.trans (List.prefix_append _ _)⟩
theorem four_symm (x : Four) : four (fun j => field.symm (x j)) = x := funext fun _ => field.apply_symm_apply _
theorem ext_symm (x : F3) : ext (fun j => field.symm (Moulin.coords x j)) = x := by simp [ext]
theorem exists_read (f : Flow) (i n : ℕ) : ∃ x : Fin n → Fin 256, str x = read f i n := ⟨_, rfl⟩

theorem tables : Tables := by
  intro O ρ Δ rules heavy _ ht he hr
  refine Classical.axiomOfChoice (r := fun z v => Reads O (G := ⟨ρ, .spec, Δ, rules, heavy⟩) z v) fun z => ?_
  rcases z with x | z | z
  · exact exists_read ..
  · cases z with
    | padCommit => exact exists_read ..
    | content => exact exists_read ..
    | mask key ct n => exact ⟨fun x => mask O.H (str key) (str ct) n x, fun _ => rfl⟩
    | cellPad id i b s k =>
      refine ⟨fun x => (number (read (stream O.H "glaze/cell-pad" [str id, two i, two b, str s, eight k]) (2 * x) 2) : ℕ), ?_⟩
      refine List.ext_getElem (by rw [padList, cellPad, List.length_ofFn, List.length_map, List.length_range]) fun x _ _ => ?_
      simp only [padList, cellPad, List.getElem_ofFn, List.getElem_map, List.getElem_range, ZMod.val_natCast]
  · cases z with
    | tossCommit => exact exists_read ..
    | checkCommit => exact exists_read ..
    | toss => exact exists_read ..
    | checkSeed => exact exists_read ..
    | view => exact exists_read ..
    | shareCommit => exact exists_read ..
    | pads => exact ⟨0, trivial⟩
    | link seed =>
      exact ⟨fun j => field.symm ((linkChallenge O.H (str seed)).getD 0 j), fun x hx => by rw [four_symm, Option.mem_def.1 hx]; rfl⟩
    | checkPad key id view i l =>
      exact ⟨fun j => field.symm (Moulin.coords ((pairPad O.H (str key) (str id) (str view) i l).getD 0) j),
        fun x hx => by rw [ext_symm, Option.mem_def.1 hx]; rfl⟩
    | weights seed n =>
      refine ⟨fun j t => field.symm (Moulin.coords (three (((drawF (stream O.H "glaze/check-coefficients" [str seed]) (12 * (n + 1)) 0).getD
        ([], 0)).1.drop (3 * (4 * n + j.val)))) t), fun count hc rho hrho j => ?_⟩
      obtain ⟨p, e, rfl⟩ := Option.map_eq_some_iff.1 hrho
      have hj := j.isLt
      rw [show 12 * count = 12 * (n + 1) + 12 * (count - (n + 1)) by omega] at e
      obtain ⟨p', e', u, eu⟩ := draws_prefix e
      have l : p'.1.length = 12 * (n + 1) := draws_length e'
      rw [ext_symm, show drawF _ _ _ = some p' from e', getElem!_pos _ _ (by simp; omega), List.getElem_map, List.getElem_range, ← eu]
      refine congrArg Moulin.coords.symm (funext fun t => ?_)
      have := t.isLt
      rw [Option.getD_some, getElem!_pos _ _ (by simp; omega), getElem!_pos _ _ (by simp; omega), List.getElem_drop, List.getElem_drop,
        List.getElem_append_left]
    | tossOut seed i n =>
      have sh : ((((shifts O.H (str seed) i n).1 : ℕ) : ZMod 32).val, (((shifts O.H (str seed) i n).2 : ℕ) : ZMod 32).val) =
          shifts O.H (str seed) i n := by simp only [shifts, ZMod.val_natCast, Nat.mod_mod]
      cases e : O.expand (str seed) i n with
      | none => exact ⟨⟨fun _ _ => 0, fun _ _ => 0, _, _⟩, sh, by rw [e]; nofun, by rw [e]; nofun⟩
      | some r =>
        obtain ⟨v, a, b, k, c⟩ := twist_of (he _ (str_length seed) ▸ e) (shifts O.H (str seed) i n).1 (shifts O.H (str seed) i n).2
        refine ⟨v, by rw [a, b]; exact sh, fun r' hr' => by cases e.symm.trans hr'; exact ht _ _ k.1 k.2, fun m hm => ?_⟩
        rw [e, Option.bind_eq_bind, Option.bind_some, hr] at hm
        exact c.trans (Option.some.inj hm)

end Refine.Glaze.Play
