import Refine.Glaze.Proof.Game.Answer
/-! # What the game leaves free -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical
open Common (Bytes Fq q Prog Two Out Dig Pad Pair call sample each)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal cells)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting

theorem put_ne {O Γ κ ρ} {p : Pool} (g : PoolGood O Γ κ ρ p) {b} (hb : b < p.blocks) {x : Block} (hx : x ≠ p.state[b]!) {p' : Pool}
    (e : p'.state = p.state.set b x) : some p' ≠ some p := fun c => hx (by
  have : (p.put b x).state[b]! = x := History.put_same p (g.each.2.2 ▸ hb)
  rw [show (p.put b x).state = p'.state from e.symm, Option.some.inj c] at this; exact this.symm)

theorem besides : Besides := by
  intro _ g K O ρ S σ hσ a y σ' ha e Γ κ p hp
  have t := hσ.took S ha e
  have gd := (hσ.stands S).good p hp
  have pool : ∀ {f}, (signerOf σ).onPool f = some (y, signerOf σ') → ∃ p', f p = some (y, p') ∧ (signerOf σ').pool = some p' := fun h => by
    rcases onPool_cases h with ⟨-, h, -⟩ | ⟨q, p', h, e, e'⟩
    · cases h.symm.trans hp
    · obtain rfl := Option.some.inj (h.symm.trans hp)
      exact ⟨p', e, by rw [e']⟩
  cases a with
  | score m x =>
    refine ⟨nofun, fun out hy => ?_⟩
    subst hy
    obtain ⟨p', h, hp'⟩ := pool t
    obtain ⟨_, c⟩ | ⟨_, c, h⟩ := keep_cases h
    · obtain ⟨_, c⟩ := ‹∃ _, _›; cases c
    cases c
    obtain ⟨b, _, _, bd', _, _, _, pr, hb, -, -, -, -, -, o1, o2⟩ := score_ok h
    obtain ⟨hb', drawn, bd, seeds, cells, scores, j, h1, h0, -, -, h2, rfl⟩ := History.score_inv h
    refine ⟨drawn, bd, _, h1, ?_, hp', fun k hk => History.scoreFold_places h2 hk⟩
    have l := gd.each.2.2
    have same := History.put_same p (l ▸ hb') (x := .bound drawn { bd with picks := cells.map fun x => O.steer bd.mu x p.set.length, scores })
    rw [o2] at same
    obtain ⟨_, pr⟩ := History.head_ok (f := fun id b => do pure (id, b, ← Parse.many 32 p.set.length)) (History.all_ok pr)
    simp only [History.parse_bind] at pr
    obtain ⟨_, _, -, pr⟩ := pr
    obtain rfl : blockIn (bytes m.val) = b := by injection pr with pr; injection pr with pr; injection pr with _ pr; injection pr
    rw [History.put_same p (l ▸ hb)] at same
    rw [o1]; injection same with _ e'; rw [← e']
  | prove m x =>
    obtain ⟨p', h, hp'⟩ := pool t
    rcases prove_cases h with ⟨⟨_, rfl⟩, rfl⟩ | ⟨b, k, sent, drawn, bd, c, rest⟩
    · refine ⟨fun ⟨⟨b, k, sent, drawn, bd⟩, c⟩ => ?_, nofun⟩
      obtain ⟨-, hb, -, c3, -⟩ := History.called_inv c
      unfold Pool.prove at h
      rw [show p'.called _ _ = _ from c] at h
      rcases keep_cases h with ⟨-, h⟩ | ⟨_, h, -⟩
      · exact (put_ne gd hb (x := .used) (by rw [c3]; nofun) (p' := (p'.put b .used).wipe Γ b) rfl (congrArg some h.symm)).elim
      · cases h
    · obtain ⟨rfl, hb, -, c3, -⟩ := History.called_inv c
      rcases rest with ⟨⟨_, rfl⟩, rfl⟩ | ⟨out, links, rfl, ol, rfl⟩
      · exact ⟨fun _ => hp' ▸ put_ne gd hb (x := .used) (by rw [c3]; nofun) rfl, nofun⟩
      · refine ⟨fun _ => hp' ▸ put_ne gd hb (by rw [c3]; nofun) rfl, fun _ hy => ?_⟩
        cases hy
        unfold Pool.openLeaf at ol
        simp only [run_bind, run_pure, run_except, run_option, run_call, need_ok, orElse_ok, Prod.mk.injEq] at ol
        obtain ⟨pick, p1, -, -, t, -, values, p2, stm, -, π, -, rfl, -⟩ := ol
        exact ⟨k, sent, drawn, bd, _, values, π, c, pick, p1, p2, rfl⟩
  | answer m =>
    obtain ⟨p', h, hp'⟩ := pool t
    refine ⟨fun ⟨hl, pre, hb, st⟩ => ?_, fun out hy => ?_⟩
    · rcases answer_cases h with ⟨-, rfl⟩ | ⟨_, _, _, _, _, -, -, -, c3, rfl, -⟩
      · unfold Pool.answer at h
        rw [if_neg (by omega)] at h
        dsimp only at h
        rw [if_pos ⟨pre, hb⟩] at h
        split at h
        · obtain ⟨x, -, e⟩ := Option.map_eq_some_iff.1 h
          exact (put_ne gd hb (x := .used) (fun c => by rw [← c] at st; cases st) rfl (congrArg some (Prod.mk.inj e).2)).elim
        · rename_i no
          revert st no; unfold blockIn; cases p'.state[Rust.number ((List.drop 32 (bytes m.val)).take 2)]! <;> simp
      · exact hp' ▸ put_ne gd hb (x := .used) (fun c => by rw [← c] at st; cases st) rfl
    · subst hy
      obtain ⟨A, hA, -, -, -, h1, -⟩ := answered S hσ ha e
      obtain rfl : A.p = p := Option.some.inj (hA.1.symm.trans hp)
      exact ⟨A, hA, h1⟩
  | ready m =>
    refine ⟨fun ⟨x, hx⟩ => ?_, fun _ _ => trivial⟩
    obtain ⟨_, _, lk⟩ := History.opened_inv hx
    have := (Prod.mk.inj (Option.some.inj t)).2
    rw [← this]
    rw [show (signerOf σ).pool = some p from hp]
    simp only [show p.opened O (bytes m.val) = _ from hx]
    split
    · intro c
      have := congrArg Pool.link (Option.some.inj c)
      rw [lk] at this; cases this
    · nofun
  | _ => exact ⟨nofun, fun _ _ => trivial⟩

end Refine.Glaze.Play
