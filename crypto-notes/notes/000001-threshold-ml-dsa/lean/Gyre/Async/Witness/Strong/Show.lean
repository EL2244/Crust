import Gyre.Async.Witness.Keygen.Plain
import Gyre.Async.Witness.Strong.Base
import Gyre.Async.Witness.Strong.Run
open Gyre.Async.Arith Gyre.Async.Circuit Gyre.Async.Coupling Gyre.Async.Game Gyre.Async.Game.Wit Common Common.Coin
set_option linter.unusedSectionVars false
noncomputable section
attribute [local irreducible] GaloisField
namespace Gyre.Async.Strong
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Classical
variable {L : Type} [Field L] [Algebra Fq L] {H : Bytes → Common.Out} {α : Type}

theorem runs_leaf {c : Arith.Circ Fq α} {vs a} (h : Arith.Runs H c vs a) : Arith.Leaf c a := by
  induction h with
  | ret a => exact .ret _
  | fresh v _ ih => exact .ask v ih
  | hash _ ih => exact .ask _ ih
  | reveal _ ih => exact .ask _ ih
  | multiply _ ih => exact .ask _ ih
theorem runs_d {c : Attempt} {vs a} (h : Arith.Runs H c vs a) : ∀ {n rd}, DAt c n → a = some rd →
    (fun i : Fin (6 * 256) => (vs.getD n []).getD i 0) = rd.d := by
  induction h with
  | ret a => intro n rd hd e; exact nomatch (show a = none from hd).symm.trans e
  | fresh v _ ih => exact fun hd e => ih (hd v) e
  | hash _ ih => exact fun hd e => ih (hd _) e
  | reveal h ih =>
    intro n rd hd e
    cases n with
    | zero => exact hd rd (e ▸ runs_leaf h)
    | succ n => exact ih (n := n) hd e
  | multiply h ih =>
    intro n rd hd e
    cases n with
    | zero => exact hd.elim
    | succ n => exact ih (n := n) (hd _) e
theorem steps_ret (sup : ℕ → Fq) (a : α) : ∀ n u j, (stepsOn H sup n (.ret a, u)).1.getD j [] = []
  | 0, _, _ => rfl
  | _ + 1, _, 0 => rfl
  | n + 1, u, j + 1 => steps_ret sup a n u j
theorem runs_steps (sup : ℕ → Fq) {c : Arith.Circ Fq α} {vs a} (h : Arith.Runs H c vs a) : ∀ n u, Eager.Fresh c 0 →
    ∀ j < n, (stepsOn H sup n (c, u)).1.getD j [] = vs.getD j [] := by
  induction h with
  | ret a => exact fun n u _ j _ => steps_ret sup a n u j
  | @fresh m k vs a v _ ih =>
    intro n u hf j hj
    obtain rfl : m = 0 := Nat.le_zero.1 hf.1
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hj)
    obtain rfl : v = fun i : Fin 0 => sup (u + i) := funext fun i => i.elim0
    exact ih (n + 1) (u + 0) (by simpa using hf.2 _) j hj
  | hash _ ih =>
    intro n u hf j hj
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hj)
    exact ih (n + 1) u (hf _) j hj
  | reveal _ ih =>
    intro n u hf j hj
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hj)
    cases j with
    | zero => rfl
    | succ j => exact ih n u (hf _) j (by omega)
  | multiply _ ih =>
    intro n u hf j hj
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hj)
    cases j with
    | zero => rfl
    | succ j => exact ih n u (hf _) j (by omega)

attribute [local irreducible] prepare finish stepsOn sigH gives PrH Circuit.verify signature
theorem showsGiven : ShowsGiven L := by
  intro H m k i msg s1 r v f mu hp hf hv
  have e := runs_steps 0 hf 4 0 (still_finish ..)
  refine Iff.trans ?_ (gives_iff 0 0 k.A k.t r.d s1 r msg mu f).symm
  rw [shows_iff, runs_d hp (dAt_prepare _) rfl, hv 0 (by omega), hv 1 (by omega), hv 3 (by omega),
    e 0 (by omega), e 1 (by omega), e 3 (by omega)]
theorem valid_sigH {A t d m mu e psi lam rho} (h : PrH H (signature A t d m mu e psi lam >>= Circuit.verify rho A t) = 1) :
    PrH H (Circuit.verify rho A t (sigH H A t d m mu e psi lam)) = 1 := by
  rw [PrH_eq, probH, distH_bind, distH_signature, PMF.pure_bind] at h
  rw [PrH_eq, probH]
  exact h

open Gyre.Async.Game.Wit Gyre.Async.JoinRun Gyre.Async.JoinRun.Kg Gyre.Async.Base.Wit.Sg
open Gyre.Async.Base.Wit (pat)
theorem showsMet : ShowsMet L := by
  let _ := Pick.zero
  obtain ⟨ans, rd, run, hp, -⟩ := Wit.Sg.pre_of_bits H0 picked.A (F := pat) fun _ _ => rfl
  obtain ⟨ws, hw⟩ := key_runs
  obtain ⟨e, a, b, l, hs⟩ := Wit.Sg.signed H0 picked hw run hp []
  refine ⟨H0, ⟨.init, fun _ => ans, fun _ => [e, a, b, l], fun _ _ => none, 0, 0, 0, 0, []⟩, picked, 0, [], rd, _, run,
    (shows_iff ..).2 ⟨List.ne_nil_of_length_pos (by have := hs.len.2.2.2; show 0 < l.length; omega), rfl⟩, ?_⟩
  dsimp only
  rw [runs_d run (dAt_prepare _) rfl]
  exact valid_sigH hs.sign

attribute [local irreducible] Wit.ctx in
theorem gave_calm [Pick] {σ z D} (h : On z D) (hu : σ.Had (.used z (.w 0) 1
    ⟨[D], [0], none, chainPre Wit.ctx z D 11 ++ chainPre Wit.ctx z D 11⟩)) :
    ∃ f, Gave quiet pubAt H0 Wit.ctx σ picked f ∧ PrH H0 (Circuit.verify picked.rho picked.A picked.t f) = 1 ∧
      f.msg = quiet.enc 0 := by
  obtain ⟨rd, e, a, b, l, hr, -, hs, -⟩ := Wit.Sg.core h
  refine ⟨_, ⟨z, 0, _, rd, mem_used.2 ⟨1, hu⟩, h.keyAt,
    ready_val h (has_pre ((preSteps h).holds_append _)) (fun _ => id) hr, ?_⟩, valid_sigH hs.sign, by unfold sigH; rfl⟩
  show PrH H0 ((fun l => decide (_ ∈ l)) <$> gives picked.A picked.t rd.d (quiet.enc 0) (quiet.mu H0 picked 0)
    (finish picked.A picked.t ((ev z D) ∘ keyS1) (rd.map (ev z D)) (quiet.mu H0 picked 0))) = 1
  rw [show (ev z D) ∘ keyS1 = material.s1 from funext h.s1]
  refine (gives_iff 0 0 _ _ rd.d _ _ _ _ _).2 ?_
  rw [hs.opens]
  exact ⟨List.ne_nil_of_length_pos (by have := hs.len.2.2.2; show 0 < l.length; omega), rfl⟩
theorem opened_key [Pick] (p : Game.Setup K48) (ω) :
    pubAt.key ω (fun i => (p.scalars (lifted (List.ofFn picked.t))).getD i 0) = picked := by
  rw [scalars_lifted, getD_ofFn]
  rfl

theorem gaveReached : GaveReached := by
  let _ := Pick.zero
  obtain ⟨τ, h, z, pub, y, hs, hu, -, -, -, -, -, ht, D, hon, x, hx, -, hw⟩ := calm_used
  obtain ⟨f, hf, hv, -⟩ := gave_calm hon ⟨x, hx, hw⟩
  obtain ⟨x', hx', -, hu⟩ := hu
  have hy : ∃ y ∈ quiet.keysIn pubAt Wit.ctx τ, y.1 = picked ∧ ∀ m ∈ y.2, m = [] := by
    refine ⟨_, List.mem_filterMap.2 ⟨(h, .pub, pub), mem_used.2 ⟨1, x', hx', hu⟩, rfl⟩, ?_, fun m hm => ?_⟩
    · dsimp only
      rw [ht]
      exact opened_key ..
    · obtain ⟨w, -, hm⟩ := List.mem_flatMap.1 hm
      obtain ⟨fact, -, hm⟩ := List.mem_filterMap.1 hm
      split at hm
      · split at hm
        · exact (Option.some.inj hm).symm
        · cases hm
      · cases hm
  obtain ⟨k, hk, e, hm⟩ := hy
  let g : Forgery := ⟨[0], take 48 0, 0, fun _ => false⟩
  have gv : (Arith.verify (fun x => pure (H0 x)) k.1.rho k.1.A k.1.t g : Coin.P Bool) = pure true := by
    show (pure (decide (infNorm (0 : Vec 5 Fq) < 524288 - 196 ∧ take 48 0 = take 48 0)) : Coin.P Bool) = _
    simp [infNorm]
  have gh : Circuit.hints g.h ≤ 55 := by simp [Circuit.hints, g]
  have gw : forged (fun x => pure (H0 x)) (quiet.keysIn pubAt Wit.ctx τ) g = pure true := by
    obtain ⟨b, e', hb⟩ := forged_iff H0 g (quiet.keysIn pubAt Wit.ctx τ)
    rw [e', hb.2 ⟨k, hk, ⟨gv, gh⟩, fun hg => nomatch hm _ hg⟩]
  refine ⟨quiet, pubAt, ones, 0, 0, H0, τ, ctx_good, hs.reach, k, hk, f, g, e ▸ hf, by rw [e]; exact hv, ?_,
    valid_of gv gh, gw, weakIsStrong _ _ _ _ _ _ ctx_good hs.reach gw⟩
  rintro ⟨s, r, pub', rd, -, -, -, h4⟩
  have := congrArg Forgery.msg (eq_only h4)
  rw [only_msg] at this
  exact nomatch this
end Gyre.Async.Strong
