import Gyre.Async.Proof.Fallback.StageInside
import Gyre.Async.Proof.Fallback.StageOwn
import Gyre.Async.Proof.Keys.GoodAll
import Gyre.Async.Proof.Keys.Run
import Gyre.Async.Proof.Signing.StageInv
open Gyre.Async.Base Gyre.Async.Fallback Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {E : Env L} {ω : Ω I} {a : Foe L} {n : ℕ}
variable {σ σ' : State ℕ (V L)}

theorem from_of_reach {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
    {c : Ctx K A P} {σ : State P A} (h : c.Reachable .none σ) : c.From .none σ := by
  induction h with
  | refl => exact .refl ⟨rfl, rfl, fun _ h => by cases h⟩
  | tail _ hs ih => exact .tail ih hs

theorem good_of_fit (hE : E.Fit) : (E.c ω).Good := by
  obtain ⟨-, -, h1, h2, -⟩ := hE.ok
  exact good_game E.p E.u ω.H ω.τ ω.υ ω.π E.dims (lies_inField _ _) (lies_inField _ _) ⟨h1, h2⟩ hE.binds

section Resolve
variable {p : Game.Setup L} {τ : Place (V L) → V L} {ς : SaltName (V L) → ℕ} {b : Act ℕ (V L)}
theorem resolve_committee {pid : ℕ} {r : Committee ℕ} (h : p.resolve τ ς σ b = some (.approve pid (.committee r))) :
    Luck.epsNum r.n r.f r.t * q ^ (16 - degree r) ≤ p.eps := by
  unfold Setup.resolve at h
  split at h
  · rename_i r'
    by_cases hc : Luck.epsNum r'.n r'.f r'.t * q ^ (16 - degree r') ≤ p.eps
    · rw [if_pos hc] at h
      cases h
      exact hc
    · rw [if_neg hc] at h
      cases h
  · cases h
    rename_i hne
    exact absurd rfl (hne _)
  · cases h
  · exfalso
    unfold Setup.resolve₂ resolve at h
    split at h
    · obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 h; cases e
    · obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 h; cases e
    · obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨z, -, e⟩ := List.exists_of_findSome?_eq_some e
      split at e
      · split_ifs at e; cases e
      · cases e
    · cases h
    · split at h <;> (try split_ifs at h) <;> simp_all [Option.map_eq_some_iff, Option.bind_eq_some_iff]
theorem resolve_loc' {pid : ℕ} {bl : Local ℕ (V L)} {x} (hx : σ.running pid = some x)
    (h : p.resolve τ ς σ b = some (.loc pid bl)) :
    (∀ s b0 ks N, bl = .deal (.deal s b0 ks N) → ks = keys τ s b0 (positionOf x s)) ∧
      ∀ s st salts, bl = .arith (.mulSend s st salts) → salts = s.positions.map fun k => ς (s, st, positionOf x s, k) := by
  unfold Setup.resolve at h
  split at h
  · split_ifs at h <;> cases h
  · cases h
  · cases h
    exact ⟨nofun, nofun⟩
  · exact Fallback.resolve_loc hx h
end Resolve

theorem inside_init : Inside E ω .init where
  reach := .refl
  committee := fun _ ⟨_, hx, _⟩ => by cases hx
  dealt := fun _ _ _ _ ⟨_, hx, _⟩ => by cases hx
  salts := fun _ _ _ _ ⟨_, hx, _⟩ => by cases hx
  addressed := fun _ hy => by cases hy
  cap := ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

theorem inside_step (_hE : E.Fit) (h : Inside E ω σ) {b b' : Act ℕ (V L)} (hr : E.p.resolve ω.τ ω.ς σ b = some b')
    (hs : (E.c ω).step .none b' σ = some σ') (hc : E.p.Capped σ') : Inside E ω σ' := by
  have hR : (E.c ω).Reachable .none σ' := .tail h.reach ⟨b', hs⟩
  have hF := from_of_reach hR
  refine ⟨hR, ?_, ?_, ?_, addressed_of hF, hc⟩
  · rintro r ⟨x', hx', hm⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx'
    rcases Base.origin hs hi hm (by simp [Basic.factKind]) with ⟨x, hx, hm⟩ | ⟨t, rfl, e⟩ | ⟨x, bl, r', -, -, ha, hm⟩
    · exact h.committee r ⟨x, List.mem_of_getElem? hx, hm⟩
    · cases e
      exact resolve_committee hr
    · exact absurd (Basic.act_kinds ha _ hm) (zero_not_kind bl)
  · rintro s j ks H ⟨x', hx', ⟨sh, hj⟩, hd⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx'
    have once := (Basic.loc_reachF _ σ' hF x' hx').2.joined s
    have later : ∀ {x}, σ.procs[i]? = some x → ∀ y ∈ x.mem, y ∈ x'.mem := fun hx y hy => by
      obtain ⟨x'', k1, k2⟩ := Basic.step_later hs hx
      obtain rfl : x'' = x' := Option.some.inj (k1.symm.trans hi)
      exact k2.mem y hy
    rcases Base.origin hs hi hd (by simp [Basic.factKind]) with ⟨x, hx, hm⟩ | ⟨t, -, e⟩ | ⟨x, bl, r, hx, rfl, ha, hm⟩
    · obtain ⟨j', sh', hj'⟩ := (Basic.loc_reachF _ σ (from_of_reach h.reach) x (List.mem_of_getElem? hx)).1 _ hm
      obtain ⟨rfl, rfl⟩ := once _ _ _ _ hj (later hx _ hj')
      obtain ⟨k1, sh'', k2, k3⟩ := h.dealt s j ks H ⟨x, List.mem_of_getElem? hx, ⟨_, hj'⟩, hm⟩
      exact ⟨k1, sh'', (below_step hs).had k2, k3⟩
    · cases e
    · obtain ⟨s0, b0, ks0, N, rfl⟩ := six_kind (Basic.act_kinds ha _ hm)
      have hk := (resolve_loc' hx hr).1 _ _ _ _ rfl
      obtain ⟨y', hy', rfl, rfl, hb, hH⟩ := actDeal_any (c := E.c ω) ha hm
      have hx0 := (Basic.running_some.1 hx).1
      obtain ⟨rfl, rfl⟩ := once _ _ _ _ hj (later hx0 _ (joinedAt_mem hy'))
      refine ⟨?_, y'.2, ⟨x', hx', hj⟩, hH⟩
      rw [hk, hb, positionOf, hy']
      rfl
  · rintro s st j pf ⟨x', hx', hm⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx'
    rcases Base.origin hs hi hm (by simp [Basic.factKind]) with ⟨x, hx, hm⟩ | ⟨t, -, e⟩ | ⟨x, bl, r, hx, rfl, ha, hm⟩
    · exact h.salts _ _ _ _ ⟨x, List.mem_of_getElem? hx, hm⟩
    · cases e
    · obtain ⟨z, rfl⟩ := Rows.arith_of_kind (Basic.act_kinds ha _ hm) (by simp [Basic.factKind])
      obtain ⟨sh, salts, rfl, hl, e⟩ := Rows.calc_beside (c := E.c ω) (au := (E.c ω).auth σ) ha _ hm rfl
      rw [e, (resolve_loc' hx hr).2 _ _ _ rfl, positionOf, joinedAt_of_live hl]
      refine List.map_congr_left fun l hl => ?_
      have := List.mem_range'_1.1 hl
      simp [Sid.positions, List.getD_eq_getElem?_getD, show l - 1 < s.n by omega, show 1 + (l - 1) = l by omega]

theorem inside_reply (hE : E.Fit) (h : Inside E ω σ) (x : Call₂ (V L)) : Inside E ω (realH E ω x σ).2 := by
  rcases x with (x | ⟨s, b, i, l, h', x⟩ | x | b) | x | ⟨x, v⟩
  · cases x <;> exact h
  · exact h
  · exact h
  · show Inside E ω (((E.p.move ω.τ ω.ς ((E.c ω).step .none) b σ).getD σ))
    cases hm : E.p.move ω.τ ω.ς ((E.c ω).step .none) b σ with
    | none => exact h
    | some σ' =>
      simp only [Setup.move, Option.filter_eq_some_iff, Option.bind_eq_some_iff, decide_eq_true_eq] at hm
      obtain ⟨⟨b', hr, hs⟩, hc⟩ := hm
      exact inside_step hE h hr hs hc
  · exact h
  · exact h
theorem inside_all (hE : E.Fit) (n : ℕ) : Inside E ω (realAt E ω a n).st := by
  induction n with
  | zero => exact inside_init
  | succ n ih =>
    rcases stage_step (realH E ω) a .init n with e | ⟨x, k, -, e⟩
    · unfold realAt; rw [e]; exact ih
    · unfold realAt; rw [e]; exact inside_reply hE ih x
end Gyre.Async.Coupling
