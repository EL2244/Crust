import Gyre.Async.Proof.Keys.MapOneMove
open Gyre.Async.Game Common
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Whole Gyre.Async.Hiding Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {E : Env L} {ω : Ω I} {σ : State ℕ (V L)}
variable {a : Foe L} {n : ℕ} {ms : List (Sd L × ℕ × ℕ)} {s : Sd L} {pub pub' : Pub ℕ (V L)} {k j : ℕ}

theorem getD_three {n m : ℕ} (F : ℕ → Fq) (l : List Fq) (y : ℕ) :
    (List.ofFn (fun c : Fin n => F c) ++ List.ofFn (fun c : Fin m => F (n + c)) ++ l).getD y 0 =
      if y < n + m then F y else l.getD (y - (n + m)) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_append, List.length_ofFn, List.getElem?_ofFn]
  split_ifs with h1 h2 h3
  · rfl
  · simp only [Option.getD_some]
    rw [Nat.add_sub_cancel' (Nat.le_of_not_lt h2)]
  · omega
  · rfl
def keygenVal (a : ℕ → Fq) (place : ℕ → ℕ) (y : ℕ) : Fq :=
  if y < 2816 then 3 * Key.tritOf (a (2 * place (2 * y))) + Key.tritOf (a (2 * place (2 * y + 1)))
  else if y < 2828 then a (11280 + (y - 2816)) else 0
theorem getD_twelve (f : ℕ → Fq) (y : ℕ) : ((List.range 12).map f).getD y 0 = if y < 12 then f y else 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  split_ifs with h
  · rw [List.getElem?_range h]; rfl
  · rw [List.getElem?_eq_none (by simpa using h)]; rfl
section
variable {p : Game.Setup L} {u : Public} {H : Bytes → Common.Out} {c : Ctx Fq (V L) ℕ} {η : Shape}
  {vals : List (Step × List (V L))} {x : Wire → V L}
theorem newVal_trits (hc : c.circ = p.circuit u H) (hk : s.hd.kind = .keygen) (hv : ∀ y ∈ vals, c.PreOn s η x y.1 y.2)
    (hr : vals.map (·.1) = (List.range (p.counts.nsteps s)).map .pre) {place}
    (hp : passing 5632 (cubes p vals · ≠ 0) = some place) :
    (∀ m < 5632, place m < 5640 ∧ let a := ownAt p η x (2 * place m); a * (a * a) ≠ 0) ∧
      ∀ k, c.newVal s η vals x k = vec fun i : Fin 1280 => keygenVal (ownAt p η x) place (1280 * k + i) := by
  rw [nsteps_keygen p hk] at hr
  have h0 := true_zero hc hk hv (by simp [hr])
  have h1 := true_one hc hk hv (by simp [hr])
  have hm (m : ℕ) (hm : m < 5632) : place m < 5640 ∧ let a := ownAt p η x (2 * place m); a * (a * a) ≠ 0 := by
    obtain ⟨hl, hne⟩ := passing_lt hp hm
    exact ⟨hl, fun e => hne ((h1 ⟨_, hl⟩).trans e)⟩
  refine ⟨hm, fun k => ?_⟩
  have e := keyOf_trits (a := fun i => at0 η (scal p (onFirst x)) (2 * i))
    (a2 := fun i => opened0 p vals i + at0 η (scal p (onFirst x)) (2 * i + 1)) (cube := cubes p vals)
    (fun i => by simp only [at0_scal, h0]) (fun i => by simp only [at0_scal, h1]) hp
  rw [newVal_keygen hc hk x e]
  refine congrArg vec (funext fun i => ?_)
  generalize 1280 * k + i.1 = y
  refine (getD_three (n := 5 * 256) (m := 6 * 256) (fun c => 3 * Key.tritOf (nth (fun i : Fin 5640 =>
    at0 η (scal p (onFirst x)) (2 * i)) (place (2 * c))) + Key.tritOf (nth (fun i : Fin 5640 =>
    at0 η (scal p (onFirst x)) (2 * i)) (place (2 * c + 1)))) _ y).trans ?_
  unfold keygenVal
  by_cases hy : y < 2816
  · rw [if_pos hy, if_pos hy, nth, nth, dif_pos (hm _ (by omega)).1, dif_pos (hm _ (by omega)).1, at0_scal, at0_scal]
  · rw [if_neg hy, if_neg hy, getD_twelve, at0_scal]
    split_ifs <;> first | rfl | omega
theorem trits_passing (h : (p.trits η vals).isSome) : ∃ place, passing 5632 (cubes p vals · ≠ 0) = some place := by
  unfold Setup.trits Forms.keyOf at h
  rw [Option.isSome_map] at h
  exact Option.isSome_iff_exists.1 h
end
theorem one_sc_vec (p : Game.Setup L) {n : ℕ} (v : Fin n → Fq) {i : ℕ} (hi : i < 3584) : p.sc (nth (vec v : V L) i) = nth v i := by
  rw [nth, dif_pos hi]
  exact sc_alg p.toSetup _
theorem chunk_eq (b : Blank) (k : ℕ) (i : Fin 1280) : b.chunk k i = let y := 1280 * k + i
    if y < 2816 then (if y < 1280 then nth b.s1 y else nth b.s2 (y - 1280)) else nth b.ω (y - 2816) := by
  have e : List.ofFn b.s1 ++ List.ofFn b.s2 = List.ofFn (fun c : Fin (5 * 256) =>
      (fun y => if y < 1280 then nth b.s1 y else nth b.s2 (y - 1280)) c) ++ List.ofFn (fun c : Fin (6 * 256) =>
      (fun y => if y < 1280 then nth b.s1 y else nth b.s2 (y - 1280)) (5 * 256 + c)) :=
    congrArg₂ (· ++ ·) (congrArg List.ofFn (funext fun c => by simp [nth, c.2]))
      (congrArg List.ofFn (funext fun c => by simp [nth, c.2]))
  unfold Blank.chunk
  rw [e]
  refine (getD_three (n := 5 * 256) (m := 6 * 256) (fun y => if y < 1280 then nth b.s1 y else nth b.s2 (y - 1280)) _ _).trans
    (if_congr Iff.rfl rfl ?_)
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, nth]
  split_ifs <;> rfl
omit [Field L] [Algebra Fq L] in
theorem old_trits (κ : ℕ) {y : ℕ} (hy : y < 2816) : 3 * ω.trit κ (2 * y) + ω.trit κ (2 * y + 1) =
    if y < 1280 then nth (ω.β κ).s1 y else nth (ω.β κ).s2 (y - 1280) := by
  unfold Ω.trit
  dsimp only
  rw [if_pos (by omega : 2 * y % 2 = 0), if_neg (by omega : ¬ (2 * y + 1) % 2 = 0), Nat.mul_div_cancel_left _ two_pos,
    show (2 * y + 1) / 2 = y by omega]
  split_ifs with h
  · rw [nth, nth, dif_pos (show y < 5 * 256 from h), dif_pos (show y < 5 * 256 from h)]
    exact digits _
  · rw [nth, nth, dif_pos (show y - 1280 < 6 * 256 by omega), dif_pos (show y - 1280 < 6 * 256 by omega)]
    exact digits _
omit [Field L] [Algebra Fq L] in
theorem trit_form (κ m : ℕ) : ∃ t : Fin 3, ω.trit κ m = (t.val : Fq) - 1 := by
  have key (v : Fin 9) : (if m % 2 = 0 then v.val / 3 else v.val % 3) < 3 := by split_ifs <;> omega
  unfold Ω.trit
  dsimp only
  by_cases h : m / 2 < 1280
  · rw [if_pos h]; exact ⟨⟨_, key _⟩, rfl⟩
  · rw [if_neg h]; exact ⟨⟨_, key _⟩, rfl⟩
theorem root_trit {place} (hp : passing 5632 (cubes E.p pub.vals · ≠ 0) = some place) {m : ℕ} (hm : m < 5632)
    (ha : let a := E.val ω s pub.deal (2 * place m); a * (a * a) ≠ 0) :
    Key.tritOf (E.root ω s pub (place m) * E.val ω s pub.deal (2 * place m)) = ω.trit (Game.origin s) m := by
  have he : ∃ z : Fin 3 × ℕ, z.2 < 5632 ∧ (∃ place', passing 5632 (fun x : Fin 5640 =>
      (E.p.scalars (valsAt pub.vals (.pre 1))).getD x 0 ≠ 0) = some place' ∧ place' z.2 = place m) ∧
      Key.tritOf (Key.ω ^ z.1.val * E.val ω s pub.deal (2 * place m)) = ω.trit (Game.origin s) z.2 := by
    obtain ⟨t, ht⟩ := trit_form (ω := ω) (Game.origin s) m
    obtain ⟨r, hr, -⟩ := trit_trade _ 0 ha t
    exact ⟨(r, m), hm, ⟨place, hp, rfl⟩, hr.trans ht.symm⟩
  rw [Env.root, dif_pos he]
  obtain ⟨h1, ⟨place', h2, h3⟩, h4⟩ := he.choose_spec
  obtain rfl : place' = place := Option.some.inj (h2.symm.trans hp)
  rw [h4, passing_inj hp h1 hm h3]

namespace OutAt
variable (ho : OutAt E ω σ s pub) (hg : s.hd.kind = .keygen)
include ho hg
theorem place : ∃ place, passing 5632 (cubes E.p pub.vals · ≠ 0) = some place := by
  have := (Plan.allowed_of_runs (c_fits E ω) ho.runs).2.2
  rw [whole_runs _ _ _ _ _ _ ho.kind] at this
  exact trits_passing (by simpa [hg] using this)
theorem now {place} (hp : passing 5632 (cubes E.p pub.vals · ≠ 0) = some place) :
    (∀ m < 5632, place m < 5640 ∧ let a := E.val ω s pub.deal (2 * place m); a * (a * a) ≠ 0) ∧
      ∀ k, (E.c ω).newVal s ((E.c ω).shape .none s 1 pub.deal) pub.vals (E.now ω s pub.deal) k =
        vec fun i : Fin 1280 => keygenVal (E.val ω s pub.deal) place (1280 * k + i) :=
  newVal_trits (c_circ E ω) hg ho.right ho.reads hp
theorem blank {place} (hp : passing 5632 (cubes E.p pub.vals · ≠ 0) = some place) (he : keygenOf σ (Game.origin s) = some (s, pub))
    (y : ℕ) : E.blank ω σ (Game.origin s) y = keygenVal (E.val ω s pub.deal) place y := by
  have hy : y % 1280 < 1280 := Nat.mod_lt _ (by omega)
  rw [Env.blank, he, Option.elim_some, ho.shape, (ho.now hg hp).2, one_sc_vec _ _ (by omega), nth, dif_pos hy, Nat.div_add_mod]
end OutAt
namespace OutAt
variable (ho : OutAt E ω σ s pub) {x' : Wire → V L} (hm : Moves E ω (E.one ω σ ms) s pub.deal x')
include ho hm
theorem moved : ∀ y ∈ pub.vals, (E.c ω).PreOn s ((E.c ω).shape .none s 1 pub.deal) x' y.1 y.2 := fun y hy =>
  preOn_turn (c_circ E ω) ho.kind (hm.turned ho.kind fun _ e => (ho.coms _ e).1) (ho.right y hy) fun k e => by
    have h := List.mem_map_of_mem (f := (·.1)) hy
    rw [ho.reads, e] at h
    obtain ⟨i, h1, h2⟩ := List.mem_map.1 h
    cases h2
    exact List.mem_range.1 h1
theorem new_keygen (hg : s.hd.kind = .keygen) (hc : comsOf σ s = some pub') (h3 : k < 3) :
    (E.c ω).newVal s ((E.c ω).shape .none s 1 pub.deal) pub.vals x' k = vec ((ω.β (Game.origin s)).chunk k) := by
  obtain ⟨place, hp⟩ := ho.place hg
  obtain ⟨e1, e2⟩ := ho.coms _ hc
  have h1 := (ho.now hg hp).1
  have t (m : ℕ) (h : m < 5632) : Key.tritOf (ownAt E.p ((E.c ω).shape .none s 1 pub.deal) x' (2 * place m)) =
      ω.trit (Game.origin s) m := by
    rw [(hm.slot ho.kind hg hc e1 (h1 m h).1).1, ← e1]
    exact root_trit (e2 ▸ hp) h (e1 ▸ (h1 m h).2)
  rw [(newVal_trits (c_circ E ω) hg (ho.moved hm) ho.reads hp).2]
  refine congrArg vec (funext fun i => ?_)
  rw [chunk_eq]
  dsimp only
  generalize 1280 * k + i.1 = y
  unfold keygenVal
  split_ifs with a1 a2 a3
  · rw [t _ (by omega), t _ (by omega), old_trits _ a1, if_pos a2]
  · rw [t _ (by omega), t _ (by omega), old_trits _ a1, if_neg a2]
  · rw [hm.head ho.kind hg (by omega), Env.slot, hc, Option.elim_some]
    dsimp only
    rw [if_neg (by omega), e1, Nat.add_sub_cancel_left, add_sub_cancel]
  · rw [nth, dif_neg (by omega)]
theorem stay_keygen (hg : s.hd.kind = .keygen) (hc : comsOf σ s = none) :
    (E.c ω).newVal s ((E.c ω).shape .none s 1 pub.deal) pub.vals x' k =
      (E.c ω).newVal s ((E.c ω).shape .none s 1 pub.deal) pub.vals (E.now ω s pub.deal) k := by
  obtain ⟨place, hp⟩ := ho.place hg
  have h1 := (ho.now hg hp).1
  have e (u : ℕ) (hu : u < 11292) : ownAt E.p ((E.c ω).shape .none s 1 pub.deal) x' u = E.val ω s pub.deal u := by
    rw [hm.head ho.kind hg hu, Env.slot, hc]
    exact add_zero _
  rw [(newVal_trits (c_circ E ω) hg (ho.moved hm) ho.reads hp).2, (ho.now hg hp).2]
  refine congrArg vec (funext fun i => ?_)
  generalize 1280 * k + i.1 = y
  unfold keygenVal
  split_ifs with a1 a2
  · have := (h1 (2 * y) (by omega)).1
    have := (h1 (2 * y + 1) (by omega)).1
    rw [e _ (by omega), e _ (by omega)]
  · exact e _ (by omega)
  · rfl
end OutAt
variable (hE : E.Fit) (h : Inside E ω σ) (hn : (E.c ω).NoLuck σ)
include hE h hn
theorem newVal_move {x' : Wire → V L} (ho : OutAt E ω σ s pub) (hm : Moves E ω (E.one ω σ ms) s pub.deal x')
    (hk : k < s.chunks') : (E.c ω).newVal s ((E.c ω).shape .none s 1 pub.deal) pub.vals x' k =
      (E.c ω).newVal s ((E.c ω).shape .none s 1 pub.deal) pub.vals (E.now ω s pub.deal) k + E.dval ω σ (Game.origin s) k := by
  by_cases hg : s.hd.kind = .keygen
  · have h3 : k < 3 := by simpa [Sid.chunks', hg] using hk
    have he := keygenOf_eq hE h hn ho.held.joined hg
    cases hc : comsOf σ s with
    | none => rw [ho.stay_keygen hm hg hc, Env.dval, he, hc, if_neg (by simp), add_zero]
    | some pub' =>
      rw [hc] at he
      have ho' := outAt hE h hn (.inr rfl) (comsOf_had hc)
      obtain ⟨place, hp⟩ := ho.place hg
      obtain ⟨e1, e2⟩ := ho.coms _ hc
      rw [ho.new_keygen hm hg hc h3, Env.dval, he, if_pos ⟨rfl, h3⟩, (ho.now hg hp).2, ← sub_eq_iff_eq_add', vec_sub]
      refine congrArg vec (funext fun i => ?_)
      rw [ho'.blank hg (e2 ▸ hp) he, e1]
      rfl
  · have hc : k < s.chunks := by
      have h1 : k = 0 := by simpa [Sid.chunks', hg] using hk
      have := (Top.joinedOk _ (Env.good (ω := ω) hE).1 σ h.reach s ho.held.joined).2.2.1
      simp only [Ctx.openOk, Faults.none, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at this
      cases e : s.src with
      | nil => exact absurd (this.1.1.1.1.2 e) hg
      | cons y l =>
        simp only [Sid.chunks, Sid.out, e, Option.map_some, Option.getD_some, Body.chunks]
        split_ifs <;> omega
    rw [Ctx.newVal, Ctx.newVal, if_neg hg, if_neg hg, hm.key, first_key hE h ho.held hc]
theorem dval_short (κ k : ℕ) : ∃ w : Fin 1280 → Fq, (∀ i : Fin 1280, E.p.counts.clen k ≤ i → w i = 0) ∧ E.dval ω σ κ k = vec w := by
  unfold Env.dval
  split_ifs with hc
  · refine ⟨_, fun i hi => ?_, rfl⟩
    obtain ⟨⟨s, pub⟩, hz⟩ := Option.isSome_iff_exists.1 hc.1
    have hz' := hz
    unfold keygenOf at hz'
    split_ifs at hz' with he
    obtain ⟨h1, h2, h3⟩ := Option.some.inj hz' ▸ he.choose_spec
    subst h2
    have ho := outAt hE h hn (.inr rfl) (comsOf_had h3)
    obtain ⟨place, hp⟩ := ho.place h1
    have hi' := i.2
    rw [clen_eq] at hi
    have hk : 2828 ≤ 1280 * k + i := by dsimp only at hi; split_ifs at hi <;> omega
    rw [ho.blank h1 hp hz, keygenVal, if_neg (by omega), if_neg (by omega), sub_zero, chunk_eq]
    dsimp only
    rw [if_neg (by omega)]
    exact dif_neg (show ¬ 1280 * k + i.1 - 2816 < 12 by omega)
  · exact ⟨0, fun _ _ => rfl, vec_zero.symm⟩
end Gyre.Async.Coupling
