import Refine.OgiveGame.Proof.Pairs.Base
/-! # Toss -/
noncomputable section
namespace Refine.Ogive.Play.Pairs
open Classical Finset Function Common
open Rust (le)
open _root_.Ogive (Salt)
open _root_.Ogive.Pairs (Seats Tossed State answer)
open Single (bind_ok need_ok pure_ok)
variable {slots : Bool} {Y : Setup slots} {K : Calls Y} {g : Y.Tables} {a : Rho × Mat} {x : Option Pair} {fit : Y.Fit} {drawn : Drawn g}

theorem not_three : formOf (.pairs slots) ≠ .three := by cases slots <;> simp [formOf]
theorem seated_of (fit : Y.Fit) {U : ℕ} (h : Y.τ.Serves U) : ∃ S : Seats slots Y.Γ, _root_.Ogive.Seated _ S ∧ seats S = U := by
  have team (i : Y.Party) : has Y.τ.team (i.val + 1) ↔ i ∈ Y.team := has_setOf fit.small _ i
  have len := Terms.Serves.length h
  have two : ((members U).filter (has Y.τ.team ·)).length = 2 := by
    rw [← members_inter]; exact h.2.2.resolve_left not_three
  have mem (j) := Terms.mem_places (τ := Y.τ) (S := U) (i := j)
  rw [Terms.places, if_neg (show Y.τ.form ≠ .three from not_three)] at len mem
  rw [width_eq, List.length_append, two] at len
  have s1 := (members_sorted U).filter (has Y.τ.team ·)
  have s2 := (members_sorted U).filter (¬ has Y.τ.team ·)
  have m1 (j) : j ∈ (members U).filter (has Y.τ.team ·) → has Y.τ.team j := fun k => by simpa using (List.mem_filter.1 k).2
  have m2 (j) : j ∈ (members U).filter (¬ has Y.τ.team ·) → ¬ has Y.τ.team j := fun k => by simpa using (List.mem_filter.1 k).2
  obtain ⟨a0, a1, e1⟩ := List.length_eq_two.1 two
  obtain ⟨b0, b1, e2⟩ := List.length_eq_two.1 (show ((members U).filter (¬ has Y.τ.team ·)).length = 2 by
    change 2 + _ = 4 at len; omega)
  rw [e1] at s1 m1 mem; rw [e2] at s2 m2 mem
  have num (j) (k : j ∈ [a0, a1] ++ [b0, b1]) : ∃ i : Y.Party, j = i.val + 1 :=
    have := h.1.has ((mem j).1 k); ⟨⟨j - 1, by have : j ≤ Y.N := this.2; show _ < Y.N; omega⟩, by simp only; omega⟩
  obtain ⟨i0, rfl⟩ := num a0 (by simp); obtain ⟨i1, rfl⟩ := num a1 (by simp)
  obtain ⟨i2, rfl⟩ := num b0 (by simp); obtain ⟨i3, rfl⟩ := num b1 (by simp)
  refine ⟨![i0, i1, i2, i3], ⟨by simpa using s1, by simpa using s2, (team _).1 (m1 _ (by simp)), (team _).1 (m1 _ (by simp)),
    mt (team _).2 (m2 _ (by simp)), mt (team _).2 (m2 _ (by simp))⟩, set_ext (seats_lt fit _)
    (lt_of_lt_of_le h.1 (Nat.pow_le_pow_right (by decide) fit.small)) fun j => ?_⟩
  rw [has_seats fit, ← mem]
  simp [Fin.exists_fin_succ]
/-- The run of the text for a set, a place, a count and fresh bytes. -/
def run (v : Tossed slots Y.Γ) : Making :=
  ⟨Y.τ, ⟨formOf (.pairs slots), Y.gid, seats v.S, v.J, 0⟩, v.S v.p + 1, Y.τ.places (seats v.S), v.p, 1, bits v.r ++ zeros 48, [], none⟩
variable {s : Signer} {i : Y.Party} {t} (hs : s.g = Y.group a t ∧ s.i = i + 1) (φ : Fns)
include hs
theorem toss_form (fit : Y.Fit) {b f y} (h : s.toss φ b f = .ok y) : ∃ v : Seats slots Y.Γ × Fin 4 × ℕ,
    _root_.Ogive.Seated _ v.1 ∧ v.1 v.2.1 = i ∧ v.2.2 < 2 ^ 16 ∧ b = Y.gid ++ le 2 (seats v.1) ++ le 2 v.2.2 := by
  simp only [Signer.toss, Order.read, bind_ok, need_ok, pure_ok, hs.1, hs.2, Play.Setup.group] at h
  obtain ⟨o, ⟨-, len, rfl⟩, -, ⟨e, fits, mine⟩, -⟩ := h
  rw [if_neg (show Y.τ.form ≠ .three from not_three)] at len
  obtain ⟨S, hS, eS⟩ := seated_of fit fits.1
  obtain ⟨p, hp⟩ := (has_seats_party fit S i).1 (eS ▸ mine)
  refine ⟨(S, p, num b 66 2), hS, hp, num_lt .., ?_⟩
  dsimp only at e eS ⊢
  rw [eS, le_num (by omega), le_num (by omega), ← e, Fips204.part, Fips204.part, List.take_of_length_le (l := b.drop 66) (by simp; omega),
    List.append_assoc, show b.drop 66 = (b.drop 64).drop 2 by simp, List.take_append_drop, List.take_append_drop]
theorem toss_typed (fit : Y.Fit) (v : Tossed slots Y.Γ) (hS : _root_.Ogive.Seated _ v.S) (hp : v.S v.p = i) (hJ : v.J < 2 ^ 16) :
    (s.toss φ (Y.gid ++ le 2 (seats v.S) ++ le 2 v.J) (bits v.r ++ zeros 48)).toOption =
      if (1 ≤ v.J ∧ v.J ≤ 4096) ∧ v.r ≠ 0 then some (run v, bits v.r) else none := by
  have l := fit.2
  have n3 : Y.τ.form ≠ .three := not_three
  have e : Order.read Y.τ.form (Y.gid ++ le 2 (seats v.S) ++ le 2 v.J) = .ok ⟨Y.τ.form, Y.gid, seats v.S, v.J, 0⟩ := by
    rw [Order.read, if_neg n3, if_neg n3, need, if_pos (by simp [l]), List.append_assoc, List.take_left' l, num_after l (seats_lt fit _),
      ← List.append_assoc, ← List.append_nil (le 2 v.J), num_after (by simp [l]) hJ]
    rfl
  have r : (bits v.r ++ zeros 48).take 48 = bits v.r := List.take_left' (by simp)
  have z : bits v.r = zeros 48 ↔ v.r = 0 := by rw [← bits_inj (y := 0), bits_zero]
  simp only [Signer.toss, hs.1, hs.2, Play.Setup.group, e, r, ne_eq, z, need, Order.Fits, n3, false_imp_iff, and_true, true_and, if_false,
    serves_seats fit hS, (has_seats_party fit v.S i).2 ⟨_, hp⟩, bind, Except.bind]
  by_cases c : 1 ≤ v.J ∧ v.J ≤ 4096 <;> by_cases d : v.r = 0 <;> simp only [c, d, if_true, if_false, not_true, not_false_iff, and_self, and_false, false_and] <;>
    try rfl
  rw [← hp, idxOf_place fit hS]; rfl
omit hs

theorem RunIs.more {runs : List (Option (Tossed slots Y.Γ))} {u v} (h : RunIs runs u v) (y) : RunIs (runs ++ [y]) u v :=
  ⟨by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h.1).1]; exact h.1, h.2⟩
theorem runs_more {runs : List (Option (Tossed slots Y.Γ))} {l l'} (h : List.Forall₂ (Option.Rel (RunIs runs)) l l') (y) :
    List.Forall₂ (Option.Rel (RunIs (runs ++ [y]))) l l' := h.imp fun _ _ k => by cases k; exacts [.some (RunIs.more ‹_› y), .none]
theorem runs_lt {runs : List (Option (Tossed slots Y.Γ))} {l l'} (h : List.Forall₂ (Option.Rel (RunIs runs)) l l') :
    ∀ m ∈ l'.reduceOption.map (·.1), m < runs.length := by
  induction h with
  | nil => simp
  | cons k _ ih =>
    cases k with
    | none => exact ih
    | some k => exact List.forall_mem_cons.2 ⟨(List.getElem?_eq_some_iff.1 k.1).1, ih⟩
theorem steps_toss (i b) : Steps K g a x fit drawn (.inr (.toss i b)) := fun s n σ h => by
  have still (e : ∀ r : Salt, i ≠ Y.u → σ.key ≠ none → ((s.keepers i).s.toss (K.φ g 0) b (bits r ++ zeros 48)).toOption = none) :
      host K g a x (.inr (.toss i b)) s = .pure (none, s) := by
    simp only [host, h.ideal.2.2.1]
    split
    · rfl
    · rename_i c
      rw [← PMF.map_const (unif Salt)]
      refine congrArg (PMF.map · _) (funext fun r => ?_)
      have := e r (fun k => c (.inl k)) fun k => c (.inr k)
      cases e : (s.keepers i).s.toss (K.φ g 0) b (bits r ++ zeros 48) <;> simp only [e] at this ⊢
      exacts [rfl, nomatch this]
  have sig (c : i ≠ Y.u) : (s.keepers i).s.g = Y.group a n.t ∧ (s.keepers i).s.i = i + 1 := ⟨(h.holds i c).signer.1, (h.holds i c).signer.2.1⟩
  cases e : anyOf fun y : Seats slots Y.Γ × Fin 4 × ℕ => _root_.Ogive.Seated _ y.1 ∧ y.1 y.2.1 = i ∧ y.2.2 < 2 ^ 16 ∧
      b = Y.gid ++ le 2 (seats y.1) ++ le 2 y.2.2 with
  | none =>
    refine .pure (still fun r c _ => ?_) (by simp only [front, e]; rfl) h
    cases k : (s.keepers i).s.toss (K.φ g 0) b (bits r ++ zeros 48)
    · rfl
    · exact (toss_form (sig c) _ fit k).elim fun v hv => (anyOf_none.1 e v hv).elim
  | some v =>
    obtain ⟨S, p, J⟩ := v
    obtain ⟨hS, hp, hJ, rfl⟩ := anyOf_spec e
    have typed (c) (r) := toss_typed (sig c) (K.φ g 0) fit ⟨S, p, J, r⟩ hS hp hJ
    by_cases c : σ.key.isSome ∧ i ≠ Y.Γ.u ∧ _root_.Ogive.Seated _ S ∧ 1 ≤ J ∧ J ≤ 4096 ∧ ∃ p, S p = i
    · have ep : c.2.2.2.2.2.choose = p := seated_injective hS (c.2.2.2.2.2.choose_spec.trans hp.symm)
      refine .draw (unif Salt) (fun r => if r = 0 then none else some (bits r))
        (fun r => if r = 0 then s else { s with runs := s.runs ++ [some (i, run ⟨S, p, J, r⟩)] })
        (fun r => if r = 0 then { n with sent := n.sent + 1 } else { n with sent := n.sent + 1, runs := n.runs ++ [some (n.sent, ⟨S, p, J, r⟩)] })
        (fun r => { σ with runs := σ.runs ++ [some ⟨S, p, J, r⟩] }) ?_ ?_ fun r _ => ?_
      · simp only [host, h.ideal.2.2.1]
        rw [if_neg (not_or.2 ⟨c.2.1, Option.isSome_iff_ne_none.1 c.1⟩)]
        refine congrArg (PMF.map · _) (funext fun r => ?_)
        have := typed c.2.1 r
        by_cases z : r = 0 <;> simp only [z, c.2.2.2.1, c.2.2.2.2.1, ne_eq, not_true, not_false_iff, and_self, and_false, if_true, if_false] at this ⊢ <;>
          generalize Signer.toss _ _ _ _ = w at this ⊢ <;> rcases w with _ | ⟨_, _⟩ <;> cases this <;> rfl
      · simp only [front, e, Option.elim_some]
        erw [serve_move (.toss i S J)]
        simp only [answer, Ogive.Pairs.toss, dif_pos c, ep, Functor.map_map, Threshold.Witness.fixed_map]
        refine congrArg₂ PMF.map (funext fun r => ?_) (PMF.bind_pure _)
        by_cases z : r = 0 <;> simp only [z, Option.elim_some, if_true, if_false]
      · have sent : n.sent = σ.runs.length := h.ideal.2.2.2.2.2
        have early : σ.key ≠ none := Option.isSome_iff_ne_none.1 c.1
        obtain ⟨i1, i2, i3, i4, i5, -⟩ := h.ideal
        split
        · exact { h with ideal := ⟨i1, i2, i3, i4, i5, by simp [sent]⟩, runs := ⟨runs_more h.runs.1 _, h.runs.2⟩ }
        · refine { h with ideal := ⟨i1, i2, i3, i4, i5, by simp [sent]⟩, early := ⟨h.early.1, fun k => (early k).elim⟩, runs := ⟨?_, ?_⟩ }
          · exact List.rel_append (runs_more h.runs.1 _) (.cons (.some ⟨by simp [sent], hp.symm, c.2.1, hS, c.2.2.2.2.1, by subst hp; rfl⟩) .nil)
          · simp only [List.reduceOption_append, List.reduceOption_cons_of_some, List.reduceOption_nil, List.map_append, List.map_cons, List.map_nil]
            exact List.nodup_append.2 ⟨h.runs.2, List.nodup_singleton _, fun m k _ k' => by
              have := runs_lt h.runs.1 m k; rw [List.mem_singleton.1 k']; omega⟩
    · refine .pure (still fun r c1 c2 => ?_) ?_ h
      · rw [typed c1 r, if_neg fun k => c ⟨Option.isSome_iff_ne_none.2 c2, c1, hS, k.1.1, k.1.2, p, hp⟩]
      · simp only [front, e, Option.elim_some]
        erw [serve_move (.toss i S J)]
        simp only [answer, Ogive.Pairs.toss, dif_neg c]; rfl
end Refine.Ogive.Play.Pairs
