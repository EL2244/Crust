import Gyre.Async.Proof.Signing.AgreeDealNear
import Gyre.Async.Proof.Signing.SignsCorrupt
import Gyre.Async.Witness.Chance.Defs
import Gyre.Async.Witness.Digests.Once
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Digests.Witness
open Gyre.Async.Rename Classical
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] {c : Ctx K A ℕ} {σ : State ℕ A}
  {g : Leaf ℕ A → Leaf ℕ A}

theorem start_init : (State.init : State ℕ A).Start := ⟨rfl, rfl, fun _ h => nomatch h⟩

theorem stmt_of_says {st : Stmt ℕ A} (h : ∀ i y, 1 ≤ i → st.on i = some y → onHd g y.hd = y.hd) : onStmt g st = st := by
  have e : st.about.map (·.map (onSay g)) = st.about := by
    refine (List.map_congr_left fun o ho => ?_).trans (List.map_id _)
    cases o with
    | none => rfl
    | some y =>
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 ho
      simp only [Option.map_some, onSay, h (n + 1) y (by omega) (by simp [Stmt.on, hn]), id]
  show ({ st with about := st.about.map (·.map (onSay g)) } : Stmt ℕ A) = st
  rw [e]

section
variable (hG : c.Good) (hc : ∀ q, c.cor q = false) (hr : c.Reachable .none σ) (hg : Fixes σ g)
include hG hr in
theorem first_party {x s i H} (hx : x ∈ σ.procs) (h : .first s i H ∈ x.mem) : (s.party i).isSome := by
  rcases (Once.inv_reach σ hr x hx).first _ _ _ h with e | ⟨sh, e⟩
  · exact e
  · simp [((Dealing.inv_reach hG hr).facts x hx _ e).1]
include hG hc hr hg in
theorem first_fixed {x s i H} (hx : x ∈ σ.procs) (h : .first s i H ∈ x.mem) : onHd g H = H := by
  obtain ⟨q, e⟩ := Option.isSome_iff_exists.1 (first_party hG hr hx h)
  exact hg s i H (((Dealing.inv_reach hG hr).facts x hx _ h).2 (by simp [Ctx.honest, e, hc]))
include hG hc hr hg in
theorem signed_fixed {w} (hw : w ∈ σ.sigs) {st} (e : w.x = .stmt st) : onStmt g st = st := by
  obtain ⟨x, hx, -, hs⟩ := (Dealing.inv_reach hG hr).sigs w hw _ e
  exact stmt_of_says fun i y hi hy => first_fixed hG hc hr hg hx (hs i y hi hy).1
include hG hc hr hg in
theorem stmtOk_fixed {s b h st} (k : Ctx.stmtOk .none (c.auth σ) s b h st = true) : onStmt g st = st := by
  simp only [Ctx.stmtOk, Bool.and_eq_true, Option.any_eq_true, Ctx.auth, hc, Bool.false_or, List.any_eq_true,
    decide_eq_true_eq] at k
  obtain ⟨-, q, -, w, hw, -, e⟩ := k
  exact signed_fixed hG hc hr hg hw e
include hG hc hr hg in
theorem dealOk_fixed {s b D} (h : Dealing.DealOk c σ s b D) : onSts g D = D :=
  (List.map_congr_left fun z hz => by rw [stmtOk_fixed hG hc hr hg (h.2.1 z hz)]; rfl).trans (List.map_id _)
include hG hc hr hg in
theorem held_fixed {x s b D} (hx : x ∈ σ.procs) (h : .held (.deal s b D) ∈ x.mem ∨ .echoed (.deal s b D) ∈ x.mem) :
    onSts g D = D := by
  have J := Dealing.inv_reach hG hr
  rcases h with h | h
  · exact dealOk_fixed hG hc hr hg ((J.facts x hx _ h) s b D rfl).1
  · exact dealOk_fixed hG hc hr hg ((J.facts x hx _ h) s b D rfl).1
include hG hc hr hg in
theorem used_fixed {x s st run pub} (hx : x ∈ σ.procs) (h : .used s st run pub ∈ x.mem) :
    ∀ D ∈ pub.deals, onSts g D = D := fun D hD => by
  obtain ⟨-, ⟨-, hd, -⟩, -⟩ := (Basic.loc_reach c σ hr x hx).1 _ h
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hD
  exact held_fixed hG hc hr hg hx (.inl (hd i D hi))
include hG hc hr hg in
theorem read_fixed_of {w lg e} (hv : c.valid .none (c.auth σ) w lg e = true) : onEntry g e = e := by
  cases e with
  | deal s b D => exact congrArg _ (dealOk_fixed hG hc hr hg (Dealing.valid_logOk hv))
  | _ => rfl
include hG hc hr hg in
theorem good_fixed_of {x s i H r} (hx : x ∈ σ.procs) (ha : c.actGood .none x s i H = some r) : onHd g H = H := by
  have J := Dealing.inv_reach hG hr
  simp only [Ctx.actGood, Option.bind_eq_some_iff] at ha
  obtain ⟨y, -, pay, hp, ha⟩ := ha
  split at ha
  · have t := (Basic.ite_some ha).1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at t
    obtain ⟨z, hz, e⟩ := List.mem_filterMap.1 (List.mem_of_find?_eq_some hp)
    split at e
    · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Basic.ite_some e
      have f := got_first c σ (Corrupt.from_of_steps start_init hr) x hx _ _ _ _ _ hz
      rcases t.1.1.1 with rfl | t
      · exact first_fixed hG hc hr hg hx f
      · obtain ⟨D, hD, t⟩ := Option.bind_eq_some_iff.1 t
        obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some t)
        obtain ⟨v, hv, hw⟩ := List.mem_filterMap.1 hw
        have k := (J.facts x hx _ (Dealing.gateDeal_mem hD) _ _ _ rfl).1
        have hp' := first_party hG hr hx f
        have k2 := k.2.1 v hv
        simp only [Ctx.stmtOk, Bool.and_eq_true, Option.any_eq_true, Ctx.auth, hc, Bool.false_or, List.any_eq_true,
          decide_eq_true_eq] at k2
        obtain ⟨-, q, -, u, hu, -, e'⟩ := k2
        obtain ⟨x', hx', -, hs⟩ := J.sigs u hu _ e'
        exact first_fixed hG hc hr hg hx'
          (hs _ w (Nat.pos_of_ne_zero fun e => by simp [e, Sid.party, Committee.party] at hp') hw).1
    · cases e
  · cases ha
end
end Gyre.Async.Digests.Witness
