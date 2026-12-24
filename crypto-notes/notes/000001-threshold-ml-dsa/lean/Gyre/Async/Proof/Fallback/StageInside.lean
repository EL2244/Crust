import Gyre.Async.Proof.Fallback.Veil
import Gyre.Async.Proof.Signing.From
import Gyre.Async.Proof.Signing.StageInside
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Fallback
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Classical
variable {L : Type} [Field L] [Algebra Fq L]
variable {σ σ' : State ℕ (V L)}

section Resolve
variable {p : Setup L} {τ : Place (V L) → V L} {ς : SaltName (V L) → ℕ} {o : Out ℕ (V L)} {b : Act ℕ (V L)}
theorem resolve_loc {pid : ℕ} {bl : Local ℕ (V L)} {x} (hx : σ.running pid = some x)
    (h : p.resolve₂ τ ς o σ b = some (.loc pid bl)) :
    (∀ s b0 ks N, bl = .deal (.deal s b0 ks N) → ks = keys τ s b0 (positionOf x s)) ∧
      ∀ s st salts, bl = .arith (.mulSend s st salts) → salts = s.positions.map fun k => ς (s, st, positionOf x s, k) := by
  unfold Setup.resolve₂ at h
  split at h
  · obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 h
    cases e
    rw [hx] at hy
    cases hy
    exact ⟨fun _ _ _ _ e => by cases e; rfl, nofun⟩
  · obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 h
    cases e
    rw [hx] at hy
    cases hy
    exact ⟨nofun, fun _ _ _ e => by cases e; rfl⟩
  · obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨z, -, e⟩ := List.exists_of_findSome?_eq_some e
    split at e
    · split_ifs at e; cases e; exact ⟨nofun, nofun⟩
    · cases e
  · cases h
  · rename_i h1 h2 _ _
    refine ⟨fun s b0 ks N e => ?_, fun s st salts e => absurd e ((Base.resolve_loc h).1 s st salts)⟩
    subst e
    exfalso
    unfold resolve at h
    split at h
    · split_ifs at h; cases h
    · exact h1 _ _ _ _ _ rfl
    · cases h
    · cases h
    · cases h
    · cases h; exact h1 _ _ _ _ _ rfl
end Resolve

theorem addressed_of {c : Ctx Fq (V L) ℕ} (hR : c.From .none σ) : Addressed σ := fun y hy fr e => by
  obtain ⟨x, -, -, hok⟩ := Basic.net_reachF c σ hR y hy
  obtain ⟨pid, p, q, m⟩ := y
  cases e
  exact hok.2.2.1

section General
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c : Ctx K A P} {x : Proc P A} {r : Res P A}
theorem joinedAt_of_live {s : Sid P A} {y} (hy : c.live x s = some y) : x.joinedAt s = some y := by
  unfold Ctx.live at hy
  split_ifs at hy
  exact hy
theorem actDeal_any {s s' : Sid P A} {b ks ks' N H} (h : c.actDeal .none x s b ks N = some r) (hd : .dealt s' ks' H ∈ r.facts) :
    ∃ y, x.joinedAt s = some y ∧ s' = s ∧ ks' = ks ∧ H.b = b ∧ H = c.mkHeader s y.1 H.prev H.N ks y.2 := by
  simp only [Ctx.actDeal, Option.bind_eq_some_iff] at h
  obtain ⟨y, hy, prev, hprev, h⟩ := h
  obtain ⟨hc, rfl⟩ := Basic.ite_some h
  simp only [List.cons_append, List.mem_cons, Fact.dealt.injEq, reduceCtorEq, List.nil_append, List.mem_map,
    and_false, exists_false, or_false] at hd
  obtain ⟨rfl, rfl, rfl⟩ := hd
  refine ⟨y, joinedAt_of_live hy, rfl, rfl, ?_, rfl⟩
  have hl := (Dealing.prevFor_spec hprev).1
  have hb : 1 ≤ b := by
    simp only [Faults.none, Bool.false_and, Bool.or_false, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
    omega
  show prev.length + 1 = b
  omega
end General

end Gyre.Async.Fallback
