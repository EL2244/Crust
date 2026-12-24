import Gyre.Async.Proof.Keygen.Twin
import Gyre.Async.Proof.Signing.RelNews
set_option linter.unusedSectionVars false
namespace Gyre.Async.Both
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c : Ctx K A P} {x : Proc P A} {au : P → Signed P A → Bool} {r : Res P A} {σ σ' : State P A}

theorem act_used_plain {b : Local P A} (h : c.act .none au x b = some r) {s st run pub}
    (hs : st ≠ .give ∧ ∀ k, st ≠ .pre k) (hy : .used s st run pub ∈ r.facts) :
    b = .arith (.showPts s st) ∨ b = .arith (.toKings s st) := by
  have hk := Basic.act_kinds h _ hy
  have hm : ∀ pub, c.modeOn .none s pub st ≠ .mul := fun pub => by
    cases st <;> simp [Ctx.modeOn, Ctx.mode] at hs ⊢
  cases b with
  | deal a => cases a <;> simp [Basic.factKind, Basic.actKinds, Basic.dealKinds] at hk
  | out a =>
    cases a with
    | give s0 j0 =>
      obtain ⟨y, pub', q0, -, -, -, rfl⟩ := Output.actGive_some h
      rcases List.mem_cons.1 hy with e | e
      · cases e
        simp at hs
      · split at e <;> simp at e
    | _ => simp [Basic.factKind, Basic.actKinds, Basic.outKinds] at hk
  | arith a =>
    change c.actCalc .none au x a = some r at h
    cases a
    all_goals simp only [Ctx.actCalc, Ctx.actToKings, Ctx.actKing, Ctx.actOpened, Ctx.actShowPts, Ctx.actShowDec,
      Ctx.actPart, Ctx.actKingSum, Ctx.actDigestEcho, Ctx.actDigestHold, Ctx.actCheck, Ctx.actTake, Ctx.actFallback,
      Ctx.actMulSend, Ctx.actProofEcho, Ctx.actProofHold, Ctx.actEndsShow, Ctx.actEndsDec, Ctx.actMulKing,
      Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    case mulSend s' st' salts =>
      obtain ⟨y, -, pub', hg, -, rfl⟩ := h
      rcases List.mem_cons.1 hy with e | e
      · cases e
        simp only [Ctx.gate, Option.filter_eq_some_iff, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hg
        have := hg.2.1.2
        simp [Faults.none] at this
        exact (hm _ this).elim
      · rcases List.mem_cons.1 e with e | e
        · cases e
        · split at e
          · split at e <;> simp at e
          · rcases List.mem_append.1 e with e | e <;> exact (not_used_toAll e).elim
    case toKings s' st' =>
      obtain ⟨y, -, pub', -, hc, rfl⟩ := h
      rcases List.mem_cons.1 hy with e | e
      · cases e
        exact .inr rfl
      · split at e
        · simp at e
        · exact (not_used_toAll e).elim
    case showPts s' st' =>
      obtain ⟨y, -, pub', -, -, rfl⟩ := h
      rcases List.mem_cons.1 hy with e | e
      · cases e
        exact .inl rfl
      · split at e
        · simp at e
        · exact (not_used_toAll e).elim
    case part s' st' =>
      obtain ⟨y, -, pub', -, hc, rfl⟩ := h
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at hy
      rcases hy with e | (e | ⟨k, -, e⟩) | e
      · cases e
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact (hm _ hc.1.1).elim
      · split at e <;> simp at e
      · split at e <;> cases e
      · split at e <;> simp at e
    case take s' st js =>
      obtain ⟨y, -, pub', -, dg, -, zs, -, -, rfl⟩ := h
      simp at hy
    case mulKing s' st js m =>
      obtain ⟨y, -, pub', -, zs, -, -, rfl⟩ := h
      simp [not_used_toAll] at hy
    case king => obtain ⟨y, -, -, rfl⟩ := h; simp [not_used_toAll] at hy
    case opened => obtain ⟨y, -, -, rfl⟩ := h; simp at hy
    case showDec => obtain ⟨y, -, -, rfl⟩ := h; simp at hy
    case kingSum => obtain ⟨y, -, _, -, -, rfl⟩ := h; simp [not_used_toAll] at hy
    case digestEcho => obtain ⟨y, -, _, -, -, rfl⟩ := h; simp [not_used_toAll] at hy
    case digestHold => obtain ⟨y, -, _, -, -, rfl⟩ := h; simp at hy
    case check => obtain ⟨y, -, _, -, _, -, -, rfl⟩ := h; simp [not_used_toAll] at hy
    case fallback => obtain ⟨y, -, -, rfl⟩ := h; simp at hy
    case proofEcho => obtain ⟨y, -, _, -, _, -, -, rfl⟩ := h; simp [not_used_toAll] at hy
    case proofHold => obtain ⟨y, -, _, -, -, rfl⟩ := h; simp at hy
    case endsShow => obtain ⟨y, -, _, -, _, -, -, rfl⟩ := h; simp [not_used_toAll] at hy
    case endsDec => obtain ⟨y, -, -, rfl⟩ := h; simp at hy
    case mulTake => obtain ⟨y, -, -, rfl⟩ := h; simp at hy
  | _ => simp [Basic.factKind, Basic.actKinds] at hk

theorem act_used_start {b : Local P A} (h : c.act .none au x b = some r) {s st run pub}
    (hs : (∃ t, st = .w t) ∨ st = .coms ∨ st = .rho) (hy : .used s st run pub ∈ r.facts) :
    b = .arith (.showPts s st) ∨ b = .arith (.toKings s st) :=
  act_used_plain h (by rcases hs with ⟨t, rfl⟩ | rfl | rfl <;> simp) hy
theorem step_used_start {a : Act P A} (h : c.step .none a σ = some σ') {s st run pub}
    (hs : (∃ t, st = .w t) ∨ st = .coms ∨ st = .rho) (hy : σ'.Had (.used s st run pub)) :
    σ.Had (.used s st run pub) ∨ ∃ pid, a = .loc pid (.arith (.showPts s st)) ∨ a = .loc pid (.arith (.toKings s st)) := by
  rcases step_had h hy with k | ⟨pid, b, x, r, rfl, -, hr, k⟩ | k
  · exact .inl k
  · exact .inr ⟨pid, (act_used_start hr hs k).imp (congrArg _) (congrArg _)⟩
  · exact (k.2 rfl).elim

theorem start_facts {s st} {b : Calc P A} (hb : b = .showPts s st ∨ b = .toKings s st) (h : c.actCalc .none au x b = some r) :
    ∃ y pub tl, c.live x s = some y ∧ c.gate .none x s st 1 = some pub ∧ r.facts = .used s st 1 pub :: tl ∧
      ∀ s' st' run pub', .used s' st' run pub' ∉ tl := by
  rcases hb with rfl | rfl
  · exact show_facts h
  · simp only [Ctx.actCalc, Ctx.actToKings, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨y, hy, pub, hg, -, rfl⟩ := h
    refine ⟨y, pub, _, hy, hg, rfl, fun s' st' run pub' e => ?_⟩
    split at e
    · simp at e
    · exact not_used_toAll e

namespace Moved
variable {μ : Move₃ K A P} {β : Type}
theorem running (pid : ℕ) : (μ.state σ).running pid = (σ.running pid).map μ.proc := by
  simp only [State.running, Move₃.state, List.getElem?_map]
  cases σ.procs[pid]? with
  | none => rfl
  | some x => by_cases h : x.up = true <;> simp [Option.filter, h, Move₃.proc]
theorem find (φ : Fact P A → Option β) (h1 : ∀ q s v, φ (.given q s v) = none) (h2 : ∀ s v, φ (.decoded s v) = none) :
    (μ.proc x).mem.findSome? φ = (μ.toMove₂.proc x).mem.findSome? φ := by
  simp only [Move₃.proc, Move₂.proc, List.findSome?_map]
  refine congrArg (List.findSome? · x.mem) (funext fun y => ?_)
  cases y <;> simp only [Function.comp, Move₃.fact, Move₂.fact, h1, h2]
theorem joinedAt : (μ.proc x).joinedAt = (μ.toMove₂.proc x).joinedAt :=
  funext fun _ => find _ (fun _ _ _ => rfl) fun _ _ => rfl
theorem filterMap (φ : Fact P A → Option β) (hφ : ∀ x y, φ (μ.fact x y) = φ y) : (μ.proc x).mem.filterMap φ = x.mem.filterMap φ := by
  simp only [Move₃.proc, List.filterMap_map]
  exact congrArg (List.filterMap · x.mem) (funext (hφ x))
theorem found_state (φ : Fact P A → Option β) (hφ : ∀ x y, φ (μ.fact x y) = φ y) :
    (μ.state σ).procs.flatMap (·.mem.filterMap φ) = σ.procs.flatMap (·.mem.filterMap φ) := by
  simp only [Move₃.state, List.flatMap_map]
  exact congrArg (List.flatMap · σ.procs) (funext fun x => filterMap φ hφ)
theorem found_start (φ : Fact P A → Option β) (hφ : ∀ x y, φ (μ.fact x y) = φ y)
    (h0 : ∀ y, (∀ s st run pub, y ≠ .used s st run pub) → φ y = none) {pid : ℕ} {r' : Res P A} {z : Fact P A} {tl tl'}
    (e : r.facts = z :: tl) (e' : r'.facts = z :: tl') (ht : ∀ s st run pub, .used s st run pub ∉ tl)
    (ht' : ∀ s st run pub, .used s st run pub ∉ tl') :
    ((μ.state σ).add pid (μ.proc x) r').procs.flatMap (·.mem.filterMap φ) =
      (σ.add pid x r).procs.flatMap (·.mem.filterMap φ) := by
  have nil : ∀ l : List (Fact P A), (∀ s st run pub, .used s st run pub ∉ l) → l.filterMap φ = [] := fun l hl =>
    List.filterMap_eq_nil_iff.2 fun y hy => h0 y fun s st run pub e => hl s st run pub (e ▸ hy)
  simp only [State.add, Move₃.state, List.flatMap_def, List.map_set, List.map_map, List.filterMap_append, e, e',
    List.filterMap_cons, nil _ ht, nil _ ht', filterMap φ hφ]
  congr 2
  exact List.map_congr_left fun x _ => filterMap φ hφ
end Moved
end Gyre.Async.Both
