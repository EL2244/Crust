import Lanes.WideC
/-! Body and result of a callee. -/
open MlDsa MlDsa.Processor
namespace Small.Wide
open Lang Ir
variable {C : Cfg} {G : Globe} {V : Proc → Option (Fn × (Dyn → K Unit))} {L : List Proc}

theorem both_cases {w low y body res n z} (h : both C w low y body res n = some z) :
    wideGet y body res n = some z ∨ widePut y body res n = some z ∨ plain C low y res n = some z := by
  simp only [both, Option.or_eq_some_iff] at h
  rcases h with h | h
  · split at h
    · exact (Option.or_eq_some_iff.1 h).imp id fun k => .inl k.2
    · cases h
  · exact .inr (.inr h.2)

variable {y : Ctx} {d : Dyn} {bl : List Blk} {ρ : Places} {m : Lang.St} {s : Ir.St} {n dep : Nat} {b r : Code} {o : Opd} {f : Flow}
  {body : Stmt} {res : Expr}
theorem both_does (hG : G.Ok) (hb : ClaimW G V L body) {w w'} (h : both G.C w (lowW G.C V body w') y body res n = some (b, r, o, f))
    (hk : Knows G V L body) (kt : ∀ T ∈ res.tables, G.tab T) (ht : y.top = false) (hf : Fit G dep (d.fp + y.frame) b)
    (hr : Rel G y n d bl ρ m s) (hs : scalars body = true → Scratch y d bl s) : Does G y n dep d bl ρ b r o (f d) body res m s := by
  rcases both_cases h with h | h | h
  · exact load_does h hr
  · exact store_does hG h hr
  intro t e hB
  simp only [plain, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
  obtain ⟨_, f1, h1, _, _, n1, f2, h2, rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨u2, z, s2, e2, nl, k⟩ := hb _ y n _ f1 h1 hk dep d bl ρ m s t e hf hr hs hB
  rcases e with _ | m'
  · have := k.2.1; rw [ht] at this; cases this
  obtain ⟨rfl, k2, k3, k4⟩ := k
  refine ⟨m', rfl, fun v ev => ?_⟩
  obtain ⟨-, -, x3, u3, s3, e3, q3, v3, w3⟩ := lowE_sound (enter := run G.E dep) (frame := y.frame) k2.dyn.1 res h2 (Nat.le_refl _)
    (k2.view hG) (only_true _) (fun T hT => k2.dyn.1 ▸ k2.mem.tab hG (kt T hT)) ev
  exact ⟨x3, u2, s2, _, s3, e2, e3, by simpa using v3, k2.mem.same q3, k3.trans (.of_same q3 (Nat.le_refl _)),
    by rw [noLeak_append, nl, noLeak_leaks, List.append_nil], fun κ => (k4 _).trans (Words.run_turns w3 _)⟩

end Small.Wide
