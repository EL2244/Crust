import ExactSeeds.SlotRuns.Proof.StepReplyDefs
/-! Low, Band and Release on a view are those of the ideal engine. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Setup
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof (chalOf hintOf stepAt HasSent Has Reach Keeps)
open Protocol (MayPass Sent Shows)
variable {X : Setup} {μ : X.G.Streams} {m : X.Mem} {st st' st₁ st₁' : X.St} {L : BoxLog X.G} {T : X.Tb} {x : X.G.Log}
  {W : VaultLog X.G} {p : X.Pub} {pend : X.Pend} {u v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {i j : X.G.H} {n a g : ℕ}
  {k : Check} {c : Rg}

theorem reply_getD {α : Type} {l : List α} {a : ℕ} {z d : α} (h : l[a]? = some z) : l.getD a d = z := by
  simp [List.getD_eq_getElem?_getD, h]
theorem truth_lowOf (o : Order p pend) (f : Filled p.st) (h : p.Leads u) (s : Has p.st j u.req) (q : u.step X.t = .low a g) (b) :
    (X.vals μ m p.st).truth (u.seen a) u.one (.plain .long (.low b)) = lowOf p.st.values u.req u.view a g b := by
  have gr := Leads.grown h
  have l := (gr.holds_lt (z := .plain .long (.low b)) ⟨g, q⟩).1
  obtain ⟨w, _, _, _, _, _, e, -⟩ := ExactSeeds.Proof.low_shape (gr.step ▸ q)
  have top : Protocol.topsIn u.view a = (u.seen a).tops := by
    rw [← gr.tops (w := w) (by simp [e]) a, e]; rfl
  rw [truth_low _ _ (o.parts f h s l).1, lowOf, reply_getD (gr.name l), reply_getD (gr.gate (.inl q)), top, ← gr.chal a]
theorem truth_bandOf (h : X.Grown u) {D} (q : u.step X.t = .band a g D) (b) :
    (X.vals μ m st).truth (u.seen a) u.one (.plain .long (.band b)) =
      if b ∈ D then ((st.values.gate (u.req.gates.getD g default) b : ℤ) : Fq) else 0 := by
  rw [truth_band, h.doubt q, reply_getD (h.gate (.inr (.inl ⟨D, q⟩)))]
theorem truth_releaseOf (o : Order p pend) (f : Filled p.st) (h : p.Leads u) (s : Has p.st j u.req) (q : u.step X.t = .release a) (b) :
    (X.vals μ m p.st).truth (u.seen a) u.one (.plain .long (.release b)) = (modq (p.st.values.nonce (u.req.attempts.getD a default)) +
      scale (chalOf X.Γ X.H X.pk u.req u.view.head? a).2 (modq X.s.1)) b := by
  have gr := Leads.grown h
  have l := (gr.holds_lt (z := .plain .long (.release b)) q).1
  rw [truth_release _ _ (o.parts f h s l).1, reply_getD (gr.name l), ← gr.chal a]
end ExactSeeds.SlotRuns.Proof.Setup
