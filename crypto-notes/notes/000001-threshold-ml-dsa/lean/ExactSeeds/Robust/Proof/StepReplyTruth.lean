import ExactSeeds.Robust.Proof.StepReplyDefs
/-! Low, Band and Release on a view are those of the ideal engine. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup.Taking
open Classical Finset Function Common Engine Relation
variable {X : Setup} {μ : X.G.Streams} {m : X.Mem} {st st' st₁ st₁' : X.St} {s : X.Party} {L : X.BoxLog} {T T' : X.Tb} {x : X.G.Log}
  {W : VaultLog X.G} {p : X.Pub} {pend : X.Pend} {u v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {i j : X.G.H} {n a g : ℕ}
  {k : Check} {r : Request X.Γ} {au : Bool}

theorem reply_getD {α : Type} {l : List α} {a : ℕ} {z d : α} (h : l[a]? = some z) : l.getD a d = z := by
  simp [List.getD_eq_getElem?_getD, h]
theorem count_eq (key : u.key = .inl r) : u.count = r.attempts.length := by simp only [Sight.count, key, Sum.elim_inl]
theorem au_false (key : u.key = .inl r) : u.au = false :=
  Bool.eq_false_iff.2 fun k => by obtain ⟨_, k⟩ := au_iff.1 k; rw [key] at k; cases k
/-- The parts that the view names are those of the values. -/
def Parts (st : X.St) (u : X.G.Sight) : Prop := ∀ a < u.count, st.values.parts (u.seen a).name = ((u.seen a).kept, (u.seen a).fresh)
theorem parts_after (o : Order p pend) (f : Filled p.st) (h : p.Leads u) (c : Entered p.st j u) (e : X.After u v) : Parts p.st v := by
  intro a l
  obtain ⟨e₁, e₂, e₃, -⟩ := after_names e a
  rw [e₁, e₂, e₃]
  exact (o.parts f h c ((after_key e).2.2.2.2.2 ▸ l)).1
theorem truth_lowOf (gr : X.Grown u) (key : u.key = .inl r) (c : Parts st u) (q : u.step X.t = .low a g) (b) :
    (X.vals μ m st).truth u a (.plain .long (.low b)) = lowOf st.values r u.view a g b := by
  have l := (gr.holds_lt (z := .plain .long (.low b)) ⟨g, q⟩).1
  obtain ⟨w, _, _, _, _, _, e, -⟩ := shape_of ((gr.step key).symm.trans q) rfl
  have top : Protocol.topsIn u.view a = (u.seen a).tops := by
    rw [← gr.tops (au_false key) (w := w) (by simp [e]) a, e]; rfl
  rw [Vals.truth, truth_low _ _ (c a l), lowOf, Request.name, reply_getD (gr.name key (count_eq key ▸ l)),
    reply_getD (gr.gate key (.inl q)), top, ← gr.chal key a]
theorem truth_bandOf (h : X.Grown u) (key : u.key = .inl r) {D} (q : u.step X.t = .band a g D) (b) :
    (X.vals μ m st).truth u a (.plain .long (.band b)) =
      if b ∈ D then ((st.values.gate (r.gates.getD g default) b : ℤ) : Fq) else 0 := by
  rw [Vals.truth, truth_band, h.doubt q, reply_getD (h.gate key (.inr (.inl ⟨D, q⟩)))]
theorem truth_releaseOf (gr : X.Grown u) (key : u.key = .inl r) (c : Parts st u) (q : u.step X.t = .release a) (b) :
    (X.vals μ m st).truth u a (.plain .long (.release b)) =
      (modq (st.values.nonce (r.name a)) + scale (chalOf X.H X.pk r u.view.head? a).2 (modq X.s.1)) b := by
  have l := (gr.holds_lt (z := .plain .long (.release b)) q).1
  rw [Vals.truth, truth_release _ _ (c a l), Request.name, reply_getD (gr.name key (count_eq key ▸ l)), ← gr.chal key a]
end ExactSeeds.Robust.Proof.Setup.Taking
