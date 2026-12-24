import KeyMoves.Bytes.Proof.LoadsKit

/-! # Bytes and symbols: the bare load and the reads of the signer in the real world -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
open Case hiding str bits value run Key Word Run Setup Stored Work Load Local Named own secret
variable {T : Sorts} {F : Frame T} (X : Case F) (C : Picks (On T)) (i : Bool)

theorem member_node {X : Case F} {C k u s s' tr p d' j a c U} (b : X.Base C k u s s' tr) {K} (sits : X.Sits s s' p K j) (e : (s'.place p).setups d' = some c)
    {v : Book F} (r : X.Setup v j a c) (hU : U ∈ (F.design.forest a.K a.kind a.L).family) (hj : j ∉ U) : X.Key v (a.node U) (c.node U) := by
  obtain ⟨-, acc⟩ := b.trace.setup_ok X.G.H_inj e sits.seat'
  obtain ⟨q, n, r', list, t⟩ := b.trace.took acc
  obtain ⟨I, hI⟩ := t.invite
  have fits := ((b.trace.fine t.was).sets (by have := t.step; omega) hI).fits
  rw [show r'.sets.1 = c.L from (congrArg Setup.L t.form).symm] at fits
  simp only [r.K, r.kind, r.L, Scene.com_forest] at fits
  exact r.node U (fits.2.2.2.2.2.1 U hU) hj
theorem step_bare (p R d) : X.StepOk C i (.bare p R d) := .untested rfl fun k u u₁ s s' tr b₀ ev st b le _ => ⟨fun _ _ => False, .of <| by
  simp only [Book.act, Tr.Capped, not_false_eq_true, if_true, step, KeyMoves.step, bare, KeyMoves.bare, val_bind, val_pure]
  refine Ends.bind (barePoint_sim b.rel ((st.kept.mono (by simp [Act.strings])).name.up le) ((st.kept.mono (by simp [Act.strings])).name.up le)) ?_
  rintro v o _ - n rfl
  exact .pure (load_same rfl b n rfl (b.rel.up n.fine n.le) rfl rfl)⟩
theorem step_vouch (p R d c) : X.StepOk C i (.vouch p R d c) := .untested rfl fun k u u₁ s s' tr b₀ ev st b le _ => ⟨fun _ _ => False, .of <| by
  simp only [Book.act, Tr.Capped, not_false_eq_true, if_true, step, KeyMoves.step, vouch, KeyMoves.vouch, val_bind, val_pure, val_guard]
  have hR : X.Name u₁.book R (b₀.name X.G R) := (st.kept.mono (by simp [Act.strings])).name.up le
  have hd : X.Name u₁.book d (b₀.name X.G d) := (st.kept.mono (by simp [Act.strings])).name.up le
  refine Ends.bind (member_sim b.rel) ?_
  rintro u₂ ⟨K, j, G⟩ ⟨K', _, G'⟩ - n₂ ⟨(rfl : K' = X.G.com K), ⟨⟩, -, -, -, g⟩
  refine Ends.bind (barePoint_sim (b.rel.up n₂.fine n₂.le) (hR.up n₂.le) (hd.up n₂.le)) ?_
  rintro u₃ o _ - n₃ rfl
  refine Ends.bind (Sim.guard (by simp only [Scene.com_f]; rfl)) fun u₄ _ _ _ n₄ _ => ?_
  have n := (n₂.trans n₃).trans n₄
  refine .given (name_gives (word_genesis (g.up n.le)) (Easy.of _ rfl)) fun u₅ n₅ q₅ => .given (name_gives (w' := .rest c.tail) (fun _ _ _ => rfl) (Easy.of _ rfl))
    fun u₆ n₆ q₆ => ?_
  have n' := (n.trans n₅).trans n₆
  refine .given (name_gives (word_bare (q₅.up n₆.le) (hR.up n'.le) (hd.up n'.le) q₆) (Easy.of _ rfl)) fun u₇ n₇ q₇ => ?_
  exact load_sign rfl b (n'.trans n₇) (word_claim q₇) rfl b.rel rfl rfl⟩
theorem step_piece (p d U) : X.StepOk C i (.piece p d U) := .untested rfl fun k u u₁ s s' tr b₀ ev st b le _ => ⟨fun _ _ => False, .of <| by
  simp only [Book.act, Tr.Capped, not_false_eq_true, if_true, step, KeyMoves.step, val_bind, val_pure, val_some?, val_read, Option.bind_some]
  refine Ends.bind (Sim.need ((b.rel.place p).works.rel _ _ ((st.kept.mono (by simp [Act.strings])).name.up le))) fun u₂ w w' _ n₂ r => ?_
  refine Ends.bind (seedAt_sim b.rel b.fine r.1) ?_
  rintro u₃ ⟨a, y⟩ ⟨c, _⟩ - n₃ ⟨K, j, sits, -, e, q, -, ey, hU, hj⟩
  have n := n₂.trans n₃
  refine .given (load_value ((member_node b sits e q (ey ▸ hU) hj).up n.le) (word_seed (r.1.up n.le) (r.2.1.up n.le)) rfl) fun u₄ n₄ _ => ?_
  exact .pure (load_same rfl b (n.trans n₄) (by rw [r.2.2]; rfl) (b.rel.up n₄.fine (n.trans n₄).le) rfl rfl)⟩
theorem step_stream (p d U x) : X.StepOk C i (.stream p d U x) := .untested rfl fun k u u₁ s s' tr b₀ ev st b le _ => ⟨fun _ _ => False, .of <| by
  simp only [Book.act, Tr.Capped, not_false_eq_true, if_true, step, KeyMoves.step, val_bind, val_pure, val_guard, val_read, Option.bind_some]
  have hd : X.Name u₁.book d (b₀.name X.G d) := (st.kept.mono (by simp [Act.strings])).name.up le
  have hx : X.Stays u₁.book (·.use X.G x) (b₀.use X.G x) := (st.kept.mono (by simp [Act.strings])).use.up le
  refine Ends.bind (seedAt_sim b.rel b.fine hd) ?_
  rintro u₃ ⟨a, y⟩ ⟨c, _⟩ - n₃ ⟨K, j, sits, -, e, q, -, ey, hU, hj⟩
  dsimp only at q
  refine Ends.bind (Sim.guard (by cases x <;> simp [Book.use, Readable, q.K, q.kind, q.L])) fun u₂ _ _ _ n₂ _ => ?_
  have n := n₃.trans n₂
  refine .given (load_value ((member_node b sits e q (ey ▸ hU) hj).up n.le) (word_seed (hd.up n.le) (hx.up n.le)) rfl) fun u₄ n₄ _ => ?_
  exact .pure (load_same rfl b (n.trans n₄) rfl (b.rel.up n₄.fine (n.trans n₄).le) rfl rfl)⟩
theorem step_link (p d l m) : X.StepOk C i (.link p d l m) := .untested rfl fun k u u₁ s s' tr b₀ ev st b le _ => ⟨fun _ _ => False, .of <| by
  simp only [Book.act, Tr.Capped, not_false_eq_true, if_true, step, KeyMoves.step, val_bind, val_pure, val_guard, val_read, Option.bind_some]
  have hd : X.Name u₁.book d (b₀.name X.G d) := (st.kept.mono (by simp [Act.strings])).name.up le
  refine Ends.bind (admitted_sim b.rel b.fine hd) ?_
  rintro u₃ ⟨a, j, y⟩ ⟨c, _, _⟩ - n₃ ⟨-, -, -, q, ⟨⟩, -⟩
  refine Ends.bind (Sim.guard (by rw [q.L])) fun u₂ _ _ _ n₂ g => ?_
  have n := n₃.trans n₂
  refine .given (load_value ((q.pair l g.1).up n.le) (word_link (use' := .other m) (hd.up n.le) fun _ _ _ => rfl) rfl) fun u₄ n₄ _ => ?_
  exact .pure (load_same rfl b (n.trans n₄) rfl (b.rel.up n₄.fine (n.trans n₄).le) rfl rfl)⟩

end KeyMoves.Bytes
