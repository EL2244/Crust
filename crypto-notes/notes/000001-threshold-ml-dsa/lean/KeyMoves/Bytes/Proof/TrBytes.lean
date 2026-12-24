import KeyMoves.Bytes.Proof.TrLogic

/-! # The translator forms and opens bytes under streams -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T} {α β : Type}
theorem Over.show (s : State (On T)) (l) : Over s (s.show l) := ⟨rfl, List.subset_append_left _ _⟩
theorem Over.both {s s' : State (On T)} (h : Over s s') (l) : Over (s.show l) (s'.show l) :=
  ⟨by rw [h.1]; rfl, List.append_subset.2 ⟨List.Subset.trans h.2 (List.subset_append_left _ _), List.subset_append_right _ _⟩⟩
namespace Case
variable {X : Case F} {C : Picks (On T)} {i : Bool} {b : Book F} {s s' : State (On T)} {e : Desk F} {σ : Term T}
theorem Open.shows (h : X.Open s σ) (o : Over s s') : X.Open s' σ := by
  cases σ
  case key => exact o.knows h
  case nonce => rw [o.1]; exact h
  case mac => exact h.imp o.knows (.imp_left fun c => by rw [o.1]; exact c)
  all_goals trivial
theorem knows_shown {D : Design (On T)} {k} (h : k ∈ s.logs.shown) : s.Knows D k := by cases k <;> simp [State.Knows, knows, h]
namespace Says
/-- After an act that opens keys under a known stream these keys are known. -/
theorem unwrap {w : Wrap (On T)} {g : Shown (On T) → Tr F β} {Q : β → Desk F → Prop} (sent : w ∈ s.logs.wraps) (kn : s.Knows X.G.D w.stream)
    (k : ∀ r e', e.book ≤ e'.book → X.Says C i b (s.show w.keys) e' (g r) Q) : X.Says C i b s e (Tr.act (.unwrap w) >>= g) Q := by
  rintro ⟨e₁, ⟨st, nm⟩, ks⟩ tr a o l n
  replace o : Over s st := o
  have v (k) : val X.t (KeyMoves.step X.G.D (X.G.picks C) k (.unwrap w) st) = some ([], st.show w.keys) := by
    have : w ∈ st.logs.wraps := by rw [o.1]; exact sent
    simp [KeyMoves.step, this, o.knows kn]
  have r : X.reply C i (Tr.act (.unwrap w)) (e₁, (st, nm), ks) = ((some ([], (st.show w.keys).logs), (st.show w.keys).veil), e₁, (st.show w.keys, nm), ks) := by
    rw [reply_act]
    cases i <;> simp [midT, KeyMoves.idealStep, v, Act.handed]
  rw [reply_bind, r] at n ⊢
  obtain ⟨tr', a', s₁, l', q⟩ := k _ e₁ l (e₁, (st.show w.keys, nm), ks) (st :: tr)
    ⟨⟨a.pub.le, a.pub.bare, fun σ h => (a.pub.open σ h).shows (.show _ _), a.pub.sec⟩, fun k h => .step (a.trace k h) (.of_val (v k))⟩ (o.both _) le_rfl n
  exact ⟨tr', a', (List.suffix_cons _ _).trans s₁, ⟨l'.le, (Over.show _ _).trans l'.shows, l'.named, l'.keys⟩, q⟩
variable (f : X.Fine b)
include f
/-- The bytes for keys under a stream, where `b₁` is the book before the act. -/
theorem bytes {b₁ : Book F} {w : Wrap (On T)} (le : b₁ ≤ b) (sent : w ∈ s.logs.wraps) (pads : ∀ j, b₁.Has (.pad w.stream j) → e.book.Has (.pad w.stream j))
    (late : ∀ j, b.Has (.pad w.stream j) → b₁.Has (.pad w.stream j)) (h : ∀ y ∈ w.keys.zipIdx, if b₁.Has (.pad w.stream y.2) then
      s.Knows X.G.D w.stream ∧ ∃ k, X.Key b k y.1 else b.Has (.cover w.stream y.2 y.1)) :
    X.Says C i b s e (Tr.bytes X.G w) fun a e' => a = (w.keys.zipIdx.map fun y => X.sent b₁ w.stream y.1 y.2) ∧
      ∀ y ∈ w.keys.zipIdx, b.Has (.cover w.stream y.2 y.1) → e'.book.Has (.cover w.stream y.2 y.1) := by
  refine Says.mapM (Q := fun (y : KeyMoves.Key (On T) × ℕ) b' => b.Has (.cover w.stream y.2 y.1) → b'.Has (.cover w.stream y.2 y.1)) (fun _ _ _ l h c => (h c).up l) fun e₁ l₁ y hy => ?_
  refine (note f).bind fun b₀ e₂ l₂ ⟨eb, nt⟩ => ?_
  have hy' := h y hy
  by_cases c : b₁.Has (.pad w.stream y.2)
  · rw [if_pos c] at hy'
    rw [if_pos (eb ▸ ((pads _ c).up l₁).up l₂)]
    obtain ⟨kn, k, hk⟩ := hy'
    have m : y.1 ∈ w.keys := List.fst_mem_of_mem_zipIdx hy
    refine unwrap sent kn fun _ e₃ _ => (bitsOf f hk (knows_shown (List.mem_append_right _ m))).bind fun a e₄ _ qa =>
      (get f (c.up le) trivial nofun).bind fun a' e₅ _ qa' => .pure fun _ _ => ⟨?_, fun h => ((f.shape _ h).2.1 (c.up le)).elim⟩
    rw [qa.1, qa'.1, Case.sent, if_pos c, hk.bits f]
  · rw [if_neg c] at hy'
    rw [if_neg fun d => c (late _ (d.up nt.le))]
    exact (get f hy' trivial nofun).mono fun a e' _ q => ⟨by rw [q.1, Case.sent, if_neg c], fun _ => q.2⟩
theorem uncover {k} {w : Wrap (On T)} (h : ∀ y ∈ w.keys.zipIdx, b.Has (.pad k y.2)) : X.Says C i b s e (Tr.uncover X.G k w) fun a e' => a.stream = k ∧
    List.Forall₂ (fun y x => X.Key b (.own (Bytes.bits y.1 ^^^ X.str (.pad k y.2))) x ∧ (Made x → e'.book.Has (.key x))) w.keys.zipIdx a.keys ∧
    ∀ y ∈ w.keys.zipIdx, e'.book.Has (.pad k y.2) := by
  refine (Says.mapM (j := fun y => Bytes.bits y.1 ^^^ X.str (.pad k y.2)) (Q := fun y b' => b'.Has (.pad k y.2)) (fun _ => .has _) fun e₁ _ y hy =>
    (get f (h y hy) trivial nofun).map fun a e' _ q => ⟨by rw [q.1], q.2⟩).bind fun l e₁ _ q => (note f).bind fun b₀ e₂ l₂ ⟨eb, nt⟩ => .pure fun e₃ l₃ => ?_
  refine ⟨rfl, ?_, fun y hy => ((q.2 y hy).up l₂).up l₃⟩
  rw [q.1, List.map_map, List.forall₂_map_right_iff, List.forall₂_same]
  intro y hy
  refine ⟨(nt.kept.mono (by simpa [q.1] using ⟨y.1, y.2, hy, rfl⟩)).key, fun m => ?_⟩
  simp only [Function.comp, Book.key] at m ⊢
  split at m
  · rename_i x e'
    unfold Book.find at e'
    split at e'
    · rename_i ex
      obtain ⟨r, hr, -⟩ := ex.choose_spec
      rw [Option.some.inj e'] at hr
      exact Book.Has.up (b := b₀) (by simp [Book.Has, Option.mem_def.1 hr]) (eb ▸ l₃)
    · cases e'
  · exact m.elim
end Says
end Case

end KeyMoves.Bytes
