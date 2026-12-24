import KeyMoves.Bytes.Proof.KeysSlots
import KeyMoves.Bytes.Proof.TrBytes
import KeyMoves.Bytes.Proof.RepairFacts

/-! # Requests, keys of tags on answers, and salts under streams -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T} {X : Case F} {C : Picks (On T)} {i : Bool} {S : Term T → Prop} {u : Store F} {b c : Book F} {s' : State (On T)} {e : Desk F}
  {tr : List (State (On T))} {k : ℕ → T.V} {p d : ℕ} {q q' : Request (On T)} {ct : Ct (On T)} {σ : Term T}
theorem ite_bind_in {α β : Type} (P : Prop) [Decidable P] (o : Option α) (f : α → Option β) :
    (if P then o.bind f else none) = o.bind fun y => if P then f y else none := by split <;> cases o <;> rfl
theorem plainOf_mem {ws : List (Wrap (On T))} {w} (m : w ∈ ws) (one : ∀ w' ∈ ws, w'.stream = w.stream → w' = w) (j : ℕ) : plainOf ws w.stream j = w.keys[j]? := by
  unfold plainOf
  rcases e : ws.find? (·.stream = w.stream) with _ | w'
  · exact absurd (List.find?_eq_none.1 e w m) (by simp)
  · rw [e, one w' (List.mem_of_find?_eq_some e) (by simpa using List.find?_some e)]; rfl
namespace Case
theorem request_parts (h : X.Stays b (·.request X.G q) q') (f : X.Fine b) : q'.K = X.G.com q.K ∧ q'.asker = q.asker ∧ X.Stays b (·.ct X.G q.ct) q'.ct ∧
    ∀ d n, X.Name b d n → (d ∈ q.names ↔ n ∈ q'.names) := by
  refine ⟨h b le_rfl f ▸ rfl, h b le_rfl f ▸ rfl, fun c l g => congrArg Request.ct (h c l g), fun d n a => ?_⟩
  rw [← h b le_rfl f, ← a b le_rfl f]
  exact (List.mem_map_of_injective f.name_inj).symm
theorem got_near (f : X.Fit b) (le : c ≤ b) (h : c.Has σ) : c.got σ = some (X.raw σ) := by
  obtain ⟨r, a⟩ := Option.isSome_iff_exists.1 h
  rw [a, f.got σ r (le.1 σ r a)]
/-- The key of the tag on an answer, as the translator names it. -/
def tagKey (X : Case F) (x : KeyMoves.Key (On T)) : KeyMoves.Key (On T) := if X.G.IsSlot x then x else .own (X.secret x)
theorem says_macKey {b₁ : Book F} (f : X.Fine b) (le : b₁ ≤ b) (f₁ : X.Fine b₁) (h : X.Stays b₁ (·.ct X.G ⟨0, .own d⟩) ct) (hp : p < F.n)
    (seen : ∀ σ, b₁.Has σ → Prompt σ → e.book.Has σ) : X.Says C i b s' e (Tr.macKey X.G (ct.open p)) fun a _ => a = X.tagKey (ct.open p) := by
  refine Says.macKey f (or_iff_not_imp_left.2 fun no c l l' => ?_)
  rcases ct_forms h f₁ with rfl | ⟨r, K, j, n, rfl, a, -⟩
  · simp only [Ct.open, if_neg hp.ne', Book.base, secret, dif_pos hp, junk, Option.map_some]
  · have g := got_near f.toFit l' ((seen _ a trivial).up l)
    unfold Ct.open at no ⊢
    split
    · next c => rw [if_pos c] at no; simp only [Book.base, secret, if_neg no, g, Option.map_some]
    · simp only [Book.base, secret, dif_pos hp, g, Option.map_some]; rfl
theorem under_answer (f : X.Fine b) (h : X.Stays b (·.ct X.G ⟨0, .own d⟩) q'.ct) (hp : p < F.n) (g : (q'.ct.secret, Bytes.bits (X.tagKey (q'.ct.open p))) ∈ X.guess)
    (t a) : X.Under b (.own (X.secret (q'.ct.open p))) (.answer q' t a) (X.tagKey (q'.ct.open p)) := by
  have aim : X.G.aim (X.G.H (.answer q' t a)) = some (if X.G.IsSlot q'.ct.secret then q'.ct.secret else .common) := by simp only [Scene.aim, Scene.word_H]
  unfold tagKey at g ⊢
  split
  · next yes =>
    have : q'.ct.open p = q'.ct.secret := by unfold Ct.open at yes ⊢; split; exacts [rfl, by rw [if_neg ‹_›] at yes; exact yes.elim]
    exact under_base (stays_open h f hp) (by rw [aim, this, if_pos (this ▸ yes)])
  · next no =>
    rw [if_neg no] at g
    by_cases c : X.G.IsSlot q'.ct.secret
    exacts [under_guess (by rw [aim, if_pos c]) c g, under_common (by rw [aim, if_neg c])]
theorem ct_ok {s} (h : X.Base C k u s s' tr) (a : X.Stays u.book (·.ct X.G ⟨0, .own d⟩) ct) (r K j n) (e : ct.secret = .kept r K j n) : K.Ok X.G.D ∧ (K.line j).isSome :=
  let ⟨_, a, _, c⟩ := h.sound _ (has_cap a h.fine e).1 _ _ _ _ e; ⟨a, c⟩
/-- One key that was sent under a stream is read again. -/
theorem stays_wrap_one {x y} (h : b.Has (.cover x 0 y)) : X.Stays b (·.wrap X.G ⟨.own 0, [.own (X.str (.cover x 0 y))]⟩) ⟨x, [y]⟩ := fun c l f => by
  have find := f.find_of (h.up l) rfl
  have ex : ∃ w', c.Covers X.G ⟨.own 0, [.own (X.str (.cover x 0 y))]⟩ w' := ⟨⟨x, [y]⟩, rfl, nofun, rfl, fun j a a' m m' => by
    rcases j with _ | j <;> simp at m m'
    exact ⟨_, m.symm, m' ▸ find⟩⟩
  simp only [Book.wrap, dif_pos ex]
  obtain ⟨-, -, len, a⟩ := ex.choose_spec
  generalize ex.choose = w at len a
  obtain ⟨x', _ | ⟨y', _ | _⟩⟩ := w <;> simp at len
  obtain ⟨_, m, m'⟩ := a 0 _ y' rfl rfl
  cases m; cases find.symm.trans m'; rfl
theorem wrap_cases (w : Wrap (On T)) : b.wrap X.G w = ⟨junk w.stream, w.keys⟩ ∨ b.Covers X.G w (b.wrap X.G w) := by
  unfold Book.wrap; split
  exacts [.inr ‹∃ w', b.Covers X.G w w'›.choose_spec, .inl rfl]
/-- The stream of an answer toward the line of an honest place is hidden. -/
theorem pad_hidden (h : Trace X.G.D C k (s' :: tr)) (hp : p < F.n) {K j m r y n a} (o : X.G.host K j = some r) :
    ¬ X.Sound s' tr (.pad (.prf (.kept p K j m) (X.G.H (.saltPad y p n a))) d) := by
  obtain ⟨line, lt⟩ := X.G.host_iff.1 o
  rintro (kn | ⟨_, _, _, _, _, _, _, e, -⟩ | ⟨_, _, _, _, _, e, le⟩)
  · rcases h.known_form X.G.H_inj kn with e | e | e | e | e | ⟨q, m, r', -, -, -, e⟩ | e
    · exact h.kept_hidden X.G.H_inj (by simpa using hp) (mem_sdiff.2 ⟨Com.mem_all_of_line line, by simp [Com.bad, line, lt]⟩) e
    all_goals simp [KeyMoves.saltOf, X.G.H_inj.eq_iff] at e
  · simp [X.G.H_inj.eq_iff] at e
  · simp only [KeyMoves.Key.prf.injEq, X.G.H_inj.eq_iff, KeyMoves.Word.saltPad.injEq] at e
    exact absurd hp (not_lt.2 (e.2.2.1 ▸ le))
end Case

end KeyMoves.Bytes
