import SeedEngine.Keyed.Proof.Laid
import SeedEngine.Keyed.Proof.Top
/-! Theorem 1 with keys, pages and own lists that are not sent back. -/
noncomputable section
namespace SeedEngine.Keyed.Proof
open Common Finset Function Classical Setting
open Setting.Paging (layer layered)
variable {G : Setting} [G.Chosen] {X : G.Profile} {K : G.Keying} {S : Finset G.Sets} {α : Type} {fill : G.Fill} {Y : G.Paging}

/-! ## The layers on calls that name keys -/
section Single
variable {Q Q' σ β : Type} {R : Q → Type} {R' : Q' → Type}

/-- The host answers a call by no call, or by one call that meets T. -/
def Single (h : (c : Q) → σ → Prog Q' R' (R c × σ)) (T : (c : Q) → (c' : Q') → (R' c' → R c) → Prop) : Prop := ∀ c s,
  (∃ a, h c s = pure a) ∨ ∃ c', ∃ e : R' c' → R c × σ, h c s = e <$> call c' ∧ T c c' fun r => (e r).1

variable {h : (c : Q) → σ → Prog Q' R' (R c × σ)} {T : (c : Q) → (c' : Q') → (R' c' → R c) → Prop} (one : Single h T)
include one

theorem Single.calls {o : Q → Bool} {o' : Q' → Bool} (ho : ∀ c c' e, T c c' e → o' c' → o c) {A : Prog Q R α} {n : ℕ}
    (hn : A.Calls o n) (s : σ) : (Prod.fst <$> A.serve h s).Calls o' n := by
  refine .map ((Prog.Calls.serve (k := 1) (fun c s => ?_) hn s).mono (one_mul _).le)
  rcases one c s with ⟨a, e⟩ | ⟨c', e, e₁, t⟩
  · rw [e]; trivial
  · rw [e₁, one_mul]
    refine .map ((Prog.Calls.call c').mono ?_)
    have := ho _ _ _ t
    cases _ : o' c' <;> cases _ : o c <;> simp_all

theorem Single.few {f : (c : Q) → R c → Option β} {f' : (c : Q') → R' c → Option β}
    (hf : ∀ c c' e, T c c' e → ∀ r, f' c' r = f c (e r)) {m : ℕ} {A : Prog Q R α} {B : Finset β} (hA : Few f m A B) (s : σ) :
    Few f' m (Prod.fst <$> A.serve h s) B := by
  refine SeedEngine.Proof.Game.Layer.few_map _ ?_
  induction A generalizing B s with
  | ret a => exact hA
  | draw l k ih => exact fun b => ih b (hA b) s
  | ask c k ih =>
    show Few f' m (h c s >>= fun r => (k r.1).serve h r.2) B
    rcases one c s with ⟨a, e⟩ | ⟨c', e, e₁, t⟩
    · rw [e, pure_bind]; exact (ih a.1 (hA a.1) _).mono subset_union_left le_rfl
    · rw [e₁]; exact fun r => hf _ _ _ t r ▸ ih _ (hA (e r).1) _
end Single

omit [G.Chosen] in
theorem deskK_single : Single (deskK X K fill) fun c c' e => (∀ r, KCall.taken c' r = KCall.taken c (e r)) ∧
    (c' = c ∨ ∃ i n e e' y, c = .run (.reply i n e y) ∧ c' = .run (.reply i n e' y)) := fun c d => by
  rcases c with c | k | ⟨a, x⟩
  · cases c with
    | reply i n e y => exact .inr ⟨.run _, _, rfl, fun _ => rfl, .inr ⟨_, _, _, _, _, rfl, rfl⟩⟩
    | _ => exact .inr ⟨.run _, _, rfl, fun _ => rfl, .inl rfl⟩
  all_goals exact .inr ⟨_, _, rfl, fun _ => rfl, .inl rfl⟩

omit [G.Chosen] in
theorem desked_calls {o : G.Call → Bool} (ho : ∀ i n e e' y, o (.reply i n e y) = o (.reply i n e' y)) {B : K.Holder α} {n : ℕ}
    (h : B.Calls (KCall.mark o) n) : (desked X fill B).Calls (KCall.mark o) n :=
  deskK_single.calls (fun c c' _ t k => by
    rcases t.2 with rfl | ⟨i, n, e, e', y, rfl, rfl⟩
    exacts [k, (ho ..).trans k]) h _

omit [G.Chosen] in
theorem desked_keeps {B : K.Holder α} {N : Counts} (h : N.Keeps B) : N.Keeps (desked X fill B) :=
  ⟨desked_calls (fun _ _ _ _ _ => rfl) h.1, desked_calls (fun _ _ _ _ _ => rfl) h.2.1, desked_calls (fun _ _ _ _ _ => rfl) h.2.2.1,
    desked_calls (fun _ _ _ _ _ => rfl) h.2.2.2.1, deskK_single.few (fun _ _ _ t => t.1) h.2.2.2.2 _⟩

variable (K) in
/-- The layer for digests and pages, on the calls of an environment that names keys. -/
def layerK (τ : Y.Draws) : (c : KCall K ⊕ Y.Raw) → (G.Dg × G.K.Λ → Option G.Dg) →
    K.Holder (Two (KCall.Ans K) Y.Ans c × (G.Dg × G.K.Λ → Option G.Dg))
  | .inl c, s => (·, s) <$> call c
  | .inr r, s => (layer τ (.inr r) s).via fun c' => call (R := KCall.Ans K) (.run c')

/-- The environment behind this layer. -/
def layeredK (τ : Y.Draws) (A : K.Reader Y α) : K.Holder α := Prod.fst <$> A.serve (layerK K τ) fun _ => none

omit [G.Chosen] in
theorem layerK_single (τ : Y.Draws) : Single (layerK K τ) fun c c' e => (∀ r, KCall.taken c' r = Y.takes c (e r)) ∧
    (c = .inl c' ∨ c.isRight ∧ ∃ z, c' = .run (.hash z)) := fun c s => by
  rcases c with c | i | ⟨κ, p⟩
  · exact .inr ⟨_, _, rfl, fun _ => rfl, .inl rfl⟩
  · exact .inl ⟨_, rfl⟩
  · simp only [layerK, layer]
    split_ifs with h
    · exact .inr ⟨.run (.hash _), _, rfl, fun _ => rfl, .inr ⟨rfl, _, rfl⟩⟩
    · exact .inl ⟨_, rfl⟩

omit [G.Chosen] in
theorem layeredK_calls (τ : Y.Draws) {o : G.Call → Bool} (ho : ∀ z, o (.hash z) = false) {A : K.Reader Y α} {n : ℕ}
    (h : A.Calls (Y.mark (KCall.mark o)) n) : (layeredK τ A).Calls (KCall.mark o) n :=
  (layerK_single τ).calls (fun c c' _ t k => by
    rcases t.2 with rfl | ⟨-, z, rfl⟩
    exacts [k, absurd ((ho z).symm.trans k) nofun]) h _

omit [G.Chosen] in
theorem layeredK_keeps (τ : Y.Draws) {A : K.Reader Y α} {N : Counts} {p : ℕ} (h : N.Laid p A) :
    Counts.Keeps { N with hashes := N.hashes + p } (layeredK τ A) :=
  ⟨(layerK_single τ).calls (fun c c' _ t k => by
      rcases t.2 with rfl | ⟨r, -⟩
      exacts [Bool.or_eq_true_iff.2 (.inl k), Bool.or_eq_true_iff.2 (.inr r)]) (h.1.1.or h.2) _,
    layeredK_calls τ (fun _ => rfl) h.1.2.1, layeredK_calls τ (fun _ => rfl) h.1.2.2.1, layeredK_calls τ (fun _ => rfl) h.1.2.2.2.1,
    (layerK_single τ).few (fun _ _ _ t => t.1) h.1.2.2.2.2 _⟩

omit [G.Chosen] in
theorem layeredK_dress (τ : Y.Draws) (F : K.Fn) (g : K.Streams) (A : K.Reader Y α) :
    (layeredK τ A).via (dress S F g) = layered τ (A.via (dressPaged S F g)) := by
  rw [layeredK, layered, via_map, via_serve, serve_via]
  congr 2
  funext c s
  rcases c with c | i | ⟨κ, p⟩
  · simp only [layerK, dressPaged, via_map, via_call, serve_via, serve_call, layer, serve_still, via_self]
  · rfl
  · simp only [layerK, dressPaged, serve_call, layer]
    split_ifs <;> rfl

theorem paged_dress (F : K.Fn) (g : K.Streams) {A : K.Reader Y α} {N : Counts} {p : ℕ} (h : N.Laid p A) :
    N.Paged p (A.via (dressPaged S F g)) := by
  have calls {o : G.Call → Bool} {o' : G.Call ⊕ Y.Raw → Bool} (h₁ : ∀ c, o' (.inl c) = o c) (h₂ : ∀ r, o' (.inr r) = false)
      (h₃ : ∀ k, o (.fix k) = false) {n : ℕ} (hn : A.Calls (Y.mark (KCall.mark o)) n) : (A.via (dressPaged S F g)).Calls o' n := by
    refine calls_via_one (fun c => ?_) hn
    rcases c with c | r
    · refine calls_via_one (o := o) (fun c => h₁ c ▸ Prog.Calls.call (Sum.inl c)) ?_
      have := calls_dress (S := S) F g h₃ (fun _ => id) (Prog.Calls.call c)
      rwa [via_call] at this
    · exact .call_zero (h₂ r) _
  refine ⟨calls (fun c => by cases c <;> rfl) (fun _ => rfl) (fun _ => rfl) h.1.1,
    calls (fun c => by cases c <;> rfl) (fun _ => rfl) (fun _ => rfl) h.1.2.1,
    calls (fun c => by cases c <;> rfl) (fun _ => rfl) (fun _ => rfl) h.1.2.2.1,
    calls (fun c => by cases c <;> rfl) (fun _ => rfl) (fun _ => rfl) h.1.2.2.2.1, few_via (fun c => ?_) h.1.2.2.2.2,
    calls_via_one (fun c => ?_) h.2⟩
  · rcases c with (c | k | ⟨a, x⟩) | r
    · by_cases hc : IsFix c
      · obtain ⟨t, rfl⟩ := hc; exact .inl ⟨_, rfl⟩
      · exact .inr ⟨.inl c, id, by simp only [dressPaged, dress_step F g hc, via_call, id_map], fun _ => rfl⟩
    · exact .inr ⟨.inl (.fix _), id, rfl, fun _ => rfl⟩
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨.inr r, id, rfl, fun _ => rfl⟩
  · rcases c with c | r
    · exact (Prog.Calls.via (o := fun _ => false) (k := 0) (m := 0) (fun c => .call_zero rfl _) (.none _ _)).mono zero_le
    · exact .call_one _

/-! ## The claims -/

theorem realizesLaid : RealizesLaid := by
  intro G _ ok X M hX k link hk hk' hl K δ apart hK F S hS T hT fill Y δ' near A N m p hN hm
  let N' : Counts := { N with hashes := N.hashes + p }
  let B (τ : Y.Draws) : K.Holder Prop := desked X fill (layeredK τ A)
  have a : statDist (laid X S F fill (hiddenKeys S) A) ((unif Y.Draws).bind fun τ => unkeyed X S F (B τ)) ≤ G.pageCost N p δ' := by
    simp only [unkeyed]
    rw [laid_all, PMF.bind_comm]
    refine statDist_bind_right _ fun g _ => ?_
    simp only [B, paged_tabled, plain_tabled, layeredK_dress]
    exact (SeedEngine.pagedStep G _ _ _ ⟨tabled_hash _, tabled_calls _⟩ Y δ' near _ _ N p (paged_dress F g hN)).1
  have b : statDist ((unif Y.Draws).bind fun τ => unkeyed X S F (B τ)) ((unif Y.Draws).bind fun τ => streamed S F (ideal X M) (B τ)) ≤
      bound X N' k link + G.readCost N' m δ apart :=
    statDist_bind_right _ fun τ _ => drawn_near (shaped_of_ok hX) hK F hS
      (fun C hC => SeedEngine.realizes G ok X M hX k link hk hk' hl Prop C N' hC) (desked_keeps (layeredK_keeps τ hN))
      (desked_calls (fun _ _ _ _ _ => rfl) (layeredK_calls τ (fun _ => rfl) hm))
  have c : statDist (idealLaid X S F fill M A) ((unif Y.Draws).bind fun τ => streamed S F (ideal X M) (B τ)) ≤ G.pageCost N p δ' := by
    simp only [streamed]
    rw [idealLaid, PMF.bind_comm]
    refine statDist_bind_right _ fun g _ => ?_
    have e (τ : Y.Draws) : (ideal X M).law ((B τ).via (dress S F g)) =
        (direct (filledStart X M) (jointFilled X M fill)).law (layered τ (A.via (dressPaged S F g))) := by
      rw [((SeedEngine.sameCode G X M _ _).2.2 fill).2, idealFilled, ← Env.law_serve, ← layeredK_dress, ← desked_dress]
    simp only [e]
    exact (SeedEngine.pagedStep G _ _ _ ((SeedEngine.sparingCode G X M).2.2 fill).2 Y δ' near _ _ N p (paged_dress F g hN)).1
  rw [statDist_comm] at c
  have d := (abs_apply_sub_le _ _ True).trans
    ((statDist_triangle _ _ _).trans (add_le_add a ((statDist_triangle _ _ _).trans (add_le_add b c))))
  refine (abs_sub_le _ (laid X S F fill (hiddenKeys S) A True).toReal _).trans ?_
  rw [laid_terms F hT]
  linarith

end SeedEngine.Keyed.Proof
