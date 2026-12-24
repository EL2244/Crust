import Quantum.Proof.WalkChainRuleTie
import Quantum.Proof.WalkRunSums
import Quantum.Statement.HashChainRules
import Quantum.Proof.BaseServe
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # The game HashChain cut to a finite set of points, and the routines that a relay serves -/
noncomputable section
open Classical Finset
namespace Common.Walk.Linked
open Quantum Compressed
variable {Q G X Y W T α β : Type} {R : Q → Type} {RG : G → Type}

/-- An entry on the points of F, as an entry of the whole game. -/
def lift (F : Finset X) : F × Y ↪ X × Y :=
  ⟨fun a => (a.1.1, a.2), fun _ _ h => Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2⟩
@[simp] theorem lift_apply (F : Finset X) (a : F × Y) : lift F a = (a.1.1, a.2) := rfl
/-- The game at w, on the points of F alone. -/
def cutGame (Γ : HashChain.Game W X Y T) (w : W) (F : Finset X) : HashChain.Game Unit F Y T :=
  ⟨PMF.pure (), Γ.head, fun _ c => Γ.part w c.1, fun _ c => Γ.names w c.1, fun _ D c => Γ.wit w (D.map (lift F)) c.1⟩
theorem cut_ok [Fintype Y] [Nonempty Y] {Γ : HashChain.Game W X Y T} {z : HashChain.Sizes} (h : Γ.Ok z) (w : W) (F : Finset X) :
    (cutGame Γ w F).Ok z where
  spread := h.spread
  few _ c := h.few w c.1
  parts _ c := h.parts w c.1
  last _ D c hw := by
    obtain ⟨⟨y, hy⟩, hp⟩ := h.last w _ _ hw
    exact ⟨⟨y, (mem_map' (lift F) (a := (c, y))).1 hy⟩, hp⟩
  one _ D c hw a ha b hb hp e :=
    (lift F).injective (h.one w _ _ hw _ (mem_map_of_mem _ ha) _ (mem_map_of_mem _ hb) hp e)
  rest _ D c hw := by
    have := h.rest w _ _ hw
    rw [filter_map, card_map] at this
    exact this
  linked _ D c hw a ha hne := by
    obtain ⟨b, hb, h1, h2⟩ := h.linked w _ _ hw _ (mem_map_of_mem _ ha) fun e => hne (Subtype.ext e)
    obtain ⟨b', hb', rfl⟩ := mem_map.1 hb
    exact ⟨b', hb', fun e => h1 (congrArg Subtype.val e), h2⟩
  rare _ D c r h1 h2 h3 hp := by
    refine le_trans (MeasureTheory.OuterMeasure.mono _ ?_) (h.rare w (D.map (lift F)) c.1 r ?_ ?_ ?_ hp)
    · rintro y ⟨D', hD', hw⟩
      refine ⟨D'.map (lift F), ?_, hw⟩
      intro a ha
      obtain ⟨a', ha', rfl⟩ := mem_map.1 ha
      rcases (@mem_insert _ (_) _ _ _).1 (hD' ha') with e | e
      · exact mem_insert.2 (.inl (congrArg _ e))
      · exact mem_insert.2 (.inr (mem_map_of_mem _ e))
    · intro a ha b hb e
      obtain ⟨a', ha', rfl⟩ := mem_map.1 ha
      obtain ⟨b', hb', rfl⟩ := mem_map.1 hb
      exact congrArg _ (h1 a' ha' b' hb' (Subtype.ext e))
    · rintro ⟨a, ha, b, hb, hne, e⟩
      obtain ⟨a', ha', rfl⟩ := mem_map.1 ha
      obtain ⟨b', hb', rfl⟩ := mem_map.1 hb
      exact h2 ⟨a', ha', b', hb', fun e' => hne (congrArg Subtype.val e'), e⟩
    · exact fun y hy => h3 y ((mem_map' (lift F) (a := (c, y))).1 hy)
/-- A win on a part of the shown entries is a win of the cut game on the database. -/
theorem wins_cut [Fintype Y] [Nonempty Y] {Γ : HashChain.Game W X Y T} {z : HashChain.Sizes} (h : Γ.Ok z) (w : W) (F : Finset X)
    (D : DB F Y) (hp : Part Γ w (shown (Y := fun _ => Y) F (fun _ v => v) D)) : (cutGame Γ w F).Wins () (entries D) := by
  obtain ⟨D₀, h₀, hw⟩ := hp
  have sub : D₀ ⊆ (entries D).map (lift F) := fun a ha => by
    obtain ⟨c, v, hc, e⟩ := h₀ a ha
    refine mem_map.2 ⟨(c, v), mem_filter.2 ⟨mem_univ _, hc⟩, ?_⟩
    exact (congrArg (fun s : (_ : X) × Y => (s.1, s.2)) e).symm
  rcases wins_mono Γ w sub hw with ⟨a, ha, b, hb, hne, e⟩ | ⟨D', hD', x, hx⟩
  · obtain ⟨a', ha', rfl⟩ := mem_map.1 ha
    obtain ⟨b', hb', rfl⟩ := mem_map.1 hb
    exact .inl ⟨a', ha', b', hb', fun e' => hne (congrArg Subtype.val e'), e⟩
  · obtain ⟨D₁, h₁, rfl⟩ := subset_map_iff.1 hD'
    obtain ⟨⟨y, hy⟩, _⟩ := h.last w _ _ hx
    obtain ⟨a, _, e⟩ := mem_map.1 hy
    obtain rfl : a.1.1 = x := congrArg Prod.fst e
    exact .inr ⟨D₁, h₁, a.1, hx⟩
theorem chance_mono {C V B : Type} [Fintype C] [Fintype V] [Fintype B] {E E' : DB C V → Prop} (h : ∀ D, E D → E' D)
    (t : Run B C V) (ψ : B → ℂ) : t.chance ψ E ≤ t.chance ψ E' := by
  have all : ∀ Ψ Rc, t.win E Ψ Rc ≤ t.win E' Ψ Rc := by
    induction t with
    | stop =>
      intro Ψ Rc
      refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
      unfold ind
      by_cases e : E Rc
      · simp [e, h Rc e]
      · simp only [e, if_false]; split_ifs <;> norm_num
    | call j next ih => exact fun Ψ Rc => sum_le_sum fun v _ => ih v _ _
    | step r k m f next ih => exact fun Ψ Rc => sum_le_sum fun o _ => ih o _ _
  exact div_le_div_of_nonneg_right (all _ _) (Nat.cast_nonneg _)

/-! ## Routines with one marked call -/
theorem plain_fix {Z : Type} {V : Z → Type} {a : G → Bool} (v : (z : Z) → V z) {g : Prog (G ⊕ Z) (Two RG V) β} {i : ℕ}
    (u : Law.Plain (Sum.elim a fun _ => true) g i) {k : β → Prog G RG α} {n : ℕ} (hk : ∀ b, Law.Plain a (k b) n) :
    Law.Plain a ((fixSide v g).bind k) (i + n) := by
  induction g generalizing i with
  | ret b => exact (hk b).mono (Nat.le_add_left _ _)
  | draw p f ih => exact u.elim
  | ask y f ih =>
    rcases y with y | y
    · refine ⟨u.1, by have := u.2.1; omega, fun r => ?_⟩
      have := ih r (u.2.2 r)
      have e : i - 1 + n = i + n - 1 := by have := u.2.1; omega
      rwa [e] at this
    · exact (ih _ (u.2.2 _)).mono (by omega)
theorem plain_none {o : G → Bool} {g : Prog G RG β} {i : ℕ} (u : Law.Plain o g i) (u0 : Law.Calls (fun _ => true) g 0) :
    Law.Plain o g 0 := by
  cases g with
  | ret b => trivial
  | draw p f => exact u.elim
  | ask y f => exact absurd u0.1 (by simp)
/-- A routine with at most n calls that both marks hold makes at most n calls of the game, once it is served. -/
theorem plain_marked (H : Relay R RG) {o k : Q → Bool} {a : G → Bool}
    (hp : Law.Pointwise o (Sum.elim a fun _ => true) 1 H.answer)
    (h0 : ∀ x s, o x → ¬ k x → Law.Calls (fun _ => true) (H.answer x s) 0) (s : H.σ) (v : (z : H.Z) → H.V z)
    {f : Prog Q R β} {j n : ℕ} (u : Law.Plain o f j) (c : Law.Calls (fun x => o x && k x) f n) :
    Law.Plain a (fixSide v (Prod.fst <$> f.serve H.answer s)) n := by
  induction f generalizing j n with
  | ret b => trivial
  | draw p f ih => exact u.elim
  | ask x f ih =>
    obtain ⟨g, hg, e⟩ := hp x s u.1
    have eq : fixSide v (Prod.fst <$> (Prog.ask x f).serve H.answer s) =
        (fixSide v g).bind fun r => fixSide v (Prod.fst <$> (f r).serve H.answer s) := by
      rw [← fixSide_bind, Prog.serve, e]
      congr 1
      simp only [← bind_eq, bind_map_left, _root_.map_bind]
    rw [eq]
    have rest := fun r => ih r (u.2.2 r) (c.2 r)
    by_cases hk : k x
    · have h1 : 1 ≤ n := by simpa [u.1, hk] using c.1
      have := plain_fix v hg rest
      simp only [u.1, hk, Bool.and_self, Bool.toNat_true] at this
      exact this.mono (by omega)
    · have z := h0 x s u.1 hk
      rw [e, Law.calls_map] at z
      have := plain_fix v (plain_none hg z) rest
      exact this.mono (by omega)
/-- A relay that answers each call shows that a program has an output. -/
theorem nonempty_out [Nonempty Y] (H : Relay R fun _ : Probe X => Y) (p : Prog Q R α) : Nonempty α :=
  nonempty_of_host (fun _ (_ : Unit) => PMF.pure (Classical.arbitrary Y, ())) (H.run p) ()
end Common.Walk.Linked
