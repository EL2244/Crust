import Gyre.Adaptive.Proof.Noted
import Gyre.Adaptive.Proof.StepCalls
import Gyre.Adaptive.Proof.Theta
/-! # A win of the real game carries to the middle game -/
noncomputable section
namespace Gyre.Adaptive
open Common Gyre.Circuit Gyre.Engine Classical Finset Polynomial
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {g N : ℕ} {π : Record p} {Λ l : List (Fall p)} {ω₀ ω₁ : Coins p}
  {sh : PadIn p → Fq} {s s' t s₁ : State p} {z : Side p}

/-- The last state of a run that is counted. -/
def Ends (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (g N : ℕ) (π : Record p) (Λ : List (Fall p)) (ω : Coins p) (y : Noted p Unit) : Prop :=
  ¬ Lucky Γ H E ω y.1.1.1 ∧ record Γ H E g y.1.1.1 = π ∧ y.2 = Λ ∧ (y.1.1.1.born[g]?).isSome ∧ (y.1.1.1.first.map (·.2.2)).sum ≤ N
/-- After the falls `l`, the state `t` can still end in such a run. -/
def Ahead (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (g N : ℕ) (π : Record p) (Λ : List (Fall p)) (ω : Coins p) (l : List (Fall p))
    (t : State p) : Prop := Reached Γ H E ω (fell Λ) t ∧ (Λ.map (·.1)).Nodup ∧ ∃ r s₁, Λ = l ++ r ∧ Final Γ H E g N (fell Λ) π ω t s₁ ∧
  ∀ l' x r', l' ++ x :: r' = r → ∃ t', At Γ H E g ω (fell Λ) (l ++ l') x t' s₁ ∧ Extends t t'
theorem Run.ahead (G : Γ.Good) (hp : Bound (fell Λ)) {y y' : Noted p Unit} (R : Run Γ H E g ω₁ sh y)
    (h : Relation.ReflTransGen (NextN Γ H E g) y y') (e : Ends Γ H E g N π Λ ω₁ y') : Ahead Γ H E g N π Λ ω₁ y.2 y.1.1.1 := by
  obtain ⟨R', r, a, b, c⟩ := R.later h
  obtain ⟨e1, e2, rfl, e4, e5⟩ := e
  have re : Reached Γ H E ω₁ (fell y'.2) y.1.1.1 := Later.mono (a ▸ fell_mono _ _) R.reached
  exact ⟨re, R'.nodup, r, _, a, ⟨b, b.extends, e1, R'.reached.basic hp (skel_of_natural natural G), e2, e4, e5,
    hopefulFormed p Γ G H E g N _ π ω₁ _ hp ⟨re, _, b, e1, e2, e4, e5⟩⟩, c⟩
theorem Ahead.hopeful (h : Ahead Γ H E g N π Λ ω₁ l t) : Hopeful Γ H E g N (fell Λ) π ω₁ t :=
  let ⟨a, _, _, s₁, _, Z, _⟩ := h; ⟨a, s₁, Z.later, Z.luck, Z.record, Z.born, Z.count⟩
theorem solves_cut (aim F) (ω : Coins p) : Solves Γ H E g aim F ω s = Solves Γ H E g (cut g s aim) F ω (blank s) := by
  funext U
  refine propext (and_congr_right fun _ => forall₄_congr fun i sid V v => imp_congr_right fun _ => imp_congr_right fun _ =>
    imp_congr_right fun sp => imp_congr_right fun _ => Eq.congr_right ?_)
  exact if_ctx_congr Iff.rfl (fun hf => (if_pos ⟨sp, hf⟩).symm) fun _ => rfl
variable (G : Γ.Good) (hp : Bound (fell Λ)) {k : KeyDraw} {δ : Fin N → G.Draw}
  (L : Linked G H E (fell Λ) π ω₁ (innerAt Γ H E g ω₀ Λ).coins k δ)
include hp L
/-- The targets of the reduction are the real values. -/
theorem cut_target {ω} (A : Ahead Γ H E g N π Λ ω₁ l s) (B : Beside (Γ := Γ) H E g ω₁ ω s s' z) :
    cut g s (target k.2.2 (image (E k.2.2) k.key) z.1.1) = cut g s (values Γ H E ω₁) := by
  funext sid V
  refine if_ctx_congr Iff.rfl (fun ⟨sp, k₀, hf⟩ => ?_) fun _ => rfl
  obtain ⟨re, -, r, s₁, -, Z, -⟩ := id A
  have b := re.basic hp (skel_of_natural natural G)
  obtain ⟨hl, -, j, v, x, hx, hV, hk, -⟩ := b.first.2 _ _ _ hf
  rcases (spent_iff.1 sp).2 with ⟨h1, h2⟩ | sg
  · obtain ⟨M, hM, e⟩ := Z.key_sid
    obtain ⟨task, M'⟩ := sid
    cases h1
    cases hM.symm.trans (Z.ext.born_get h2)
    obtain ⟨x₁, hx₁, gr⟩ := Z.ext.member hx
    have := key_zero G hp Z L (e ▸ hx₁) (hV.trans gr.2.2.2.1) (e ▸ hl) (e ▸ hk)
    rw [e] at this
    exact this
  · obtain ⟨name, w, c, h1, h2⟩ := id sg
    obtain ⟨task, M⟩ := sid
    cases h1
    obtain ⟨V₀, k₁, a1, a2, a3⟩ := cached G hp b A.hopeful.not_lucky hx hV hf hk
    exact B.lookup G ⟨_, (B.cache _).2 ⟨_, V₀, k₁, _, sg, a1, a2, a3, rfl⟩⟩
/-- The history that a fall shows is the same on both sides. -/
theorem history_same {x : Fall p} (A : Ahead Γ H E g N π Λ ω₁ (l ++ [x]) s) :
    history ω₁ s x.1 = history (innerAt Γ H E g ω₀ (l ++ [x])).coins (Engine.mirror Γ H E (innerAt Γ H E g ω₀ (l ++ [x])).coins s) x.1 := by
  obtain ⟨re, nd, r, s₁, rfl, Z, a⟩ := id A
  have b := re.basic hp (skel_of_natural natural G)
  have hj : x.1 ∈ fell (l ++ [x]) := by rw [fell_snoc]; exact mem_insert_self _ _
  have pts := fun m q => points_same G hp nd Z L a m q hj
  unfold history
  congr 1
  · refine List.flatMap_congr fun y hy => ?_
    congr 1
    · split
      · rename_i e
        rw [coins_same G hp nd Z L a (List.mem_zipIdx_iff_getElem?.1 hy) (.inl (e ▸ hj))]
      · rfl
    · cases y.1.own
      · rfl
      · refine congrArg List.ofFn (funext fun q => ?_)
        unfold trim; split
        exacts [rfl, pts _ _]
  · simp only [Engine.mirror, List.flatMap_map]
    refine List.flatMap_congr fun y hy => ?_
    split
    · rename_i e
      obtain ⟨j, name, v⟩ := y
      cases e
      rw [(b.keyPoly_spec natural G hp A.hopeful.not_lucky hy ω₁).2.2 rfl]
      exact congrArg List.ofFn (funext fun i => keyPoly_padded natural G pts name i)
    · rfl
/-- The relation between the two runs. -/
def Rel (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (g : ℕ) (ω₀ ω₁ : Coins p) (sh : PadIn p → Fq) (y : Noted p Unit)
    (y' : Noted p (Side p)) : Prop := Run Γ H E g ω₁ sh y ∧ y'.1.1.2 = innerAt Γ H E g ω₀ y.2 ∧ y'.2 = y.2 ∧
  Beside (Γ := Γ) H E g ω₁ (innerAt Γ H E g ω₀ y.2).coins y.1.1.1 y'.1.1.1 y'.1.2
theorem step_twin (hS : StepOld) (mv : Move p) (y : Noted p Unit) (y' : Noted p (Side p))
    (good : ∃ b, Relation.ReflTransGen (NextN Γ H E g) y b ∧ Ends Γ H E g N π Λ ω₁ b)
    (rel : Rel Γ H E g ω₀ ω₁ (fun x => last Γ H E (fell Λ) π ω₁ (innerAt Γ H E g ω₀ Λ).coins x + (innerAt Γ H E g ω₀ Λ).extra x) y y') :
    Twin (fun a a' => (∃ b, Relation.ReflTransGen (NextN Γ H E g) a.2 b ∧ Ends Γ H E g N π Λ ω₁ b) → a.1 = a'.1 ∧
      Rel Γ H E g ω₀ ω₁ (fun x => last Γ H E (fell Λ) π ω₁ (innerAt Γ H E g ω₀ Λ).coins x + (innerAt Γ H E g ω₀ Λ).extra x) a.2 a'.2)
      (hostN Γ H E g mv y)
      (noting g (fun _ z => target k.2.2 (image (E k.2.2) k.key) z.1.1) (hostMiddle G H E g k δ) mv y') := by
  set sh := fun x => last Γ H E (fell Λ) π ω₁ (innerAt Γ H E g ω₀ Λ).coins x + (innerAt Γ H E g ω₀ Λ).extra x
  obtain ⟨⟨⟨s, u⟩, ⟨⟩⟩, l⟩ := y
  obtain ⟨⟨⟨s', u'⟩, z⟩, l'⟩ := y'
  obtain ⟨R, e1, e2, B⟩ := rel
  have e0 := R.inner
  obtain ⟨b, hb, en⟩ := good
  have A := R.ahead G hp hb en
  dsimp only at e0 e1 e2 B A
  subst e0 e1 e2
  have nx : Leaves (fun a => NextN Γ H E g (((s, ⟨fell l', ω₁, sh⟩), ()), l') a.2) (hostN Γ H E g mv (((s, ⟨fell l', ω₁, sh⟩), ()), l')) :=
    leaves_mono (fun a h => ⟨mv, a.1, h⟩) (leaves_self _)
  by_cases hm : ∃ j, mv = .fall j
  · obtain ⟨j, rfl⟩ := hm
    refine Twin.with_leaves (P := fun a a' => Ahead Γ H E g N π Λ ω₁ a.2.2 a.2.1.1.1 → a.1 = a'.1 ∧
      a'.2.1.1.2 = innerAt Γ H E g ω₀ a.2.2 ∧ a'.2.2 = a.2.2 ∧
      Beside (Γ := Γ) H E g ω₁ (innerAt Γ H E g ω₀ a.2.2).coins a.2.1.1.1 a'.2.1.1.1 a'.2.1.2) ?_ nx
      fun a a' hn h ⟨b, hb, en⟩ => let R' := (R.next hn).1; let q := h (R'.ahead G hp hb en); ⟨q.1, R', q.2⟩
    have es : s' = Engine.mirror Γ H E (innerAt Γ H E g ω₀ l').coins s := B.state
    have ct := cut_target G hp L A B
    simp only [hostN, noting, host, hostMiddle, answer, note, innerAt_fallen]
    split
    swap
    · exact .ret fun _ => ⟨rfl, by simp, rfl, by simpa using B⟩
    have ec : cut g s' (target k.2.2 (image (E k.2.2) k.key) z.1.1) = cut g s (values Γ H E ω₁) := by rw [es]; exact ct
    have eb : blank s' = blank s := by rw [es]; rfl
    have ei : ({ (mend Γ H E g k.2.2 (image (E k.2.2) k.key) j s' (innerAt Γ H E g ω₀ l') z.1).2 with
        fallen := insert j (mend Γ H E g k.2.2 (image (E k.2.2) k.key) j s' (innerAt Γ H E g ω₀ l') z.1).2.fallen } : Inner p) =
        innerAt Γ H E g ω₀ (l' ++ [(j, blank s, cut g s (values Γ H E ω₁))]) := by
      rw [innerAt_snoc]
      simp only [mend, after, solution, solves_cut (s := s'), ec, eb]
      rw [es]; rfl
    have ed : (mend Γ H E g k.2.2 (image (E k.2.2) k.key) j s' (innerAt Γ H E g ω₀ l') z.1).1 =
        Engine.mirror Γ H E (innerAt Γ H E g ω₀ (l' ++ [(j, blank s, cut g s (values Γ H E ω₁))])).coins s := by
      rw [← ei]
      simp only [mend]
      generalize plus _ _ _ = ω'
      rw [es]
      simp only [Engine.mirror, List.map_map]
      congr 2; funext y; simp
    refine .ret fun A' => ⟨?_, ei, by rw [ec, eb], ed, B.count, B.cache, B.log, B.holder⟩
    refine (history_same G hp L A').trans ?_
    rw [← ed, ← ei]
  · have nt {σ : Type} (aim) (y : (State p × Inner p) × σ) : note g aim mv y = [] := by
      cases mv <;> first | rfl | exact absurd ⟨_, rfl⟩ hm
    obtain ⟨-, -, r, -, eΛ, -⟩ := id A
    have tw := hS p Γ G H E g N _ π ω₁ _ k δ hp L sh (innerAt Γ H E g ω₀ l') (by rw [innerAt_fallen, eΛ]; exact fell_mono _ _)
      (Ahead Γ H E g N π Λ ω₁ l') (fun t a => ⟨a.hopeful, by
        obtain ⟨re, nd, r, s₁, rfl, Z, a⟩ := a
        exact near G hp nd Z L a re⟩) mv (fun j e => hm ⟨j, e⟩) s s' z A B
    rw [innerAt_fallen] at tw
    refine Twin.with_leaves (P := fun a a' => a.2.2 = l' ∧ a'.2.2 = l' ∧ (Ahead Γ H E g N π Λ ω₁ l' a.2.1.1.1 → a.1 = a'.1 ∧
      a'.2.1.1.2 = innerAt Γ H E g ω₀ l' ∧ Beside (Γ := Γ) H E g ω₁ (innerAt Γ H E g ω₀ l').coins a.2.1.1.1 a'.2.1.1.1 a'.2.1.2))
      (tw.map fun a a' h => ⟨by simp [nt], by simp [nt], h⟩) nx ?_
    rintro a a' hn ⟨h1, h2, h⟩ ⟨b, hb, en⟩
    have R' := (R.next hn).1
    have q := h (h1 ▸ R'.ahead G hp hb en)
    exact ⟨q.1, R', h1 ▸ q.2.1, h2.trans h1.symm, h1 ▸ q.2.2⟩
end Gyre.Adaptive
