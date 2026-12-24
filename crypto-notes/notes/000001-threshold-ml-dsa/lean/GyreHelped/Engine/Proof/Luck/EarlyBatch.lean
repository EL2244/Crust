import GyreHelped.Engine.Proof.Luck.Armed
import GyreHelped.Engine.Proof.Luck.EarlyShape
import GyreHelped.Engine.Proof.Luck.EarlyViews
/-! # An armed coin and the echo before its opening

An armed coin's view is an echo `W` that every honest helper made, the passed echo, the true opening of the coin and, for the
degree test, the last fold's coin and an echo (`Canon`). The view `W` is fixed by the coin's input. Once every honest helper has
made that echo, whether the coin is armed no longer changes; and in the move in which the last of them makes it, no honest
helper has gone past `W`. -/
noncomputable section
namespace GyreHelped.Engine.Luck
open Classical Finset Function Common Polynomial

variable {p : Setup} {κ : ℕ}

/-- A batch with the view of each helper's process. -/
structure Seen (p : Setup) (κ : ℕ) extends Batch p κ where (view : Fin p.M → List (Input κ))

/-- What follows the opening in a coin's input. -/
def tail (t : Tag) : List (Input κ) := if t = .degree then [.echoed] else []
theorem hashed_append (V W : List (Input κ)) : Input.hashed (V ++ W) = Input.hashed V ++ Input.hashed W := List.filter_append ..
theorem Tail.hashed {t : Tag} {U : List (Input κ)} (h : Tail t U) (W : List (Input κ)) (ps : List Fq[X]) :
    Input.hashed (W ++ [.echoed, .listed ps] ++ U) = Input.hashed W ++ [.echoed, .listed ps] ++ tail t := by
  unfold Tail at h
  unfold tail
  split_ifs at h ⊢
  · obtain ⟨ρ, rfl⟩ := h
    simp [Input.hashed]
  · subst h
    simp [Input.hashed]
theorem Tail.takes {t : Tag} {U : List (Input κ)} (h : Tail t U) (W : List (Input κ)) (ps : List Fq[X]) :
    takesIn (W ++ [.echoed, .listed ps] ++ U) = takesIn W := by
  unfold Tail at h
  split_ifs at h
  · obtain ⟨ρ, rfl⟩ := h
    simp [takesIn]
  · subst h
    simp [takesIn]
theorem after_of_not_fits {S α : Type} {c : Plan κ S α} {e : Input κ} (h : ¬ c.Fits e) : c.after e = .stop := by
  cases c <;> cases e <;> simp_all [Plan.Fits, Plan.after]
theorem run_stop' {S α : Type} (V : List (Input κ)) : (Plan.stop : Plan κ S α).run V = .stop := by
  induction V with
  | nil => rfl
  | cons e V ih => exact ih

namespace Seen
variable (B B' : Seen p κ)
/-- The facts of a batch in a reached state. -/
structure Ok : Prop where
  honest : ∃ b, b ∉ p.Ch
  made : ∀ W, B.echoed W → ∀ b, b ∉ p.Ch → ∃ f ∈ B.plan b, W <+: B.view b ∧ ∃ k, f W = .echo k
  passed : ∀ b f W, b ∉ p.Ch → f ∈ B.plan b → W ++ [.echoed] <+: B.view b → B.echoed W
  listed : ∀ b f V ps, b ∉ p.Ch → f ∈ B.plan b → V ++ [.listed ps] <+: B.view b →
    ∃ v k, f V = .list v k ∧ Batch.Through b v ps
  next : ∀ b f, b ∉ p.Ch → f ∈ B.plan b → EchoNext f (B.view b)
  pre : ∀ b f V t k, f ∈ B.plan b → f V = .coin t k → Pre V t
  run : ∀ b f, f ∈ B.plan b → ∃ c : ℕ → Plan κ Fq Unit, ∀ V, f V = (c (takesIn V)).run V
/-- `B'` is a later form of `B`. -/
structure Grown : Prop where
  echoed : ∀ W, B.echoed W → B'.echoed W
  plan : ∀ b f, b ∉ p.Ch → f ∈ B.plan b → ∃ f' ∈ B'.plan b, B.view b <+: B'.view b ∧
    ∀ V, takesIn V ≤ takesIn (B.view b) → f' V = f V
/-- The form of an armed view. -/
def Canon (W : List (Input κ)) (ps : List Fq[X]) (U : List (Input κ)) (t : Tag) : Prop :=
  B.echoed W ∧ Tail t U ∧ ∀ b, b ∉ p.Ch → ∀ f ∈ B.plan b,
    (∃ v k, f (W ++ [.echoed]) = .list v k ∧ Batch.Through b v ps) ∧ ∃ k, f (W ++ [.echoed, .listed ps] ++ U) = .coin t k
/-- Every honest helper has made the echo before the opening in the coin input `(H, t)`. -/
def EchoedFor (H : List (Input κ)) (t : Tag) : Prop :=
  ∃ W ps, B.echoed W ∧ H = Input.hashed W ++ [.echoed, .listed ps] ++ tail t
/-- The coin input `(H, t)` is armed. -/
def ArmedFor (H : List (Input κ)) (t : Tag) : Prop := ∃ V, B.Armed V t ∧ Input.hashed V = H

variable {B B'}
theorem Ok.fits (h : B.Ok) {b : Fin p.M} {f : List (Input κ) → Plan κ Fq Unit} (hf : f ∈ B.plan b) {V U : List (Input κ)}
    {e : Input κ} {t : Tag} {k} (hk : f (V ++ e :: U) = .coin t k) (ht : takesIn (V ++ e :: U) = takesIn V) : (f V).Fits e := by
  obtain ⟨c, hc⟩ := h.run b f hf
  by_contra hn
  rw [hc] at hn
  rw [hc, ht, Plan.run_append, Plan.run_cons, after_of_not_fits hn, run_stop'] at hk
  cases hk

theorem forced_kind {V : List (Input κ)} {e : Input κ} (hs : ∃ b, b ∉ p.Ch ∧ (B.plan b).isSome) (h : B.Forced V e) :
    e ≠ .taken ∧ ∀ o, e ≠ .shown o := by
  obtain ⟨b, hb, hf⟩ := hs
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 hf
  have := h b hb f hf
  refine ⟨?_, fun o => ?_⟩ <;> rintro rfl <;> generalize f V = c at this <;> cases c <;> exact this

/-- Before the opening in an armed view stands the echo that arms it. -/
theorem head_eq {W W₀ U₀ U : List (Input κ)} {ps : List Fq[X]} (hs : ∃ b, b ∉ p.Ch ∧ (B.plan b).isSome) (hH : Head W₀)
    (hF : ∀ U₁ e, U₁ ++ [e] <+: U → B.Forced (W ++ [.echoed] ++ U₁) e)
    (hC : ∀ U₁ ps r, (U₁ ++ [.listed ps] <+: U ∨ U₁ ++ [.sealed ps] <+: U) → Input.coin r ∉ U₁)
    (hU : U₀ ++ [.listed ps] <+: U) (e : W ++ [.echoed] ++ U₀ = W₀ ++ [.echoed]) : U₀ = [] ∧ W = W₀ := by
  rcases List.eq_nil_or_concat U₀ with rfl | ⟨U₁, e₁, rfl⟩
  · exact ⟨rfl, by simpa using e⟩
  exfalso
  simp only [List.concat_eq_append, ← List.append_assoc] at e hU
  obtain ⟨e, he⟩ := List.append_inj' e rfl
  have hU₁ : U₁ <+: U := ((List.prefix_append _ _).trans (List.prefix_append _ _)).trans hU
  rcases List.eq_nil_or_concat U₁ with rfl | ⟨U₂, e₂, rfl⟩
  · rcases hH with ⟨W₁, o, rfl⟩ | ⟨W₁, rfl⟩ | ⟨W₁, δ, l, rfl⟩
    · simpa using (List.append_inj' (by simpa using e : W ++ [Input.echoed] = W₁ ++ [.shown o]) rfl).2
    · simpa using (List.append_inj' (by simpa using e : W ++ [Input.echoed] = W₁ ++ [.taken]) rfl).2
    · simpa using (List.append_inj' (by simpa using e : W ++ [Input.echoed] = (W₁ ++ [.coin δ]) ++ [.listed l]) rfl).2
  simp only [List.concat_eq_append, ← List.append_assoc] at e hU₁
  have hk := forced_kind hs (hF U₂ e₂ hU₁)
  rcases hH with ⟨W₁, o, rfl⟩ | ⟨W₁, rfl⟩ | ⟨W₁, δ, l, rfl⟩
  · exact hk.2 o (by simpa using (List.append_inj' e rfl).2)
  · exact hk.1 (by simpa using (List.append_inj' e rfl).2)
  · obtain ⟨e', he'⟩ := List.append_inj' (e.trans (by simp : W₁ ++ [Input.coin δ, .listed l] = (W₁ ++ [.coin δ]) ++ [.listed l])) rfl
    obtain rfl : e₂ = .listed l := by simpa using he'
    rcases List.eq_nil_or_concat U₂ with rfl | ⟨U₃, e₃, rfl⟩
    · simpa using (List.append_inj' (by simpa using e' : W ++ [Input.echoed] = W₁ ++ [.coin δ]) rfl).2
    · simp only [List.concat_eq_append, ← List.append_assoc] at e' hU₁
      obtain rfl : e₃ = .coin δ := by simpa using (List.append_inj' e' rfl).2
      exact hC _ l δ (Or.inl hU₁) (by simp)

theorem last_split {W U Z : List (Input κ)} {e : Input κ} (h : W ++ [.echoed] ++ U = Z ++ [e]) :
    (U = [] ∧ W = Z ∧ e = .echoed) ∨ ∃ U₀, U = U₀ ++ [e] ∧ W ++ [.echoed] ++ U₀ = Z := by
  rcases List.eq_nil_or_concat U with rfl | ⟨U₀, e₀, rfl⟩
  · obtain ⟨h1, h2⟩ := List.append_inj' (by simpa using h : W ++ [Input.echoed] = Z ++ [e]) rfl
    exact Or.inl ⟨rfl, h1, by simpa using h2.symm⟩
  · simp only [List.concat_eq_append, ← List.append_assoc] at h
    obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    exact Or.inr ⟨U₀, by simpa using h2, h1⟩
theorem forced_list {V : List (Input κ)} {ps : List Fq[X]} (h : B.Forced V (.listed ps)) {b : Fin p.M} (hb : b ∉ p.Ch)
    {f : List (Input κ) → Plan κ Fq Unit} (hf : f ∈ B.plan b) : ∃ v k, f V = .list v k ∧ Batch.Through b v ps := by
  have := h b hb f hf
  generalize f V = c at this
  cases c <;> first | exact this.elim | exact ⟨_, _, rfl, this⟩

/-- **An armed view has the form `Canon`.** -/
theorem Ok.canon (h : B.Ok) {V : List (Input κ)} {t : Tag} (hA : B.Armed V t) :
    ∃ W ps U, V = W ++ [.echoed, .listed ps] ++ U ∧ B.Canon W ps U t := by
  obtain ⟨W, U, hV, hW, hF, hC, hs, hc⟩ := hA
  obtain ⟨b₀, hb₀, hf₀⟩ := id hs
  obtain ⟨f₀, hf₀⟩ := Option.isSome_iff_exists.1 hf₀
  obtain ⟨k₀, hk₀⟩ := hc b₀ hb₀ f₀ hf₀
  obtain ⟨W₀, ps, U', hH, hV', hT⟩ := h.pre b₀ f₀ V t k₀ hf₀ hk₀
  refine ⟨W₀, ps, U', hV', ?_⟩
  have fin (U₀ : List (Input κ)) (hU : U₀ ++ [.listed ps] <+: U) (e : W ++ [.echoed] ++ U₀ = W₀ ++ [.echoed]) :
      B.Canon W₀ ps U' t := by
    obtain ⟨rfl, rfl⟩ := head_eq hs hH hF hC hU e
    exact ⟨hW, hT, fun b hb f hf => ⟨forced_list (by simpa using hF [] _ hU) hb hf, hV' ▸ hc b hb f hf⟩⟩
  have hT' := hT
  unfold Tail at hT'
  split_ifs at hT'
  · obtain ⟨ρ, rfl⟩ := hT'
    rcases last_split (hV.symm.trans (hV'.trans (by simp :
        _ = (W₀ ++ [Input.echoed, .listed ps, .coin ρ]) ++ [.echoed]))) with ⟨rfl, rfl, -⟩ | ⟨U₁, rfl, e₁⟩
    · refine ⟨?_, hT, fun b hb f hf => ⟨?_, hV' ▸ hc b hb f hf⟩⟩
      · obtain ⟨f, hf, hv, -⟩ := h.made _ hW b₀ hb₀
        exact h.passed b₀ f W₀ hb₀ hf (List.IsPrefix.trans ⟨[.listed ps, .coin ρ], by simp⟩ hv)
      · obtain ⟨f', hf', hv, -⟩ := h.made _ hW b hb
        exact h.listed b f _ ps hb hf (List.IsPrefix.trans ⟨[.coin ρ], by simp⟩ hv)
    · rcases last_split (e₁.trans (by simp : _ = (W₀ ++ [Input.echoed, .listed ps]) ++ [.coin ρ])) with
        ⟨-, -, e⟩ | ⟨U₂, rfl, e₂⟩
      · cases e
      rcases last_split (e₂.trans (by simp : _ = (W₀ ++ [Input.echoed]) ++ [.listed ps])) with ⟨-, -, e⟩ | ⟨U₀, rfl, e₃⟩
      · cases e
      exact fin U₀ ⟨[.coin ρ, .echoed], by simp⟩ e₃
  · subst hT'
    rcases last_split (hV.symm.trans (hV'.trans (by simp : _ = (W₀ ++ [Input.echoed]) ++ [.listed ps]))) with
      ⟨-, -, e⟩ | ⟨U₀, rfl, e₃⟩
    · cases e
    exact fin U₀ List.prefix_rfl e₃

/-- After the opening comes a coin. -/
theorem Canon.coin (h : B.Ok) {W U : List (Input κ)} {ps : List Fq[X]} {t : Tag} (hC : B.Canon W ps U t) {b : Fin p.M}
    (hb : b ∉ p.Ch) {f : List (Input κ) → Plan κ Fq Unit} (hf : f ∈ B.plan b) :
    ∃ t k, f (W ++ [.echoed, .listed ps]) = .coin t k := by
  obtain ⟨-, hT, hc⟩ := hC
  obtain ⟨-, k, hk⟩ := hc b hb f hf
  have hT' := hT
  unfold Tail at hT'
  split_ifs at hT'
  · obtain ⟨ρ, rfl⟩ := hT'
    have := h.fits hf (V := W ++ [.echoed, .listed ps]) (e := .coin ρ) (U := [.echoed]) hk (by simp [takesIn])
    generalize f _ = c at this
    cases c <;> first | exact this.elim | exact ⟨_, _, rfl⟩
  · subst hT'
    exact ⟨t, k, by simpa using hk⟩

/-- **The form `Canon` is armed.** -/
theorem Canon.armed (h : B.Ok) {W U : List (Input κ)} {ps : List Fq[X]} {t : Tag} (hC : B.Canon W ps U t) :
    B.Armed (W ++ [.echoed, .listed ps] ++ U) t := by
  have hC' := hC
  obtain ⟨hW, hT, hc⟩ := hC
  obtain ⟨b₀, hb₀⟩ := h.honest
  obtain ⟨f₀, hf₀, -⟩ := h.made W hW b₀ hb₀
  have l0 : B.Forced (W ++ [.echoed] ++ []) (.listed ps) := fun b hb f hf => by
    obtain ⟨⟨v, k, hv, ht⟩, -⟩ := hc b hb f hf
    rw [List.append_nil, hv]
    exact ht
  refine ⟨W, .listed ps :: U, by simp, hW, ?_, ?_, ⟨b₀, hb₀, by rw [Option.mem_def.1 hf₀]; rfl⟩,
    fun b hb f hf => (hc b hb f hf).2⟩
  all_goals
    have hT' := hT
    unfold Tail at hT'
    split_ifs at hT'
  · obtain ⟨ρ, rfl⟩ := hT'
    intro U₀ e hU
    rcases prefix_snoc (W := [Input.listed ps, .coin ρ]) (i' := .echoed) hU with hU | ⟨rfl, rfl⟩
    · rcases prefix_snoc (W := [Input.listed ps]) (i' := .coin ρ) hU with hU | ⟨rfl, rfl⟩
      · rcases prefix_snoc (W := []) (i' := Input.listed ps) hU with hU | ⟨rfl, rfl⟩
        · simp at hU
        · exact l0
      · intro b hb f hf
        obtain ⟨t', k, hk⟩ := hC'.coin h hb hf
        rw [show W ++ [.echoed] ++ [.listed ps] = W ++ [.echoed, .listed ps] by simp, hk]
        trivial
    · intro b hb f hf
      obtain ⟨-, k, hk⟩ := hc b hb f hf
      have := h.fits hf (V := W ++ [.echoed] ++ [.listed ps, .coin ρ]) (e := .echoed) (U := []) (t := t) (k := k)
        (by simpa using hk) (by simp [takesIn])
      generalize f _ = c at this
      cases c <;> first | exact this.elim | trivial
  · subst hT'
    intro U₀ e hU
    rcases prefix_snoc (W := []) (i' := Input.listed ps) hU with hU | ⟨rfl, rfl⟩
    · simp at hU
    · exact l0
  · obtain ⟨ρ, rfl⟩ := hT'
    intro U₀ ps' r hU
    rcases hU with hU | hU
    all_goals
      rcases prefix_snoc (W := [Input.listed ps, .coin ρ]) (i' := .echoed) hU with hU | ⟨-, e⟩
      · rcases prefix_snoc (W := [Input.listed ps]) (i' := .coin ρ) hU with hU | ⟨-, e⟩
        · rcases prefix_snoc (W := []) (i' := Input.listed ps) hU with hU | ⟨rfl, -⟩
          · simp at hU
          · simp
        · cases e
      · cases e
  · subst hT'
    intro U₀ ps' r hU
    rcases hU with hU | hU
    all_goals
      rcases prefix_snoc (W := []) (i' := Input.listed ps) hU with hU | ⟨rfl, -⟩
      · simp at hU
      · simp

/-- Once every honest helper has made the echo, the form holds earlier as it holds later. -/
theorem Canon.back (h : B.Ok) (g : B.Grown B') {W U : List (Input κ)} {ps : List Fq[X]} {t : Tag} (hW : B.echoed W)
    (hC : B'.Canon W ps U t) : B.Canon W ps U t := by
  refine ⟨hW, hC.2.1, fun b hb f hf => ?_⟩
  obtain ⟨f', hf', -, e⟩ := g.plan b f hb hf
  obtain ⟨f₁, hf₁, hv, -⟩ := h.made W hW b hb
  have ht := takesIn_mono hv
  rw [← e _ (by simpa [takesIn] using ht), ← e _ (by rwa [hC.2.1.takes])]
  exact hC.2.2 b hb f' hf'

/-- Two echoes that every honest helper made, with the same inputs but for coins, are one. -/
theorem Ok.echoed_eq (h : B.Ok) {W W' : List (Input κ)} (hW : B.echoed W) (hW' : B.echoed W')
    (e : Input.hashed W = Input.hashed W') : W = W' := by
  obtain ⟨b, hb⟩ := h.honest
  have one : ∀ {W W' : List (Input κ)}, B.echoed W → W' <+: B.view b → W <+: W' → Input.hashed W = Input.hashed W' → W = W' := by
    rintro W _ hW hv ⟨U, rfl⟩ e
    obtain ⟨f, hf, -, k, hk⟩ := h.made W hW b hb
    cases U with
    | nil => simp
    | cons i U =>
      obtain rfl := h.next b f hb hf W i k (List.IsPrefix.trans ⟨U, by simp⟩ hv) hk
      rw [hashed_append] at e
      simp [Input.hashed] at e
  obtain ⟨f, hf, hv, -⟩ := h.made W hW b hb
  obtain ⟨f', hf', hv', -⟩ := h.made W' hW' b hb
  rcases List.prefix_or_prefix_of_prefix hv hv' with l | l
  · exact one hW hv' l e
  · exact (one hW' hv l e.symm).symm

theorem input_inj {H H' : List (Input κ)} {ps ps' : List Fq[X]} {t : Tag}
    (e : H ++ [.echoed, .listed ps] ++ tail t = H' ++ [.echoed, .listed ps'] ++ tail t) : H = H' ∧ ps = ps' := by
  obtain ⟨h1, h2⟩ := List.append_inj' (List.append_cancel_right e) rfl
  exact ⟨h1, by simpa using h2⟩

theorem ArmedFor.echoedFor (h : B.Ok) {H : List (Input κ)} {t : Tag} (hA : B.ArmedFor H t) : B.EchoedFor H t := by
  obtain ⟨V, hA, rfl⟩ := hA
  obtain ⟨W, ps, U, rfl, hC⟩ := h.canon hA
  exact ⟨W, ps, hC.1, hC.2.1.hashed W ps⟩
/-- An armed input has the form `Canon` at the echo that its input names. -/
theorem ArmedFor.canon (h : B.Ok) {H W : List (Input κ)} {ps : List Fq[X]} {t : Tag} (hA : B.ArmedFor H t) (hW : B.echoed W)
    (e : H = Input.hashed W ++ [.echoed, .listed ps] ++ tail t) :
    ∃ U, B.Canon W ps U t ∧ H = Input.hashed (W ++ [.echoed, .listed ps] ++ U) := by
  obtain ⟨V, hA, rfl⟩ := hA
  obtain ⟨W', ps', U, rfl, hC⟩ := h.canon hA
  obtain ⟨e1, rfl⟩ := input_inj ((hC.2.1.hashed W' ps').symm.trans e)
  obtain rfl := h.echoed_eq hC.1 hW e1
  exact ⟨U, hC, rfl⟩
/-- **Once the echo is made, an input armed later was armed already.** -/
theorem ArmedFor.back (h : B.Ok) (h' : B'.Ok) (g : B.Grown B') {H : List (Input κ)} {t : Tag} (hE : B.EchoedFor H t)
    (hA : B'.ArmedFor H t) : B.ArmedFor H t := by
  obtain ⟨W, ps, hW, e⟩ := hE
  obtain ⟨U, hC, e'⟩ := hA.canon h' (g.echoed W hW) e
  exact ⟨_, (hC.back h g hW).armed h, e'.symm⟩
/-- **In the move that completes an echo, no honest helper had gone past it.** -/
theorem Ok.before (h : B.Ok) (h' : B'.Ok) (g : B.Grown B') {W : List (Input κ)} (hn : ¬ B.echoed W) (hW : B'.echoed W)
    {b : Fin p.M} (hb : b ∉ p.Ch) {f : List (Input κ) → Plan κ Fq Unit} (hf : f ∈ B.plan b) : B.view b <+: W := by
  obtain ⟨f', hf', hv, e⟩ := g.plan b f hb hf
  obtain ⟨f₁, hf₁, hv₁, k, hk⟩ := h'.made W hW b hb
  obtain rfl : f₁ = f' := Option.some.inj ((Option.mem_def.1 hf₁).symm.trans hf')
  rcases List.prefix_or_prefix_of_prefix hv hv₁ with l | ⟨U, hU⟩
  · exact l
  cases U with
  | nil => exact hU ▸ by simp
  | cons i U =>
    have l : W ++ [i] <+: B.view b := ⟨U, by simpa using hU⟩
    obtain rfl := h'.next b f₁ hb hf₁ W i k (l.trans hv) hk
    exact absurd (h.passed b f W hb hf l) hn
end Seen
end GyreHelped.Engine.Luck
