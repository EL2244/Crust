import GyreHelped.Engine.Proof.Luck.FactsSkel
import GyreHelped.Engine.Proof.Luck.Armed
/-! # Armed views of one batch, as the run goes on

For one batch, read through its skeleton and the honest helpers' views (`Good`), and for the same batch in a later state
(`Keeps`): an armed view stays armed (`armed_mono`); a view that is armed later, with the hashed inputs of a view that is armed
now (`armed_back`) or of a view at which an honest helper stands at a coin now (`armed_back_read`), is armed now; and a view at
which an honest helper read a coin, with true lists, is armed (`armed_of_read`). -/
noncomputable section
namespace GyreHelped.Engine.Luck.Facts
open Classical Function Common Polynomial

variable {p : Setup} {κ : ℕ}

/-! ## Inputs and nodes -/

section Nodes
variable {S α : Type} {c : Plan κ S α}
theorem after_ne_stop {e : Input κ} {V : List (Input κ)} (h : c.run (e :: V) ≠ .stop) : c.after e ≠ .stop :=
  fun h0 => h (by rw [Plan.run_cons, h0, Plan.run_stop])
theorem step_ne_stop {W Z : List (Input κ)} {e : Input κ} (hW : W ++ [e] <+: Z) (h : c.run Z ≠ .stop) :
    (c.run W).after e ≠ .stop := by
  obtain ⟨R, rfl⟩ := hW
  rw [List.append_assoc, Plan.run_append] at h
  exact after_ne_stop h
theorem echo_of_after (h : c.after .echoed ≠ .stop) : ∃ k, c = .echo k := by
  cases c <;> first | exact ⟨_, rfl⟩ | exact absurd rfl h
theorem coin_of_after {r : Ext Fq} (h : c.after (.coin r) ≠ .stop) : ∃ t k, c = .coin t k := by
  cases c <;> first | exact ⟨_, _, rfl⟩ | exact absurd rfl h
theorem echoed_of_echo {k : Plan κ S α} {e : Input κ} (h : (Plan.echo k).after e ≠ .stop) : e = .echoed := by
  cases e <;> first | rfl | exact absurd rfl h
theorem coin_of_coin {t : Tag} {k : Ext Fq → Plan κ S α} {e : Input κ} (h : (Plan.coin t k).after e ≠ .stop) :
    ∃ r, e = .coin r := by
  cases e <;> first | exact ⟨_, rfl⟩ | exact absurd rfl h
/-- After an echo node on a path that goes on comes the echo. -/
theorem echoed_next {W Z : List (Input κ)} {k : Plan κ S α} (hW : W <+: Z) (hne : W ≠ Z) (hk : c.run W = .echo k)
    (h : c.run Z ≠ .stop) : W ++ [.echoed] <+: Z := by
  obtain ⟨R, rfl⟩ := hW
  cases R with
  | nil => simp at hne
  | cons e R =>
    have h1 : W ++ [e] <+: W ++ e :: R := by simp
    have h2 := step_ne_stop h1 h
    rw [hk] at h2
    exact echoed_of_echo h2 ▸ h1
end Nodes

theorem hashed_append (V W : List (Input κ)) : Input.hashed (V ++ W) = Input.hashed V ++ Input.hashed W := List.filter_append ..
theorem hashed_cons_coin (r : Ext Fq) (V : List (Input κ)) : Input.hashed (.coin r :: V) = Input.hashed V := rfl
theorem hashed_cons {e : Input κ} (he : ∀ r, e ≠ .coin r) (V : List (Input κ)) : Input.hashed (e :: V) = e :: Input.hashed V := by
  cases e <;> first | rfl | exact absurd rfl (he _)
theorem mem_hashed {e : Input κ} {V : List (Input κ)} : e ∈ Input.hashed V ↔ e ∈ V ∧ ∀ r, e ≠ .coin r := by
  unfold Input.hashed
  rw [List.mem_filter]
  cases e <;> simp
theorem takesIn_append (V W : List (Input κ)) : takesIn (V ++ W) = takesIn V + takesIn W := by simp [takesIn]
theorem takesIn_hashed (V : List (Input κ)) : takesIn (Input.hashed V) = takesIn V := by
  induction V with
  | nil => rfl
  | cons e V ih => cases e <;> simp_all [takesIn, Input.hashed]
theorem takesIn_eq_zero {U : List (Input κ)} (h : ∀ e ∈ U, e ≠ .taken) : takesIn U = 0 := by
  unfold takesIn
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro e he
  have := h e he
  cases e <;> simp_all
theorem snoc_prefix_of_mem {β : Type} {U : List β} {e : β} (h : e ∈ U) : ∃ U₀, U₀ ++ [e] <+: U := by
  obtain ⟨U₀, U₁, rfl⟩ := List.append_of_mem h
  exact ⟨U₀, by simp⟩

/-- A list or a sealed list. -/
def Opened : Input κ → Prop | .listed _ => True | .sealed _ => True | _ => False
/-- No list or sealed list follows a coin. -/
def Clean (U : List (Input κ)) : Prop := ∀ U₀ e r, U₀ ++ [e] <+: U → Opened e → Input.coin r ∉ U₀
theorem clean_iff {U : List (Input κ)} :
    Clean U ↔ ∀ U₀ ps r, (U₀ ++ [.listed ps] <+: U ∨ U₀ ++ [.sealed ps] <+: U) → Input.coin r ∉ U₀ := by
  refine ⟨fun h U₀ ps r hU => hU.elim (fun hU => h U₀ _ r hU trivial) fun hU => h U₀ _ r hU trivial, fun h U₀ e r hU he => ?_⟩
  cases e with
  | listed ps => exact h U₀ ps r (.inl hU)
  | sealed ps => exact h U₀ ps r (.inr hU)
  | _ => exact he.elim

/-- Two paths of one plan with the same hashed inputs: if no list follows a coin on one, none does on the other. -/
theorem Clean.lockstep {S α : Type} : ∀ (Z U : List (Input κ)) (c : Plan κ S α), c.run U ≠ .stop → c.run Z ≠ .stop →
    Input.hashed U = Input.hashed Z → Clean U → Clean Z
  | [], _, _, _, _, _, _ => fun U₀ e r h => by simp at h
  | e :: Z, U, c, hU, hZ, hh, hc => by
    by_cases he : ∃ r, e = .coin r
    · obtain ⟨r₀, rfl⟩ := he
      obtain ⟨t, k, rfl⟩ := coin_of_after (after_ne_stop hZ)
      have none : ∀ e' ∈ Z, ¬ Opened e' := fun e' he' ho => by
        have hne : ∀ r, e' ≠ .coin r := fun r h => by subst h; exact ho
        have h1 : e' ∈ U := (mem_hashed.1 (by rw [hh, hashed_cons_coin]; exact mem_hashed.2 ⟨he', hne⟩)).1
        cases U with
        | nil => simp at h1
        | cons e₁ Y =>
          obtain ⟨r₁, rfl⟩ := coin_of_coin (after_ne_stop hU)
          obtain ⟨Y₀, hY⟩ := snoc_prefix_of_mem ((List.mem_cons.1 h1).resolve_left (hne r₁))
          exact hc (.coin r₁ :: Y₀) e' r₁ (List.cons_prefix_cons.2 ⟨rfl, hY⟩) ho List.mem_cons_self
      intro U₀ e' r h ho
      cases U₀ with
      | nil => simp
      | cons e₀ U₁ => exact absurd ho (none e' ((List.cons_prefix_cons.1 h).2.subset (by simp)))
    · have he' : ∀ r, e ≠ .coin r := fun r h => he ⟨r, h⟩
      rw [hashed_cons he'] at hh
      cases U with
      | nil => cases hh
      | cons e₁ Y =>
        have h1 : ∀ r, e₁ ≠ .coin r := fun r h => by
          subst h
          obtain ⟨t, k, rfl⟩ := coin_of_after (after_ne_stop hU)
          exact he (coin_of_coin (after_ne_stop hZ))
        rw [hashed_cons h1] at hh
        obtain ⟨rfl, hh'⟩ := List.cons.inj hh
        have ih := Clean.lockstep Z Y (c.after e₁) hU hZ hh' fun U₀ e' r h ho hr =>
          hc (e₁ :: U₀) e' r (List.cons_prefix_cons.2 ⟨rfl, h⟩) ho (List.mem_cons_of_mem _ hr)
        intro U₀ e' r h ho hr
        cases U₀ with
        | nil => simp at hr
        | cons e₀ U₁ =>
          obtain ⟨rfl, h₂⟩ := List.cons_prefix_cons.1 h
          exact (List.mem_cons.1 hr).elim (fun h0 => h1 r h0.symm) (ih U₁ e' r h₂ ho)

/-! ## One batch -/

/-- What a state shows of a batch: the honest helpers' plans have the skeleton `Sk`; an echo that all honest helpers made lies on
each one's view `vw b`, at an echo; an echo that passed was made by all; each list of a view goes through the helper's values;
and a coin stands right after an echo, or after an echo and one list. -/
structure Good (B : Batch p κ) (Sk : Plan κ PUnit.{1} Unit) (vw : Fin p.M → List (Input κ)) : Prop where
  skel : ∀ b, b ∉ p.Ch → ∀ f ∈ B.plan b, ∀ V, (f V).map nil id = Sk.run V
  made : ∀ W, B.echoed W → ∀ b, b ∉ p.Ch → (B.plan b).isSome ∧ W <+: vw b ∧ ∃ k, Sk.run W = .echo k
  echoed : ∀ b, b ∉ p.Ch → ∀ V, V ++ [.echoed] <+: vw b → B.echoed V
  listed : ∀ b, b ∉ p.Ch → ∀ f ∈ B.plan b, ∀ V ps, V ++ [.listed ps] <+: vw b → ∃ v k, f V = .list v k ∧ Batch.Through b v ps
  sealed : ∀ b, b ∉ p.Ch → ∀ f ∈ B.plan b, ∀ V ps, V ++ [.sealed ps] <+: vw b → ∃ v k, f V = .sealed v k ∧ Batch.Through b v ps
  near : ∀ V t k, Sk.run V = .coin t k → (∃ W, V = W ++ [.echoed]) ∨ ∃ W ps, V = W ++ [.echoed] ++ [.listed ps]
/-- The batch in a later state: echoes stay, views extend, and a plan stays at views with the takes that the helper had made. -/
structure Keeps (B B' : Batch p κ) (vw vw' : Fin p.M → List (Input κ)) : Prop where
  echoed : ∀ W, B.echoed W → B'.echoed W
  view : ∀ b, b ∉ p.Ch → vw b <+: vw' b
  plan : ∀ b, b ∉ p.Ch → ∀ f ∈ B.plan b, ∃ f' ∈ B'.plan b, ∀ V, takesIn V ≤ takesIn (vw b) → f' V = f V

/-- The view `W ++ [echoed] ++ U` is armed through the echo on `W`. -/
def Via (B : Batch p κ) (W U : List (Input κ)) (t : Tag) : Prop :=
  B.echoed W ∧ (∀ U₀ e, U₀ ++ [e] <+: U → B.Forced (W ++ [.echoed] ++ U₀) e) ∧
    (∀ U₀ ps r, (U₀ ++ [.listed ps] <+: U ∨ U₀ ++ [.sealed ps] <+: U) → Input.coin r ∉ U₀) ∧
    (∃ b, b ∉ p.Ch ∧ (B.plan b).isSome) ∧ ∀ b, b ∉ p.Ch → ∀ f ∈ B.plan b, ∃ k, f (W ++ [.echoed] ++ U) = .coin t k
theorem armed_iff {B : Batch p κ} {V : List (Input κ)} {t : Tag} :
    B.Armed V t ↔ ∃ W U, V = W ++ [.echoed] ++ U ∧ Via B W U t :=
  ⟨fun ⟨W, U, e, h⟩ => ⟨W, U, e, by subst e; exact h⟩, fun ⟨W, U, e, h⟩ => ⟨W, U, e, by subst e; exact h⟩⟩

section Batch
variable {B B' : Batch p κ} {Sk : Plan κ PUnit.{1} Unit} {vw vw' : Fin p.M → List (Input κ)} {W U W' U' V V' : List (Input κ)}
  {t t' : Tag}

theorem Via.kind (h : Via B W U t) {e : Input κ} (he : e ∈ U) : e = .echoed ∨ Opened e ∨ ∃ r, e = .coin r := by
  obtain ⟨U₀, hU⟩ := snoc_prefix_of_mem he
  obtain ⟨b, hb, hs⟩ := h.2.2.2.1
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 hs
  have := h.2.1 U₀ e hU b hb f hf
  generalize f (W ++ [.echoed] ++ U₀) = c at this
  cases e <;> first | exact .inl rfl | exact .inr (.inl trivial) | exact .inr (.inr ⟨_, rfl⟩) | (cases c <;> exact this.elim)
theorem Via.takes (h : Via B W U t) : takesIn (W ++ [.echoed] ++ U) = takesIn W := by
  have : takesIn U = 0 := takesIn_eq_zero fun e he h0 => by
    subst h0
    rcases h.kind he with h1 | h1 | ⟨r, h1⟩ <;> cases h1
  rw [takesIn_append, takesIn_append, this]
  rfl
theorem Via.node (g : Good B Sk vw) (h : Via B W U t) : ∃ k, Sk.run (W ++ [.echoed] ++ U) = .coin t k := by
  obtain ⟨b, hb, hs⟩ := h.2.2.2.1
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨k, hk⟩ := h.2.2.2.2 b hb f hf
  exact ⟨_, by rw [← g.skel b hb f hf, hk]; rfl⟩

/-- Two batches whose honest helpers' plans agree along the view arm it alike. -/
theorem Via.congr {B₁ B₂ : Batch p κ} (h : Via B₁ W U t) (he : B₂.echoed W)
    (same : ∀ b, b ∉ p.Ch → ∃ f₁ f₂, B₁.plan b = some f₁ ∧ B₂.plan b = some f₂ ∧
      ∀ X, takesIn X ≤ takesIn W → f₂ X = f₁ X) : Via B₂ W U t := by
  have ht := h.takes
  obtain ⟨-, h2, h3, ⟨b₀, hb₀, -⟩, h5⟩ := h
  refine ⟨he, fun U₀ e hU b hb f hf => ?_, h3, ⟨b₀, hb₀, ?_⟩, fun b hb f hf => ?_⟩
  · obtain ⟨f₁, f₂, e1, e2, e3⟩ := same b hb
    obtain rfl : f₂ = f := Option.some.inj (e2.symm.trans hf)
    rw [e3 _ (ht ▸ takesIn_mono ((List.prefix_append_right_inj _).2 ((List.prefix_append _ _).trans hU)))]
    exact h2 U₀ e hU b hb f₁ e1
  · obtain ⟨f₁, f₂, -, e2, -⟩ := same b₀ hb₀
    rw [e2]; rfl
  · obtain ⟨f₁, f₂, e1, e2, e3⟩ := same b hb
    obtain rfl : f₂ = f := Option.some.inj (e2.symm.trans hf)
    rw [e3 _ ht.le]
    exact h5 b hb f₁ e1

theorem Keeps.same (k : Keeps B B' vw vw') (g : Good B Sk vw) {W₀ : List (Input κ)} (he : B.echoed W₀) (b : Fin p.M)
    (hb : b ∉ p.Ch) : ∃ f f', B.plan b = some f ∧ B'.plan b = some f' ∧ ∀ X, takesIn X ≤ takesIn W₀ → f' X = f X := by
  obtain ⟨hs, hW, -⟩ := g.made W₀ he b hb
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨f', hf', e⟩ := k.plan b hb f hf
  exact ⟨f, f', hf, hf', fun X hX => e X (hX.trans (takesIn_mono hW))⟩

theorem Via.mono (k : Keeps B B' vw vw') (g : Good B Sk vw) (h : Via B W U t) : Via B' W U t :=
  h.congr (k.echoed W h.1) (k.same g h.1)
theorem Via.back (k : Keeps B B' vw vw') (g : Good B Sk vw) (h : Via B' W U t) (he : B.echoed W) : Via B W U t :=
  h.congr he fun b hb => let ⟨f, f', e1, e2, e3⟩ := k.same g he b hb; ⟨f', f, e2, e1, fun X hX => (e3 X hX).symm⟩

/-- **An armed view stays armed.** -/
theorem armed_mono (k : Keeps B B' vw vw') (g : Good B Sk vw) (h : B.Armed V t) : B'.Armed V t :=
  let ⟨W, U, e, h⟩ := armed_iff.1 h; armed_iff.2 ⟨W, U, e, h.mono k g⟩

/-- A view armed through a later echo, with the hashed inputs of a view armed through an earlier one, is armed through the
earlier echo too. -/
theorem Via.shift (g : Good B Sk vw) (h : Via B W U t) (h' : Via B W' U' t') (hW : W ++ [.echoed] <+: W')
    (hh : Input.hashed (W ++ [.echoed] ++ U) = Input.hashed (W' ++ [.echoed] ++ U')) :
    ∃ Z, W' ++ [.echoed] ++ U' = W ++ [.echoed] ++ Z ∧ Via B W Z t' := by
  obtain ⟨R, rfl⟩ := hW
  have eZ : W ++ [.echoed] ++ R ++ [.echoed] ++ U' = W ++ [.echoed] ++ (R ++ [.echoed] ++ U') := by simp
  rw [eZ, hashed_append (W ++ [Input.echoed]) U, hashed_append (W ++ [Input.echoed])] at hh
  replace hh := List.append_cancel_left hh
  obtain ⟨k, hk⟩ := h.node g
  obtain ⟨k', hk'⟩ := h'.node g
  refine ⟨R ++ [.echoed] ++ U', eZ, h.1, fun U₀ e hU b hb f hf => ?_, clean_iff.1 ?_, h.2.2.2.1, fun b hb f hf => ?_⟩
  · obtain ⟨-, hv, ke, hke⟩ := g.made _ h'.1 b hb
    have node : (Sk.run (W ++ [.echoed] ++ U₀)).after e ≠ .stop :=
      step_ne_stop (Z := W ++ [.echoed] ++ R ++ [.echoed] ++ U') (by rw [eZ, List.append_assoc (W ++ [Input.echoed])]; simpa using hU)
        (by rw [hk']; simp)
    have ofEcho : e = .echoed → Batch.ForcedAt b (f (W ++ [.echoed] ++ U₀)) e := fun he => by
      subst he
      obtain ⟨k₀, hk₀⟩ := echo_of_after node
      obtain ⟨k₁, hk₁, -⟩ := Plan.map_eq_echo ((g.skel b hb f hf _).trans hk₀)
      rw [hk₁]; trivial
    have ofCoin : ∀ r, e = .coin r → Batch.ForcedAt b (f (W ++ [.echoed] ++ U₀)) e := fun r he => by
      subst he
      obtain ⟨t₀, k₀, hk₀⟩ := coin_of_after node
      obtain ⟨k₁, hk₁, -⟩ := Plan.map_eq_coin ((g.skel b hb f hf _).trans hk₀)
      rw [hk₁]; trivial
    by_cases hc : ∃ r, e = .coin r
    · obtain ⟨r, hr⟩ := hc; exact ofCoin r hr
    have hmem : e ∈ U := (mem_hashed.1 (by rw [hh]; exact mem_hashed.2 ⟨hU.subset (by simp), fun r hr => hc ⟨r, hr⟩⟩)).1
    rcases h.kind hmem with he | he | he
    · exact ofEcho he
    · rcases List.prefix_or_prefix_of_prefix hU (by simp : R ++ [.echoed] <+: R ++ [.echoed] ++ U') with h1 | h1
      · rcases prefix_snoc h1 with h1 | ⟨-, h1⟩
        · have hin : W ++ [.echoed] ++ U₀ ++ [e] <+: vw b := by
            refine List.IsPrefix.trans ?_ hv
            rw [List.append_assoc (W ++ [Input.echoed])]
            exact (List.prefix_append_right_inj _).2 h1
          cases e with
          | listed ps => obtain ⟨v, k₀, e1, e2⟩ := g.listed b hb f hf _ ps hin; rw [e1]; exact e2
          | sealed ps => obtain ⟨v, k₀, e1, e2⟩ := g.sealed b hb f hf _ ps hin; rw [e1]; exact e2
          | _ => exact he.elim
        · exact ofEcho h1
      · rcases List.prefix_concat_iff.1 h1 with h2 | ⟨U₁, rfl⟩
        · obtain ⟨-, h3⟩ := List.append_inj' h2 rfl
          exact ofEcho (List.singleton_inj.1 h3).symm
        · have h3 : U₁ ++ [e] <+: U' := by
            rw [List.append_assoc (R ++ [Input.echoed])] at hU
            exact (List.prefix_append_right_inj _).1 hU
          have := h'.2.1 U₁ e h3 b hb f hf
          rwa [show W ++ [.echoed] ++ R ++ [.echoed] ++ U₁ = W ++ [.echoed] ++ (R ++ [.echoed] ++ U₁) by simp] at this
    · exact absurd he hc
  · refine Clean.lockstep _ U (Sk.run (W ++ [Input.echoed])) ?_ ?_ hh (clean_iff.2 h.2.2.1)
    · rw [← Plan.run_append, hk]; simp
    · rw [← Plan.run_append, ← eZ, hk']; simp
  · rw [← eZ]; exact h'.2.2.2.2 b hb f hf

/-- **A view armed later, with the hashed inputs of a view armed now, is armed now.** -/
theorem armed_back (k : Keeps B B' vw vw') (g : Good B Sk vw) (g' : Good B' Sk vw') (h₀ : B.Armed V t) (h₀' : B'.Armed V' t')
    (hh : Input.hashed V' = Input.hashed V) : B.Armed V' t' := by
  obtain ⟨W, U, rfl, h⟩ := armed_iff.1 h₀
  obtain ⟨W', U', rfl, h'⟩ := armed_iff.1 h₀'
  obtain ⟨b, hb, -⟩ := h.2.2.2.1
  obtain ⟨-, hv, ke, hke⟩ := g.made _ h.1 b hb
  obtain ⟨-, hv', ke', hke'⟩ := g'.made _ h'.1 b hb
  by_cases e : W' = W
  · subst e; exact armed_iff.2 ⟨_, _, rfl, h'.back k g h.1⟩
  rcases List.prefix_or_prefix_of_prefix hv' (hv.trans (k.view b hb)) with hle | hle
  · have := echoed_next hle e hke' (by rw [hke]; simp)
    exact armed_iff.2 ⟨_, _, rfl, h'.back k g (g.echoed b hb _ (this.trans hv))⟩
  · obtain ⟨Z, eZ, hZ⟩ := (h.mono k g).shift g' h' (echoed_next hle (Ne.symm e) hke (by rw [hke']; simp)) hh.symm
    exact armed_iff.2 ⟨W, Z, eZ, hZ.back k g h.1⟩

/-- **A view armed later, with the hashed inputs of the view at which an honest helper stands at a coin now, is armed now.** -/
theorem armed_back_read (k : Keeps B B' vw vw') (g : Good B Sk vw) (g' : Good B' Sk vw') {a : Fin p.M} (ha : a ∉ p.Ch)
    {kc : Ext Fq → Plan κ PUnit.{1} Unit} (hc : Sk.run (vw a) = .coin t kc) (h₀' : B'.Armed V' t')
    (hh : Input.hashed V' = Input.hashed (vw a)) : B.Armed V' t' := by
  obtain ⟨W', U', rfl, h'⟩ := armed_iff.1 h₀'
  obtain ⟨-, hv', ke', hke'⟩ := g'.made _ h'.1 a ha
  rcases List.prefix_or_prefix_of_prefix hv' (k.view a ha) with hle | ⟨R, rfl⟩
  · have := echoed_next hle (fun e => by rw [e, hc] at hke'; cases hke') hke' (by rw [hc]; simp)
    exact armed_iff.2 ⟨_, _, rfl, h'.back k g (g.echoed a ha _ this)⟩
  · have := congrArg List.length hh
    simp only [hashed_append, List.length_append] at this
    have h1 : (Input.hashed ([.echoed] : List (Input κ))).length = 1 := rfl
    omega

/-- **A view at which an honest helper read a coin, with true lists, is armed.** -/
theorem armed_of_read (g : Good B Sk vw) {a : Fin p.M} (ha : a ∉ p.Ch) (hs : (B.plan a).isSome) (hV : V <+: vw a)
    {kc : Ext Fq → Plan κ PUnit.{1} Unit} (hc : Sk.run V = .coin t kc) (hT : ListsTrue B.plan V) : B.Armed V t := by
  have node : ∀ b, b ∉ p.Ch → ∀ f ∈ B.plan b, ∃ k, f V = .coin t k := fun b hb f hf =>
    let ⟨k₁, hk₁, _⟩ := Plan.map_eq_coin ((g.skel b hb f hf _).trans hc); ⟨k₁, hk₁⟩
  rcases g.near V t kc hc with ⟨W, rfl⟩ | ⟨W, ps, rfl⟩
  · exact ⟨W, [], by simp, g.echoed a ha W hV, fun U₀ e h => by simp at h, fun U₀ ps r h => by simp at h, ⟨a, ha, hs⟩, node⟩
  · refine ⟨W, [.listed ps], rfl, g.echoed a ha W ((List.prefix_append _ _).trans hV), fun U₀ e h b hb f hf => ?_,
      fun U₀ ps' r h => ?_, ⟨a, ha, hs⟩, node⟩
    · obtain ⟨rfl, rfl⟩ : U₀ = [] ∧ e = .listed ps := by
        rcases prefix_snoc (W := []) h with h | h
        · simp at h
        · exact h
      obtain ⟨fa, hfa⟩ := Option.isSome_iff_exists.1 hs
      obtain ⟨va, ka, ea, hlen, hdeg⟩ := g.listed a ha fa hfa _ ps hV
      obtain ⟨v, kb, eb, hev⟩ := hT _ ps List.prefix_rfl b hb f hf
      have same : v.map (Prod.map nil id) = va.map (Prod.map nil id) := by
        have h1 := (g.skel b hb f hf (W ++ [.echoed])).trans (g.skel a ha fa hfa _).symm
        rw [ea, eb] at h1
        exact (Plan.list.inj h1).1
      have hl : v.length = va.length := by simpa using congrArg List.length same
      rw [List.append_nil, eb]
      refine ⟨hlen.trans hl.symm, fun i hi => ⟨?_, hev i hi⟩⟩
      have hd : (v.getD i (0, 0)).2 = (va.getD i (0, 0)).2 := by
        have h1 := congrArg (fun l : List (PUnit.{1} × ℕ) => (l[i]?).map Prod.snd) same
        simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hl ▸ hi), Option.map_some,
          Option.some.injEq] at h1
        rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (hl ▸ hi)]
        exact h1
      rw [hd]
      exact (hdeg i (hl ▸ hi)).1
    · have : U₀ = [] := by
        rcases h with h | h <;> rcases prefix_snoc (W := []) h with h | h <;> first | exact h.1 | simp at h
      subst this
      simp
end Batch
end GyreHelped.Engine.Luck.Facts
