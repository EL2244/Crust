import SeedEngine.Statement.Sampler
import SeedEngine.Proof.PlainRules
import SeedEngine.Proof.Layouts
import SeedEngine.Proof.Game.SwapLaws
/-! The written sampler is uniform on the streams that make the record true at matched places. -/
noncomputable section
namespace SeedEngine.Proof.Sampler
open Finset Function Classical Common Setting Setting.Program Proof.Plain
variable {G : Setting} [G.Chosen] {X : G.Profile} {P : G.Program} {L : G.Layout} {J : G.Tools} {h : G.Hand} {x : G.H → G.Priv}
  {e : G.Replies} {record : G.Entries} {a a' a₀ : G.Stream} {p : G.Place}
  {gap : (G.Sets → Option G.Stream) → G.Vals → G.Replies → G.Replies → G.PerTie}

/-- The streams have the same sources and the same unused pieces. -/
def Akin (P : G.Program) (L : G.Layout) (a a' : G.Stream) : Prop :=
  L.src a = L.src a' ∧ ∀ p, P.Masked p → ¬ P.Matched p → P.mask p a = P.mask p a'

theorem Akin.symm (k : Akin P L a a') : Akin P L a' a := ⟨k.1.symm, fun p m n => (k.2 p m n).symm⟩

theorem Akin.trans (k : Akin P L a a') (k' : Akin P L a' a₀) : Akin P L a a₀ :=
  ⟨k.1.trans k'.1, fun p m n => (k.2 p m n).trans (k'.2 p m n)⟩

theorem hiding_plus (h : G.Hand) (a : G.Stream) : (h.hiding a).t G.plus = a := pick_plus ..

theorem rest_iff : (P.natural L gap).rest (h.hiding a).t = (P.natural L gap).rest (h.hiding a').t ↔ Akin P L a a' := by
  rw [rest_eq, hiding_plus, hiding_plus]; rfl

theorem Akin.alike (k : Akin P L a a') : (P.natural L 0).Alike (h.hiding a) (h.hiding a') :=
  ⟨funext fun U => by by_cases u : U = G.plus <;> simp [known, Hand.hiding, pick, u], rest_iff.2 k, rfl, rfl⟩

/-- A true reply plus its mask reads the masks of earlier rounds only. -/
theorem truth_masked (hw : P.Wired L) (k : Akin P L a a') (nl : ¬ P.Loose p)
    (low : ∀ p', P.Matched p' → ¬ P.Loose p' → P.round p' < P.round p → P.mask p' a = P.mask p' a') :
    P.truth (h.hiding a) x e p + (G.kind _).pr (P.masked p none (h.hiding a)) =
      P.truth (h.hiding a') x e p + (G.kind _).pr (P.masked p none (h.hiding a')) := by
  have al := k.alike (h := h)
  have hk := kin_of_alike al
  have un : ∀ {k : Kind G.H G.σ} {w : G.Wire k}, P.Until L (P.round p) w →
      P.wire w none (h.hiding a) (P.before (P.round p) e) = P.wire w none (h.hiding a') (P.before (P.round p) e) := fun hw =>
    built_exact hk rfl rfl (fun p' lt c => ⟨masked_of_alike al fun m => by
      rw [hiding_plus, hiding_plus]; exact low p' m c.2 lt, rfl⟩) (fun _ f => f.elim) hw
  have wired := hw.places p
  have other : ¬ P.Masked p → (0 : (G.kind (G.sort p)).V) + (G.kind _).pr (P.masked p none (h.hiding a)) =
      0 + (G.kind _).pr (P.masked p none (h.hiding a')) := fun m => by rw [masked_other P _ _ m, masked_other P _ _ m]
  unfold WiredAt at wired
  unfold truth
  unfold Masked at other
  unfold Loose at nl
  rcases hp : P.role p with _ | ⟨j, value⟩ | _ | ⟨S, φ⟩ | ⟨S, φ, how⟩ | ⟨S, φ, j⟩ | _ <;> rw [hp] at wired other nl <;> simp only []
  · exact other id
  · rw [sub_add_cancel, sub_add_cancel, code_own hk wired]
  · exact other id
  · rw [map_sub, map_sub, sub_add_cancel, sub_add_cancel, form_exact (all_mono wired fun _ => un)]
  · rw [map_sub, map_sub, sub_add_cancel, sub_add_cancel]
    cases how
    · rw [form_exact (all_mono wired fun _ => still_eq hk rfl)]
    all_goals rw [form_exact (all_mono wired fun _ => un)]
  · exact absurd ⟨_, _, _, rfl⟩ nl
  · exact other id

theorem truth_matched (hw : P.Plain L) (k : Akin P L a a') (m : P.Matched p) (nl : ¬ P.Loose p)
    (low : ∀ p', P.Matched p' → ¬ P.Loose p' → P.round p' < P.round p → P.mask p' a = P.mask p' a') :
    P.truth (h.hiding a) x e p + P.mask p a = P.truth (h.hiding a') x e p + P.mask p a' := by
  have u := truth_masked (h := h) (x := x) (e := e) hw.1 k nl low
  have v := pr_masked_alike (k.alike (h := h)) m (masked_of_matched m (hw.2 p))
  rw [hiding_plus, hiding_plus] at v
  have w := congrArg₂ (· - ·) u v
  simp only [add_sub_assoc, sub_sub_cancel] at w
  exact w

theorem truth_other (hw : P.Plain L) (k : Akin P L a a') (m : ¬ P.Matched p) (nl : ¬ P.Loose p)
    (low : ∀ p', P.Matched p' → ¬ P.Loose p' → P.round p' < P.round p → P.mask p' a = P.mask p' a') :
    P.truth (h.hiding a) x e p = P.truth (h.hiding a') x e p := by
  have u := truth_masked (h := h) (x := x) (e := e) hw.1 k nl low
  rw [masked_of_alike (k.alike (h := h)) fun c => absurd c m] at u
  exact add_right_cancel u

/-! ## The rounds -/
section Solve
variable {W : G.Replies → G.Hand} {m : G.Replies}

theorem solve_free (hp : ¬ (P.Matched p ∧ ¬ P.Loose p) ∨ record p = none) (r : ℕ) : P.solve W x e record m r p = m p := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [solve]
    split_ifs with c
    · rw [hp.resolve_left (not_not.2 c.2), Option.map_none, Option.getD_none, add_zero, ih]
    · exact ih

theorem solve_stays {r r' : ℕ} (hp : P.round p ≤ r) (hr : r ≤ r') :
    P.solve W x e record m r' p = P.solve W x e record m r p := by
  induction r', hr using Nat.le_induction with
  | base => rfl
  | succ r' hr ih =>
    simp only [solve]
    rw [if_neg fun c => by omega, ih]
end Solve

/-- The stream is akin to `a₀` and makes the record true at matched places, loose ones aside. -/
def Meets (P : G.Program) (L : G.Layout) (a₀ : G.Stream) (h : G.Hand) (x : G.H → G.Priv) (e : G.Replies) (record : G.Entries)
    (a : G.Stream) : Prop :=
  Akin P L a a₀ ∧ ∀ p b, P.Matched p → record p = some b → ¬ P.Loose p → P.truth (h.hiding a) x e p = b

/-- The places whose pieces the record leaves free. -/
def Open (P : G.Program) (record : G.Entries) (p : G.Place) : Prop := P.Matched p ∧ (P.Loose p ∨ record p = none)

/-- The stream that the sampler makes from the pieces `u`. -/
def made (J : G.Tools) (P : G.Program) (a₀ : G.Stream) (h : G.Hand) (x : G.H → G.Priv) (e : G.Replies) (record : G.Entries)
    (r : ℕ) (u : G.Replies) : G.Stream :=
  J.reset a₀ (P.solve (fun m => h.hiding (J.reset a₀ m)) x e record (fun p => if P.Matched p then u p else P.mask p a₀) r)

theorem made_akin (hJ : J.Fit P L) (r u) : Akin P L (made J P a₀ h x e record r u) a₀ :=
  ⟨hJ.src .., fun p m n => by rw [made, hJ.mask _ _ _ m, solve_free (.inl fun c => n c.1), if_neg n]⟩

theorem made_open (hw : P.Plain L) (hJ : J.Fit P L) (r u) (o : Open P record p) :
    P.mask p (made J P a₀ h x e record r u) = u p := by
  rw [made, hJ.mask _ _ _ (masked_of_matched o.1 (hw.2 p)), solve_free (o.2.imp_left fun l c => c.2 l), if_pos o.1]

theorem made_meets (hs : P.Shape X) (hw : P.Plain L) (hJ : J.Fit P L) (u) :
    Meets P L a₀ h x e record (made J P a₀ h x e record P.depth u) := by
  refine ⟨made_akin hJ _ _, fun p b m hb nl => ?_⟩
  have one := (round_mem P hs (matched_ne_idle P m)).1
  have le := hs.round_depth nl
  obtain ⟨k, hk⟩ : ∃ k, P.round p = k + 1 := ⟨P.round p - 1, by omega⟩
  have key := truth_matched (h := h) (x := x) (e := e) hw
    ((made_akin (a₀ := a₀) (h := h) (x := x) (e := e) (record := record) hJ P.depth u).trans
      (made_akin (h := h) (x := x) (e := e) (record := record) hJ k u).symm) m nl fun p' m' _ lt => by
      have k' := masked_of_matched m' (hw.2 p')
      rw [made, made, hJ.mask _ _ _ k', hJ.mask _ _ _ k', solve_stays (r := k) (by omega) (by omega)]
  have k' := masked_of_matched m (hw.2 p)
  have step : P.mask p (made J P a₀ h x e record P.depth u) = P.mask p (made J P a₀ h x e record k u) +
      (P.truth (h.hiding (made J P a₀ h x e record k u)) x e p - b) := by
    rw [made, hJ.mask _ _ _ k', solve_stays hk.le (hk ▸ le), made, hJ.mask _ _ _ k']
    simp only [solve]
    rw [if_pos ⟨hk, m, nl⟩, hb]
    rfl
  rw [step] at key
  have := eq_sub_of_add_eq key
  rw [this]
  abel

theorem Meets.unique (hw : P.Plain L) (k : Meets P L a₀ h x e record a) (k' : Meets P L a₀ h x e record a')
    (o : ∀ p, Open P record p → P.mask p a = P.mask p a') : a = a' := by
  have ak := k.1.trans k'.1.symm
  have all : ∀ r p, P.round p = r → P.Matched p → P.mask p a = P.mask p a' := fun r => by
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro p hp m
      by_cases l : P.Loose p
      · exact o p ⟨m, .inl l⟩
      rcases hb : record p with _ | b
      · exact o p ⟨m, .inr hb⟩
      have := truth_matched (h := h) (x := x) (e := e) hw ak m l fun p' m' _ lt => ih _ (hp ▸ lt) p' rfl m'
      rw [k.2 p b m hb l, k'.2 p b m hb l] at this
      exact add_left_cancel this
  exact hw.1.laid.1 _ _ ak.1 fun p mk => (Classical.em (P.Matched p)).elim (all _ p rfl) (ak.2 p mk)

open Game.Swap in
/-- The sampler is uniform on these streams. No premise on the rest, the values or the record is needed. -/
theorem made_law (hs : P.Shape X) (hw : P.Plain L) (hJ : J.Fit P L) :
    (unif G.Replies).map (made J P a₀ h x e record P.depth) = given (unif G.Stream) (Meets P L a₀ h x e record) := by
  have one : OneOne (Meets P L a₀ h x e record) (Open P record) fun a p => P.mask p a :=
    ⟨fun a a' k k' o => k.unique hw k' o, fun u => ⟨_, made_meets hs hw hJ u, fun p o => made_open hw hJ _ u o⟩⟩
  have ne : ∃ a, Meets P L a₀ h x e record a := ⟨_, made_meets hs hw hJ 0⟩
  have law := one.law (Lens.whole _) ne (fun _ k => k) (fun _ k => k) fun _ _ _ k _ => k
  have back : ∀ a u, Meets P L a₀ h x e record a → (∀ p, Open P record p → P.mask p a = u p) →
      made J P a₀ h x e record P.depth (cutTo (Open P record) u) = a := fun a u k o =>
    (made_meets hs hw hJ _).unique hw k fun p c => by rw [made_open hw hJ _ _ c, cutTo, if_pos c, o p c]
  refine ext_mean fun g => ?_
  have := congrArg (mean · fun u => g (made J P a₀ h x e record P.depth u)) law
  simp only [mean_map] at this ⊢
  rw [← mean_congr _ fun u _ => congrArg g (back _ u (made_meets hs hw hJ u) fun p c => made_open hw hJ _ u c), ← this]
  exact mean_congr _ fun a ha => congrArg g (back a _ (Pingo.Engine.Proof.on_passes ne ha) fun _ _ => rfl)

theorem sampler_eq {J : G.Program → G.Tools} (hs : P.Shape X) (hw : P.Plain L) (hJ : (J P).Fit P L) (rest : G.Rest) :
    sampler J P rest h x e record = given (unif G.Stream) (Meets P L ((J P).base rest) h x e record) := made_law hs hw hJ

/-- The stream that `base` reads from a rest has this rest. -/
theorem base_akin (hJ : J.Fit P L) (t : G.Sets → G.Stream) : Akin P L (J.base ((P.natural L gap).rest t)) (t G.plus) :=
  ⟨(hJ.base _ _).1, fun p m n => ((hJ.base _ _).2 p m n).trans (if_pos ⟨m, n⟩)⟩

theorem samplerLaw : SamplerLaw := by
  intro G _ X M J P L gap hs hw hJ hM rest h x e record ⟨a₁, k₁⟩ closed
  rw [sampler_eq hs hw hJ, conditioned]
  rw [hM] at k₁ ⊢
  obtain ⟨rfl, k₁⟩ := k₁
  have b := base_akin (gap := gap) hJ (h.hiding a₁).t
  rw [hiding_plus] at b
  refine congrArg _ (funext fun a => propext ⟨fun k => ⟨rest_iff.2 (k.1.trans b), fun p v hv nl => ?_⟩,
    fun k => ⟨(rest_iff.1 k.1).trans b.symm, fun p v _ => k.2 p v⟩⟩)
  have ak := k.1.trans b
  have low : ∀ r p, P.round p = r → (record p).isSome → ¬ P.Loose p → ∀ p', P.Matched p' → ¬ P.Loose p' →
      P.round p' < P.round p → P.mask p' a = P.mask p' a₁ := fun r => by
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro p hp s nl p' m' l' lt
      have s' := closed p p' s nl m' l' lt
      obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.1 s'
      have := truth_matched (h := h) (x := x) (e := e) hw ak m' l' (ih _ (hp ▸ lt) p' rfl s' l')
      rw [k.2 p' v' m' hv' l', k₁ p' v' hv' l'] at this
      exact add_left_cancel this
  by_cases m : P.Matched p
  · exact k.2 p v m hv nl
  · rw [truth_other hw ak m nl (low _ p rfl (by rw [hv]; rfl) nl), k₁ p v hv nl]

theorem sameWorld : SameWorld := fun G _ X M => by
  have : frontBy X M (conditioned M) = front X M := by
    funext c s
    cases c <;> rfl
  exact congrArg (fun k => (func X M).served k _) this

end SeedEngine.Proof.Sampler
