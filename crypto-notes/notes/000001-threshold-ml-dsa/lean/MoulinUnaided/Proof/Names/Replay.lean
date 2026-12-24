import MoulinUnaided.Layout.Script
import MoulinUnaided.Proof.Box.FrameTape
open Moulin
noncomputable section
namespace MoulinUnaided.Proof.Names
open Classical Finset Function MoulinUnaided.Box
open MoulinUnaided.Layout (Trail listed)
open MoulinUnaided.Layout.Trail (nil takes shows)
variable {Ω X S α β : Type} [AddCommGroup S] [Module Fp S]

structure Reading (Ω X S : Type) [AddCommGroup S] [Module Fp S] where
  (φ : Ω → S →ₗ[Fp] Fp) (nm : X → S) (one : S) (φ_one : ∀ ω, φ ω one = 1)
inductive Replays (r : Reading Ω X S) : Set Ω → Program S α → Set X → α → Set Ω → Trail S → Prop
  | ret (pre R a) : Replays r pre (.ret a) R a pre nil
  | named {pre ι fin k R R' a post t} (x : ι → X) : Injective x → (∀ i, x i ∈ R \ R') → R' ⊆ R →
      Replays r pre (k (r.nm ∘ x)) R' a post t → Replays r pre (.fresh ι fin k) R a post (@takes _ _ fin (r.nm ∘ x) ++ t)
  | times {pre ι fin x y k R a post t} (p : ι → S) : (∀ ω ∈ pre, ∀ i, r.φ ω (p i) = r.φ ω (x i) * r.φ ω (y i)) →
      Replays r pre (k p) R a post t → Replays r pre (.mul ι fin x y k) R a post (@takes _ _ fin p ++ t)
  | shown {pre ι fin x k R a post t} (v : ι → Fp) : Replays r (pre ∩ {ω | ∀ i, v i = r.φ ω (x i)}) (k v) R a post t →
      Replays r pre (.tell ι fin x k) R a post (@shows _ _ fin v ++ t)
  | need {pre p k R a post t} : p → Replays r pre k R a post t → Replays r pre (.need p k) R a post t
  | fixed {pre ι fin R a post t} {k : (ι → S) → (ι → Fp) → Program S α} (z m : ι → S) (v : ι → Fp) :
      (∀ ω ∈ pre, ∀ i, v i = r.φ ω (z i - m i)) → Replays r pre (k m v) R a post t →
      Replays r pre (.fresh ι fin fun l => .tell ι fin (z - l) (k l)) R a post (@takes _ _ fin m ++ (@shows _ _ fin v ++ t))
variable {r : Reading Ω X S} {pre mid post : Set Ω} {R R' : Set X} {a : α} {b : β} {t t' : Trail S}

theorem app_nil (t : Trail S) : t ++ nil = t := congrArg₂ Trail.mk (List.append_nil _) (List.append_nil _)
theorem app_assoc (t t' t'' : Trail S) : t ++ t' ++ t'' = t ++ (t' ++ t'') :=
  congrArg₂ Trail.mk (List.append_assoc ..) (List.append_assoc ..)

theorem Replays.mono {c : Program S α} (h : Replays r pre c R a post t) {R'} (hR : R ⊆ R') : Replays r pre c R' a post t := by
  induction h generalizing R' with
  | ret => exact .ret ..
  | named x hx h1 h2 h3 _ => exact .named x hx (fun i => ⟨hR (h1 i).1, (h1 i).2⟩) (h2.trans hR) h3
  | times p hp _ ih => exact .times p hp (ih hR)
  | shown v _ ih => exact .shown v (ih hR)
  | need hp _ ih => exact .need hp (ih hR)
  | fixed z m v hv _ ih => exact .fixed z m v hv (ih hR)
theorem Replays.bind {c : Program S α} {f : α → Program S β} (h : Replays r pre c R a mid t)
    (h' : Replays r mid (f a) R' b post t') (hd : Disjoint R R') : Replays r pre (c >>= f) (R ∪ R') b post (t ++ t') := by
  induction h with
  | ret => exact h'.mono Set.subset_union_right
  | named x hx h1 h2 _ ih =>
    rw [app_assoc]
    exact .named x hx (fun i => ⟨.inl (h1 i).1, fun h => h.elim (h1 i).2 (Set.disjoint_left.1 hd (h1 i).1)⟩)
      (Set.union_subset_union_left _ h2) (ih h' (hd.mono_left h2))
  | times p hp _ ih => rw [app_assoc]; exact .times p hp (ih h' hd)
  | shown v _ ih => rw [app_assoc]; exact .shown v (ih h' hd)
  | need hp _ ih => exact .need hp (ih h' hd)
  | fixed z m v hv _ ih => rw [app_assoc, app_assoc]; exact .fixed (k := fun l y => Program.bind _ f) z m v hv (ih h' hd)

def patch {ι γ : Type} [Fintype ι] (v : ι → γ) (u : ℕ) (x : ℕ → γ) (i : ℕ) : γ :=
  if h : u ≤ i ∧ i - u < Fintype.card ι then v ((Fintype.equivFin ι).symm ⟨i - u, h.2⟩) else x i
theorem patch_low {ι γ : Type} [Fintype ι] (v : ι → γ) (u : ℕ) (x : ℕ → γ) (j : ι) :
    patch v u x (u + Fintype.equivFin ι j) = v j := by
  have h : u ≤ u + Fintype.equivFin ι j ∧ u + Fintype.equivFin ι j - u < Fintype.card ι :=
    ⟨by omega, by have := (Fintype.equivFin ι j).2; omega⟩
  rw [patch, dif_pos h, show (⟨_, h.2⟩ : Fin _) = Fintype.equivFin ι j from Fin.ext (by simp), Equiv.symm_apply_apply]
theorem patch_high {ι γ : Type} [Fintype ι] (v : ι → γ) (u : ℕ) (x : ℕ → γ) {i : ℕ} (h : u + Fintype.card ι ≤ i) :
    patch v u x i = x i := dif_neg (by omega)
def laid {γ : Type} [Zero γ] (u : ℕ) (l : List γ) (i : ℕ) : γ := if u ≤ i then l.getD (i - u) 0 else 0
theorem patch_laid {ι γ : Type} [Fintype ι] [Zero γ] (v : ι → γ) (u : ℕ) (l : List γ) :
    patch v u (laid (u + Fintype.card ι) l) = laid u (listed v ++ l) := funext fun i => by
  have n : (listed v).length = Fintype.card ι := List.length_ofFn
  unfold patch laid
  split_ifs with a b c d e
  · rw [List.getD_append _ _ _ _ (n ▸ a.2), List.getD_eq_getElem _ _ (n ▸ a.2)]; simp only [listed, List.getElem_ofFn, comp_apply]
  · omega
  · rw [List.getD_append_right _ _ _ _ (by omega), n, Nat.sub_sub]
  · omega
  · omega
  · rfl
theorem split_at (ι : Type) [Fintype ι] {u u' : ℕ} {p : ℕ → Prop} (h₁ : ∀ j : ι, p (u + Fintype.equivFin ι j))
    (h₂ : ∀ i, u + Fintype.card ι ≤ i → i < u' → p i) (i : ℕ) (a : u ≤ i) (b : i < u') : p i := by
  by_cases hi : i < u + Fintype.card ι
  · have := h₁ ((Fintype.equivFin ι).symm ⟨i - u, by omega⟩)
    rwa [Equiv.apply_symm_apply, show u + (i - u) = i by omega] at this
  · exact h₂ i (by omega) b
theorem since_eq {ι γ : Type} [Fintype ι] {v : ι → γ} {u u' : ℕ} {x y : ℕ → γ} (hu : u + Fintype.card ι ≤ u')
    (h : ∀ i, u ≤ i → i < u' → y i = patch v u x i) : since ι y u = v := funext fun j => by
  have := (Fintype.equivFin ι j).2
  rw [since, h _ (by omega) (by omega), patch_low]

structure Played (r : Reading Ω X S) (pre : Set Ω) (c : Program S α) (R : Set X) (a : α) (post : Set Ω) (u u' w w' : ℕ)
    (F : ℕ → S) (M : ℕ → Option X) (V : ℕ → Fp) : Prop where
  le : u ≤ u' ∧ w ≤ w'
  names : ∀ i x, u ≤ i → i < u' → M i = some x → x ∈ R ∧ F i = r.nm x
  apart : ∀ i j x, u ≤ i → i < u' → u ≤ j → j < u' → M i = some x → M j = some x → i = j
  ends : ∀ (T α₁ : Type) (ν : S → T) (ψ : α → α₁) c₁, Program.Image ν ψ c c₁ → ∀ sup view,
    (∀ i, u ≤ i → i < u' → sup i = ν (F i)) → (∀ i, w ≤ i → i < w' → view i = V i) → c₁.out sup view u w = some (ψ a)
  exact : ∀ ω (α₂ : Type) (Q : α → α₂ → Prop) c', Program.Maps (r.φ ω) Q c c' → ∀ s view,
    (∀ i, u ≤ i → i < u' → s i = r.φ ω (F i)) → (∀ i, w ≤ i → i < w' → view i = V i) →
    (ω ∈ post ↔ ω ∈ pre ∧ c'.Exact .id s view u w)
  fixed : ∀ ω ∈ pre, ∀ (α₂ : Type) (Q : α → α₂ → Prop) c', Program.Maps (r.φ ω) Q c c' → ∀ s view,
    (∀ i x, u ≤ i → i < u' → M i = some x → s i = r.φ ω (F i)) → (∀ i, w ≤ i → i < w' → view i = V i) →
    c'.Exact .id s view u w → ∀ i, u ≤ i → i < u' → s i = r.φ ω (F i)
  short : ∀ m, c.Takes m → u' ≤ u + m
variable {u u' w w' : ℕ} {F : ℕ → S} {M : ℕ → Option X} {V : ℕ → Fp}

theorem Played.shown {ι} [fin : Fintype ι] {x k} {v : ι → Fp}
    (h : Played r (pre ∩ {ω | ∀ i, v i = r.φ ω (x i)}) (k v) R a post u u' (w + Fintype.card ι) w' F M V) :
    Played r pre (.tell ι fin x k) R a post u u' w w' F M (patch v w V) := by
  have hw := h.le.2
  have hv {view} (hv : ∀ i, w ≤ i → i < w' → view i = patch v w V i) : since ι view w = v ∧
      ∀ i, w + Fintype.card ι ≤ i → i < w' → view i = V i :=
    ⟨since_eq hw hv, fun i a b => by rw [hv i (by omega) b, patch_high _ _ _ a]⟩
  refine ⟨⟨h.le.1, by omega⟩, h.names, h.apart, fun T α₁ ν ψ c₁ hI sup view hs hw => ?_,
    fun ω α₂ Q c' hI s view hs hw => ?_, fun ω hω α₂ Q c' hI s view hs hw he => ?_, fun m hm => h.short m (hm v)⟩
  · cases hI with | tell hk => rw [Program.out, (hv hw).1]; exact h.ends T α₁ ν ψ _ (hk v) sup view hs (hv hw).2
  · cases hI with | tell hk => rw [Program.Exact, (hv hw).1, h.exact ω α₂ Q _ (hk v) s view hs (hv hw).2]; exact and_assoc
  · cases hI with
    | tell hk =>
      rw [Program.Exact, (hv hw).1] at he
      exact h.fixed ω ⟨hω, he.1⟩ α₂ Q _ (hk v) s view hs (hv hw).2 he.2
theorem Played.place {ι : Type} [Fintype ι] {c c₀ : Program S α} (v : ι → S) (M₀ : ι → Option X)
    (h : Played r pre c R' a post (u + Fintype.card ι) u' w w' F M V) (hR : R' ⊆ R)
    (h₀ : ∀ i x, M₀ i = some x → x ∈ R \ R' ∧ v i = r.nm x ∧ ∀ j, M₀ j = some x → i = j)
    (ends : ∀ (T α₁ : Type) (ν : S → T) (ψ : α → α₁) c₁, Program.Image ν ψ c₀ c₁ → ∃ c₂, Program.Image ν ψ c c₂ ∧
      ∀ sup view, since ι sup u = ν ∘ v → c₁.out sup view u w = c₂.out sup view (u + Fintype.card ι) w)
    (step : ∀ ω (α₂ : Type) (Q : α → α₂ → Prop) c', Program.Maps (r.φ ω) Q c₀ c' → ∃ c₂, Program.Maps (r.φ ω) Q c c₂ ∧ ∀ s view,
      (since ι s u = r.φ ω ∘ v → ω ∈ pre → (c'.Exact .id s view u w ↔ c₂.Exact .id s view (u + Fintype.card ι) w)) ∧
      (ω ∈ pre → (∀ i x, M₀ i = some x → since ι s u i = r.φ ω (v i)) → (∀ i, w ≤ i → i < w' → view i = V i) →
        c'.Exact .id s view u w → since ι s u = r.φ ω ∘ v))
    (short : ∀ m, c₀.Takes m → Fintype.card ι ≤ m ∧ c.Takes (m - Fintype.card ι)) :
    Played r pre c₀ R a post u u' w w' (patch v u F) (patch M₀ u M) V := by
  have hu := h.le.1
  have hs {T : Type} {ν : S → T} {sup} (hs : ∀ i, u ≤ i → i < u' → sup i = ν (patch v u F i)) : since ι sup u = ν ∘ v ∧
      ∀ i, u + Fintype.card ι ≤ i → i < u' → sup i = ν (F i) :=
    ⟨funext fun j => by
      have := (Fintype.equivFin ι j).2
      rw [since, hs _ (by omega) (by omega), patch_low, comp_apply],
    fun i a b => by rw [hs i (by omega) b, patch_high _ _ _ a]⟩
  refine ⟨⟨by omega, h.le.2⟩, fun i x a b => ?_, fun i j x a b a' b' => ?_, fun T α₁ ν ψ c₁ hI sup view h1 hw => ?_,
    fun ω α₂ Q c' hI s view h1 hw => ?_, fun ω hω α₂ Q c' hI s view h1 hw he => ?_, fun m hm => ?_⟩
  · refine split_at ι (p := fun i => patch M₀ u M i = some x → x ∈ R ∧ patch v u F i = r.nm x) (fun j => ?_)
      (fun i a b => ?_) i a b
    · rw [patch_low, patch_low]; exact fun e => ⟨(h₀ j x e).1.1, (h₀ j x e).2.1⟩
    · rw [patch_high _ _ _ a, patch_high _ _ _ a]; exact fun e => ⟨hR (h.names i x a b e).1, (h.names i x a b e).2⟩
  · refine split_at ι (p := fun i => patch M₀ u M i = some x → patch M₀ u M j = some x → i = j) (fun i => ?_)
      (fun i a b => ?_) i a b
    · refine split_at ι (p := fun j => patch M₀ u M (u + _) = some x → patch M₀ u M j = some x → u + _ = j) (fun j => ?_)
        (fun j a b => ?_) j a' b'
      · rw [patch_low, patch_low]; exact fun e e' => by rw [(h₀ i x e).2.2 j e']
      · rw [patch_low, patch_high _ _ _ a]; exact fun e e' => absurd (h.names j x a b e').1 (h₀ i x e).1.2
    · refine split_at ι (p := fun j => patch M₀ u M i = some x → patch M₀ u M j = some x → i = j) (fun j => ?_)
        (fun j a' b' => ?_) j a' b'
      · rw [patch_low, patch_high _ _ _ a]; exact fun e e' => absurd (h.names i x a b e).1 (h₀ j x e').1.2
      · rw [patch_high _ _ _ a, patch_high _ _ _ a']; exact h.apart i j x a b a' b'
  · obtain ⟨c₂, h2, h3⟩ := ends T α₁ ν ψ c₁ hI
    rw [h3 sup view (hs h1).1]; exact h.ends T α₁ ν ψ c₂ h2 sup view (hs h1).2 hw
  · obtain ⟨c₂, h2, h3⟩ := step ω α₂ Q c' hI
    rw [h.exact ω α₂ Q c₂ h2 s view (hs h1).2 hw]
    exact and_congr_right fun hω => ((h3 s view).1 (hs h1).1 hω).symm
  · obtain ⟨c₂, h2, h3⟩ := step ω α₂ Q c' hI
    have e := (h3 s view).2 hω (fun i x e => by
      have := (Fintype.equivFin ι i).2
      rw [since, h1 _ x (by omega) (by omega) ((patch_low ..).trans e), patch_low]) hw he
    refine split_at ι (fun j => by rw [patch_low]; exact congrFun e j) fun i a b => ?_
    rw [patch_high _ _ _ a]
    refine h.fixed ω hω α₂ Q c₂ h2 s view (fun i x a b e => ?_) hw (((h3 s view).1 e hω).1 he) i a b
    rw [h1 i x (by omega) b ((patch_high _ _ _ a).trans e), patch_high _ _ _ a]
  · have := h.short _ (short m hm).2; have := (short m hm).1; omega

theorem Played.cast {c : Program S α} {F' V'} (e : F = F') (e' : V = V') (h : Played r pre c R a post u u' w w' F M V) :
    Played r pre c R a post u u' w w' F' M V' := e ▸ e' ▸ h
theorem Replays.played {c : Program S α} (h : Replays r pre c R a post t) :
    ∀ u w, ∃ u' w' M, Played r pre c R a post u u' w w' (laid u t.took) M (laid w t.shown) := by
  induction h with
  | ret pre R a =>
    refine fun u w => ⟨u, w, fun _ => none, ⟨le_rfl, le_rfl⟩, by omega, by omega, fun _ _ _ _ _ hI _ _ _ _ => ?_,
      fun _ _ _ _ hI _ _ _ _ => ?_, by omega, by omega⟩
    · cases hI with | ret h => exact congrArg some h.symm
    · cases hI; exact (and_iff_left trivial).symm
  | @named pre ι fin k R R' a post t x hx hR hR' _ ih =>
    intro u w
    obtain ⟨u', w', M, h⟩ := ih (u + Fintype.card ι) w
    refine ⟨u', w', _, .cast (patch_laid (r.nm ∘ x) u t.took) rfl <| h.place (r.nm ∘ x) (fun i => some (x i)) hR'
      (fun i y e => by cases e; exact ⟨hR i, rfl, fun j e => hx (Option.some.inj e).symm⟩) ?_ ?_ fun m hm => ⟨hm.1, hm.2 _⟩⟩
    · intro T α₁ ν ψ c₁ hI
      cases hI with | fresh hk => exact ⟨_, hk _, fun sup view e => by rw [Program.out, e]⟩
    · intro ω α₂ Q c' hI
      cases hI with
      | fresh hk => exact ⟨_, hk _, fun s view => ⟨fun e _ => by rw [Program.Exact, e], fun _ e _ _ => funext fun i => e i _ rfl⟩⟩
  | @times pre ι fin x y k R a post t p hp _ ih =>
    intro u w
    obtain ⟨u', w', M, h⟩ := ih (u + Fintype.card ι) w
    refine ⟨u', w', _, .cast (patch_laid p u t.took) rfl <| h.place p (fun _ => none) subset_rfl nofun ?_ ?_ fun m hm => ⟨hm.1, hm.2 _⟩⟩
    · intro T α₁ ν ψ c₁ hI
      cases hI with | mul hk => exact ⟨_, hk _, fun sup view e => by rw [Program.out, e]⟩
    · intro ω α₂ Q c' hI
      cases hI with
      | mul hk =>
        refine ⟨_, hk _, fun s view => ⟨fun e hω => ?_, fun hω _ _ he => funext fun i => (he.1 i).trans (hp ω hω i).symm⟩⟩
        rw [Program.Exact, e]
        exact and_iff_right fun i => hp ω hω i
  | @shown _ _ _ _ _ _ _ _ t v _ ih => exact fun u w => let ⟨u', w', M, h⟩ := ih u _; ⟨u', w', M, .cast rfl (patch_laid v w t.shown) h.shown⟩
  | @need pre p k R a post t hp _ ih =>
    intro u w
    obtain ⟨u', w', M, h⟩ := ih u w
    refine ⟨u', w', M, h.le, h.names, h.apart, fun T α₁ ν ψ c₁ hI => ?_, fun ω α₂ Q c' hI => ?_,
      fun ω hω α₂ Q c' hI => ?_, h.short⟩ <;> cases hI with | need hk => ?_
    · intro sup view h1 h2; rw [Program.out, if_pos hp]; exact h.ends T α₁ ν ψ _ hk sup view h1 h2
    · exact fun s view => h.exact ω α₂ Q _ hk s view
    · exact fun s view h1 h2 he => h.fixed ω hω α₂ Q _ hk s view h1 h2 he
  | @fixed pre ι fin R a post t k z m v hv _ ih =>
    intro u w
    obtain ⟨u', w', M, h⟩ := ih (u + Fintype.card ι) (w + Fintype.card ι)
    have e : pre ∩ {ω | ∀ i, v i = r.φ ω ((z - m) i)} = pre := Set.inter_eq_left.2 hv
    have h' := Played.shown (k := k m) (e.symm ▸ h)
    refine ⟨u', w', _, .cast (patch_laid m u t.took) (patch_laid v w t.shown) <| h'.place m (fun _ => none) subset_rfl nofun ?_ ?_ fun n hn => ⟨hn.1, hn.2 _⟩⟩
    · intro T α₁ ν ψ c₁ hI
      cases hI with | fresh hk => exact ⟨_, hk _, fun sup view e => by rw [Program.out, e]⟩
    · intro ω α₂ Q c' hI
      cases hI with
      | @fresh _ _ _ k' hk =>
        refine ⟨_, hk _, fun s view => ⟨fun e _ => by rw [Program.Exact, e], fun hω _ hw he => ?_⟩⟩
        have e₀ : r.φ ω ∘ (fun i => m i + (since ι s u i - r.φ ω (m i)) • r.one) = since ι s u := funext fun i => by
          simp [r.φ_one]
        have h1 := hk fun i => m i + (since ι s u i - r.φ ω (m i)) • r.one
        rw [Program.Exact] at he
        rw [e₀] at h1
        generalize k' (since ι s u) = c₂ at h1 he
        cases h1
        have e₁ := he.1
        rw [since_eq h.le.2 hw] at e₁
        refine funext fun i => ?_
        have e₂ := (hv ω hω i).symm.trans (e₁ i)
        have e₃ := congrFun e₀ i
        simp only [comp_apply, LinearMap.id_apply, Pi.sub_apply, map_sub] at e₂ e₃ ⊢
        rw [e₃] at e₂
        linear_combination e₂
end MoulinUnaided.Proof.Names
