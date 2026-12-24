import Rime.Mldsa87.Proof.BoxFrontKey
noncomputable section
namespace Rime.Mldsa87.Box
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Core.Mix
open Rime.Mldsa87.Tokens (Head Shown)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {C' : PieceSet (Gs ρ W)} {H : Mat → PMF (Head ρ)} {serves : Mldsa87.Bound 13 → Prop}
theorem head_none {t : Shown ρ W.qC} {θ} (h : t.heads θ = none) :
    t.head H θ = (H t.A).map fun x => (x, { t with heads := update t.heads θ (some x) }) := by
  unfold Shown.head; rw [h]; rfl
theorem head_some {t : Shown ρ W.qC} {θ x} (h : t.heads θ = some x) : t.head H θ = PMF.pure (x, t) := by
  unfold Shown.head; rw [h]; rfl
theorem Ok.made {s : Front ρ W (Kept ρ W)} {t} (ok : Ok serves s t) {n} (hn : s.book.fresh = some n) {x}
    (hx : ∀ y ∈ x, y.1 ∈ honest y.2) {s₁ : Front ρ W (Kept ρ W)} {t₁ : Shown ρ W.qC} (hk : s₁.k = s.k)
    (hb : s₁.book = s.book.made n x) (hA : t₁.A = t.A) (hs : Served serves t₁) (hh : ∀ θ h, t₁.heads θ = some h → s₁.x.head θ = h)
    (hl : ∀ i S, x = some (i, S) → Leads i S → (t₁.heads n).isSome) (ho : ∀ θ, θ ≠ n → t₁.heads θ = t.heads θ)
    (ha : t₁.asked = t.asked) : Ok serves s₁ t₁ where
  A := hA.trans (ok.A.trans (congrArg Start.A hk.symm))
  served := hs
  heads := hh
  lead θ i S e l := by
    rw [hb] at e
    by_cases c : θ = n
    · subst c; exact hl i S (by simpa [Book.made] using e) l
    · rw [ho θ c]; exact ok.lead θ i S (by simpa [Book.made, c] using e) l
  fresh θ e := by
    have v := Book.fresh_val hn
    rw [hb] at e
    have e' : s.book.next + 1 ≤ θ.val := e
    have : θ ≠ n := fun k => by subst k; omega
    rw [ho θ this]; exact ok.fresh θ (by omega)
  asked θ e := by rw [hb]; exact ok.asked θ (ha ▸ e)
  book := hb ▸ ok.book.made hn hx
def made₁ (s : Front ρ W (Kept ρ W)) (n : Fin W.qC) (x : Option (Fin ρ.n × SignerSet (Gs ρ W))) : Front ρ W (Kept ρ W) :=
  { s with book := s.book.made n x }
variable (serves) in
def lead₁ (s : Front ρ W (Kept ρ W)) (n : Fin W.qC) (i : Fin ρ.n) (S : SignerSet (Gs ρ W)) (h : Head ρ) : Front ρ W (Kept ρ W) :=
  { made₁ s n (some (i, S)) with lost := decide (¬ ∀ k, serves (h.d k)), x := { s.x with head := update s.x.head n h } }
def plain₁ (s : Front ρ W (Kept ρ W)) (n : Fin W.qC) (i : Fin ρ.n) (S : SignerSet (Gs ρ W)) (b : Body ρ) : Front ρ W (Kept ρ W) :=
  { made₁ s n (some (i, S)) with x := { s.x with body := update s.x.body n b } }
theorem cpl_commit (i S) (s : Front ρ W (Kept ρ W)) (t) (ok : Ok serves s t) :
    Cpl serves (holding C' true H serves (.commit i S) s) (Law.nest (toTokens C').host (tok H) (.commit i S) (down s, t)) := by
  have hf : (down s).fresh i S = s.fresh i S := rfl
  cases hn : s.fresh i S with
  | none =>
    have e₁ : holding C' true H serves (.commit i S) s = pure (none, s) := by simp only [holding, hn]
    have e₂ : Law.nest (toTokens C').host (tok H) (.commit i S) (down s, t) = pure (none, down s, t) := by
      simp only [Law.nest, toTokens, hf, hn]; rfl
    rw [e₁, e₂]; exact cpl_pure (rel_down fun _ => ok)
  | some n =>
    obtain ⟨hb, hd⟩ := Option.filter_eq_some_iff.1 hn
    have hi : i ∈ honest S := (of_decide_eq_true hd).2.1
    have hv : n.val = s.book.next := Book.fresh_val hb
    have free : t.heads n = none := ok.fresh n hv.ge
    simp only [holding, hn]
    unfold Law.nest; simp only [toTokens, hf, hn]
    show Cpl serves (sample (voidLaw ρ) >>= _) (sample (voidLaw ρ) >>= _)
    refine cpl_bind fun v => ?_
    have hl : s.lost = false := by simpa using (of_decide_eq_true hd).1
    cases v
    · by_cases hL : Leads i S
      · simp only [Bool.false_eq_true, ↓reduceIte, hL]
        intro g
        show Eqv _ _ _ (fixed g ((fun h => (some (h.d, fun a => encode ρ.nu (h.D a)), lead₁ serves s n i S h)) <$> sample (H s.k.A)))
          ((t.head H n).map fun r => (some (r.1.d, fun a => encode ρ.nu (r.1.D a)), down (made₁ s n (some (i, S))), r.2))
        rw [Hop.fixed_map, fixed_sample, head_none free, PMF.map_comp, show H s.k.A = H t.A from by rw [ok.A]]
        refine eqv_map fun h _ => ⟨rfl, ?_⟩
        by_cases sv : ∀ k, serves (h.d k)
        · have e : (lead₁ serves s n i S h).lost = false := by simp [lead₁, sv]
          refine .inl ⟨fun k => (by simp [e] at k), fun _ => ⟨?_, ok.made hb (x := some (i, S)) (fun y e => by cases e; exact hi)
            rfl rfl rfl ⟨ok.served.1, fun θ y e k => ?_⟩ (fun θ y e => ?_) (fun _ _ _ _ => by simp) (fun θ c => update_of_ne c ..) rfl⟩⟩
          · show down (made₁ s n (some (i, S))) = down (lead₁ serves s n i S h)
            simp only [down, made₁, lead₁, hl]; simp [sv]
          · by_cases c : θ = n
            · subst c; simp at e; subst e; exact sv k
            · exact ok.served.2 θ y (by simpa [c] using e) k
          · by_cases c : θ = n
            · subst c; simp [lead₁] at e ⊢; exact e
            · simp only [Function.comp_apply, lead₁, update_of_ne c] at e ⊢; exact ok.heads θ y e
        · exact .inr ⟨by simp [Dead, lead₁, sv], .inr fun k => sv (k.2 n h (by simp))⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, hL]
        show Cpl serves ((fun b => (some (shown s.k.A b), plain₁ s n i S b)) <$> sample (bodies ρ true))
          ((fun b => (some (shown s.k.A b), down (plain₁ s n i S b), t)) <$> sample (bodies ρ true))
        refine cpl_map fun b => ⟨rfl, .inl (rel_down fun _ => ok.made hb (x := some (i, S)) (fun y e => by cases e; exact hi) rfl rfl
          rfl ok.served (fun θ y e => ok.heads θ y e) (fun _ _ e l => by cases e; exact (hL l).elim) (fun _ _ => rfl) rfl)⟩
    · show Cpl serves (pure (none, made₁ s n none)) (pure (none, down (made₁ s n none), t))
      exact cpl_pure (rel_down fun _ => ok.made hb (x := none) nofun rfl rfl rfl ok.served (fun θ y e => ok.heads θ y e) nofun
        (fun _ _ => rfl) rfl)
end Rime.Mldsa87.Box
