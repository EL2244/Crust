import Refine.MoulinMajorityFull.Proof.LocalRulesEnds
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)
variable {G : MoulinMajority.Setup} {T T₁ L β γ : Type} {X : Tables} {line : L → Line}

theorem meets_pure {kind : T → Halt → Prop} {R : T → L → β → Prop} {c : Aeneas.Std.Result (T × L)} {l : Line} {a : β}
    {t : T} {L' : L} (hc : c = .ok (t, L')) (hl : line L' = l) (hR : R t L' a) : Meets X line kind c (pure a) l R :=
  fun _ => ⟨t, L', hc, hl, hR⟩
theorem meets_halt {kind : T → Halt → Prop} {R : T → L → β → Prop} {c : Aeneas.Std.Result (T × L)} {l : Line} {h : Halt}
    {t : T} {L' : L} (hc : c = .ok (t, L')) (hl : line L' = l) (hk : kind t h) : Meets X line kind c (halt h) l R :=
  fun _ => ⟨t, L', hc, hl, hk⟩
theorem meets_of_ends {kind : T → Halt → Prop} {R : T → L → β → Prop} {c : Aeneas.Std.Result (T × L)} {p : Prg β}
    {l l' : Line} {a : β} (he : EndsP X p l (.ok a) l') {t : T} {L' : L} (hc : c = .ok (t, L')) (hl : line L' = l')
    (hR : R t L' a) : Meets X line kind c p l R := by
  unfold Meets; intro _; rw [he.1]; exact ⟨t, L', hc, hl, hR⟩
theorem meets_weaken {kind kind' : T → Halt → Prop} {R R' : T → L → β → Prop} {c : Aeneas.Std.Result (T × L)}
    {p : Prg β} {l : Line} (hm : Meets X line kind c p l R) (hk : ∀ t h, kind t h → kind' t h)
    (hR : ∀ t L' b, R t L' b → R' t L' b) : Meets X line kind' c p l R' := by
  unfold Meets at hm ⊢
  intro hg
  have hm := hm hg
  rcases he : exec X p.run l with ⟨(h | b) | _ | _, l'⟩ <;> rw [he] at hm
  · obtain ⟨t, L', h1, h2, h3⟩ := hm; exact ⟨t, L', h1, h2, hk _ _ h3⟩
  · obtain ⟨t, L', h1, h2, h3⟩ := hm; exact ⟨t, L', h1, h2, hR _ _ _ h3⟩
  · intro ho; obtain ⟨t, L', h1, h2, h, h3⟩ := hm ho; exact ⟨t, L', h1, h2, h, hk _ _ h3⟩
  · trivial

theorem pointsAsked_prg_bind (X : Tables) (x : Prg γ) (f : γ → Prg β) (l : Line) :
    pointsAsked X (x >>= f).run l = pointsAsked X x.run l ++ match exec X x.run l with
      | (.ok (.ok a), l') => pointsAsked X (f a).run l' | _ => [] := by
  rw [ExceptT.run_bind, pointsAsked_bind]
  rcases exec X x.run l with ⟨(e | a) | _ | _, l'⟩ <;> rfl

theorem meets_bind {kind₁ : T₁ → Halt → Prop} {kind : T → Halt → Prop} {R₁ : T₁ → L → γ → Prop} {R : T → L → β → Prop}
    {c₁ : Aeneas.Std.Result (T₁ × L)} {k : T₁ → L → Aeneas.Std.Result (T × L)} {p : Prg γ} {f : γ → Prg β} {l : Line}
    (h₁ : Meets X line kind₁ c₁ p l R₁)
    (hok : ∀ t L₁ a, R₁ t L₁ a → Meets X line kind (k t L₁) (f a) (line L₁) R)
    (herr : ∀ t L₁ h, kind₁ t h → ∃ t', k t L₁ = .ok (t', L₁) ∧ kind t' h) :
    Meets X line kind (c₁ >>= fun x => k x.1 x.2) (p >>= f) l R := by
  unfold Meets at h₁ ⊢
  intro hg
  have ha := pointsAsked_prg_bind X p f l
  have h₁ := h₁ fun z hz => hg z (by rw [ha]; exact List.mem_append_left _ hz)
  rw [exec_prg_bind]
  rcases he : exec X p.run l with ⟨(h | a) | _ | _, l'⟩ <;> rw [he] at h₁ ha
  · obtain ⟨t, L₁, hc, hl, hk⟩ := h₁
    obtain ⟨t', hk', hkind⟩ := herr t L₁ h hk
    exact ⟨t', L₁, by rw [hc, Aeneas.Std.bind_tc_ok, hk'], hl, hkind⟩
  · obtain ⟨t, L₁, hc, hl, hR⟩ := h₁
    have hm := hok t L₁ a hR
    unfold Meets at hm
    rw [hl] at hm
    rw [hc, Aeneas.Std.bind_tc_ok]
    exact hm fun z hz => hg z (by rw [ha]; exact List.mem_append_right _ hz)
  · intro ho
    obtain ⟨t, L₁, hc, hl, h, hk⟩ := h₁ ho
    obtain ⟨t', hk', hkind⟩ := herr t L₁ h hk
    exact ⟨t', L₁, by rw [hc, Aeneas.Std.bind_tc_ok, hk'], hl, h, hkind⟩
  · trivial

theorem meets_run_bind {kind₁ : T₁ → Halt → Prop} {kind : T → Halt → Prop} {R₁ : T₁ → L → γ × Here G → Prop}
    {R : T → L → β × Here G → Prop} {c₁ : Aeneas.Std.Result (T₁ × L)} {k : T₁ → L → Aeneas.Std.Result (T × L)}
    {x : Run G γ} {f : γ → Run G β} {H : Here G} {l : Line}
    (h₁ : Meets X line kind₁ c₁ (x.run H) l R₁)
    (hok : ∀ t L₁ a H₁, R₁ t L₁ (a, H₁) → Meets X line kind (k t L₁) ((f a).run H₁) (line L₁) R)
    (herr : ∀ t L₁ h, kind₁ t h → ∃ t', k t L₁ = .ok (t', L₁) ∧ kind t' h) :
    Meets X line kind (c₁ >>= fun x => k x.1 x.2) ((x >>= f).run H) l R := by
  rw [StateT.run_bind]
  exact meets_bind h₁ (fun t L₁ a hR => hok t L₁ a.1 a.2 hR) herr
end Refine.MoulinMajorityFull
