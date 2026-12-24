import Refine.MoulinMajorityFull.Proof.CoordinatorLocal
import Refine.MoulinMajorityFull.Proof.Draw
import Refine.MoulinMajorityFull.Proof.GateBase
import Refine.MoulinMajorityFull.Proof.LocalRulesMeets
import Refine.MoulinMajorityFull.Proof.Quorum
import Refine.MoulinMajorityFull.Proof.SteerBase
import Refine.MoulinMajorityFull.Proof.Task
import Rust.MoulinMajorityFull.Funs.CoordinatorRun
open moulin_majority_full.coordinator moulin_majority_full.signing
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full

theorem meets_map {T T' L β : Type} {X : Tables} {line : L → Line} {kind : T → Halt → Prop} {kind' : T' → Halt → Prop}
    {R : T → L → β → Prop} {R' : T' → L → β → Prop} {c : Aeneas.Std.Result (T × L)} {p : Prg β} {l : Line}
    (g : T → T') (hm : Meets X line kind c p l R) (hk : ∀ t h, kind t h → kind' (g t) h)
    (hR : ∀ t L b, R t L b → R' (g t) L b) : Meets X line kind' (c >>= fun x => .ok (g x.1, x.2)) p l R' := by
  unfold Meets at hm ⊢
  intro hg
  have hm := hm hg
  rcases he : exec X p.run l with ⟨(h | b) | _ | _, l'⟩ <;> rw [he] at hm
  · obtain ⟨t, L', hc, hl, h3⟩ := hm; exact ⟨g t, L', by rw [hc, Aeneas.Std.bind_tc_ok], hl, hk _ _ h3⟩
  · obtain ⟨t, L', hc, hl, h3⟩ := hm; exact ⟨g t, L', by rw [hc, Aeneas.Std.bind_tc_ok], hl, hR _ _ _ h3⟩
  · intro ho; obtain ⟨t, L', hc, hl, h, h3⟩ := hm ho; exact ⟨g t, L', by rw [hc, Aeneas.Std.bind_tc_ok], hl, h, hk _ _ h3⟩
  · trivial

section
variable [X : MoulinMajority.Rust.Ext]
theorem carry_online (d : Relay) (w : Signing) : carry d (.Signing w) = (carry_on d w >>= fun x =>
    .ok ((match x.1 with | .Ok v => .Ok (Finished.Signing v) | .Err e => .Err e : core.result.Result Finished End), x.2)) := by
  unfold carry
  refine congrArg (carry_on d w >>= ·) (funext fun x => ?_)
  obtain ⟨r, d'⟩ := x
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

end

theorem meets_spec_bind {T L α β : Type} {X : Tables} {line : L → Line} {kind : T → Halt → Prop} {R : T → L → β → Prop}
    {c₀ : Aeneas.Std.Result α} {Q : α → Prop} {f : α → Aeneas.Std.Result (T × L)} {p : Prg β} {l : Line}
    (h₀ : c₀ ⦃ x => Q x ⦄) (h : ∀ x, Q x → Meets X line kind (f x) p l R) : Meets X line kind (c₀ >>= f) p l R := by
  obtain ⟨x, e, hx⟩ := spec_imp_exists h₀
  rw [e, Aeneas.Std.bind_tc_ok]
  exact h x hx

theorem meets_fmap {T L β γ : Type} {X : Tables} {line : L → Line} {kind : T → Halt → Prop} {R : T → L → β → Prop}
    {R' : T → L → γ → Prop} {c : Aeneas.Std.Result (T × L)} {p : Prg β} {l : Line} (g : β → γ)
    (h : Meets X line kind c p l R) (hR : ∀ t L b, R t L b → R' t L (g b)) : Meets X line kind c (g <$> p) l R' := by
  have e : (c >>= fun x => Aeneas.Std.Result.ok (x.1, x.2)) = c := by
    simp only [Prod.mk.eta]; exact bind_pure c
  rw [map_eq_bind_pure_comp, ← e]
  exact meets_bind h (fun t L₁ a hR' => meets_pure rfl rfl (hR _ _ _ hR')) fun t L₁ h hk => ⟨t, rfl, hk⟩

theorem named_class (k : Moulin.Proof.Class) (n : Usize) (hn : n.val = Draw.classNo k) (h32 : k = .c32) :
    params.named n ⦃ r => ∃ c, r = some c ∧ ClassReads c k ⦄ :=
  spec_mono (named_spec n) fun r hr => by
    subst h32
    simp only [Draw.classNo] at hn; simp only [hn, if_true] at hr; exact ⟨_, hr, classes_read⟩

theorem meets_then {T₁ T L β : Type} {X : Tables} {line : L → Line} {kind₁ : T₁ → Halt → Prop} {kind : T → Halt → Prop}
    {R₁ : T₁ → L → β → Prop} {R : T → L → β → Prop} {c₁ : Aeneas.Std.Result (T₁ × L)} {k : T₁ × L → Aeneas.Std.Result (T × L)}
    {p : Prg β} {l : Line} (h₁ : Meets X line kind₁ c₁ p l R₁)
    (hok : ∀ t L₁ a, R₁ t L₁ a → ∃ t', k (t, L₁) = .ok (t', L₁) ∧ R t' L₁ a)
    (herr : ∀ t L₁ h, kind₁ t h → ∃ t', k (t, L₁) = .ok (t', L₁) ∧ kind t' h) :
    Meets X line kind (c₁ >>= k) p l R := by
  unfold Meets at h₁ ⊢
  intro hg
  have h₁ := h₁ hg
  rcases he : exec X p.run l with ⟨(h | b) | _ | _, l'⟩ <;> rw [he] at h₁
  · obtain ⟨t, L', hc, hl, h3⟩ := h₁; obtain ⟨t', hk, h4⟩ := herr t L' h h3
    exact ⟨t', L', by rw [hc, Aeneas.Std.bind_tc_ok, hk], hl, h4⟩
  · obtain ⟨t, L', hc, hl, h3⟩ := h₁; obtain ⟨t', hk, h4⟩ := hok t L' b h3
    exact ⟨t', L', by rw [hc, Aeneas.Std.bind_tc_ok, hk], hl, h4⟩
  · intro ho; obtain ⟨t, L', hc, hl, h, h3⟩ := h₁ ho; obtain ⟨t', hk, h4⟩ := herr t L' h h3
    exact ⟨t', L', by rw [hc, Aeneas.Std.bind_tc_ok, hk], hl, h, h4⟩
  · trivial

end Refine.MoulinMajorityFull.Coordinator
