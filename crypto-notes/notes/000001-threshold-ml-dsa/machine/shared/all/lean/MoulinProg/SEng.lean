import MoulinProg.KEngine
import MoulinProg.PEngine
import MoulinProg.SPlug
import MoulinProg.SBase
/-! The engine of all kinds of runs. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.JCode Classical

theorem kind_cases {R : Par} {i : Place} {hd : Vec} (h : Params R i hd) :
    (rd hd 1 = 4 ∧ R.pk) ∨ (rd hd 1 = 3 ∧ ¬ R.pk ∧ R.kind = .reshare) ∨ (rd hd 1 ≠ 4 ∧ rd hd 1 ≠ 3 ∧ ¬ R.pk ∧ R.kind ≠ .reshare ∧ Val.KB R) := by
  rw [h.par.1]
  unfold kindOf Par.pk Val.KB
  cases R.kind <;> by_cases k : R.kap = 0 <;> simp [k]
/-- The value for the kind of R. -/
noncomputable def byKind {α : Sort _} (R : Par) (a b c : α) : α := if R.pk then a else if R.kind = .reshare then b else c
theorem byKind_p {α : Sort _} {R : Par} {a b c : α} (h : R.pk) : byKind R a b c = a := if_pos h
theorem byKind_r {α : Sort _} {R : Par} {a b c : α} (h : ¬ R.pk) (k : R.kind = .reshare) : byKind R a b c = b := by
  rw [byKind, if_neg h, if_pos k]
theorem byKind_k {α : Sort _} {R : Par} {a b c : α} (h : ¬ R.pk) (k : R.kind ≠ .reshare) : byKind R a b c = c := by
  rw [byKind, if_neg h, if_neg k]
theorem kinds (R : Par) : R.pk ∨ (¬ R.pk ∧ R.kind = .reshare) ∨ (¬ R.pk ∧ R.kind ≠ .reshare ∧ Val.KB R) := by
  unfold Par.pk Val.KB
  cases R.kind <;> by_cases k : R.kap = 0 <;> simp [k]

noncomputable def eng : Engine (fun _ => True) j_size j_plan j_efirst j_enext where
  ep R := byKind R (packed.ep R) (engR.ep R) (engK.ep R)
  es R := byKind R (packed.es R) (engR.es R) (engK.es R)
  mx R := byKind R (packed.mx R) (engR.mx R) (engK.mx R)
  St o R := byKind R (packed.St o R) (engR.St o R) (engK.St o R)
  small R _ ok := by
    rcases kinds R with a | ⟨a, b⟩ | ⟨a, b, c⟩
    · simp only [byKind_p a]; exact packed.small R a ok
    · simp only [byKind_r a b]; exact engR.small R b ok
    · simp only [byKind_k a b]; exact engK.small R c ok
  size_spec O R i res hd _ ok hr h := by
    have s := h.size
    rcases kind_cases h with ⟨e, a⟩ | ⟨e, a, b⟩ | ⟨e, _, a, b, c⟩
    · simp only [byKind_p a]
      vc_start; vc_split
      · vc_call packed.size_spec O R i res hd a ok hr h; vc; assumption
      · omega
    · simp only [byKind_r a b]
      vc_start; vc_split
      · omega
      · vc_call engR.size_spec O R i res hd b ok hr h; vc; assumption
    · simp only [byKind_k a b]
      vc_start; vc_split
      · omega
      · vc_call engK.size_spec O R i res hd c ok hr h; vc; assumption
  plan_spec O R i r rc pl hd _ ok h hr h9 hz := by
    have s := h.size
    have z : pl.size = 2320 := by rw [hz, size_zeros]
    rcases kind_cases h with ⟨e, a⟩ | ⟨e, a, b⟩ | ⟨e, _, a, b, c⟩
    · vc_start; vc_split
      · vc_call packed.plan_spec O R i r rc pl hd a ok h hr h9 hz; vc; assumption
      · omega
    · vc_start; vc_split
      · omega
      · vc_call engR.plan_spec O R i r rc pl hd b ok h hr h9 hz; vc; assumption
    · vc_start; vc_split
      · omega
      · vc_call engK.plan_spec O R i r rc pl hd c ok h hr h9 hz; vc; assumption
  frame o R i s key k tr hd px sx px' sx' := by
    rcases kinds R with a | ⟨a, b⟩ | ⟨a, b, c⟩
    · simp only [byKind_p a]; exact packed.frame o R i s key k tr hd px sx px' sx'
    · simp only [byKind_r a b]; exact engR.frame o R i s key k tr hd px sx px' sx'
    · simp only [byKind_k a b]; exact engK.frame o R i s key k tr hd px sx px' sx'
  first_spec O o T R i rid v key k px sx res hd ks _ h hk hr hx z1 z2 := by
    have s := h.size
    have s' := hk.size
    rcases kind_cases h.toParams with ⟨e, a⟩ | ⟨e, a, b⟩ | ⟨e, _, a, b, c⟩
    · simp only [byKind_p a] at h ⊢
      vc_start; vc_split
      · vc_call packed.first_spec O o T R i rid v key k px sx res hd ks a h hk hr hx z1 z2; vc; assumption
      · omega
    · simp only [byKind_r a b] at h ⊢
      vc_start; vc_split
      · omega
      · vc_call engR.first_spec O o T R i rid v key k px sx res hd ks b h hk hr hx z1 z2; vc; assumption
    · simp only [byKind_k a b] at h ⊢
      vc_start; vc_split
      · omega
      · vc_call engK.first_spec O o T R i rid v key k px sx res hd ks c h hk hr hx z1 z2; vc; assumption
  next_spec O o T R i rid v key k ts y rc c ok px sx res hd ks rho inp ix _ h hk hs hl h9 hy hr hx hrho e1 e2 e3 hD := by
    have s := h.size
    have s' := hk.size
    have s2 := hy.size
    have s3 : rho.size = 32 := by rw [size_of_toList hrho]; simp [rhoBytes, tab]
    intro x ts' m
    rcases kind_cases h.toParams with ⟨e, a⟩ | ⟨e, a, b⟩ | ⟨e, e', a, b, g⟩
    · simp only [byKind_p a] at h hs ⊢
      have g := packed.next_spec O o T R i rid v key k ts y rc c ok px sx res hd ks rho inp ix a h hk hs hl h9 hy hr hx hrho e1 e2 e3 hD
      dsimp only at g
      vc_start; vc_step 1; vc_split
      · vc_call g; vc; assumption
      · omega
    · simp only [byKind_r a b] at h hs ⊢
      have g := engR.next_spec O o T R i rid v key k ts y rc c ok px sx res hd ks rho inp ix b h hk hs hl h9 hy hr hx hrho e1 e2 e3 hD
      dsimp only at g
      vc_start; vc_step 1; vc_split
      · omega
      · vc_split
        · vc_call g; vc; assumption
        · omega
    · simp only [byKind_k a b] at h hs ⊢
      have g' := engK.next_spec O o T R i rid v key k ts y rc c ok px sx res hd ks rho inp ix g h hk hs hl h9 hy hr hx hrho e1 e2 e3 hD
      dsimp only at g'
      vc_start; vc_step 1; vc_split
      · omega
      · vc_split
        · omega
        · vc_call g'; vc; assumption
end Threshold.JPf
