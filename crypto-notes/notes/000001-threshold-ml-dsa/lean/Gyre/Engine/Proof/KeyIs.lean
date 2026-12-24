import Gyre.Engine.Proof.Apart
import Gyre.Engine.Proof.After
/-! # The stored key is the drawn key -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset Polynomial

theorem keyIs : KeyIs := by
  intro p Γ G H E g N π ω₁ ω₂ k δ s i name hp L hh hs hg
  obtain ⟨s₁, F⟩ := hh.final G hp
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hs
  have hd := stored_mem (F.ext.stored hv)
  obtain ⟨M, hM, eS⟩ := F.key_sid
  rw [F.ext.born_get hg] at hM
  cases hM
  obtain ⟨-, x, hx, hxv, -⟩ := F.basic.stored i name v hd
  obtain ⟨-, hst, -⟩ := F.basic.keyPoly_spec natural G hp F.luck hd ω₁
  obtain ⟨eU, -, -, a, tr, -⟩ := F.batch G hp (b := π.key) List.mem_cons_self
  -- the member that stored is locked, at the record's transcript
  obtain ⟨D, h, V, e⟩ := ne_nil_of_kind (Γ := Γ) (H := H) (E := E) (sid := (.keygen, name.members)) (V := name.view)
    (by rw [kind_eq natural G ω₁, hst]; simp [Plan.front])
  have kind : ((bare Γ H E (.keygen, name.members) D).run V).1.front.1 = 7 := by
    rw [← skeleton_dealt _ D h, ← e, kind_eq natural G ω₁, hst]; rfl
  have lk : (skeleton Γ H E (.keygen, name.members) x.view).2 = true := by
    rw [hxv, e, skeleton_dealt]
    obtain ⟨b, hb⟩ := st_run (pre_bare (Γ := Γ) (H := H) (E := E) (.keygen, name.members) D) V
    by_contra hl
    simp only [St, hl] at hb
    generalize ((bare Γ H E (.keygen, name.members) D).run V).1 = c at kind hb
    cases c <;> first | exact hb.elim | cases kind
  obtain ⟨L₀, hL₀, a₀⟩ := exists_lockedAt lk
  have eL : π.key.view = L₀ := by
    rw [eU, eS]; exact F.basic.lockView_eq natural G hp F.luck hx hL₀ a₀
  have tv := F.inv.locked _ i x hx lk
  obtain ⟨D', h', V₀, o₀, e₀, a₁, a₂, -⟩ := a₀.shape
  obtain ⟨U, hU⟩ := hL₀
  rw [hxv, e, e₀] at hU
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (D' = D ∧ h' = h) ∧ V₀ ++ [.shown o₀] ++ U = V := by simpa using hU
  rw [hxv, e] at tv
  have ec := clear_eq (H := H) (E := E) natural G ω₁ (.keygen, name.members) D' h'
  have flag (W : View p) := (congrArg Prod.snd (ec W)).trans
    (congrArg Prod.snd (skeleton_bare (H := H) (E := E) natural G ω₁ (.keygen, name.members) (.dealt D' h' :: W))).symm
  have tv : (clear Γ H E ω₁ (.keygen, name.members) D' h' fun i =>
    ((Task.keygen : Task p).keyPoly Γ H E ω₁ i).eval 0).True (V₀ ++ [.shown o₀] ++ U) := tv
  have l₁ := (flag (V₀ ++ [Event.shown o₀])).trans ((congrArg Prod.snd (skeleton_dealt _ D' h' _)).trans a₂)
  have l₂ := (flag V₀).trans ((congrArg Prod.snd (skeleton_dealt _ D' h' _)).trans a₁)
  obtain ⟨-, after⟩ := keygen_after (V₀ := V₀ ++ [Event.shown o₀]) (h := ⟨l₁, by rw [List.dropLast_concat]; exact l₂⟩)
  have em : materialOf ω₁ π.key =
      (walk (keyPrepare fun i => tapeClear ω₁ name.members D' h' (2944 + i)) (V₀ ++ [.shown o₀])).join := by
    simp only [materialOf, eL, e₀, eS]
  have fin : ((keyRest E (materialOf ω₁ π.key)).run U).1 = .store name.rho name.t fun c => (keyPoly Γ H E ω₁ name c).eval 0 := by
    rw [em]
    refine (congrArg Prod.fst (after U)).symm.trans ((congrArg Prod.fst (ec _)).trans ?_)
    rw [← e, hst]; rfl
  have tU : (keyRest E (materialOf ω₁ π.key)).True U := by
    have := tv.suffix
    have e₁ := congrArg Prod.fst (after [])
    rw [List.append_nil] at e₁
    rw [em]
    exact (congrArg (fun c : Plan Fq => c.True U) e₁).mp this
  cases hm : materialOf ω₁ π.key with
  | none => rw [hm, keyRest_none] at fin; cases fin
  | some mat =>
    have := L.key tr (by simp [hm])
    rw [this] at fin tU
    rcases keyRest_some E k.material U with ⟨-, c⟩ | ⟨-, c⟩ | ⟨_, -, c⟩ | ⟨o, o', rfl, c⟩ | c
    · rw [fin] at c; cases c
    · rw [fin] at c; cases c
    · rw [fin] at c; cases c
    · rw [fin] at c
      injection c with c₁ c₂ c₃
      have r := (keyRest_true E _ o o' tU).2.2
      have r' := Circuit.Main.generates.2 E k
      rw [r] at r'
      injection r' with r₁ r₂
      exact ⟨c₁.trans r₁, c₂.trans r₂, c₃⟩
    · rw [fin] at c; cases c
end Gyre.Engine
