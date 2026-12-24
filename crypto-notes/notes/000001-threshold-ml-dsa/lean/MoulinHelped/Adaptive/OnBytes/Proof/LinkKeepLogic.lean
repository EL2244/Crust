-- Counterpart under static corruption: `MoulinHelped.Proof.LinkKeepLogic`.
import Shared.Games.Base.Mean
import MoulinHelped.Adaptive.OnBytes.Proof.LinkKeepInv
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Keep
open Classical Finset Function Shared.Games Moulin.Proof Common
attribute [local instance] noBad
variable {G : Setup} {α β ι : Type} {k : Kit G} {g : Fix'} {s : Wires G} {σ : Mach G}

theorem Runs.mono {P P' : β → Mach G → Prop} {p : Prog (Vault G) Vault.Reply β} (h : Runs k g P p σ) (u : ∀ b σ, P b σ → P' b σ) :
    Runs k g P' p σ := by
  induction p generalizing σ with
  | ret b => exact u _ _ h
  | draw q f ih => exact fun b => ih b (h b)
  | ask x f ih => exact ⟨h.1, fun y σ' d e => ih y (h.2 y σ' d e)⟩
theorem Runs.bind {P : β → Mach G → Prop} {p : Prog (Vault G) Vault.Reply α} {f : α → Prog (Vault G) Vault.Reply β}
    (h : Runs k g (fun a σ' => Runs k g P (f a) σ') p σ) : Runs k g P (p.bind f) σ := by
  induction p generalizing σ with
  | ret b => exact h
  | draw q f ih => exact fun b => ih b (h b)
  | ask x f ih => exact ⟨h.1, fun y σ' d e => ih y (h.2 y σ' d e)⟩
variable (k g) in
def Ok (p : W G β) (s : Wires G) (σ : Mach G) (Q : β → Wires G → Mach G → Prop) : Prop := ¬ Excused σ →
  Runs k g (fun (y : Option β × Wires G) σ' => ¬ Excused σ' ∧ y.1.elim (Inv k g y.2 σ') (Q · y.2 σ')) (p s) σ
variable {Q : β → Wires G → Mach G → Prop}
theorem ok_mono {p : W G β} {Q' : β → Wires G → Mach G → Prop} (h : Ok k g p s σ Q)
    (u : ∀ b s σ, ¬ Excused σ → Q b s σ → Q' b s σ) : Ok k g p s σ Q' := fun e => (h e).mono fun y _ r =>
  ⟨r.1, by rcases y with ⟨_ | b, s⟩; exacts [r.2, u _ _ _ r.1 r.2]⟩
theorem ok_pure {b : β} (h : ¬ Excused σ → Q b s σ) : Ok k g (pure b) s σ Q := fun e => ⟨e, h e⟩
theorem ok_fail (h : ¬ Excused σ → Inv k g s σ) : Ok k g (failure : W G β) s σ Q := fun e => ⟨e, h e⟩
theorem ok_bind {p : W G α} {f : α → W G β} (h : Ok k g p s σ fun a s' σ' => Ok k g (f a) s' σ' Q) : Ok k g (p >>= f) s σ Q :=
  fun e => Runs.bind ((h e).mono fun y _ r => by
    rcases y with ⟨_ | a, s⟩
    exacts [r, r.2 r.1])
theorem ok_then {p : W G α} {f : α → W G β} {P : α → Wires G → Mach G → Prop} (h : Ok k g p s σ P)
    (u : ∀ a s' σ', ¬ Excused σ' → P a s' σ' → Ok k g (f a) s' σ' Q) : Ok k g (p >>= f) s σ Q := ok_bind (ok_mono h u)
theorem ok_map {p : W G α} {f : α → β} (h : Ok k g p s σ fun a => Q (f a)) : Ok k g (f <$> p) s σ Q :=
  ok_then (f := fun a => pure (f a)) h fun _ _ _ _ r => ok_pure fun _ => r
theorem ok_assume {p : W G β} (h : ¬ Excused σ → Ok k g p s σ Q) : Ok k g p s σ Q := fun e => h e e
theorem ok_get {f : Wires G → W G β} (h : Ok k g (f s) s σ Q) : Ok k g (get >>= f) s σ Q := h
theorem ok_set {s' : Wires G} {f : Unit → W G β} (h : Ok k g (f ()) s' σ Q) : Ok k g (set s' >>= f) s σ Q := h
theorem ok_modify {u : Wires G → Wires G} {f : Unit → W G β} (h : Ok k g (f ()) (u s) σ Q) : Ok k g (modify u >>= f) s σ Q := h
theorem ok_down {x : Vault G} {Q : x.Reply → Wires G → Mach G → Prop} (h : ∀ y σ', Does k g x σ y σ' → ¬ Excused σ' → Q y s σ')
    (b : IsEnc x → σ.1.2.2.bad = false := by rintro ⟨_, _, ⟨⟩⟩) : Ok k g (down x) s σ Q := fun _ => ⟨b, fun y σ' d e => ⟨e, h y σ' d e⟩⟩
theorem ok_need {p : Prop} {f : Unit → W G β} (i : Inv k g s σ) (h : p → Ok k g (f ()) s σ Q) : Ok k g (need' p >>= f) s σ Q := by
  unfold need'; split_ifs with c
  exacts [h c, ok_fail fun _ => i]
theorem ok_mapM {f : ι → W G α} (P : List (ι × α) → Wires G → Mach G → Prop) (l : List ι)
    (step : ∀ done i rest s σ, l = done.map (·.1) ++ i :: rest → P done s σ → Ok k g (f i) s σ fun a => P (done ++ [(i, a)]))
    (h : P [] s σ) : Ok k g (l.mapM f) s σ fun out s' σ' => out.length = l.length ∧ P (l.zip out) s' σ' := by
  suffices u : ∀ rest done s σ, l = done.map (·.1) ++ rest → P done s σ →
      Ok k g (rest.mapM f) s σ fun out s' σ' => out.length = rest.length ∧ P (done ++ rest.zip out) s' σ' by simpa using u l [] s σ rfl h
  intro rest; induction rest with
  | nil => intro done s σ _ h; exact ok_pure fun _ => by simpa using h
  | cons i rest ih =>
    intro done s σ e h
    rw [List.mapM_cons]
    refine ok_then (step done i rest s σ e h) fun a s' σ' _ r => ok_then (ih (done ++ [(i, a)]) s' σ' (by simpa using e) r)
      fun out _ _ _ r => ok_pure fun _ => ⟨by simp [r.1], by simpa using r.2⟩
theorem ok_each {f : ι → W G α} (P : Wires G → Mach G → Prop) (l : List ι)
    (step : ∀ i ∈ l, ∀ s σ, P s σ → Ok k g (f i) s σ fun _ => P) (h : P s σ) : Ok k g (l.mapM f) s σ fun _ => P :=
  ok_mono (ok_mapM (fun _ => P) l (fun _ i _ s σ e r => step i (by simp [e]) s σ r) h) fun _ _ _ _ r => r.2
theorem ok_filterM {f : ι → W G Bool} (P : Wires G → Mach G → Prop) (R : ι → Prop) (l : List ι)
    (step : ∀ i ∈ l, ∀ s σ, P s σ → Ok k g (f i) s σ fun b s σ => P s σ ∧ (b = false → R i)) (h : P s σ) :
    Ok k g (l.filterM f) s σ fun out s σ => P s σ ∧ ∀ i ∈ l, i ∉ out → R i := by
  suffices u : ∀ rest acc s σ, rest ⊆ l → P s σ → Ok k g (List.filterAuxM f rest acc) s σ fun out s σ =>
      P s σ ∧ acc ⊆ out ∧ ∀ i ∈ rest, i ∉ out → R i by
    unfold List.filterM
    exact ok_then (u l [] s σ (fun _ m => m) h) fun out _ _ _ r => ok_pure fun _ => ⟨r.1, fun i m n => r.2.2 i m (by simpa using n)⟩
  intro rest; induction rest with
  | nil => exact fun acc s σ _ h => ok_pure fun _ => ⟨h, fun _ m => m, by simp⟩
  | cons i rest ih =>
    intro acc s σ e h
    rw [List.filterAuxM]
    refine ok_then (step i (e (by simp)) s σ h) fun b s' σ' _ r => ok_mono (ih _ s' σ' (fun _ m => e (by simp [m])) r.1)
      fun out _ _ _ u => ⟨u.1, fun x m => u.2.1 (by cases b <;> simp [m]), fun x m n => ?_⟩
    rcases List.mem_cons.1 m with rfl | m
    · cases b
      exacts [r.2 rfl, (n (u.2.1 (by simp))).elim]
    · exact u.2.2 x m n
end MoulinHelped.Adaptive.OnBytes.Linking.Keep
