import NilasRoot.Proof.Flat
/-! # The approvers: the form of each step, and what their record shows -/
noncomputable section
namespace NilasRoot
open Classical Function Common Common.Ladder
variable {Y : Join} {Q τ α : Type} {R : Q → Type}

/-! ## The steps, under any host that answers oracle calls with no change of state -/
section
variable (H : (y : (Y.S.sum Y.Z₁).Z ⊕ Y.root.Q ⊕ Y.leaf.Q) → τ → Prog Q R (Below Y y × τ))
theorem desk_root (x : Y.root.Q) (u : Desk Y) (t : τ) : (desk (.root x) u).serve H t =
    if ∀ a ∈ Y.root.names x, Y.free a.2 then (fun r => ((some r.1, u), r.2)) <$> H (.inr (.inl x)) t else pure ((none, u), t) := by
  rw [desk]; split_ifs <;> rfl
theorem desk_leaf (x : Y.leaf.Q) (u : Desk Y) (t : τ) :
    (desk (.leaf x) u).serve H t = (fun r => ((r.1, u), r.2)) <$> H (.inr (.inr x)) t := rfl
theorem desk_approve (g : (z : (Y.S.sum Y.Z₁).Z) → Prog Q R ((Y.S.sum Y.Z₁).V z)) (e : ∀ z t, H (.inl z) t = (·, t) <$> g z)
    (x : Y.root.Q) (c : Y.leaf.Cert) (u : Desk Y) (t : τ) : (desk (.approve x c) u).serve H t =
    (Y.root.names x).elim (pure ((none, u), t)) fun a => (approves u.input x c a.2).via g >>= fun o =>
      o.elim (pure ((none, u), t)) fun f => (fun r => ((some r.1,
        if Y.root.took x r.1 then ⟨u.input, ⟨x, c, f⟩ :: u.passes⟩ else u), r.2)) <$> H (.inr (.inl x)) t := by
  rw [desk]
  cases Y.root.names x with
  | none => rfl
  | some m =>
    simp only [Option.elim_some]
    rw [serve_bind, serve_via (fun z => call (R := Below Y) (Sum.inl z)) H g t (fun z => (bind_ret _).trans (e z t)),
      bind_map_left]
    refine congrArg _ (funext fun o => ?_)
    cases o <;> rfl
end

/-! ## The record -/
theorem onLeaf_bind {β : Type} (p : (Y.S.sum Y.Z₁).Code α) (k : α → (Y.S.sum Y.Z₁).Code β) :
    onLeaf (p >>= k) = onLeaf p >>= fun a => onLeaf (k a) := via_bind ..
/-- Each recorded certificate is on a list that an approver holds, the verifier reads its fields, and its test of the
vouches is decided by the table. -/
def Good (u : Desk Y) (T : Tab Y.all.V) : Prop := ∀ p ∈ u.passes, Y.holds u.input p.move p.cert ∧
  (∀ a ∈ Y.root.names p.move, Y.read a.2 = some (Y.view p.fields)) ∧ Decides T (onLeaf (Y.leaf.check p.cert)) (some p.fields)
theorem Good.mono {u : Desk Y} {T T'} (g : Good u T) (e : Extends T T') : Good u T' :=
  fun p hp => ⟨(g p hp).1, (g p hp).2.1, (g p hp).2.2.mono e⟩
theorem approves_good (ok : Y.Ok) (i x c m T) : ∀ r ∈ (lawWith (ans Y.all.ν) (onLeaf (approves i x c m)) T).support, ∀ f,
    r.1 = some f → Y.holds i x c ∧ Y.read m = some (Y.view f) ∧ Decides r.2 (onLeaf (Y.leaf.check c)) (some f) := by
  intro r hr f hf
  unfold approves at hr
  split_ifs at hr with h
  · rw [onLeaf_bind, lawWith_bind] at hr
    obtain ⟨⟨o, T'⟩, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    have d := decides_run _ (noDraw_via (ok.plain c) (by rintro (z | z) <;> exact fun _ => trivial)) T _ hb
    cases o with
    | none => have := leaves_support (P := (· = none)) (p := onLeaf (pure none)) rfl _ _ r hr; simp [this] at hf
    | some f' =>
      have l : Leaves (fun o => ∀ f, o = some f → f = f' ∧ Y.read m = some (Y.view f')) (onLeaf ((fun ok : Prop =>
          if ok then some f' else none) <$> (Y.forms x f' m).via fun z => call (Sum.inl z))) := by
        refine leaves_via (leaves_bind (leaves_via (ok.parses x f' m) _) fun b hb => ?_) _
        intro f e
        by_cases c : b
        · exact ⟨by simpa [c, eq_comm] using e, hb c⟩
        · simp [c] at e
      have := leaves_support l _ _ r hr f hf
      obtain ⟨rfl, e⟩ := this
      exact ⟨h, e, d.mono (extends_run _ _ _ r hr)⟩
  · have := leaves_support (P := (· = none)) (p := onLeaf (pure none)) rfl _ _ r hr; simp [this] at hf
theorem both_call (z) (s : Y.root.σ × Y.leaf.σ) : both (.inl z) s = (·, s) <$> onLeaf (call z) := rfl
theorem via_onLeaf (p : (Y.S.sum Y.Z₁).Code α) : p.via (fun z => onLeaf (Y := Y) (call z)) = onLeaf p :=
  congrArg p.via (funext fun _ => bind_ret _)
theorem step_good (ok : Y.Ok) (x s T) (g : Good s.1 T) :
    ∀ r ∈ (lawWith (ans Y.all.ν) (Y.game.answer x s) T).support, Good r.1.2.1 r.2 := by
  intro r hr
  have same {p : Y.all.Code (Two Y.all.V Y.game.R x × Y.game.σ)} {T'} (h : r ∈ (lawWith (ans Y.all.ν) p T').support)
      (e : Extends T T') (l : Leaves (·.2.1 = s.1) p) : Good r.1.2.1 r.2 := by
    rw [leaves_support l _ _ r h]; exact (g.mono e).mono (extends_run _ _ _ r h)
  have rf : Extends T T := fun _ _ h => h
  rcases x with z | x | x | ⟨x, c⟩
  · exact same hr rf fun _ => rfl
  · refine same hr rf ?_
    show Leaves _ (_ <$> (desk (.root x) s.1).serve both s.2)
    rw [desk_root]; split_ifs
    · exact leaves_map (leaves_all _ fun _ => rfl)
    · exact rfl
  · exact same hr rf (leaves_map (p := (desk (.leaf x) s.1).serve both s.2) (by rw [desk_leaf]; exact leaves_all _ fun _ => rfl))
  · change r ∈ (lawWith _ (_ <$> (desk (.approve x c) s.1).serve both s.2) T).support at hr
    rw [desk_approve both _ both_call] at hr
    cases e : Y.root.names x with
    | none => rw [e] at hr; exact same hr rf (by exact rfl)
    | some m =>
      rw [e, Option.elim_some, via_onLeaf, map_bind, lawWith_bind] at hr
      obtain ⟨⟨o, T'⟩, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
      have ex := extends_run _ _ _ _ hb
      cases o with
      | none => exact same hr ex (by exact rfl)
      | some f =>
        obtain ⟨a, b, d⟩ := approves_good ok _ x c m.2 T _ hb f rfl
        have l := leaves_support (P := fun y => y.2.1 = ⟨s.1.input, ⟨x, c, f⟩ :: s.1.passes⟩ ∨ y.2.1 = s.1)
          (leaves_map (leaves_all _ fun y => by dsimp only; split_ifs <;> simp)) _ _ r hr
        have ex' := extends_run _ _ _ r hr
        rcases l with l | l <;> rw [l]
        · intro p hp
          rcases List.mem_cons.1 hp with rfl | hp
          · exact ⟨a, fun _ h => (Option.some.inj (e.symm.trans h)) ▸ b, d.mono ex'⟩
          · exact ((g.mono ex).mono ex') p hp
        · exact (g.mono ex).mono ex'
end NilasRoot
