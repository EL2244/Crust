import Gyre.Records.Late.Proof.Translate
/-! # Later states extend earlier ones, and the invariant is kept -/
noncomputable section
namespace Gyre.Records.Late
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask program tape slice pick dealt)
open Gyre.Engine (Twin Valid)
variable {p : Setup} {κ : Kinds p} {Q Q' σ α β : Type} {R : Q → Type} {R' : Q' → Type}

section Leaves
theorem lv_pure {P : α → Prop} {a : α} (h : P a) : Leaves P (pure a : Prog Q R α) := h
theorem lv_bind {P : β → Prop} {c : Prog Q R α} {f : α → Prog Q R β} (h : ∀ a, Leaves P (f a)) : Leaves P (c >>= f) := by
  induction c with
  | ret a => exact h a
  | draw l k ih => exact fun b => ih b
  | ask x k ih => exact fun r => ih r
theorem lv_map {P : β → Prop} {c : Prog Q R α} {f : α → β} (h : ∀ a, P (f a)) : Leaves P (f <$> c) :=
  lv_bind fun a => lv_pure (h a)
theorem lv_mono {P P' : α → Prop} {c : Prog Q R α} (h : Leaves P c) (hP : ∀ a, P a → P' a) : Leaves P' c := by
  induction c with
  | ret a => exact hP a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem lv_via {P : α → Prop} {c : Prog Q R α} (h : Leaves P c) (f : (x : Q) → Prog Q' R' (R x)) : Leaves P (c.via f) := by
  induction c with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact lv_bind fun r => ih r (h r)
theorem lv_serve {P : α → Prop} {c : Prog Q R α} (h : Leaves P c) (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Leaves (fun y => P y.1) (c.serve k s) := by
  induction c generalizing s with
  | ret a => exact h
  | draw l k' ih => exact fun b => ih b (h b) s
  | ask x k' ih => exact lv_bind fun r => ih r.1 (h r.1) r.2
theorem lv_bind' {P : β → Prop} {P' : α → Prop} {c : Prog Q R α} {f : α → Prog Q R β} (hc : Leaves P' c)
    (h : ∀ a, P' a → Leaves P (f a)) : Leaves P (c >>= f) := by
  induction c with
  | ret a => exact h a hc
  | draw l k ih => exact fun b => ih b (hc b)
  | ask x k ih => exact fun r => ih r (hc r)
theorem lv_serve_inv {I : σ → Prop} (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (hk : ∀ x s, I s → Leaves (fun y => I y.2) (k x s))
    (c : Prog Q R α) {s : σ} (hs : I s) : Leaves (fun y => I y.2) (c.serve k s) := by
  induction c generalizing s with
  | ret a => exact hs
  | draw l k' ih => exact fun b => ih b hs
  | ask x k' ih => exact lv_bind' (hk x s hs) fun r hr => ih r.1 hr
end Leaves

/-- `y` extends `x`, and so on for states. -/
theorem Proc.Grows.refl (x : Proc κ) : x.Grows x :=
  ⟨rfl, rfl, rfl, rfl, fun _ h => ⟨h, rfl⟩, fun V h => ⟨V, h, rfl, rfl, List.prefix_refl _, rfl, rfl⟩⟩
theorem Proc.Grows.trans {x y z : Proc κ} (a : x.Grows y) (b : y.Grows z) : x.Grows z := by
  obtain ⟨a1, a2, a0, a3, a4, a5⟩ := a
  obtain ⟨b1, b2, b0, b3, b4, b5⟩ := b
  refine ⟨b1.trans a1, b2.trans a2, b0.trans a0, b3.trans a3, fun c hc => ?_, fun V hV => ?_⟩
  · obtain ⟨e1, e2⟩ := a4 c hc
    obtain ⟨e3, e4⟩ := b4 c e1
    exact ⟨e3, e4.trans e2⟩
  · obtain ⟨W, hW, w1, w2, w3, w4, w5⟩ := a5 V hV
    obtain ⟨U, hU, u1, u2, u3, u4, u5⟩ := b5 W hW
    exact ⟨U, hU, u1.trans w1, u2.trans w2, w3.trans u3, u4.trans w4, u5.trans w5⟩
theorem Proc.Grows.blank {x y : Proc κ} (a : x.Grows y) : x.blank.Grows y.blank := by
  obtain ⟨a1, a2, a0, a3, a4, a5⟩ := a
  refine ⟨a1, a2, a0, a3, a4, fun V hV => ?_⟩
  obtain ⟨W, hW, w1, w2, w3, w4, w5⟩ := a5 V hV
  exact ⟨W, hW, w1, w2, w3, by simp [Proc.blank, w4], w5⟩

/-- Later states: the log grows at its front, each process grows, and the disk and the gifts grow at their ends. -/
def Extends (s t : State κ) : Prop :=
  s.log <:+ t.log ∧ (∀ (n : ℕ) x, s.procs[n]? = some x → ∃ y, t.procs[n]? = some y ∧ x.Grows y) ∧ s.disk <+: t.disk ∧ s.gifts <+: t.gifts
theorem Extends.refl (s : State κ) : Extends s s :=
  ⟨List.suffix_refl _, fun _ x h => ⟨x, h, .refl x⟩, List.prefix_refl _, List.prefix_refl _⟩
theorem Extends.trans {s t u : State κ} (a : Extends s t) (b : Extends t u) : Extends s u := by
  refine ⟨a.1.trans b.1, fun n x hx => ?_, a.2.2.1.trans b.2.2.1, a.2.2.2.trans b.2.2.2⟩
  obtain ⟨y, hy, g⟩ := a.2.1 n x hx
  obtain ⟨z, hz, g'⟩ := b.2.1 n y hy
  exact ⟨z, hz, g.trans g'⟩
theorem Extends.under {ρ : Record κ} {s t : State κ} (a : Extends s t) (h : Under ρ t) : Under ρ s := by
  refine ⟨a.1.trans h.1, fun n x hx => ?_, (a.2.2.1.map _).trans h.2.2.1, (a.2.2.2.map _).trans h.2.2.2⟩
  obtain ⟨y, hy, g⟩ := a.2.1 n x hx
  obtain ⟨z, hz, g'⟩ := h.2.1 n y hy
  exact ⟨z, hz, g.blank.trans g'⟩

/-- Each process grows. -/
def ProcsGrow (s t : State κ) : Prop := ∀ (n : ℕ) x, s.procs[n]? = some x → ∃ y, t.procs[n]? = some y ∧ x.Grows y
theorem ProcsGrow.refl (s : State κ) : ProcsGrow s s := fun _ x h => ⟨x, h, .refl x⟩
theorem ProcsGrow.set {s : State κ} {n : ℕ} {x y : Proc κ} (hx : s.procs[n]? = some x) (g : x.Grows y) (t : State κ)
    (ht : t.procs = s.procs.set n y) : ProcsGrow s t := by
  intro m z hz
  rw [ht]
  by_cases e : m = n
  · subst e; rw [hx] at hz; cases hz
    refine ⟨y, ?_, g⟩
    rw [List.getElem?_set_self]; exact (List.getElem?_eq_some_iff.1 hx).1
  · exact ⟨z, by rw [List.getElem?_set_ne (Ne.symm e)]; exact hz, .refl z⟩
theorem ProcsGrow.set2 {s t : State κ} {n : ℕ} {x y : Proc κ} (hx : s.procs[n]? = some x) (ht : t.procs = s.procs.set n y)
    (g : x.Grows y) : ProcsGrow s t := ProcsGrow.set hx g t ht
theorem ProcsGrow.append {s : State κ} (y : Proc κ) (t : State κ) (ht : t.procs = s.procs ++ [y]) : ProcsGrow s t := by
  intro m z hz
  exact ⟨z, by rw [ht, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hz).1]; exact hz, .refl z⟩

theorem Proc.Grows.of_eq {x y : Proc κ} (h1 : y.party = x.party) (h2 : y.job = x.job) (h0 : y.line = x.line) (h3 : y.hello = x.hello)
    (h4 : y.batch = x.batch) (h5 : y.own = x.own) (h6 : y.seen = x.seen) (h7 : y.points = x.points) (h8 : y.pads = x.pads) : x.Grows y :=
  ⟨h1, h2, h0, h3, fun b hb => ⟨h4.trans hb, h5⟩, fun V hV => ⟨V, h6.trans hV, rfl, rfl, List.prefix_refl _, h7, h8⟩⟩
theorem Proc.Grows.fresh {x y : Proc κ} (h1 : y.party = x.party) (h2 : y.job = x.job) (h0 : y.line = x.line) (h3 : y.hello = x.hello)
    (h4 : y.batch = x.batch) (h5 : y.own = x.own) (h6 : x.seen = none) : x.Grows y :=
  ⟨h1, h2, h0, h3, fun b hb => ⟨h4.trans hb, h5⟩, fun V hV => by rw [h6] at hV; cases hV⟩
theorem Proc.Grows.next {x y : Proc κ} {V : Seen κ} (hV : x.seen = some V) (e : Event p) (d : κ.Digest) (h1 : y.party = x.party)
    (h2 : y.job = x.job) (h0 : y.line = x.line) (h3 : y.hello = x.hello) (h4 : y.batch = x.batch) (h5 : y.own = x.own)
    (h6 : y.seen = some { V with rest := V.rest ++ [e], V := d }) (h7 : y.points = x.points) (h8 : y.pads = x.pads) : x.Grows y :=
  ⟨h1, h2, h0, h3, fun b hb => ⟨h4.trans hb, h5⟩, fun W hW => by
    rw [hV] at hW; cases hW; exact ⟨_, h6, rfl, rfl, List.prefix_append _ _, h7, h8⟩⟩

variable (F : Format κ) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
theorem step_grows (hook : Hook κ Q R σ) (ω : Coins p) (n : ℕ) (x : Proc κ) (sid : κ.Digest) (M : Hellos κ) (mv : Move κ)
    (s : State κ) (z : σ) (hx : s.procs[n]? = some x) :
    Leaves (fun y => ProcsGrow s y.2.1 ∧ y.2.1.log = s.log ∧ s.disk <+: y.2.1.disk ∧ s.gifts <+: y.2.1.gifts) (step F Γ H E hook ω n x sid M mv s z) := by
  unfold step
  generalize place Γ H E s x = pl
  obtain ⟨c, locked⟩ := pl
  dsimp only
  split
  all_goals
    repeat' (first | (simp only [Functor.map_map, bind_map_left, pure_bind, Bool.false_eq_true, if_false, if_true, Function.comp_def]) | refine lv_bind (fun _ => ?_) | refine lv_map (fun _ => ?_) | refine lv_pure ?_ | split | dsimp only)
  all_goals
    refine ⟨?_, by first | rfl | trivial, by first | exact List.prefix_refl _ | exact List.prefix_append _ _ | trivial,
      by first | exact List.prefix_refl _ | exact List.prefix_append _ _ | trivial⟩
    first
    | exact ProcsGrow.refl _
    | exact fun m y hy => ⟨y, hy, .refl y⟩
    | (refine ProcsGrow.set hx ?_ _ rfl
       first
       | exact Proc.Grows.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl
       | exact Proc.Grows.next (by assumption) _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl
       | exact Proc.Grows.fresh rfl rfl rfl rfl rfl rfl (by simp_all))

theorem lv_and {P P' : α → Prop} {c : Prog Q R α} (h : Leaves P c) (h' : Leaves P' c) : Leaves (fun a => P a ∧ P' a) c := by
  induction c with
  | ret a => exact ⟨h, h'⟩
  | draw l k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact fun r => ih r (h r) (h' r)
theorem lv_map' {P : β → Prop} {P' : α → Prop} {c : Prog Q R α} {f : α → β} (h : Leaves P' c) (hf : ∀ a, P' a → P (f a)) :
    Leaves P (f <$> c) := lv_bind' h fun a ha => lv_pure (hf a ha)

theorem Proc.Grows.join {x y : Proc κ} (hb : x.batch = none) (h1 : y.party = x.party) (h2 : y.job = x.job) (h0 : y.line = x.line)
    (h3 : y.hello = x.hello) (h6 : y.seen = x.seen) (h7 : y.points = x.points) (h8 : y.pads = x.pads) : x.Grows y :=
  ⟨h1, h2, h0, h3, fun b h => (by rw [hb] at h; cases h), fun V hV => ⟨V, h6.trans hV, rfl, rfl, List.prefix_refl _, h7, h8⟩⟩

theorem settle_grows (s : State κ) (j : Party p) (c : κ.Context) (old : Line κ) (sid V : κ.Digest) (v : Vec 5 Fq) :
    Leaves (fun t => ProcsGrow s t ∧ t.log = s.log ∧ s.disk <+: t.disk ∧ s.gifts <+: t.gifts) (settle (Q := Q) (R := R) s j c old sid V v) :=
  lv_map fun _ => ⟨fun _ y hy => ⟨y, hy, .refl y⟩, rfl, List.prefix_append _ _, List.prefix_refl _⟩

theorem drive_grows (hook : Hook κ Q R σ) (ω : Draws κ) (mv : Move κ) (s : State κ) (z : σ) :
    Leaves (fun y => ProcsGrow s y.2.1 ∧ y.2.1.log = s.log ∧ s.disk <+: y.2.1.disk ∧ s.gifts <+: y.2.1.gifts)
      (drive F Γ H E hook ω mv s z) := by
  have same : ProcsGrow s s ∧ s.log = s.log ∧ s.disk <+: s.disk ∧ s.gifts <+: s.gifts :=
    ⟨.refl _, rfl, List.prefix_refl _, List.prefix_refl _⟩
  unfold drive
  split
  · refine lv_pure ?_
    dsimp only
    split_ifs
    all_goals first
    | exact same
    | exact ⟨ProcsGrow.append _ _ rfl, rfl, List.prefix_refl _, List.prefix_refl _⟩
  · split
    · split
      · exact lv_map' (settle_grows s _ _ _ _ _ _) fun _ h => h
      · exact lv_pure same
    · exact lv_pure same
  · next _ _ _ _ _ x hx =>
    dsimp only
    split
    · next hc =>
      repeat' (first | refine lv_bind (fun _ => ?_) | refine lv_map (fun _ => ?_) | refine lv_pure ?_)
      exact ⟨ProcsGrow.set2 hx rfl (Proc.Grows.join hc.1 rfl rfl rfl rfl rfl rfl rfl), rfl, List.prefix_refl _, List.prefix_refl _⟩
    · exact lv_pure same
  · next x _ _ _ hx =>
    cases hb : x.batch with
    | none => exact lv_pure same
    | some b => exact step_grows F Γ H E hook ω.1 _ x b.1 b.2 _ s z hx
  · exact lv_pure same

theorem resolve_suffix (l₀ : List (Entry κ)) (x : Q ⊕ Datum κ ⊕ In κ) (l : List (Entry κ)) (h : l₀ <:+ l) :
    Leaves (fun y => l₀ <:+ y.2) (resolve (Q := Q) (R := R) F x l) := by
  rcases x with a | a | a
  · exact lv_map fun _ => h
  · exact lv_map fun _ => h.trans (List.suffix_cons _ _)
  · refine lv_map fun _ => ?_
    dsimp only; split
    · exact h
    · exact h.trans (List.suffix_cons _ _)

theorem answer_extends (hook : Hook κ Q R σ) (ω : Draws κ) (x : In κ ⊕ Move κ) (s : State κ × σ) :
    Leaves (fun y => Extends s.1 y.2.1) (answer F Γ H E hook ω x s) := by
  unfold answer
  split
  · split
    · exact lv_map fun _ => .refl _
    · exact lv_pure (.refl _)
  · exact lv_map fun _ => .refl _
  · refine lv_map' (lv_and (lv_serve (drive_grows F Γ H E hook ω _ s.1 s.2) (resolve F) s.1.log)
      (lv_serve_inv (I := fun l => s.1.log <:+ l) (resolve F) (fun x l h => resolve_suffix F _ x l h) _ (List.suffix_refl _)))
      fun r hr => ⟨hr.2, hr.1.1, hr.1.2.2⟩

theorem Proc.blank_blank (x : Proc κ) : x.blank.blank = x.blank := by
  simp only [Proc.blank]; congr 1; funext i; split <;> rfl
theorem State.blank_disk_blank (s : State κ) : s.blank.blank.disk = s.blank.disk := by simp [State.blank, Function.comp_def]
theorem State.blank_gifts_blank (s : State κ) : s.blank.blank.gifts = s.blank.gifts := by simp [State.blank, Function.comp_def]
theorem Under.of_blank {ρ : Record κ} {t : State κ} (h : Under ρ t.blank) : Under ρ t := by
  refine ⟨h.1, fun n y hy => ?_, t.blank_disk_blank ▸ h.2.2.1, t.blank_gifts_blank ▸ h.2.2.2⟩
  obtain ⟨z, hz, g⟩ := h.2.1 n y.blank (by simp [State.blank, hy])
  exact ⟨z, hz, by rwa [Proc.blank_blank] at g⟩

theorem Proc.Grows.own {x y : Proc κ} (hb : x.batch = none) (g : x.Grows y) (o : Option (Head κ)) : x.Grows { y with own := o } := by
  obtain ⟨g1, g2, g0, g3, -, g5⟩ := g
  exact ⟨g1, g2, g0, g3, fun b h => (by rw [hb] at h; cases h), g5⟩

theorem shadow_extends (ρ : Record κ) (ν : Fin p.procs → κ.Digest) (x : In κ ⊕ Move κ) (s : State κ) :
    Leaves (fun y => ∃ t, Extends s t ∧ y.2 = t.blank) (shadow ρ F Γ H E ν x s) := by
  unfold shadow
  exact lv_map' (lv_via (answer_extends F Γ H E _ _ x (s, ())) _) fun r hr => ⟨_, hr, rfl⟩

/-- Later states, read without their secrets. -/
def ExtendsB (s w : State κ) : Prop :=
  s.log <:+ w.log ∧ (∀ (n : ℕ) x, s.procs[n]? = some x → ∃ y, w.procs[n]? = some y ∧ x.blank.Grows y.blank) ∧
    s.blank.disk <+: w.blank.disk ∧ s.blank.gifts <+: w.blank.gifts
theorem ExtendsB.of_extends' {s t : State κ} (h : Extends s t) : ExtendsB s t := by
  refine ⟨h.1, fun n x hx => ?_, h.2.2.1.map _, h.2.2.2.map _⟩
  obtain ⟨y, hy, g⟩ := h.2.1 n x hx
  exact ⟨y, hy, g.blank⟩
theorem ExtendsB.of_extends {s t : State κ} (h : Extends s t) : ExtendsB s t.blank := by
  refine ⟨h.1, fun n x hx => ?_, t.blank_disk_blank ▸ h.2.2.1.map _, t.blank_gifts_blank ▸ h.2.2.2.map _⟩
  obtain ⟨y, hy, g⟩ := h.2.1 n x hx
  exact ⟨y.blank, by simp [State.blank, hy], by rw [Proc.blank_blank]; exact g.blank⟩
theorem ExtendsB.under {ρ : Record κ} {s w : State κ} (h : ExtendsB s w) (hu : Under ρ w) : Under ρ s := by
  refine ⟨h.1.trans hu.1, fun n x hx => ?_, h.2.2.1.trans hu.2.2.1, h.2.2.2.trans hu.2.2.2⟩
  obtain ⟨y, hy, g⟩ := h.2.1 n x hx
  obtain ⟨z, hz, g'⟩ := hu.2.1 n y hy
  exact ⟨z, hz, g.trans g'⟩
theorem ExtendsB.own {s w : State κ} (h : ExtendsB s w) {n : ℕ} {x y : Proc κ} (hx : s.procs[n]? = some x) (hb : x.batch = none)
    (hy : w.procs[n]? = some y) (o : Option (Head κ)) : ExtendsB s { w with procs := w.procs.set n { y with own := o } } := by
  refine ⟨h.1, fun m x' hx' => ?_, h.2.2⟩
  obtain ⟨y', hy', g⟩ := h.2.1 m x' hx'
  by_cases hm : m = n
  · subst hm; rw [hx] at hx'; cases hx'; rw [hy] at hy'; cases hy'
    refine ⟨{ y with own := o }, ?_, Proc.Grows.own (by simp [Proc.blank, hb]) g o⟩
    simp only [List.getElem?_set_self', hy]; rfl
  · exact ⟨y', by simp only; rw [List.getElem?_set_ne (Ne.symm hm)]; exact hy', g⟩

theorem translate_back (ρ : Record κ) (ν : Fin p.procs → κ.Digest) (x : In κ ⊕ Move κ) (s : State κ) :
    Leaves (fun y => ExtendsB s y.2) (translate ρ F Γ H E ν x s) := by
  have sh (x : In κ ⊕ Move κ) : Leaves (fun y => ExtendsB s y.2) (shadow ρ F Γ H E ν x s) :=
    lv_mono (shadow_extends F Γ H E ρ ν x s) fun y h => by
      obtain ⟨t, h1, h2⟩ := h; rw [h2]; exact ExtendsB.of_extends h1
  unfold translate
  split
  · exact sh _
  · split
    · refine lv_bind fun _ => ?_
      split
      · exact lv_pure (.of_extends' (.refl s))
      · exact lv_map' (lv_via (lv_and (lv_serve (settle_grows s _ _ _ _ _ _) (resolve F) s.log)
          (lv_serve_inv (I := fun l => s.log <:+ l) (resolve F) (fun x l h => resolve_suffix F _ x l h) _ (List.suffix_refl _))) _)
          fun r hr => .of_extends' ⟨hr.2, hr.1.1, hr.1.2.2⟩
    · exact lv_pure (.of_extends' (.refl s))
  · refine lv_bind' (sh _) fun r hr => ?_
    obtain ⟨o, t⟩ := r
    dsimp only at hr ⊢
    split
    all_goals repeat' (first | refine lv_bind (fun _ => ?_) | refine lv_map (fun _ => ?_) | refine lv_pure ?_ | split)
    all_goals first | exact hr | (exact hr.own ‹_› ‹_› ‹_› _)

theorem keeps_L (T : (x : In κ) → x.Out) (hook : Hook κ Q R σ) (ω : Draws κ) (x : In κ ⊕ Move κ) (s : State κ × σ) (ρ : Record κ) :
    Leaves (fun y => Under ρ y.2.1 → Under ρ s.1) (hostL F Γ H E T hook ω x s) :=
  lv_mono (lv_via (answer_extends F Γ H E hook ω x s) _) fun _ h hu => h.under hu

theorem keeps_E {σ' : Type} (ρ : Record κ) (g : Tables κ) (hook : Reshare.Hook p Q R σ') (ω : Draws κ) (x : In κ ⊕ Move κ)
    (s : State κ × Reshare.State p × σ') : Leaves (fun y => Under ρ y.2.1 → Under ρ s.1) (hostE F Γ H E ρ g hook ω x s) :=
  lv_map' (lv_serve (translate_back F Γ H E ρ ω.2 x s.1) _ _) fun _ h hu => h.under hu
end Gyre.Records.Late
