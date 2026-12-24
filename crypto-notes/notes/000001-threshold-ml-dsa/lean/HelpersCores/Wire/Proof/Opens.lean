import HelpersCores.Wire.Proof.Fine
/-! # The book takes note of the sums that may show -/
noncomputable section
namespace HelpersCores.Wire
open Classical Finset Function Common Common.KeyOnly
open NunatakCores (Profile Parties Item Plan Vault Name Request View Chal)
open NunatakCores.Plain (Widths Ask Seen Safe Scene)
variable {p : Profile} {Γ : Parties} {L : Locks} {C : Cast p Γ L} {ω : Widths} {Q : ℕ} {g : Bytes → Out} {key : Key}
  {B B' : Book p Γ} {D : Desk C} {u : Below p Γ L} {ex : Name → Prop} {n k : ℕ}

theorem goes_move (okΓ : Γ.Ok) (i : Fine ω Q g key B D u ex) (n : ℕ) (x : HelpersCores.Move p Γ) :
    Goes ω Q g key (fun o c s V => (Whole ω Q g key o.2 c s V ∧ Grows B o.2 (fun l m => m = n ∧ x = .take l)
      (fun a => a.1 = n ∧ o.1 ≠ none ∧ ∃ j, x = .third a.2 j ∨ ∃ b, x = .bits a.2 j b) (fun a => a.1 = n ∧ x = .stored a.2 ∧ o.1 ≠ none) ∧
      (o.1 ≠ none → ∃ r, B.At n r ∧ Took o.2 n r x)) ∧ Stable ω key u.2.1 u.2.2 s V) (Book.step ω g Q key.pub (.move n x) B) u.1 u.2.1 u.2.2 := by
  refine goes_stable ?_ i.whole.base.wf i.whole.base.exact.copies
  simp only [Book.step]
  cases e : B.requests[n]? with
  | none => exact ⟨i.whole, { closed := i.closed }, absurd rfl⟩
  | some r => exact (goes_and (i.whole.move okΓ e x) (grows_move i.whole i.closed e x)).mono fun _ _ _ _ h => ⟨h.1, h.2.1, fun z => ⟨r, e, h.2.2 z⟩⟩

variable (B n k) in
def OpenAt (f : Plan p → Item p) : Prop := ∀ r v, B.At n r → (∀ l ∈ Γ.honest r.crew, B.replies (n, k) l = some v ∧ f (r.plan n k) ∈ B.spentFor (n, k) l) →
  f (r.plan n k) ∈ B.opened (n, k)
theorem OpenAt.later (okΓ : Γ.Ok) (i : Fine ω Q g key B D u ex) {T T' T''} (gr : Grows B B' T T' T'') (no : ¬ T' (n, k)) {f} (h : OpenAt B n k f) : OpenAt B' n k f :=
  fun r v hr all => by
    have sp (l hl) := (gr.newSpent _ l _ (all l hl).2).resolve_right no
    have rep (l hl) := (i.whole.extra.spent _ l _ (sp l hl)).1
    obtain ⟨r', z, -⟩ := i.whole.base.sound.joined _ n (by rw [i.whole.replied (rep _ (okΓ.hidden _))]; nofun)
    cases hr.unique (gr.at _ _ z)
    refine gr.opened _ _ (h r v z fun l hl => ⟨?_, sp l hl⟩)
    obtain ⟨v', x⟩ := Option.ne_none_iff_exists'.1 (rep l hl); rw [x, ← (all l hl).1, gr.replies _ _ _ x]
theorem opens_low {b c s V} {Φ} (h : Goes ω Q g key Φ (Book.step (L := L) ω g Q key.pub (.move n (.low k b)) B) c s V) :
    Goes ω Q g key (fun o c s V => Φ o c s V ∧ OpenAt o.2 n k fun π => .block (π.block b)) (Book.step ω g Q key.pub (.move n (.low k b)) B) c s V := by
  simp only [Book.step] at h ⊢
  cases e : B.requests[n]? with
  | none => rw [e] at h; exact ⟨h, fun r _ hr => by cases e.symm.trans hr⟩
  | some r =>
    simp only [e, Option.elim_some, Book.move] at h ⊢
    cases z : Book.common (Γ.honest r.crew) (B.replies (n, k)) with
    | none => rw [z] at h; exact ⟨h, fun r' v hr all => by cases e.symm.trans hr; exact absurd ⟨v, fun l hl => (all l hl).1⟩ (common_none z)⟩
    | some v =>
      simp only [z, Option.elim_some] at h ⊢
      split_ifs at h ⊢ with y
      · exact ⟨h.1, fun o ho => ⟨h.2 o ho, fun r' _ hr _ => by cases e.symm.trans hr; exact mem_grow.2 (.inl ⟨rfl, rfl⟩)⟩⟩
      · exact ⟨h, fun r' _ hr all => by cases e.symm.trans hr; exact by_contra fun w => y ⟨.inl fun l hl => (all l hl).2, w⟩⟩
theorem opens_resp {c s V} {Φ} (h : Goes ω Q g key Φ (Book.step (L := L) ω g Q key.pub (.move n (.resp k)) B) c s V) :
    Goes ω Q g key (fun o c s V => Φ o c s V ∧ OpenAt o.2 n k fun π => .nonce π.nonce) (Book.step ω g Q key.pub (.move n (.resp k)) B) c s V := by
  simp only [Book.step] at h ⊢
  cases e : B.requests[n]? with
  | none => rw [e] at h; exact ⟨h, fun r _ hr => by cases e.symm.trans hr⟩
  | some r =>
    simp only [e, Option.elim_some, Book.move] at h ⊢
    cases z : Book.common (Γ.honest r.crew) (B.replies (n, k)) with
    | none => rw [z] at h; exact ⟨h, fun r' v hr all => by cases e.symm.trans hr; exact absurd ⟨v, fun l hl => (all l hl).1⟩ (common_none z)⟩
    | some v =>
      simp only [z, Option.elim_some] at h ⊢
      split_ifs at h ⊢ with y
      · exact ⟨h.1, fun o ho => ⟨h.2 o ho, fun r' _ hr _ => by cases e.symm.trans hr; exact mem_grow.2 (.inl ⟨rfl, rfl⟩)⟩⟩
      · exact ⟨h, fun r' _ hr all => by cases e.symm.trans hr; exact by_contra fun w => y ⟨.inl fun l hl => (all l hl).2, w⟩⟩
theorem opens_stored (okΓ : Γ.Ok) (i : Fine ω Q g key B D u ex) {Φ} (h : Goes ω Q g key Φ (Book.step (L := L) ω g Q key.pub (.move n (.stored k)) B) u.1 u.2.1 u.2.2) :
    Goes ω Q g key (fun o c s V => Φ o c s V ∧ (∀ v, o.1 = some v → ∃ κ, B.rounds (n, k) = some κ ∧ v = stored κ key.1.2 (u.2.1.draw u.2.2 (n, k)).items) ∧
      (o.1 = none → ∀ r, B.At n r → (∀ l ∈ Γ.honest r.crew, l ∈ B.third (n, k)) → (¬ ∃ v, ∀ l ∈ Γ.honest r.crew, B.replies (n, k) l = some v) → D.vals (n, k) ≠ none))
      (Book.step ω g Q key.pub (.move n (.stored k)) B) u.1 u.2.1 u.2.2 := by
  simp only [Book.step] at h ⊢
  cases e : B.requests[n]? with
  | none => rw [e] at h; exact ⟨h, nofun, fun _ r hr => by cases e.symm.trans hr⟩
  | some r =>
    simp only [e, Option.elim_some, Book.move] at h ⊢
    cases z : B.rounds (n, k) with
    | none =>
      rw [z] at h
      refine ⟨h, nofun, fun _ r hr all _ => ?_⟩
      obtain ⟨r', x, d, y⟩ := i.whole.extra.third _ _ (all _ (okΓ.hidden _))
      exact absurd z ((i.whole.base.sound.passed _ n r' (i.whole.replied (i.whole.extra.spent _ _ _ (y _ ⟨d, .inl rfl⟩)).1) x).1 k d)
    | some κ =>
      simp only [z, Option.elim_some] at h ⊢
      split_ifs at h ⊢ with y
      · refine ⟨h.1, h.2, fun v x => ⟨κ, rfl, ?_⟩, nofun⟩
        cases x
        simp only [Seen.draw, i.whole.base.exact.copies, Option.getD_none, i.whole.base.linked.plan (n, k) r (i.whole.base.sound.rounds _ (by simp [z])) e]
      · refine ⟨h, nofun, fun _ r' hr all split => i.bared _ (by_contra fun w => ?_)⟩
        cases e.symm.trans hr
        exact y ⟨all, dif_neg split, w⟩

theorem goes_opens (okΓ : Γ.Ok) (i : Fine ω Q g key B D u (· = (n, k))) :
    Goes ω Q g key (fun o c s V => Fine ω Q g key o.1 o.2 (c, s, V) (fun _ => False) ∧ Later ω key B D u o.1 o.2 (c, s, V) ∧ o.2.found = D.found ∧ o.2.handed = D.handed)
      (opens ω g Q key.pub B D n k) u.1 u.2.1 u.2.2 := by
  have fold (l : List p.Slot) {B' : Book p Γ} {u'} (P : p.Slot → Prop) (i' : Fine ω Q g key B' D u' (· = (n, k))) (lt : Later ω key B D u B' D u')
      (h : ∀ b, P b → OpenAt B' n k fun π => .block (π.block b)) :
      Goes ω Q g key (fun B'' c s V => Fine ω Q g key B'' D (c, s, V) (· = (n, k)) ∧ Later ω key B D u B'' D (c, s, V) ∧
        ∀ b, P b ∨ b ∈ l → OpenAt B'' n k fun π => .block (π.block b))
        (l.foldlM (fun B b => (·.2) <$> Book.step ω g Q key.pub (.move n (.low k b)) B) B') u'.1 u'.2.1 u'.2.2 := by
    induction l generalizing B' u' P with
    | nil => exact ⟨i', lt, fun b e => h b (e.resolve_right nofun)⟩
    | cons b l ih =>
      refine (Goes.seq_iff ..).2 ((Goes.map_iff ..).2 ((opens_low (goes_move okΓ i' n (.low k b))).mono ?_))
      rintro o c s V ⟨⟨⟨w, gr, -⟩, st⟩, op⟩
      obtain ⟨f, l'⟩ := i'.step (u' := (c, s, V)) (ex' := (· = (n, k))) okΓ w gr st (by simp) (by simp) (fun _ => .inl rfl) (by simp)
      refine (ih (fun b' => P b' ∨ b' = b) f (lt.trans l') ?_).mono fun _ _ _ _ e => ⟨e.1, e.2.1, fun b' z => e.2.2 b' (by simpa [or_assoc] using z)⟩
      rintro b' (e | rfl)
      exacts [(h b' e).later okΓ i' gr (by simp), op]
  refine (Goes.seq_iff ..).2 ((fold _ (fun _ => False) i ⟨{ closed := i.closed }, .refl, fun _ => rfl, fun _ _ => rfl⟩ nofun).mono ?_)
  rintro B₁ c₁ s₁ V₁ ⟨i₁, l₁, o₁⟩
  refine (Goes.seq_iff ..).2 ((opens_resp (goes_move okΓ i₁ n (.resp k))).mono ?_)
  rintro ⟨_, B₂⟩ c₂ s₂ V₂ ⟨⟨⟨w, gr, -⟩, st⟩, o₂⟩
  obtain ⟨i₂, l₂⟩ := i₁.step (u' := (c₂, s₂, V₂)) (ex' := (· = (n, k))) okΓ w gr st (by simp) (by simp) (fun _ => .inl rfl) (by simp)
  have o₁ (b) := (o₁ b (.inr (List.mem_finRange b))).later okΓ i₁ gr (by simp)
  refine (Goes.seq_iff ..).2 ((opens_stored okΓ i₂ (goes_move okΓ i₂ n (.stored k))).mono ?_)
  rintro ⟨v, B₃⟩ c₃ s₃ V₃ ⟨⟨⟨w, gr, -⟩, st⟩, tr, no⟩
  obtain ⟨i₃, l₃⟩ := i₂.step (u' := (c₃, s₃, V₃)) (ex' := (· = (n, k))) (vals := v.elim D.vals fun v => update D.vals (n, k) (some v)) okΓ w gr st (by simp) (by simp)
    (fun a => by
      cases v with
      | none => exact .inl rfl
      | some v =>
        by_cases e : a = (n, k)
        · obtain ⟨κ, x, rfl⟩ := tr v rfl; subst e; exact .inr ⟨κ, x, update_self ..⟩
        · exact .inl (update_of_ne e ..))
    (by rintro ⟨_, _⟩ ⟨rfl, ⟨⟩, z⟩; cases v; exacts [absurd rfl z, by simp])
  have e : (v.elim D fun v => { D with vals := update D.vals (n, k) (some v) }) = { D with vals := v.elim D.vals fun v => update D.vals (n, k) (some v) } := by
    cases v <;> rfl
  show _ ∧ _
  simp only [e]
  refine ⟨{ i₃ with split := fun a r _ hr all split => ?_, opened := fun a r y w _ hr hy all => ?_ }, (l₁.trans l₂).trans l₃, trivial, trivial⟩
  · by_cases z : a = (n, k)
    swap; · exact i₃.split a r z hr all split
    subst z
    cases v with
    | some v => simp
    | none =>
      have th (l hl) := (gr.newThird _ l (all l hl)).resolve_right (by simp)
      obtain ⟨r', x, -⟩ := i₂.whole.extra.third _ _ (th _ (okΓ.hidden _))
      cases hr.unique (gr.at _ _ x)
      exact no rfl r x th fun ⟨v, y⟩ => split ⟨v, fun l hl => gr.replies _ _ _ (y l hl)⟩
  · by_cases z : a = (n, k)
    swap; · exact i₃.opened a r y w z hr hy all
    subst z
    rcases hy.2 with rfl | ⟨b, rfl⟩
    exacts [o₂.later okΓ i₂ gr (by simp) r w hr all, (o₁ b).later okΓ i₂ gr (by simp) r w hr all]
end HelpersCores.Wire
