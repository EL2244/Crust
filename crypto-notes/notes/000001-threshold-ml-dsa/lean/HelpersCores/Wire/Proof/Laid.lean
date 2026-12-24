import HelpersCores.Wire.Proof.Fine
import HelpersCores.Wire.Proof.Moved
/-! # The layer follows the book -/
noncomputable section
namespace HelpersCores.Wire
open Classical Finset Function Common Common.KeyOnly
open NunatakCores (Profile Parties Item Plan Vault Name Request View Chal)
open NunatakCores.Plain (Widths Ask Seen Safe Scene)
variable {p : Profile} {Γ : Parties} {L : Locks} {C : Cast p Γ L} {K : ℕ} {ω : Widths} {Q : ℕ} {g : Bytes → Out} {key : Key}
  {B B' : Book p Γ} {D D' : Desk C} {u u' : Below p Γ L} {α : Name} {k : Fin K} {t t' : Lay C K} {ex : Name → Prop}

variable (B D) in
def Has (α : Name) (P : Front C → Prop) : Prop := Fixed B D α ∧ ∃ X, front B D α = some X ∧ P X
variable (ω key B D u) in
/-- All honest signers have answered step 4 on the true values. -/
def Real (α : Name) : Prop := Has B D α fun X => ∃ v w, (∀ l ∈ Γ.honest X.crew, B.replies α l = some v ∧ B.answers α l = some w) ∧
  (∀ y, X.plan.Names y → y ∈ B.opened α) ∧ (v.top, w.2, w.1) = view (secrets ω key u) α X.κ v.chal
variable (B D u) in
def RowOk : Row C → Prop
  | .xi m .. => D.batch m.1 ≠ none ∧ u.2.1.hold (.nonce m) ≠ .unborn ∧ ∃ r, B.At m.1 r
  | .stored α .. | .tag α .. | .overTop α .. | .overMask α .. => Fixed B D α
  | _ => False
variable (key B D) in
def SentOk (j : Γ.Party) : Label C → Prop
  | .top α c a msg => Has B D α fun X => c = X.crew ∧ a ∈ X.R \ C.bad ∧ B.tops α j = some msg
  | .low α c A m R v b => Has B D α fun X => c = X.crew ∧ A = key.1.2 ∧ m = X.plan.nonce ∧ R = X.R \ C.bad ∧ B.replies α j = some v ∧
      .block (X.plan.block b) ∈ B.spentFor α j
  | .resp α c m R v => Has B D α fun X => c = X.crew ∧ m = X.plan.nonce ∧ R = X.R \ C.bad ∧ B.replies α j = some v ∧ j ∈ B.third α
  | .lock α c R v w i => Has B D α fun X => c = X.crew ∧ R = X.panel \ C.bad ∧ i ∈ Γ.signers c ∧ B.replies α j = some v ∧ B.answers α j = some w
  | .own α _ o => Fixed B D α ∧ o.Corrupt
variable (ω key B D u k t) in
def SeedOk (o : Option C.U) : Row C → Prop
  | .top α c a => o ≠ none ∧ ∃ msg, ∀ l ∈ Γ.honest c, t.1.sent (k, .top α c a msg) l ≠ none
  | .pair α i => (∃ c R v w, i ∈ Γ.honest c ∧ ∀ l ∈ Γ.honest c, t.1.sent (k, .lock α c R v w i) l ≠ none) ∧ (o ≠ none → Real ω key B D u α)
  | .sub α a j => o ≠ none ∧ Has B D α fun X => a ∈ X.R \ C.bad ∧ j ∈ B.third α
  | .mask α c a => o ≠ none ∧ Real ω key B D u α ∧ Has B D α fun X => c = X.crew ∧ a ∈ X.R \ C.bad
  | _ => True
variable (ω key B D u k t) in
structure Laid : Prop where
  rows : ∀ r, t.1.rows (k, r) ≠ none → RowOk B D u r ∧ t.2.rows (k, r) = fun κ => rowIn ω key.pub (secrets ω key u) B D r fun i => κ (k, i)
  sent : ∀ l j, t.1.sent (k, l) j ≠ none → SentOk key B D j l ∧ t.2.sent (k, l) j = fun κ => sendIn ω key.pub (secrets ω key u) B D j l fun i => κ (k, i)
  seeds : ∀ r o, t.1.seeds (k, r) = some o → SeedOk ω key B D u k t o r
  parts : ∀ α c a j, t.1.parts (k, .stored α c a) j ≠ none → j ∈ B.third α
  found : ∀ y ∈ D.found, ∃ r v, B.At y.name.1 r ∧ t.1.seeds (k, y.row r.crew) = some (some v)
variable (B D k t) in
/-- The rows of each hand-off have shown. -/
def Rowed : Prop := ∀ n a r, (n, a) ∈ D.handed → B.At n r → ∀ ρ, .row ρ ∈ handOff B n r a → t.1.rows (k, ρ) ≠ none

section Later
variable (ok : C.Ok) (okΓ : Γ.Ok) (i : Fine ω Q g key B D u ex) (l : Later ω key B D u B' D' u')
include ok okΓ i l
theorem front_later (h : Fixed B D α) : front B' D' α = front B D α := by
  obtain ⟨X, r, f⟩ := i.facts ok okΓ h; rw [(f.later h l).1, f.front]
theorem Has.later {P P' : Front C → Prop} (h : Has B D α P) (e : ∀ X, P X → P' X) : Has B' D' α P' :=
  let ⟨a, X, b, c⟩ := h; ⟨a.later l, X, (front_later ok okΓ i l a).trans b, e X c⟩
theorem Real.later (h : Real ω key B D u α) : Real ω key B' D' u' α := by
  obtain ⟨X, r, f⟩ := i.facts ok okΓ h.1
  obtain ⟨-, a, b⟩ := f.later h.1 l
  refine Has.later ok okΓ i l h fun X ⟨v, w, x, y, z⟩ => ⟨v, w, fun j hj => ⟨l.grows.replies _ _ _ (x j hj).1, l.grows.answers _ _ _ (x j hj).2⟩,
    fun y' e => l.grows.opened _ _ (y y' e), z.trans ?_⟩
  simp only [view, secrets, a, b]
theorem RowOk.later {r : Row C} (h : RowOk B D u r) :
    RowOk B' D' u' r ∧ rowIn ω key.pub (secrets ω key u') B' D' r = rowIn ω key.pub (secrets ω key u) B D r := by
  cases r with
  | top | mask | sub | pair => exact h.elim
  | xi m c a =>
    obtain ⟨x, y, r, z⟩ := h
    refine ⟨⟨l.batch _ x ▸ x, (l.stable.nonce m y).1, r, l.grows.at _ _ z⟩, funext fun κ => ?_⟩
    simp only [rowIn, secrets, helpers_at z, helpers_at (l.grows.at _ _ z), points_later l x, (l.stable.nonce m y).2]
  | stored α | tag α | overTop α | overMask α =>
    obtain ⟨X, r, f⟩ := i.facts ok okΓ h
    obtain ⟨x, a, b⟩ := f.later h l
    exact ⟨Fixed.later h l, funext fun κ => by simp only [rowIn, secrets, x, f.front, a, b]⟩
theorem SentOk.later {j} {y : Label C} (h : SentOk key B D j y) :
    SentOk key B' D' j y ∧ sendIn ω key.pub (secrets ω key u') B' D' j y = sendIn ω key.pub (secrets ω key u) B D j y := by
  cases y with
  | top => exact ⟨Has.later ok okΓ i l h fun _ e => ⟨e.1, e.2.1, l.grows.tops _ _ _ e.2.2⟩, rfl⟩
  | low => exact ⟨Has.later ok okΓ i l h fun _ ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, l.grows.replies _ _ _ e, l.grows.spent _ _ _ f⟩,
      funext fun κ => by simp only [sendIn, front_later ok okΓ i l h.1, secrets]⟩
  | resp => exact ⟨Has.later ok okΓ i l h fun _ ⟨a, b, c, d, e⟩ => ⟨a, b, c, l.grows.replies _ _ _ d, l.grows.third _ _ e⟩,
      funext fun κ => by simp only [sendIn, front_later ok okΓ i l h.1, secrets]⟩
  | lock => exact ⟨Has.later ok okΓ i l h fun _ ⟨a, b, c, d, e⟩ => ⟨a, b, c, l.grows.replies _ _ _ d, l.grows.answers _ _ _ e⟩,
      funext fun κ => by simp only [sendIn, front_later ok okΓ i l h.1, secrets]⟩
  | own α c o =>
    obtain ⟨X, r, f⟩ := i.facts ok okΓ h.1
    obtain ⟨x, a, b⟩ := f.later h.1 l
    exact ⟨⟨h.1.later l, h.2⟩, funext fun κ => by simp only [sendIn, secrets, x, f.front, a, b]⟩
theorem Laid.later (h : Laid ω key B D u k t) (e : D'.found = D.found) : Laid ω key B' D' u' k t where
  rows r x := let ⟨a, b⟩ := h.rows r x; let ⟨c, d⟩ := a.later ok okΓ i l; ⟨c, by rw [b, d]⟩
  sent y j x := let ⟨a, b⟩ := h.sent y j x; let ⟨c, d⟩ := a.later ok okΓ i l; ⟨c, by rw [b, d]⟩
  seeds r o x := by
    have a := h.seeds r o x
    cases r with
    | pair => exact ⟨a.1, fun z => (a.2 z).later ok okΓ i l⟩
    | sub => exact ⟨a.1, Has.later ok okΓ i l a.2 fun _ z => ⟨z.1, l.grows.third _ _ z.2⟩⟩
    | mask => exact ⟨a.1, a.2.1.later ok okΓ i l, Has.later ok okΓ i l a.2.2 fun _ => id⟩
    | _ => exact a
  parts α c a j x := l.grows.third _ _ (h.parts α c a j x)
  found y x := let ⟨r, v, a, b⟩ := h.found y (e ▸ x); ⟨r, v, l.grows.at _ _ a, b⟩
theorem handOff_later {n r a} (h : (n, a) ∈ D.handed) (hr : B.At n r) : handOff B' n r a = handOff (C := C) B n r a := by
  refine List.flatMap_congr fun j hj => ?_
  obtain ⟨X, r', f⟩ := i.facts ok okΓ (α := (n, j)) ⟨(i.handed n a h).1, (i.handed n a h).2.1, (i.handed n a h).2.2, r, hr, List.mem_range.1 hj⟩
  cases hr.unique f.at
  obtain ⟨r', x, -⟩ := f.nonce
  rw [f.plan] at x
  rw [helpers_at x, helpers_at (l.grows.at _ _ x)]
theorem Rowed.later (h : Rowed B D k t) (e : D'.handed = D.handed) : Rowed B' D' k t := fun n a r x hr ρ y => by
  obtain ⟨r', z, -⟩ := i.whole.extra.passed n (i.handed n a (e ▸ x)).1
  cases hr.unique (l.grows.at _ _ z)
  exact h n a r (e ▸ x) z ρ (handOff_later ok okΓ i l (e ▸ x) z ▸ y)
end Later

theorem Laid.moved {R M P E} (h : Laid ω key B D u k t) (m : Moved t t' R M P E)
    (hR : ∀ r y, R (k, r) y → RowOk B D u r ∧ y = fun κ => rowIn ω key.pub (secrets ω key u) B D r fun i => κ (k, i))
    (hM : ∀ l j x, M (k, l) j x → SentOk key B D j l ∧ x = fun κ => sendIn ω key.pub (secrets ω key u) B D j l fun i => κ (k, i))
    (hP : ∀ α c a j, P (k, .stored α c a) j → j ∈ B.third α) (hE : ∀ r o, E (k, r) o → SeedOk ω key B D u k t' o r) : Laid ω key B D u k t' where
  rows r x := (m.rows (k, r)).elim (fun e => e.2 ▸ h.rows r (e.1 ▸ x)) fun e => hR r _ e.2
  sent l j x := (m.sent (k, l) j).elim (fun e => e.2 (e.1 ▸ x) ▸ h.sent l j (e.1 ▸ x)) fun e => hM l j _ e.2
  seeds r o x := by
    rcases m.seeds (k, r) with e | ⟨-, o', e, z⟩
    · have a := h.seeds r o (e ▸ x)
      cases r with
      | top => exact ⟨a.1, a.2.imp fun _ z l hl => m.send (z l hl)⟩
      | pair => exact ⟨let ⟨c, R, v, w, y, z⟩ := a.1; ⟨c, R, v, w, y, fun l hl => m.send (z l hl)⟩, a.2⟩
      | _ => exact a
    · cases x.symm.trans e; exact hE r o z
  parts α c a j x := (m.parts _ j).elim (fun e => h.parts α c a j (e ▸ x)) fun e => hP α c a j e.2
  found y x := let ⟨r, v, a, b⟩ := h.found y x; ⟨r, v, a, m.seed b⟩
theorem Rowed.moved {R M P E} (h : Rowed B D k t) (m : Moved t t' R M P E) : Rowed B D k t' := fun n a r x hr ρ y => m.row (h n a r x hr ρ y)

/-- The rows that an attempt reads have shown once an honest signer has taken its batch. -/
theorem Rowed.rows (i : Fine ω Q g key B D u ex) (h : Rowed B D k t) {X r l} (f : Facts B D u α X r) (hl : B.status l α.1 = .passed) :
    (∀ a ∈ X.R \ C.bad, t.1.rows (k, .xi X.plan.nonce X.crew a) ≠ none ∧ t.1.rows (k, .stored α X.crew a) ≠ none ∧ t.1.rows (k, .overTop α X.crew a) ≠ none ∧
      t.1.rows (k, .overMask α X.crew a) ≠ none) ∧ ∀ a ∈ X.panel \ C.bad, ∀ o ∈ Γ.signers X.crew, t.1.rows (k, .tag α X.crew o a) ≠ none := by
  have own (a) (ha : a ∉ C.bad) (ρ) := h α.1 a r (i.taken l _ hl a ha) f.at ρ
  simp only [handOff, List.mem_flatMap, List.mem_range, List.mem_append] at own
  refine ⟨fun a ha => ?_, fun a ha o ho => own a (mem_sdiff.1 ha).2 _ ⟨α.2, f.size, .inr ?_⟩⟩
  · obtain ⟨ha, hb⟩ := mem_sdiff.1 ha
    have e : a ∈ helpers C B (r.plan α.1 α.2).nonce := f.plan ▸ f.R ▸ ha
    refine ⟨?_, own a hb _ ⟨α.2, f.size, .inl (.inr ?_)⟩, own a hb _ ⟨α.2, f.size, .inl (.inr ?_)⟩, own a hb _ ⟨α.2, f.size, .inl (.inr ?_)⟩⟩
    · obtain ⟨r', x, y, z, w⟩ := f.nonce
      have st : B.status l X.plan.nonce.1 = .passed := by
        rcases Request.Names.has (⟨f.size, f.plan ▸ .inl rfl⟩ : r.Names α.1 α.2 (.nonce X.plan.nonce)) with s | s
        exacts [(show X.plan.nonce.1 = α.1 from s.batch) ▸ hl, (i.whole.base.sound.carried f.at (by rw [hl]; nofun) s).1]
      refine h _ a r' (i.taken l _ st a hb) x _ (List.mem_flatMap.2 ⟨_, List.mem_range.2 z, List.mem_append_left _ (List.mem_append_left _ ?_)⟩)
      rw [if_pos ⟨w, helpers_at x ▸ f.R ▸ ha⟩, y, f.crew]; exact List.mem_singleton_self _
    all_goals simp [e, f.crew]
  · rw [if_pos (f.panel ▸ (mem_sdiff.1 ha).1), f.crew]
    exact List.mem_map.2 ⟨o, mem_toList.2 (f.crew ▸ ho), rfl⟩
end HelpersCores.Wire
