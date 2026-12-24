import Stateless.Steps.Proof.Realizes.Lock.Mono
import Stateless.Steps.Proof.Realizes.Lock.Each
/-! # Two runs in step: a delivery

A MAC that passes on a hidden link was given, so the ciphertext is that of the sender's record, and it opens to the message kept for
the link. The link from `J` opens under the pad that `J` names. -/
noncomputable section
namespace Stateless.Steps.Ops.Fix
open Classical Finset Function Common
open Nunatak.Engine (B32 B64)
open Stateless.Sessions (Book label)

variable {P : Setup} {X : Fix P} {D : Recs P} {z : Notes} {a a₁ : St P} {b b₁ : St P × Book} {s : Sess} {mu : Bytes} {y : Place}
  {n : ℕ} {views : ℕ → B64} {slots : ℕ → Slots}
theorem slot_sync (ops : X.OpSpecs) (t : X.Twins a b.1) (o : Option (Wire P)) :
    X.Sync Calm a b (slotOf o) (slotOf o) fun v v' a' _ => v = v' ∧ SlotIs a'.T o v := by
  rcases o with _ | w
  · exact .pure t ⟨rfl, rfl⟩
  · exact Sync.map (((ops a b t).1.ro (.slot w)).imp fun v _ _ _ _ q => ⟨congrArg some q.1, v, q.2, rfl⟩)
/-- The test of a slot. -/
theorem slot_test (ops : X.OpSpecs) (t : X.Twins a b.1) (o : Option (Wire P)) (h : Option B64) {α β : Type}
    {f : OptionT (Code P Unit) α} {f' : OptionT (Code P Shown) β} {Q : α → β → St P → St P → Prop}
    (k : ∀ a' b', X.Went Calm a b a' b' → SlotIs a'.T o h → X.SyncO Calm a' b' f f' Q) :
    X.SyncO Calm a b (do need (h = (← OptionT.lift (slotOf o))); f) (do need (h = (← OptionT.lift (slotOf o))); f') Q := by
  refine (SyncO.lift (slot_sync ops t o)).bind fun v v' a' b' w ⟨e, q⟩ => ?_
  subst e
  refine (SyncO.need w.twins Iff.rfl).bind fun _ _ a'' b'' w' ⟨e, _, e', _⟩ => k a'' b'' (w.trans w') ?_
  rw [e, e']; exact q
/-- What a message from place `x` opened to. -/
def Unsealed (X : Fix P) (D : Recs P) (σ : St P) (s : Sess) (mu : Bytes) (y : Place) (n : ℕ) (V : B64) (x : Place) (p : Payload P)
    (o o' : Option (Payload P)) : Prop :=
  (∀ c, p = .sealed c → if s.party x = X.J then
      o = some (.sealed (shape s n x y (c - X.held (.pad (s.party x) (s.party y) V)))) ∧ o' = o
    else ∃ ρ, D (s.party x, V) = some ρ ∧ ρ.s = s ∧ ρ.mu = mu ∧ ρ.y = x ∧ ρ.n = n ∧
      o = some (.sealed (ρ.one.msg n x y)) ∧ o' = some (.sealed (ρ.two.msg n x y))) ∧
  ((∀ c, p ≠ .sealed c) → o = some p ∧ o' = some p ∧ (s.party x ≠ X.J → Mac.link (s.party x) (s.party y) V p ∈ σ.log.issued))
/-- A ciphertext with a given MAC on a hidden link is that of the sender's record. -/
theorem Inv.sender (h : X.Inv D z a b) (bl : s.blank = s) (hl : mu.length = 64) (H : Hist a.T s (label mu) views slots n)
    {x : Place} (hx : s.party x ≠ X.J) (hy : s.party y ≠ X.J) {c : Body P}
    (e : Mac.link (s.party x) (s.party y) (views n) (.sealed c) ∈ a.log.issued) :
    ∃ ρ b₀ b₀' u, D (s.party x, views n) = some ρ ∧ ρ.s = s ∧ ρ.mu = mu ∧ ρ.y = x ∧ ρ.n = n ∧
      a.kept.chan (s.party x, s.party y, views n) = some b₀ ∧ b.1.kept.chan (s.party x, s.party y, views n) = some b₀' ∧
      a.T (.u (s.party x) (s.party y) (views n)) = some u ∧ c = shape s n x y u ∧
      ρ.one.msg n x y = shape s n x y b₀ ∧ ρ.two.msg n x y = shape s n x y b₀' := by
  obtain ⟨ρ, x', t, r, ex, es⟩ := h.ownA.link _ _ _ _ e
  have k := h.recs _ _ r
  obtain ⟨rfl, rfl, rfl, rfl, -⟩ := h.at_place r bl hl H
  obtain rfl := k.started.valid.party_inj ex
  obtain ⟨due, b₀, -, e₁, c₁, t₁, w₁, s₁⟩ := k.baseA.of_sent es
  obtain ⟨b₀', -, e₂, c₂, t₂, -, s₂⟩ := k.baseB.of_due due
  rw [if_neg (not_holds hx hy)] at s₁ s₂
  rw [k.views_eq] at s₂
  rw [k.view] at s₁ s₂
  obtain ⟨u, eu, ec⟩ := s₁.2
  cases es.symm.trans w₁
  exact ⟨ρ, b₀, b₀', u, r, rfl, rfl, rfl, rfl, s₁.1, s₂.1, eu, ec, e₁, e₂⟩
theorem decrypt_sync (ops : X.OpSpecs) (h : X.Inv D z a b) (bl : s.blank = s) (hl : mu.length = 64)
    (H : Hist a.T s (label mu) views slots n) (hy : s.party y ≠ X.J) (w : X.Went Calm a b a₁ b₁) (x : Place) (m : Wire P) :
    X.SyncO Calm a₁ b₁ (decrypt s n (views n) x y m) (decrypt s n (views n) x y m)
      fun v v' _ _ => X.Unsealed D a s mu y n (views n) x m.1 (some v) (some v') := by
  obtain ⟨p, t⟩ := m
  refine ((ops _ _ w.twins).1.check _ _).bind fun _ _ a₂ b₂ w₂ q => ?_
  have q (hx : s.party x ≠ X.J) : Mac.link (s.party x) (s.party y) (views n) p ∈ a.log.issued :=
    w.one.issued_eq ▸ q.resolve_left (not_holds hx hy)
  rcases p with c | m | m | m
  rotate_left
  iterate 3 exact .pure w₂.twins ⟨nofun, fun _ => ⟨rfl, rfl, q⟩⟩
  refine (SyncO.need w₂.twins Iff.rfl).bind fun _ _ a₃ b₃ w₃ _ => ?_
  have w₃ := (w.trans w₂).trans w₃
  by_cases hx : s.party x = X.J
  · refine (SyncO.lift ((ops _ _ w₃.twins).1.unsealHeld _ _ _ c (holds_iff.2 (.inl hx)))).bind fun v v' _ _ w₄ ⟨e, e'⟩ => ?_
    refine .pure w₄.twins ⟨fun c' k => ?_, fun k => absurd rfl (k c)⟩
    cases k
    rw [if_pos hx, e', e]; exact ⟨rfl, rfl⟩
  · obtain ⟨ρ, b₀, b₀', u, r, e₁, e₂, e₃, e₄, c₁, c₂, eu, ec, m₁, m₂⟩ := h.sender bl hl H hx hy (q hx)
    refine (SyncO.lift ((ops _ _ w₃.twins).1.unsealHidden _ _ _ c b₀ b₀' u (not_holds hx hy) (w₃.one.later.chan _ _ c₁)
      (w₃.two.later.chan _ _ c₂) (w₃.one.later.T _ _ eu))).bind fun v v' _ _ w₄ ⟨e, e'⟩ => ?_
    refine .pure w₄.twins ⟨fun c' k => ?_, fun k => absurd rfl (k c)⟩
    rw [if_neg hx, e', e, ec, shape_open', shape_open']
    exact ⟨ρ, r, e₁, e₂, e₃, e₄, by rw [m₁], by rw [m₂]⟩

/-- **A delivery opens alike in both games.** -/
theorem openSpec (ops : X.OpSpecs) : X.OpenSpec := by
  intro D z a b s mu y n slots d w w' h _ bl hl hy H ev es
  refine (SyncO.need h.twins Iff.rfl).bind fun _ _ a₁ b₁ w₁ ⟨due, _⟩ => ?_
  have self : d.from' y = none := Option.not_isSome_iff_eq_none.1 fun k => Sess.not_due_self ((due y).2.1 k)
  refine (SyncO.each (Pre := X.Went Calm a b) (Q := fun x o o' σ _ =>
      (x ≠ y → SlotIs σ.T (w.sent x) (d.slots y x) ∧ SlotIs σ.T (d.from' x) (d.slots x y)) ∧
      (d.from' x = none → o = none ∧ o' = none) ∧ ∀ m, d.from' x = some m → X.Unsealed D a s mu y n (w.views n) x m.1 o o')
    (fun x a₂ b₂ t w₂ => ?_) (fun _ _ _ _ k k' => k'.trans k)
    (fun _ _ _ _ _ _ _ c _ q => ⟨fun u => ⟨(q.1 u).1.mono c.later.T, (q.1 u).2.mono c.later.T⟩, q.2⟩) w₁.twins w₁).bind
    fun v v' a₂ b₂ w₂ q => ?_
  · unfold openFrom
    split_ifs with e
    · exact .pure t ⟨fun k => absurd e k, fun _ => ⟨rfl, rfl⟩, fun m k => by simp [e, self] at k⟩
    rw [ev, es]
    refine slot_test ops t _ _ fun a₃ b₃ w₃ s₃ => slot_test ops w₃.twins _ _ fun a₄ b₄ w₄ s₄ => ?_
    have s₃ := s₃.mono w₄.one.later.T
    rcases k : d.from' x with _ | m <;> rw [k] at s₄
    · exact .pure w₄.twins ⟨fun _ => ⟨s₃, s₄⟩, fun _ => ⟨rfl, rfl⟩, nofun⟩
    · refine SyncO.map ((decrypt_sync ops h bl hl H hy ((w₂.trans w₃).trans w₄) x m).imp fun _ _ _ _ w₅ q => ?_)
      exact ⟨fun _ => ⟨s₃.mono w₅.one.later.T, s₄.mono w₅.one.later.T⟩, nofun, fun _ u => Option.some.inj u ▸ q⟩
  · rw [ev]
    refine (SyncO.lift ((ops _ _ w₂.twins).1.ro _)).bind fun V V' a₃ b₃ w₃ ⟨e, k⟩ => .pure w₃.twins ⟨e, k, due, fun x u => ?_,
      fun x => (q x).2.1, fun x c t u => ((q x).2.2 _ u).1 c rfl, fun x m t u no => ?_⟩
    · exact ⟨((q x).1 u).1.mono w₃.one.later.T, ((q x).1 u).2.mono w₃.one.later.T⟩
    · have := ((q x).2.2 _ u).2 no
      exact ⟨this.1, this.2.1, fun c => ((w₁.trans w₂).trans w₃).one.later.issued (this.2.2 c)⟩
end Stateless.Steps.Ops.Fix
