import Stateless.Steps.Proof.Realizes.Lock.Base
import Stateless.Steps.Proof.Realizes.Lock.Each
import Stateless.Steps.Proof.Realizes.Lock.Specs
/-! # Two runs in step: oracles, MACs, pads and tags -/
noncomputable section
namespace Stateless.Steps.Ops
open Classical Finset Function Common
open Nunatak.Engine (B32 B64)
open Stateless.Sessions (Book)

variable {P : Setup} {σ : St P}

/-! ## Changes of the records alone -/
theorem keeps_update {K V : Type} [DecidableEq K] {f : K → Option V} {k : K} (e : f k = none) (v : V) :
    Keeps f (update f k (some v)) := fun k' u h => by
  rwa [update_of_ne fun c => by simp [← c, h] at e]
theorem calm_tests (l : List (Mac P × B32)) : Calm σ (({ σ.log with tests := l }, σ.kept), σ.2) :=
  { (Moves.rfl : Calm σ σ) with later := { (Later.rfl : Later σ σ) with }, prf := fun _ => .inl ⟨rfl, rfl⟩ }
theorem calm_etaTests (l : List (B64 × Tops × P.F.E)) : Calm σ (({ σ.log with etaTests := l }, σ.kept), σ.2) :=
  { (Moves.rfl : Calm σ σ) with later := { (Later.rfl : Later σ σ) with }, prf := fun _ => .inl ⟨rfl, rfl⟩ }
theorem moves_issue (x : Mac P) : Moves none {x} σ (({ σ.log with issued := insert x σ.log.issued }, σ.kept), σ.2) :=
  { (Moves.rfl : Moves none {x} σ σ) with
    later := { (Later.rfl : Later σ σ) with issued := Set.subset_insert _ _ }
    issued := fun _ h => h.elim .inr .inl, prf := fun _ => .inl ⟨rfl, rfl⟩ }
theorem moves_etas {κ : Option Key} {f : B64 → Option Tops} (k : Keeps σ.log.etas f)
    (h : ∀ V, f V = σ.log.etas V ∨ ∃ i, κ = some (i, 0, V)) : Moves κ ∅ σ (({ σ.log with etas := f }, σ.kept), σ.2) :=
  { (Moves.rfl : Moves κ ∅ σ σ) with later := { (Later.rfl : Later σ σ) with etas := k }, etas := h, prf := fun _ => .inl ⟨rfl, rfl⟩ }
theorem moves_eta (i : Party) {V : B64} (e : σ.log.etas V = none) (η : Tops) :
    Moves (some (i, 0, V)) ∅ σ (({ σ.log with etas := update σ.log.etas V (some η) }, σ.kept), σ.2) :=
  moves_etas (keeps_update e η) fun V' => (eq_or_ne V' V).elim (fun c => .inr ⟨i, by rw [c]⟩) fun c => .inl (by rw [update_of_ne c])
theorem moves_chan {i l : Party} (y : Place) {V : B64} (e : σ.kept.chan (i, l, V) = none) (m : Body P) :
    Moves (some (i, y, V)) ∅ σ ((σ.log, { σ.kept with chan := update σ.kept.chan (i, l, V) (some m) }), σ.2) :=
  { (Moves.rfl : Moves (some (i, y, V)) ∅ σ σ) with
    later := { (Later.rfl : Later σ σ) with chan := keeps_update e m }
    chan := fun i' l' V' => (eq_or_ne (i', l', V') (i, l, V)).elim (fun c => .inr ⟨y, by cases c; rfl⟩)
      fun c => .inl (update_of_ne c ..)
    prf := fun _ => .inl ⟨rfl, rfl⟩ }

namespace Fix
variable {X : Fix P} {a b : St P}
theorem Twins.relog (t : X.Twins a b) (f : Log P → Log P) : X.Twins ((f a.log, a.kept), a.2) ((f b.log, b.kept), b.2) :=
  t.log ▸ t.records t.calmA t.calmB t.pairs
theorem SyncS.modify {M : St P → St P → Prop} {f f' : Log P × Kept P → Log P × Kept P} {Q : Unit → Unit → St P → St P → Prop}
    (m : M a (f a.1, a.2)) (m' : M b (f' b.1, b.2)) (t : X.Twins (f a.1, a.2) (f' b.1, b.2))
    (r : ∀ s, Later (f a.1, a.2) s → f s.1 = s.1) (r' : ∀ s, Later (f' b.1, b.2) s → f' s.1 = s.1)
    (q : Q () () (f a.1, a.2) (f' b.1, b.2)) : X.SyncS M a b (modify f) (modify f') Q :=
  BothS.modify ⟨m, m', t, .modify r, .modify r', q⟩

/-! ## MACs -/
theorem issueS (t : X.Twins a b) (x : Mac P) : X.SyncS (Moves none {x}) a b (answer X.J X.held (.issue x))
    (answer X.J X.held (.issue x)) fun v v' _ _ => v = v' := by
  have r (c s : St P) (l : Later (({ c.log with issued := insert x c.log.issued }, c.kept), c.2) s) :
      (({ s.log with issued := insert x s.log.issued }, s.kept) : Log P × Kept P) = s.1 := by
    rw [Set.insert_eq_of_mem (l.issued (Set.mem_insert _ _))]
  rw [answer]; split
  · exact .pure t rfl
  · refine (SyncS.cell t _).moves.bind fun v v' a₁ b₁ _ _ t₁ q => ?_
    exact (SyncS.modify (Q := fun _ _ _ _ => True) (moves_issue x) (moves_issue x)
      (t₁.relog fun L => { L with issued := insert x L.issued }) (r a₁) (r b₁) trivial).bind fun _ _ _ _ _ _ t₂ _ => .pure t₂ q.1
theorem RepS.check {x : Mac P} {v : B32} (n : ¬ x.key.HeldBy X.J) (i : x ∈ σ.log.issued) (c : σ.2.C (.mac x) = some v) (u : B32) :
    X.RepS σ (answer X.J X.held (.check x u)) (u = v) := by
  rw [answer, if_neg n]
  refine (RepS.cell c).bind (.get fun s l _ => ?_)
  rw [if_pos (l.issued i)]; exact .pure _
theorem checkS (t : X.Twins a b) {x : Mac P} (h : x.key.HeldBy X.J ∨ x ∈ a.log.issued) (u : B32) :
    X.SyncS Calm a b (answer X.J X.held (.check x u)) (answer X.J X.held (.check x u)) fun v v' _ _ => v = v' := by
  by_cases n : x.key.HeldBy X.J
  · rw [answer, if_pos n]; exact .pure t rfl
  have i := h.resolve_left n
  unfold SyncS
  conv => enter [4]; rw [answer, if_neg n]
  conv => enter [5]; rw [answer, if_neg n]
  refine BothS.bind (SyncS.cell t _) fun v v' a₁ b₁ ⟨m, m', t₁, _, _, e, _, _, c, _⟩ => .get ?_
  have i₁ := m.later.issued i
  have i₂ : x ∈ b₁.log.issued := t₁.log ▸ i₁
  subst e
  rw [if_pos i₁, if_pos i₂]
  exact .pure ⟨m, m', t₁, .check n i₁ c u, .check n i₂ (t₁.C ▸ c) u, rfl⟩
theorem check_refused (t : X.Twins a b) {x : Mac P} (n : ¬ x.key.HeldBy X.J) (i : x ∉ a.log.issued) (u : B32) :
    X.BothS a b (answer X.J X.held (.check x u)) (answer X.J X.held (.check x u))
      fun v v' a' b' => ¬ v ∧ ¬ v' ∧ Calm a a' ∧ Calm b b' ∧ X.Twins a' b' := by
  rw [answer, if_neg n]
  refine BothS.bind (SyncS.cell t _) fun v v' a₁ b₁ ⟨m, m', t₁, _⟩ => .get ?_
  have i₁ : x ∉ a₁.log.issued := Calm.issued_eq m ▸ i
  have i₂ : x ∉ b₁.log.issued := t₁.log ▸ i₁
  rw [if_neg i₁, if_neg i₂]
  refine BothS.bind (Q := fun _ _ a' b' => Calm a a' ∧ Calm b b' ∧ X.Twins a' b') (.modify ?_) fun _ _ _ _ k => .pure ⟨id, id, k⟩
  exact ⟨m.trans (calm_tests _), m'.trans (calm_tests _), t₁.relog fun L => { L with tests := (x, u) :: L.tests }⟩

/-! ## MACs on masks -/
theorem RepS.etaMac {V : B64} {η : Tops} {v Δ : P.F.E} (e : σ.log.etas V = some η) (h : σ.T (.tag V) = some v)
    (c : σ.2.C (.delta V) = some Δ) : X.RepS σ (answer X.J X.held (.etaMac X.J V η)) v := by
  rw [answer, if_neg (not_not.2 rfl)]
  refine (RepS.pt h).bind ((RepS.cell c).bind (.get fun s l _ => ?_))
  simp only [l.etas _ _ e, if_true]
  exact .bind (.pure _) (.pure _)
theorem etaMacS (t : X.Twins a b) (i : Party) {V : B64} (e : a.log.etas V = none) (η : Tops) :
    X.SyncS (Moves (some (i, 0, V)) ∅) a b (answer X.J X.held (.etaMac X.J V η)) (answer X.J X.held (.etaMac X.J V η))
      fun v v' a' b' => v = v' ∧ a'.log.etas V = some η ∧ a'.kept.chan = a.kept.chan ∧ b'.kept.chan = b.kept.chan := by
  unfold SyncS
  conv => enter [4]; rw [answer, if_neg (not_not.2 rfl)]
  conv => enter [5]; rw [answer, if_neg (not_not.2 rfl)]
  refine BothS.bind (SyncS.pt t _) fun v v' a₁ b₁ ⟨m₁, m₁', t₁, _, _, ev, _, _, h⟩ => ?_
  refine BothS.bind (SyncS.cell t₁ _) fun Δ _ a₂ b₂ ⟨m₂, m₂', t₂, _, _, _, _, _, c, _⟩ => .get ?_
  have e₂ : a₂.log.etas V = none := by rw [Calm.etas_eq (m₁.trans m₂), e]
  have e₂' : b₂.log.etas V = none := t₂.log ▸ e₂
  have h₂ := m₂.later.T _ _ h
  subst ev
  simp only [e₂, e₂']
  refine BothS.bind (Q := fun _ _ a' b' => Moves (some (i, 0, V)) ∅ a₂ a' ∧ Moves (some (i, 0, V)) ∅ b₂ b' ∧ X.Twins a' b' ∧
    a'.log.etas = update a₂.log.etas V (some η) ∧ a'.kept = a₂.kept ∧ b'.kept = b₂.kept) (.modify ⟨moves_eta i e₂ η,
      moves_eta i e₂' η, t₂.relog fun L => { L with etas := update L.etas V (some η) }, by dsimp only [St.log], rfl, rfl⟩) ?_
  intro _ _ a₃ b₃ ⟨m₃, m₃', t₃, e, ka, kb⟩
  have e₃ : a₃.log.etas V = some η := by rw [e, update_self]
  have h₃ := m₃.later.T _ _ h₂
  have c₃ := m₃.later.C _ _ c
  exact .pure ⟨(Calm.moves (m₁.trans m₂)).trans m₃, (Calm.moves (m₁'.trans m₂')).trans m₃', t₃, .etaMac e₃ h₃ c₃,
    .etaMac (t₃.log ▸ e₃) (t₃.T ▸ h₃) (t₃.C ▸ c₃), rfl, e₃, ka ▸ Calm.chan_eq (m₁.trans m₂), kb ▸ Calm.chan_eq (m₁'.trans m₂')⟩
theorem RepS.etaCheck {V : B64} {η : Tops} {v : P.F.E} (e : σ.log.etas V = some η) (h : σ.T (.tag V) = some v) (u : P.F.E) :
    X.RepS σ (answer X.J X.held (.etaCheck X.J V η u)) (u = v) := by
  rw [answer, if_neg (not_not.2 rfl)]
  refine .get fun s l _ => ?_
  simp only [l.etas _ _ e, if_true]
  exact (RepS.pt (l.T _ _ h)).map _
theorem etaCheckS (t : X.Twins a b) {V : B64} {η : Tops} (e : a.log.etas V = some η) (u : P.F.E) :
    X.SyncS Calm a b (answer X.J X.held (.etaCheck X.J V η u)) (answer X.J X.held (.etaCheck X.J V η u)) fun v v' _ _ => v = v' := by
  have e' : b.log.etas V = some η := t.log ▸ e
  unfold SyncS
  conv => enter [4]; rw [answer, if_neg (not_not.2 rfl)]
  conv => enter [5]; rw [answer, if_neg (not_not.2 rfl)]
  refine .get ?_
  simp only [e, e', if_true]
  refine BothS.map (BothS.mono (SyncS.pt t _) fun v v' a₁ b₁ ⟨m, m', t₁, _, _, ev, _, _, h⟩ => ?_)
  subst ev
  exact ⟨m, m', t₁, .etaCheck (m.later.etas _ _ e) h u, .etaCheck (m'.later.etas _ _ e') (t₁.T ▸ h) u, rfl⟩
theorem etaCheck_refused (t : X.Twins a b) {V : B64} {η η₀ : Tops} (e : a.log.etas V = some η₀) (n : η₀ ≠ η) (u : P.F.E) :
    X.BothS a b (answer X.J X.held (.etaCheck X.J V η u)) (answer X.J X.held (.etaCheck X.J V η u))
      fun v v' a' b' => ¬ v ∧ ¬ v' ∧ Calm a a' ∧ Calm b b' ∧ X.Twins a' b' := by
  have e' : b.log.etas V = some η₀ := t.log ▸ e
  rw [answer, if_neg (not_not.2 rfl)]
  refine .get ?_
  simp only [e, e', if_neg n]
  refine BothS.bind (Q := fun _ _ a' b' => Calm a a' ∧ Calm b b' ∧ X.Twins a' b') (.modify ?_) fun _ _ _ _ k => .pure ⟨id, id, k⟩
  exact ⟨calm_etaTests _, calm_etaTests _, t.relog fun L => { L with etaTests := (V, η, u) :: L.etaTests }⟩

/-! ## Pads -/
section Pad
variable {i l : Party} {V : B64} {u m₀ : Body P}
theorem RepS.padOf (n : ¬ (KeyName.pair s(i, l)).HeldBy X.J) (c : σ.kept.chan (i, l, V) = some m₀) (h : σ.T (.u i l V) = some u)
    (m : Body P) : X.RepS σ (padOf X.J X.held i l V m) (u - m₀) := by
  rw [Ops.padOf, if_neg n]
  refine (RepS.pt h).bind (.get fun s k _ => ?_)
  have c' := k.chan _ _ c
  simp only [c', Option.getD_some]
  refine (RepS.modify fun s' k' => ?_).bind (.pure _)
  rw [update_eq_self_iff.2 (k'.chan _ _ c').symm]
/-- The first message on a hidden link. -/
theorem padS (t : X.Twins a b) (n : ¬ (KeyName.pair s(i, l)).HeldBy X.J) (y : Place) (c : a.kept.chan (i, l, V) = none)
    (c' : b.kept.chan (i, l, V) = none) (m m' : Body P) :
    X.SyncS (Moves (some (i, y, V)) ∅) a b (padOf X.J X.held i l V m) (padOf X.J X.held i l V m') fun v v' a' b' =>
      ∃ u, a'.T (.u i l V) = some u ∧ v = u - m ∧ v' = u - m' ∧ a'.kept.chan = update a.kept.chan (i, l, V) (some m) ∧
        b'.kept.chan = update b.kept.chan (i, l, V) (some m') := by
  unfold SyncS
  conv => enter [4]; rw [padOf, if_neg n]
  conv => enter [5]; rw [padOf, if_neg n]
  refine BothS.bind (SyncS.pt t _) fun v v' a₁ b₁ ⟨k, k', t₁, _, _, ev, _, _, h⟩ => .get ?_
  have c₁ : a₁.kept.chan (i, l, V) = none := by rw [Calm.chan_eq k, c]
  have c₁' : b₁.kept.chan (i, l, V) = none := by rw [Calm.chan_eq k', c']
  subst ev
  simp only [c₁, c₁', Option.getD_none]
  refine BothS.bind (Q := fun _ _ a' b' => a' = ((a₁.log, { a₁.kept with chan := update a₁.kept.chan (i, l, V) (some m) }), a₁.2) ∧
    b' = ((b₁.log, { b₁.kept with chan := update b₁.kept.chan (i, l, V) (some m') }), b₁.2)) (.modify ⟨rfl, rfl⟩) ?_
  rintro _ _ a₂ b₂ ⟨ea, eb⟩
  have e₂ : a₂.kept.chan = update a.kept.chan (i, l, V) (some m) := by rw [ea, ← Calm.chan_eq k]
  have e₂' : b₂.kept.chan = update b.kept.chan (i, l, V) (some m') := by rw [eb, ← Calm.chan_eq k']
  have t₂ : X.Twins a₂ b₂ := by rw [ea, eb, ← t₁.log]; exact t₁.records t₁.calmA t₁.calmB t₁.pairs
  have h₂ : a₂.T (.u i l V) = some v := ea ▸ h
  exact .pure ⟨(Calm.moves k).trans (ea ▸ moves_chan y c₁ m), (Calm.moves k').trans (eb ▸ moves_chan y c₁' m'), t₂,
    .padOf n (by rw [e₂, update_self]) h₂ m, .padOf n (by rw [e₂', update_self]) (t₂.T ▸ h₂) m', v, h₂, rfl, rfl, e₂, e₂'⟩
end Pad

/-! ## The claim -/
theorem plainSpec {b : St P × Book} (t : X.Twins a b.1) : X.PlainSpec a b where
  ro x := Sync.core ((SyncS.pt t (.pub x)).imp fun _ _ _ _ _ _ _ q => ⟨q.1, q.2.2.2⟩)
  check x u := by
    by_cases h : x.key.HeldBy X.J ∨ x ∈ a.log.issued
    · exact SyncO.test (Sync.core ((checkS t h u).imp fun _ _ _ _ _ _ _ e => ⟨iff_of_eq e, fun _ => h⟩))
    · exact SyncO.refuse (BothS.core ((check_refused t (not_or.1 h).1 (not_or.1 h).2 u).mono
        fun _ _ _ _ ⟨n, n', m, m', t⟩ => ⟨n, n', m, m', rfl, t⟩))
  unsealHeld i l V c h := Sync.core (by rw [answer, padOf, if_pos h]; exact .map (.pure t ⟨rfl, rfl⟩))
  unsealHidden i l V c m m' u n e e' h :=
    Sync.core (.again t ((RepS.padOf n e h 0).map _) ((RepS.padOf n e' (t.T ▸ h) 0).map _) ⟨rfl, rfl⟩)
  etaHeld j V η η' h := Sync.core (by rw [answer, answer, if_pos h, if_pos h]; exact .pure t ⟨rfl, rfl⟩)
  etaHidden i V η e := Sync.core (etaMacS t i e η)
  etaCheck j V η u h := by
    by_cases hj : j = X.J
    · subst hj
      obtain ⟨η₀, e⟩ := Option.ne_none_iff_exists'.1 (h rfl)
      by_cases n : η₀ = η
      · subst n
        exact SyncO.test (Sync.core ((etaCheckS t e u).imp fun _ _ _ _ _ _ _ k => ⟨iff_of_eq k, fun _ _ => e⟩))
      · exact SyncO.refuse (BothS.core ((etaCheck_refused t e n u).mono fun _ _ _ _ ⟨n, n', m, m', t⟩ => ⟨n, n', m, m', rfl, t⟩))
    · refine SyncO.test (Sync.core ?_)
      rw [answer, if_pos hj]; exact .pure t ⟨Iff.rfl, fun _ e => absurd e hj⟩
  tags l p W i := .again t (.ext fun _ => rfl) (.ext fun _ => rfl) ⟨rfl, rfl⟩
  issue x := Sync.core (issueS t x)
end Fix
end Stateless.Steps.Ops
