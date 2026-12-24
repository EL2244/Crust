import Stateless.Steps.Proof.Realizes.Lock.Turn
/-! # Two runs in step: the record of a new reply -/
noncomputable section
namespace Stateless.Steps.Ops.Fix
open Classical Finset Function Common
open Nunatak.Engine (B64)
open Stateless.Sessions (Index Item Book label)

variable {P : Setup} {X : Fix P}
/-- What one game knows of the parts of a reply before its encryption, for running it again. -/
structure Before (X : Fix P) {Memo τ : Type} (G : Game P Memo τ) (σ : St P) (s : Sess) (mu : Bytes) (y : Place) (n : ℕ) (d : Delivery P)
    (V : B64) (w : Run P Memo) (inbox : Place → Option (Payload P)) (v : Said P × Run P Memo) : Prop where
  start : n = 0 → w = run₀ ∧ inbox = fun _ => none
  opens : ∀ m, n = m + 1 → X.Rep G.e σ (openDelivery s y m d w).run (some (inbox, V))
  round : n ≤ s.C.E + 2 → ∃ u, X.Rep G.e σ (streams s y n V w) u ∧
    X.Rep G.e σ (speak G.F G.settle X.A s (label mu) (X.g (label mu)) y n inbox u).run (some v)
  five : n = s.C.E + 3 → let u := G.um s mu y (v.2.views (s.C.E + 1)) (topsOf s (halfE G.F X.A s (label mu) y v.2)) w.macD
    X.Rep G.e σ (streams s y n V w) { v.2 with memo := w.memo, sent := w.sent } ∧
      v.1 = .only (toOne (across y) (.sealed (planesOf u.1, 0, 0, 0, 0, u.2.1, 0)))
theorem Before.again {Memo τ : Type} {G : Game P Memo τ} {σ σ' s mu y n d V w inbox v sent} (h : X.Before G σ s mu y n d V w inbox v)
    (bl : s.blank = s) (l : Later σ σ') (hV : v.2.views n = V) (r : X.Rep G.e σ' (sendAll s y n V v.1.out) sent) (msg : Msgs P) :
    X.Again G σ' s mu y n d ⟨w, inbox, v.1, { v.2 with sent }, msg⟩ := by
  subst hV
  refine ⟨h.start, fun m e => (h.opens m e).mono l, fun e => ?_, r, fun e => ⟨(h.five e).1.mono l, (h.five e).2⟩⟩
  obtain ⟨u, r₁, r₂⟩ := h.round e
  rw [run_round, bl]
  refine (r₁.mono l).bind ?_
  rw [OptionT.run_bind]
  exact (r₂.mono l).bind ((r.map _).bind (.pure _))

variable {D : Recs P} {z : Notes} {a a' : St P} {b b' : St P × Book} {s : Sess} {mu : Bytes} {y : Place} {n : ℕ}
  {slots : ℕ → Slots} {d : Delivery P} {old old' : Msgs P} {w u : Run P Unit} {w' u' : Run P Shown}
  {inbox inbox' : Place → Option (Payload P)} {v : Said P × Run P Unit} {v' : Said P × Run P Shown}
/-- The encryption of a new reply of steps 1 to 5, and its record. -/
theorem seal_add (ops : X.OpSpecs) (hi : X.InvSpec) (hc : X.CarSpec)
    (h : X.Ready D z a b s mu y n slots d old old' u u' inbox inbox') (new : D (s.party y, u.views n) = none)
    (hn : n ≤ s.C.E + 3 ∧ (y = 0 → n ≤ s.C.E + 2)) (k : X.Went (Moves (some (s.party y, y, u.views n)) ∅) a b a' b')
    (sp : X.Spoke a a' b.1 b'.1 s mu y n old old' u u' inbox inbox' v v')
    (bA : X.Before X.one a' s mu y n d (u.views n) w inbox v) (bB : X.Before X.two b'.1 s mu y n d (u.views n) w' inbox' v')
    (par : ∀ m, n = m + 1 → ∃ ρ₀, D (s.party y, u.views m) = some ρ₀ ∧ ρ₀.one.z = w ∧ ρ₀.two.z = w') :
    X.Both a' b' (sendAll s y n (u.views n) v.1.out) (sendAll s y n (u.views n) v'.1.out) fun t t' a'' b'' => b''.2 = b.2 ∧
      ∃ D' κ ρ, X.Inv D' z a'' b'' ∧ D' κ = some ρ ∧ ρ.s = s ∧ ρ.mu = mu ∧ ρ.y = y ∧ ρ.n = n ∧
        (ρ.one.said, ρ.one.z) = (v.1, { v.2 with sent := t }) ∧ (ρ.two.said, ρ.two.z) = (v'.1, { v'.2 with sent := t' }) := by
  obtain ⟨fA, fB⟩ := hi.free D z a b s _ u.views slots n y h.inv h.started.valid h.blank h.drewA.hist new
  have car := hc D z a b s mu y n slots d old old' u u' inbox inbox' v.1.out v'.1.out h sp.sealed
  have outy : v.1.out y = none := by have := sp.out y; rw [if_neg Sess.not_due_self] at this; exact this.1
  refine Both.mono ((ops a' b' k.twins).2.1 s y n (u.views n) v.1.out v'.1.out h.started.valid.1 outy fun x => ?_)
    fun t t' a'' b'' ⟨k', r, r', e, iss, st⟩ => ⟨k'.book.trans k.book, ?_⟩
  · have := sp.out x
    split_ifs at this with due
    · obtain ⟨m, m', e, e'⟩ := this
      refine .inr ⟨m, m', e, e', ?_⟩
      split_ifs with hh
      · have := (sp.rel.gave n le_rfl x due).held hh
        rwa [extend_out, extend_out, e, e'] at this
      · rw [sp.frameA.2.2.2, sp.frameB.2.2.2]; exact ⟨fA.chan _, fB.chan _⟩
    · exact .inl this
  subst e
  have all := (k.mono fun _ _ m => m.mono (N' := Set.univ) (.inr rfl) (Set.empty_subset _)).trans k'
  have vA : v.2.views = u.views := sp.frameA.1
  have vB : v'.2.views = u.views := sp.frameB.1.trans h.views
  have dA : X.Drew a s mu y n slots v.2 := ⟨vA ▸ h.drewA.hist, by rw [vA, sp.frameA.2.1]; exact h.drewA.stA,
    by rw [vA, sp.frameA.2.2.1]; exact h.drewA.stB⟩
  have dB : X.Drew b.1 s mu y n slots v'.2 := ⟨sp.frameB.1 ▸ h.drewB.hist, by rw [sp.frameB.1, sp.frameB.2.1]; exact h.drewB.stA,
    by rw [sp.frameB.1, sp.frameB.2.2.1]; exact h.drewB.stB⟩
  have oA := sp.ownA.mono k'.one.later (dA.mono k.one.later) h.started.honest
  have oB := sp.ownB.mono k'.two.later (dB.mono k.two.later) h.started.honest
  have dA' := dA.mono all.one.later
  have dB' := dB.mono all.two.later
  let ρ : Rec P := ⟨s, mu, y, n, slots, d, ⟨w, inbox, v.1, { v.2 with sent := t }, extend s old n y inbox v.1.out⟩,
    ⟨w', inbox', v'.1, { v'.2 with sent := t }, extend s old' n y inbox' v'.1.out⟩⟩
  refine ⟨_, (s.party y, u.views n), ρ, hi.add D z a b a'' b'' ρ (u.views n) h.inv new all (fun x hx => ?_) ?_, update_self .., rfl, rfl,
    rfl, rfl, rfl, rfl⟩
  · refine (iss x hx).imp_left fun i => ?_
    simpa using k.one.issued i
  refine ⟨by rw [← vA], h.blank, all.book ▸ h.started, hn, ⟨⟨dA'.hist, dA'.stA, dA'.stB⟩, fun m hm x due => ?_, fun m hm x due => ?_, fun x => ?_,
    ⟨sp.quiet.1, sp.quiet.2.1⟩⟩, ⟨⟨dB'.hist, dB'.stA, dB'.stB⟩, fun m hm x due => ?_, fun m hm x due => ?_, fun x => ?_, sp.quiet.2.2⟩,
    { oA with }, { oB with }, { sp.rel with }, rfl, bA.again h.blank k'.one.later (by rw [vA]) r _,
    bB.again h.blank k'.two.later (by rw [vB]) r' _, fun m hm => ?_⟩
  · exact vA ▸ (car m hm x y (.inr rfl) due).1.mono all.one.later
  · exact vA ▸ (car m hm y x (.inl rfl) due).1.mono all.one.later
  · have := sp.out x
    split_ifs at this ⊢ with due
    · obtain ⟨m, m', e, e'⟩ := this
      exact ⟨m, e, by show extend _ _ _ _ _ _ _ _ _ = _; rw [extend_out, e]; rfl, vA ▸ ((st x).2 m m' e e').1⟩
    · exact ⟨this.1, (st x).1 this.1⟩
  · exact vB ▸ (car m hm x y (.inr rfl) due).2.1.mono all.two.later
  · exact vB ▸ (car m hm y x (.inl rfl) due).2.1.mono all.two.later
  · have := sp.out x
    split_ifs at this ⊢ with due
    · obtain ⟨m, m', e, e'⟩ := this
      exact ⟨m', e', by show extend _ _ _ _ _ _ _ _ _ = _; rw [extend_out, e']; rfl, vB ▸ ((st x).2 m m' e e').2⟩
    · exact ⟨this.2, (st x).1 this.1⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hd, hh⟩ := h.prev m hm
    exact ⟨hd, fun x => ⟨(hh.due x).2, fun c => (hh.slots x c).2.mono all.one.later.T⟩, vA ▸ par m hm⟩
end Stateless.Steps.Ops.Fix
