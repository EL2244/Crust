import Stateless.Steps.Proof.Realizes.Lock.Seal
/-! # Two runs in step: one reply -/
noncomputable section
namespace Stateless.Steps.Ops
open Classical Finset Function Common
open Nunatak.Engine (B64)
open Stateless.Sessions (Index Item Book label)

/-- The first replies read `r` on the session's coordinates alone. -/
def EarlyReads : Prop := ∀ (P : Setup) (Memo : Type) F A (s : Sess) l r r' y n inbox (z : Run P Memo), s.Valid →
  (∀ k i, s.Uses k i → r k i = r' k i) → early F A s l r y n inbox z = early F A s l r' y n inbox z
namespace Fix
variable {P : Setup} {X : Fix P}
variable {D : Recs P} {z : Notes} {a a' : St P} {b b' : St P × Book} {s : Sess} {y : Place} {g : Index → Vec 5 (ZMod 8)} {n : ℕ}
  {slots : ℕ → Slots} {d : Delivery P} {V : B64} {w u : Run P Unit} {w' u' : Run P Shown} {inbox inbox' : Place → Option (Payload P)}

theorem speak_blank (he : EarlyReads) {Memo : Type} (F settle) (hv : s.Valid) (ha : y ≠ 0 → X.Asking z s y g)
    (hn : y = 0 ∨ n ≤ s.C.E + 2) (inbox) (w : Run P Memo) : speak F settle X.A s (label (X.muAt s)) g y n inbox w =
      speak F settle X.A s.blank (label (X.muAt s)) (X.g (label (X.muAt s))) y n inbox w := by
  unfold speak
  by_cases h0 : y = 0
  · rw [if_pos h0, if_pos h0]; rfl
  have hn := hn.resolve_left h0
  rw [if_neg h0, if_neg h0, if_pos hn, if_pos (show n ≤ s.blank.C.E + 2 from hn)]
  refine he P Memo F X.A s.blank _ _ _ y n inbox w hv fun k i hu => ?_
  have : s.item k ∈ s.list := by rw [Sess.item, List.getD_eq_getElem _ _ (show (k : ℕ) < s.list.length from hu.1)]; exact List.getElem_mem _
  simp only [publicPart, Sess.blank_kind, Sess.blank_item]
  cases hk : s.kind
  · rfl
  · rw [(ha h0).true' hk _ this]; rfl

theorem Opened.parent (h : X.Opened D z a b s y g n slots d V w w' inbox inbox') (k : X.After D z a b s y n slots V w w' u u' a' b')
    (hn : n ≤ s.C.E + 4) : ∀ m, n = m + 1 → ∃ ρ₀, D (s.party y, u.views m) = some ρ₀ ∧ ρ₀.one.z = w ∧ ρ₀.two.z = w' := by
  intro m hm
  obtain ⟨⟨_, _, t⟩, -⟩ := h.prev m hm
  obtain ⟨ρ, h1, -, -, -, -, -, h7⟩ := t.early (by omega)
  exact ⟨ρ, by rw [k.views, update_of_ne (by omega)]; exact h1, h7⟩

/-- A reply up to `E + 2`. -/
theorem round_early (hX : X.Ok) (he : EarlyReads) (ops : X.OpSpecs) (hs : X.StreamSpec) (hi : X.InvSpec) (hc : X.CarSpec)
    (hD : X.DealerSpec) (hO : X.OpenerSpec) (hV : X.VerifierSpec) (h : X.Opened D z a b s y g n slots d V w w' inbox inbox')
    (hn : n ≤ s.C.E + 2) : X.Both a b (round X.one.F X.one.settle X.A s (label (X.muAt s)) g y n V inbox w).run
      (round X.two.F X.two.settle X.A s (label (X.muAt s)) g y n V inbox' w').run (X.Reached z s y g n) := by
  have bl {Memo : Type} (F settle) (inbox) (w : Run P Memo) : round F settle X.A s (label (X.muAt s)) g y n V inbox w =
      round F settle X.A s.blank (label (X.muAt s)) (X.g (label (X.muAt s))) y n V inbox w := by
    unfold round
    simp only [speak_blank (s := s) he F settle h.started.valid h.asking (.inr hn), Sess.blank_blank]
  rw [bl, bl]
  rcases e : D (s.party y, V) with _ | ρ
  swap
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h.same e
    have ok := h.inv.recs _ _ e
    have rA := ok.againA.round (by rw [h1, h4]; exact hn)
    have rB := ok.againB.round (by rw [h1, h4]; exact hn)
    rw [ok.views_eq] at rB
    rw [h1, h2, h3, h4, h5, h6, h8] at rA
    rw [h1, h2, h3, h4, h5, h7, h9] at rB
    exact .again h.inv.twins rA rB (.inr ⟨_, _, D, _, rfl, rfl, at_rec h.inv e h1 h2 h3 h4 h.asking (by omega)⟩)
  rw [run_round, run_round, Sess.blank_blank]
  refine Both.bind (h.streams hX hs hi) fun u u' a₁ b₁ k => ?_
  obtain ⟨old, old', rd⟩ := h.ready k (by omega)
  obtain rfl := k.view
  obtain ⟨fA, fB⟩ := hi.free D z a₁ b₁ s.blank _ u.views slots n y k.inv h.started.valid rfl k.drewA.hist e
  have sp : X.SpeakSpec fun s y n => n ≤ s.C.E + 2 := fun D z a b s mu y n sl d o o' w w' i i' r c => by
    by_cases h0 : y = 0
    · exact hD D z a b s mu y n sl d o o' w w' i i' r ⟨h0, c⟩
    by_cases h1 : n ≤ s.C.E + 1
    · exact hO D z a b s mu y n sl d o o' w w' i i' r ⟨h0, h1⟩
    · exact hV D z a b s mu y n sl d o o' w w' i i' r ⟨h0, by omega⟩
  refine Both.obind (sp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rd hn fA fB) fun o o' a₂ b₂ q => ?_
  rcases q with ⟨e₁, e₂, c⟩ | ⟨v, v', e₁, e₂, c, r, r', q⟩
  · exact .inl ⟨e₁, e₂, .inl ⟨rfl, rfl, D, inv_calm hi k.inv c⟩⟩
  have lA := k.went.one.later.trans c.one.later
  have lB := k.went.two.later.trans c.two.later
  refine .inr ⟨v, v', e₁, e₂, Both.lift (Both.map (Both.mono (seal_add ops hi hc rd e ⟨by simp only [Sess.blank_C]; omega, fun _ => hn⟩ c q
    ⟨fun e => ⟨(h.zero e).1, (h.zero e).2.2.1⟩, fun m e => (h.prev m e).2.2.2.1.mono lA, fun _ => ⟨u, k.repA.mono c.one.later, r⟩,
      fun e => absurd e (by simp only [Sess.blank_C]; omega)⟩
    ⟨fun e => ⟨(h.zero e).2.1, (h.zero e).2.2.2⟩, fun m e => (h.prev m e).2.2.2.2.mono lB, fun _ => ⟨u', k.repB.mono c.two.later, r'⟩,
      fun e => absurd e (by simp only [Sess.blank_C]; omega)⟩ (h.parent k (by omega)))
    fun t t' a₃ b₃ ⟨_, D', κ, ρ, i, e, h1, h2, h3, h4, h5, h6⟩ => .inr ⟨_, _, D', ρ.slots, rfl, rfl, ?_⟩))⟩
  rw [← h5, ← h6]
  exact at_rec i e h1 h2 h3 h4 h.asking (by omega)

theorem place_of_last (h : n ≤ s.last y) (hn : s.C.E + 3 ≤ n) : y ≠ 0 := by
  rintro rfl
  simp only [Sess.last, if_true] at h; omega
theorem speak_late {Memo : Type} (F settle A l) (hy : y ≠ 0) (hn : s.C.E + 3 ≤ n) (inbox) (w : Run P Memo) :
    speak F settle A s l g y n inbox w = late F settle A s l g y n inbox w := by
  unfold speak; rw [if_neg hy, if_neg (by omega)]

/-- Reply `E + 3`. -/
theorem round_five (hX : X.Ok) (ops : X.OpSpecs) (hs : X.StreamSpec) (hi : X.InvSpec) (hc : X.CarSpec) (hU : X.UnmaskSpec)
    (h : X.Opened D z a b s y g (s.C.E + 3) slots d V w w' inbox inbox') :
    X.Both a b (round X.one.F X.one.settle X.A s (label (X.muAt s)) g y (s.C.E + 3) V inbox w).run
      (round X.two.F X.two.settle X.A s (label (X.muAt s)) g y (s.C.E + 3) V inbox' w').run (X.Reached z s y g (s.C.E + 3)) := by
  have hy := place_of_last h.last le_rfl
  rw [run_round, run_round]
  refine Both.bind (h.streams hX hs hi) fun u u' a₁ b₁ k => ?_
  obtain ⟨old, old', rd⟩ := h.ready k (by omega)
  obtain rfl := k.view
  rw [speak_late _ _ _ _ hy le_rfl, speak_late _ _ _ _ hy le_rfl, late, late, if_pos rfl, if_pos rfl]
  refine Both.obind (hU D z a₁ b₁ s y g slots d old old' u u' inbox inbox' rd (h.asking hy)) fun o o' a₂ ⟨σ, bk⟩ ⟨ea, eb, fu, en, q⟩ => ?_
  dsimp only at eb fu en q
  subst ea eb
  have i₂ := hi.book D z z a₂ b₁ bk k.inv fu subset_rfl en
  rcases q with ⟨e₁, e₂⟩ | ⟨v, v', e₁, e₂, th, sp, ev, ev'⟩
  · exact .inl ⟨e₁, e₂, .inl ⟨rfl, rfl, D, i₂⟩⟩
  rw [← k.views'] at ev'
  have mA : u.macD = w.macD := by rw [k.eqA]
  have mB : u'.macD = w'.macD := by rw [k.eqB]
  have zA : ({ u with memo := w.memo, sent := w.sent } : Run P Unit) = u := by rw [k.eqA]
  have zB : ({ u' with memo := w'.memo, sent := w'.sent } : Run P Shown) = u' := by rw [k.eqB]
  refine .inr ⟨v, v', e₁, e₂, Both.lift (Both.map ?_)⟩
  rcases e : D (s.party y, u.views (s.C.E + 3)) with _ | ρ
  · have rd₂ : X.Ready D z a₂ (b₁.1, bk) s.blank (X.muAt s) y (s.C.E + 3) slots d old old' u u' inbox inbox' :=
      { rd with inv := i₂, started := rd.started.mono fu subset_rfl }
    refine Both.mono (seal_add ops hi hc rd₂ e ⟨le_rfl, fun c => absurd c hy⟩ (.rfl i₂.twins) sp
      ⟨by simp, fun m e => (h.prev m e).2.2.2.1.mono k.went.one.later, fun c => absurd c (by simp only [Sess.blank_C]; omega), fun _ => ?_⟩
      ⟨by simp, fun m e => (h.prev m e).2.2.2.2.mono k.went.two.later, fun c => absurd c (by simp only [Sess.blank_C]; omega), fun _ => ?_⟩
      (h.parent k (by omega))) fun t t' a₃ b₃ ⟨eb, D', κ, ρ, i, e, h1, h2, h3, h4, h5, h6⟩ => .inr ⟨_, _, D', ρ.slots, rfl, rfl, ?_⟩
    · rw [ev, ← mA]; exact ⟨by dsimp only; rw [zA]; exact k.repA, rfl⟩
    · rw [ev', ← mB]; exact ⟨by dsimp only; rw [zB]; exact k.repB, rfl⟩
    · rw [← h5, ← h6]
      exact at_rec i e h1 h2 h3 h4 h.asking fun _ => eb ▸ th
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := h.same e
  have ok := i₂.recs _ _ e
  have e5 : ρ.n = ρ.s.C.E + 3 := by rw [h1, h4]; rfl
  obtain ⟨sA, dA⟩ := ok.againA.five e5
  obtain ⟨sB, dB⟩ := ok.againB.five e5
  have nA := (ok.ownA.unmasked (h3 ▸ hy) e5).1
  have nB := (ok.ownB.unmasked (h3 ▸ hy) e5).1
  have tA := ok.againA.sends
  have tB := ok.againB.sends
  rw [ok.views_eq] at sB tB
  rw [h1, h3, h4, h5, h6] at sA
  rw [h1, h3, h4, h5, h7] at sB
  rw [h1, h3, h4, h5] at tA tB
  have : Nonempty Book := ⟨bk⟩
  have uA := k.repA.unique i₂.twins.liveA sA
  have uB := k.repB.unique i₂.twins.liveB sB
  rw [h1, h2, h3, h6, ← mA] at dA
  rw [h1, h2, h3, h7, ← mB] at dB
  rw [h1, h2, h3] at nA nB
  have fA : (v.1, { v.2 with sent := ρ.one.z.sent }) = (ρ.one.said, ρ.one.z) := by
    rw [ev, dA, uA]; dsimp only; erw [← nA]; rfl
  have fB : (v'.1, { v'.2 with sent := ρ.two.z.sent }) = (ρ.two.said, ρ.two.z) := by
    rw [ev', dB, uB]; dsimp only; erw [← nB]; rfl
  rw [← (Prod.mk.inj fA).1] at tA
  rw [← (Prod.mk.inj fB).1] at tB
  refine .again i₂.twins tA tB (.inr ⟨_, _, D, ρ.slots, rfl, rfl, ?_⟩)
  rw [fA, fB]
  exact at_rec i₂ e h1 h2 h3 h4 h.asking fun _ => th

/-- The encryption of a reply from `E + 4` on. -/
theorem late_send (ops : X.OpSpecs) (hi : X.InvSpec) (h : X.Opened D z a b s y g n slots d V w w' inbox inbox')
    (k : X.After D z a b s y n slots V w w' u u' a' b') (hn : s.C.E + 4 ≤ n) {o o' a₂ b₂} (q : X.Told D z a' b' s y g n u u' o o' a₂ b₂) :
    (o = none ∧ o' = none ∧ X.Reached z s y g n none none a₂ b₂) ∨ ∃ v v', o = some v ∧ o' = some v' ∧ X.Both a₂ b₂
      (OptionT.lift ((fun sent => (v.1, { v.2 with sent })) <$> sendAll s.blank y n V v.1.out)).run
      (OptionT.lift ((fun sent => (v'.1, { v'.2 with sent })) <$> sendAll s.blank y n V v'.1.out)).run (X.Reached z s y g n) := by
  obtain ⟨i, cA, cB, fu, ⟨e, e'⟩ | ⟨v, v', e, e', sd, lt, fA, fB, cl, fo⟩⟩ := q
  · exact .inl ⟨e, e', .inl ⟨rfl, rfl, D, i⟩⟩
  refine .inr ⟨v, v', e, e', Both.lift (Both.map ?_)⟩
  rw [sd]
  refine Both.mono ((ops a₂ b₂ i.twins).2.2 s.blank y n V v.1.out fun x c e => (cl x _ e).1 c rfl)
    fun t t' a₃ b₃ ⟨m, _, _, et⟩ => .inr ⟨_, _, D, slots, rfl, rfl, ?_⟩
  have dA := (k.drewA.mono cA.later).mono m.one.later
  have dB := (k.drewB.mono cB.later).mono m.two.later
  have st : X.Started z b₃.2 s.blank (X.muAt s) y := m.book ▸ (k.went.book ▸ h.started : X.Started z b'.2 _ _ y).mono fu subset_rfl
  refine ⟨hi.moves _ _ _ _ _ _ _ i m ?_, st, h.asking, ⟨fA.1 ▸ dA.hist, ?_, ?_⟩, ⟨fB.1 ▸ dB.hist, ?_, ?_⟩,
    fB.1.trans (k.views'.trans fA.1.symm), et.symm, ⟨rfl, rfl, m.book ▸ fo⟩, fun c => by omega, fun c => by omega,
    fun _ => m.book ▸ ⟨lt.memo, lt.agree, lt.seven⟩⟩
  · rintro _ ⟨x, p, ex, rfl⟩
    have nm : V ∈ Names a₂.T := k.view ▸ (k.drewA.mono cA.later).hist.view_mem le_rfl
    refine ⟨(cl x p ex).1, m.one.grow.names nm, fun c => Clear.grow m.one.grow nm (k.view ▸ (cl x p ex).2 fun j => c ?_)⟩
    exact holds_iff.2 (.inr j)
  · dsimp only; rw [fA.1, fA.2.1]; exact dA.stA
  · dsimp only; rw [fA.1, fA.2.2]; exact dA.stB
  · dsimp only; rw [fB.1, fB.2.1]; exact dB.stA
  · dsimp only; rw [fB.1, fB.2.2]; exact dB.stB

/-- **One reply.** -/
theorem roundSpec (hX : X.Ok) (he : EarlyReads) (ops : X.OpSpecs) (hs : X.StreamSpec) (hi : X.InvSpec) (hc : X.CarSpec)
    (hD : X.DealerSpec) (hO : X.OpenerSpec) (hV : X.VerifierSpec) (hU : X.UnmaskSpec) (hR : X.RounderSpec) (hS : X.SignerSpec) :
    X.RoundSpec := by
  intro D z a b s y g n slots d V w w' inbox inbox' h
  by_cases h2 : n ≤ s.C.E + 2
  · exact round_early hX he ops hs hi hc hD hO hV h h2
  by_cases h3 : n = s.C.E + 3
  · subst h3; exact round_five hX ops hs hi hc hU h
  have hy := place_of_last h.last (by omega)
  rw [run_round, run_round]
  refine Both.bind (h.streams hX hs hi) fun u u' a₁ b₁ k => ?_
  rw [speak_late _ _ _ _ hy (by omega), speak_late _ _ _ _ hy (by omega)]
  refine Both.obind (Q := X.Told D z a₁ b₁ s y g n u u') ?_ fun o o' a₂ b₂ q => late_send ops hi h k (by omega) q
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨⟨_, _, t⟩, -, hh, -⟩ := h.prev m rfl
  by_cases h4 : m = s.C.E + 3
  · subst h4
    obtain ⟨old, old', rd⟩ := h.ready k le_rfl
    exact hR D z a₁ b₁ s y g slots d old old' u u' inbox inbox' rd (h.asking hy) (k.went.book ▸ t.through rfl)
  have lt := t.late (by omega)
  have hk : s.kind = .attempts := by
    have := h.last
    unfold Sess.last at this
    rw [if_neg hy] at this
    cases e : s.kind
    · rw [if_pos e] at this; omega
    · rfl
  refine hS D z a₁ b₁ s y g m slots d u u' inbox inbox' k.inv h.started.valid hk hy (by omega) k.drewA.hist ?_ ?_
  · rw [k.eqA, k.eqB, k.went.book]; exact ⟨lt.memo, lt.agree, lt.seven⟩
  · rw [show u.views m = w.views m by rw [k.views, update_of_ne (by omega)], show u.sent = w.sent by rw [k.eqA]]
    exact hh.mono .rfl k.went.one.later
end Fix
end Stateless.Steps.Ops
