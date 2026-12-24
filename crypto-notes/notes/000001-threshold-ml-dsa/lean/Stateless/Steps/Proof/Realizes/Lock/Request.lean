import Stateless.Steps.Proof.Realizes.Lock.Start
/-! # Two runs in step: a request, and the whole run -/
noncomputable section
namespace Stateless.Steps.Ops
open Classical Finset Function Common
open Nunatak.Engine (B64)
open Stateless.Sessions (Index Item Book label FactsHold)

namespace Fix
variable {P : Setup} (X : Fix P)
/-- The `μ` of a session. -/
abbrev muAt (s : Sess) : Bytes := muOf X.H X.pk s.S.msg
/-- A party after reply `n` of a request. -/
structure At (D : Recs P) (z : Notes) (a : St P) (b : St P × Book) (s : Sess) (y : Place) (g : Index → Vec 5 (ZMod 8)) (n : ℕ)
    (slots : ℕ → Slots) (v : Said P × Run P Unit) (v' : Said P × Run P Shown) : Prop where
  inv : X.Inv D z a b
  started : X.Started z b.2 s.blank (X.muAt s) y
  asking : y ≠ 0 → X.Asking z s y g
  drewA : X.Drew a s.blank (X.muAt s) y n slots v.2
  drewB : X.Drew b.1 s.blank (X.muAt s) y n slots v'.2
  views : v'.2.views = v.2.views
  sent : v'.2.sent = v.2.sent
  facts : v'.1.facts = v.1.facts ∧ v'.1.sig = v.1.sig ∧ ∀ f ∈ v.1.facts, X.FactOK b.2 (s.party y) (label (X.muAt s)) f
  early : n ≤ s.C.E + 3 → ∃ ρ, D (s.party y, v.2.views n) = some ρ ∧ ρ.s = s.blank ∧ ρ.mu = X.muAt s ∧ ρ.y = y ∧ ρ.n = n ∧
    (∀ k < n, ρ.slots k = slots k) ∧ ρ.one.z = v.2 ∧ ρ.two.z = v'.2
  through : n = s.C.E + 3 → X.Through b.2 s y
  late : s.C.E + 4 ≤ n → X.Late b.2 s y g n v.2 v'.2
/-- A party that has the view `V` of round `n` and the messages of the round before. -/
structure Opened (D : Recs P) (z : Notes) (a : St P) (b : St P × Book) (s : Sess) (y : Place) (g : Index → Vec 5 (ZMod 8)) (n : ℕ)
    (slots : ℕ → Slots) (d : Delivery P) (V : B64) (w : Run P Unit) (w' : Run P Shown)
    (inbox inbox' : Place → Option (Payload P)) : Prop where
  inv : X.Inv D z a b
  started : X.Started z b.2 s.blank (X.muAt s) y
  asking : y ≠ 0 → X.Asking z s y g
  last : n ≤ s.last y
  hist : Hist a.T s.blank (label (X.muAt s)) (update w.views n V) slots n
  views : w'.views = w.views
  zero : n = 0 → w = run₀ ∧ w' = run₀ ∧ (inbox = fun _ => none) ∧ inbox' = fun _ => none
  prev : ∀ m, n = m + 1 → (∃ u u', X.At D z a b s y g m slots (u, w) (u', w')) ∧ d.slots = slots m ∧
    X.Heard D a s.blank (X.muAt s) y m (w.views m) w.sent d inbox inbox' ∧
    X.Rep X.realHost a (openDelivery s.blank y m d w).run (some (inbox, V)) ∧
    X.Rep X.simHost b.1 (openDelivery s.blank y m d w').run (some (inbox', V))
/-- The end of a part of a request: both refused, or both are after reply `n`. -/
def Reached (z : Notes) (s : Sess) (y : Place) (g : Index → Vec 5 (ZMod 8)) (n : ℕ) (o : Option (Said P × Run P Unit))
    (o' : Option (Said P × Run P Shown)) (a : St P) (b : St P × Book) : Prop :=
  (o = none ∧ o' = none ∧ ∃ D, X.Inv D z a b) ∨ ∃ v v' D slots, o = some v ∧ o' = some v' ∧ X.At D z a b s y g n slots v v'
/-- One reply. -/
def RoundSpec : Prop := ∀ D z a b s y g n slots d V w w' inbox inbox', X.Opened D z a b s y g n slots d V w w' inbox inbox' →
  X.Both a b (round X.one.F X.one.settle X.A s (label (X.muAt s)) g y n V inbox w).run
    (round X.two.F X.two.settle X.A s (label (X.muAt s)) g y n V inbox' w').run (X.Reached z s y g n)

variable {X}
theorem inv_calm (hi : X.InvSpec) {D z a b a' b'} (h : X.Inv D z a b) (w : X.Went Calm a b a' b') : X.Inv D z a' b' :=
  hi.moves D z a b a' b' ∅ h w fun _ k => nomatch k
theorem Drew.moves {Memo : Type} {σ σ' : St P} {s mu y n slots slots'} {w : Run P Memo} {κ N} (h : X.Drew σ s mu y n slots w)
    (m : Moves κ N σ σ') (e : ∀ k < n, slots' k = slots k) : X.Drew σ' s mu y n slots' w :=
  ⟨⟨m.later.T _ _ h.hist.1, fun k hk => e k hk ▸ m.later.T _ _ (h.hist.2 k hk)⟩, m.S ▸ h.stA, m.S ▸ h.stB⟩
theorem At.calm (hi : X.InvSpec) {D z a b a' b' s y g n slots slots' v v'} (h : X.At D z a b s y g n slots v v')
    (w : X.Went Calm a b a' b') (e : ∀ k < n, slots' k = slots k) : X.At D z a' b' s y g n slots' v v' :=
  ⟨inv_calm hi h.inv w, w.book ▸ h.started, h.asking, h.drewA.moves w.one e, h.drewB.moves w.two e, h.views, h.sent, w.book ▸ h.facts,
    fun k => have ⟨ρ, h1, h2, h3, h4, h5, h6, h7⟩ := h.early k; ⟨ρ, h1, h2, h3, h4, h5, fun k hk => (h6 k hk).trans (e k hk).symm, h7⟩,
    w.book ▸ h.through, w.book ▸ h.late⟩

/-- One delivery and the reply to it. -/
theorem step_both (hi : X.InvSpec) (ho : X.OpenSpec) (hr : X.RoundSpec) {D z a b s y g n slots v v'} (d : Delivery P)
    (h : X.At D z a b s y g n slots v v') (hn : n + 1 ≤ s.last y) :
    X.Both a b (step X.one.F X.one.settle X.A s (label (X.muAt s)) g y v (d, n)).run
      (step X.two.F X.two.settle X.A s (label (X.muAt s)) g y v' (d, n)).run (X.Reached z s y g (n + 1)) := by
  refine Both.obind (ho D z a b s.blank _ y n slots d v.2 v'.2 h.inv h.started.valid rfl h.started.length h.started.honest
    h.drewA.hist h.views h.sent) fun o o' a' b' q => ?_
  rcases q with ⟨e, e', w⟩ | ⟨⟨inbox, V⟩, ⟨inbox', V'⟩, e, e', w, r, r', rfl, nx, hd⟩
  · exact .inl ⟨e, e', .inl ⟨rfl, rfl, D, inv_calm hi h.inv w⟩⟩
  have h' := h.calm hi w (slots' := update slots n d.slots) fun k hk => update_of_ne hk.ne _ _
  refine .inr ⟨_, _, e, e', hr D z a' b' s y g (n + 1) (update slots n d.slots) d _ v.2 v'.2 inbox inbox'
    ⟨h'.inv, h'.started, h.asking, hn, ⟨?_, fun k hk => ?_⟩, h.views, by simp, fun m hm => ?_⟩⟩
  · rw [update_of_ne (by omega)]; exact h'.drewA.hist.1
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · rw [update_of_ne (f := v.2.views) (by omega), update_of_ne (f := v.2.views) (by omega)]; exact h'.drewA.hist.2 k hk
    · rw [update_of_ne (by omega), update_self, update_self]; exact nx
  · obtain rfl : n = m := by omega
    exact ⟨⟨_, _, h'⟩, by rw [update_self], hd, r, r'⟩

theorem steps_both (hi : X.InvSpec) (ho : X.OpenSpec) (hr : X.RoundSpec) {z s y g} (ds : List (Delivery P)) :
    ∀ {D a b n slots v v'}, X.At D z a b s y g n slots v v' → n + ds.length ≤ s.last y →
    X.Both a b ((ds.zipIdx n).foldlM (step X.one.F X.one.settle X.A s (label (X.muAt s)) g y) v).run
      ((ds.zipIdx n).foldlM (step X.two.F X.two.settle X.A s (label (X.muAt s)) g y) v').run (X.Reached z s y g (n + ds.length)) := by
  induction ds with
  | nil => exact fun h _ => .pure (.inr ⟨_, _, _, _, rfl, rfl, h⟩)
  | cons d ds ih =>
    intro D a b n slots v v' h hn
    simp only [List.zipIdx_cons, List.foldlM_cons, List.length_cons] at hn ⊢
    refine Both.obind (step_both hi ho hr d h (by omega)) fun o o' a' b' q => q.imp (fun ⟨e, e', k⟩ => ⟨e, e', .inl ⟨rfl, rfl, k⟩⟩)
      fun ⟨u, u', D', sl, e, e', k⟩ => ⟨u, u', e, e', ?_⟩
    rw [show n + (ds.length + 1) = n + 1 + ds.length by omega]
    exact ih k (by omega)

/-- The rounds of a request that started. -/
theorem rounds_both (ops : X.OpSpecs) (hi : X.InvSpec) (ho : X.OpenSpec) (hr : X.RoundSpec) {D z a b y g} (rq : Request P)
    (h : X.Inv D z a b) (hs : X.Started z b.2 rq.sess.blank (X.muAt rq.sess) y) (ha : y ≠ 0 → X.Asking z rq.sess y g)
    (hy : rq.sess.party y = rq.party) :
    X.Both a b (rounds X.one.F X.one.settle X.A (label (X.muAt rq.sess)) rq y g).run
      (rounds X.two.F X.two.settle X.A (label (X.muAt rq.sess)) rq y g).run fun o o' a' b' => o = o' ∧ ∃ D, X.Inv D z a' b' := by
  refine Both.obind (SyncO.need h.twins Iff.rfl) fun o o' a' b' q => ?_
  rcases q with ⟨e, e', w⟩ | ⟨_, _, e, e', w, -, -, hn, -⟩
  · exact .inl ⟨e, e', rfl, D, inv_calm hi h w⟩
  refine .inr ⟨_, _, e, e', Both.obind (SyncO.lift ((ops a' b' w.twins).1.ro _)) fun o o' a₁ b₁ q => ?_⟩
  rcases q with ⟨e, e', w'⟩ | ⟨V, _, e, e', w', -, -, rfl, hV⟩
  · exact .inl ⟨e, e', rfl, D, inv_calm hi h (w.trans w')⟩
  have w₁ := w.trans w'
  refine .inr ⟨_, _, e, e', Both.obind (hr D z a₁ b₁ rq.sess y g 0 (fun _ _ _ => none) ⟨fun _ => none, fun _ _ => none⟩ V run₀ run₀ _ _
    ⟨inv_calm hi h w₁, w₁.book ▸ hs, ha, Nat.zero_le _, ⟨hV, by simp⟩, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩, by simp⟩)
    fun o o' a₂ b₂ q => q.imp (fun ⟨e, e', k⟩ => ⟨e, e', rfl, k⟩) fun ⟨v, v', D₂, sl, e, e', k⟩ => ⟨v, v', e, e', ?_⟩⟩
  refine Both.obind (steps_both hi ho hr rq.deliveries k (by simpa using hn)) fun o o' a₃ b₃ q =>
    q.imp (fun ⟨e, e', k⟩ => ⟨e, e', rfl, k⟩) fun ⟨⟨u, x⟩, ⟨u', x'⟩, D₃, sl, e, e', k⟩ => ⟨_, _, e, e', ?_⟩
  obtain ⟨e₁, e₂, ok⟩ := k.facts
  dsimp only at e₁ e₂ ok ⊢
  rw [e₁]
  refine Both.obind (SyncO.lift (reports_sync ops rq.party _ u.facts subset_rfl a₃ b₃ k.inv.twins)) fun o o' a₄ b₄ q => ?_
  rcases q with ⟨e, e', w⟩ | ⟨_, _, e, e', w, -, -, rfl⟩
  · exact .inl ⟨e, e', rfl, D₃, inv_calm hi k.inv w⟩
  refine .inr ⟨_, _, e, e', .pure ⟨by rw [e₂, show x'.sent = x.sent from k.sent], D₃, hi.moves _ _ _ _ _ _ _ k.inv w ?_⟩⟩
  rintro _ ⟨f, hf, rfl | ⟨j, rfl⟩⟩ <;> exact hy ▸ ok f hf

theorem length_muAt (s : Sess) : (X.muAt s).length = 64 := by
  rw [muAt, muOf, take, List.length_take, List.length_ofFn]; rfl
/-- One call or request of the forger. -/
theorem host_both (ops : X.OpSpecs) (hi : X.InvSpec) (ho : X.OpenSpec) (hr : X.RoundSpec) (x : Asks P) {D z a b} (h : X.Inv D z a b) :
    X.Both a b (host X.one.F X.one.settle X.A X.H X.pk X.J x z) (host X.two.F X.two.settle X.A X.H X.pk X.J x z)
      fun v v' a' b' => v = v' ∧ ∃ D, X.Inv D v.2 a' b' := by
  rcases x with x | rq
  · exact Both.map (Both.mono ((ops a b h.twins).1.ro x) fun _ _ _ _ q => ⟨by rw [q.2.2.2.1], D, inv_calm hi h q.1⟩)
  simp only [host]
  split_ifs with hJ
  · exact .pure ⟨rfl, D, h⟩
  refine Both.bind (start_sync ops h.twins h.facts _ rq hJ) fun o o' a' b' q => ?_
  rcases q with ⟨rfl, rfl, w⟩ | ⟨⟨y, g⟩, _, rfl, rfl, w, -, -, rfl, hv, hy, hf⟩
  · exact .pure ⟨rfl, D, inv_calm hi h w⟩
  have h' := inv_calm hi h w
  rw [← w.book] at hf
  have sub : z.started ⊆ (noted z rq (label (X.muAt rq.sess)) y).started := by
    unfold noted; dsimp only; split_ifs
    exacts [Set.subset_insert _ _, subset_rfl]
  have he : X.End (noted z rq (label (X.muAt rq.sess)) y) b'.2 := by
    obtain ⟨h1, h2, h3, h4⟩ := h'.book
    refine ⟨fun m hm => ?_, h2.trans sub, fun m hm => .inr (h3 m hm), fun S hS => ?_⟩
    · obtain ⟨i, j, ne, hi, hj⟩ := h1 m hm
      exact ⟨i, j, ne, .inr hi, .inr hj⟩
    unfold noted at hS; dsimp only at hS
    split_ifs at hS with c
    · rcases hS with rfl | hS
      · refine ⟨?_, rq.party, ?_, hJ, (hf c.1 c.2).1⟩
        · have := hv; unfold Sess.Valid at this ⊢; rw [c.2] at this; exact this
        · rw [← hy]; have := c.1; fin_cases y
          exacts [absurd rfl this, .inl rfl, .inr rfl]
      · exact h4 S hS
    · exact h4 S hS
  have h'' := hi.book D z _ a' b' b'.2 h' ⟨subset_rfl, subset_rfl, subset_rfl⟩ (Set.subset_insert _ _) he
  refine Both.bind (rounds_both ops hi ho hr rq h'' ⟨hv, length_muAt _, hy ▸ hJ, hy ▸ .inl rfl, fun h0 hk => hy ▸ (hf h0 hk).1⟩
    (fun h0 => ⟨h0, fun hk => ?_, .inl rfl, fun hk => (hf h0 hk).2⟩) hy) fun _ _ _ _ q => .pure ⟨by rw [q.1], q.2⟩
  unfold noted; dsimp only; rw [if_pos ⟨h0, hk⟩]; exact .inl rfl

theorem inv_init : X.Inv (fun _ => none) ⟨∅, ∅, ∅⟩ St.init (St.init, ⟨∅, ∅, ∅⟩) := by
  have l : X.Live St.init := ⟨id, inj_empty, closed_empty, ((good_init (Cl := X.stated)).2 id).2⟩
  refine ⟨⟨rfl, rfl, rfl, l, l, id, id, by simp [St.init]⟩, ⟨by simp [St.init], by simp [St.init],
    fun _ _ _ _ _ _ _ _ _ _ _ _ k => absurd rfl k⟩, fun _ _ k => (nomatch k),
    ?_, ?_, by simp [St.init], by simp [St.init], by simp [End]⟩ <;> constructor <;> simp [St.init]

theorem serve_both (ops : X.OpSpecs) (hi : X.InvSpec) (ho : X.OpenSpec) (hr : X.RoundSpec) {α : Type}
    (p : Prog (Asks P) (Asks.Reply P) α) : ∀ {D z a b}, X.Inv D z a b →
    X.Both a b (p.serve (host X.one.F X.one.settle X.A X.H X.pk X.J) z) (p.serve (host X.two.F X.two.settle X.A X.H X.pk X.J) z)
      fun v v' a' b' => v = v' ∧ ∃ D, X.Inv D v.2 a' b' := by
  induction p with
  | ret x => exact fun h => .pure ⟨rfl, _, h⟩
  | draw l k ih =>
    intro D z a b h
    have := (Coupled.refl l).bind (k₂ := 1) (ε₂ := 0) fun u u' e => by subst e; exact ih u h
    rw [one_mul, zero_add] at this
    exact this
  | ask x k ih => exact fun h => Both.bind (host_both ops hi ho hr x h) fun v v' _ _ ⟨e, _, h'⟩ => by subst e; exact ih v.1 h'
end Fix

/-- **In step**, from the claims on operations, the invariant, deliveries and replies. -/
theorem lockstep_of (h : ∀ (P : Setup) (X : Fix P), X.Ok → X.OpSpecs ∧ X.InvSpec ∧ X.OpenSpec ∧ X.RoundSpec) : Lockstep := by
  intro P X hX α p
  obtain ⟨ops, hi, ho, hr⟩ := h P X hX
  refine Coupled.mono (Fix.serve_both ops hi ho hr p Fix.inv_init) (fun r r' q => q.imp_right fun ⟨e, D, k⟩ => ?_) le_rfl le_rfl
  exact ⟨e, k.book, k.twins.calmA, k.twins.calmB, k.twins.log, k.twins.T, k.twins.C, k.twins.liveA.good⟩
end Stateless.Steps.Ops
