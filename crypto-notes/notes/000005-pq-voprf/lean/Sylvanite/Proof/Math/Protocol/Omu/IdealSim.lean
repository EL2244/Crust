import Sylvanite.Proof.Math.Protocol.Omu.IdealInv
/-! For each table, the ideal game follows the real one until a bet comes true. -/
open ENNReal
namespace Sylvanite.Suite
open Params Hidden
variable {S : Suite} {ε₁ εT : ℝ≥0∞}

/-- The server's own check-hash query for an entry. -/
abbrev honQ (ω : S.Ω) (kid : S.H.Kid) (tag : S.H.Tag) (ct : S.P.Ct) (κ : S.Ω → S.Key) : S.HQ :=
  .hc kid tag ct (κ ω).1 (κ ω).2

/-- The real table is the ideal one together with the server's entries. -/
structure Tabs (ω : S.Ω) (kid : S.H.Kid)
    (hon : S.H.Tag → S.P.Ct → Option ((S.Ω → S.Key) × S.H.Dig)) (L L' : Log S.HQ S.HR) : Prop where
  own : ∀ tag ct e, hon tag ct = some e → L.get (honQ ω kid tag ct e.1) = some e.2
  other : ∀ q, (∀ tag ct e, hon tag ct = some e → q ≠ honQ ω kid tag ct e.1) → L.get q = L'.get q

structure SInv (ω : S.Ω) (k : S.Pub) (σ : S.ExtState) (t : S.IState) (ρ : Part S.JM) : Prop where
  cnt : σ.cnt = t.s.cnt
  seen : σ.seen = t.s.seen
  logs : σ.logs.2 = t.s.logs.2
  tabs : Tabs ω k.kid t.hon σ.logs.1 t.s.logs.1
  key : ∀ tag ct e, t.hon tag ct = some e → ∃ h m, S.H.toH (ω (.ht k.kid tag)) = some h ∧
    t.s.seen tag ct = some m ∧ e.1 = keyAt h m
  ri : RI ω ρ t.n t.n
  card : ∀ tag, (t.rev tag).card ≤ t.s.cnt tag * S.P.nMain
  own : ∀ h a, ρ (.sym (h, a)) ≠ none → ∃ tag, ρ (.ht k.kid tag) ≠ none ∧
    S.H.toH (ω (.ht k.kid tag)) = some h ∧ a ∈ t.rev tag

variable {ω : S.Ω} {k : S.Pub} {σ : S.ExtState} {t : S.IState} {ρ : Part S.JM}

theorem SInv.step (h : SInv ω k σ t ρ) {ρ'} (a b : ℕ) (r : RI ω ρ' (t.n + 1) (t.n + 1))
    (e : Ext' ρ ρ') : SInv ω k σ { t with a := a, b := b, n := t.n + 1 } ρ' :=
  { h with ri := r
           own := fun x a c => (h.own x a (e.2 _ c)).imp fun _ u => ⟨e.1 _ u.1, u.2⟩ }

theorem Tabs.cons {kid hon L L'} (h : Tabs ω kid hon L L') {q : S.HQ}
    (hq : ∀ tag ct e, hon tag ct = some e → q ≠ honQ ω kid tag ct e.1) (r : S.HR q) :
    Tabs ω kid hon (⟨q, r⟩ :: L) (⟨q, r⟩ :: L') := by
  refine ⟨fun tag ct e he => ?_, fun q' hq' => ?_⟩
  · rw [Log.get_cons_ne (hq tag ct e he).symm]; exact h.own tag ct e he
  · by_cases e : q' = q
    · subst e; simp
    · rw [Log.get_cons_ne e, Log.get_cons_ne e]; exact h.other q' hq'

theorem roH_some {L : Log S.HQ S.HR} {q r} (h : L.get q = some r) : roH q L = PMF.pure (r, L) :=
  ro_of_some _ h
theorem roH_none {L : Log S.HQ S.HR} {q} (h : L.get q = none) :
    roH q L = (PMF.uniformOfFintype (S.HR q)).map fun r => (r, ⟨q, r⟩ :: L) := ro_of_none _ h

theorem lift_ro {kid hon L L'} (h : Tabs ω kid hon L L') {q : S.HQ}
    (hq : ∀ tag ct e, hon tag ct = some e → q ≠ honQ ω kid tag ct e.1) (s : BS S.JM) :
    Lift ω (roH q L) (Comp.coin (roH q L')) s fun a b ρ =>
      a.1 = b.1 ∧ Tabs ω kid hon a.2 b.2 ∧ ρ = s.ρ ∧ a.2.get q = some a.1 := by
  have e := h.other q hq
  cases g : L.get q with
  | some r =>
    rw [roH_some g, roH_some (e ▸ g)]
    refine Lift.of_tri fun o ho _ => ?_
    simp [PMF.pure_map] at ho; subst ho; exact ⟨rfl, h, rfl, g⟩
  | none =>
    rw [roH_none g, roH_none (e ▸ g)]
    exact Lift.coin_map _ _ _ _ fun r _ => ⟨rfl, h.cons hq r, rfl, by simp⟩

theorem lift_lazy {s : BS S.JM} (h : SInv ω k σ t s.ρ) (q : S.Q)
    (hq : ∀ q', q = .inl q' → ∀ tag ct e, t.hon tag ct = some e → q' ≠ honQ ω k.kid tag ct e.1) :
    Lift ω (lazyQ q σ) (lazyI q t) s fun a b ρ => a.1 = b.1 ∧ SInv ω k a.2 b.2 ρ := by
  have h' := h.step (t.a + 1) t.b (h.ri.mono (Nat.le_succ _) (Nat.le_succ _)) (.refl _)
  rw [← PMF.map_id (lazyQ q σ)]
  refine Lift.map ?_
  rcases q with q | q
  · simp only [lazyQ, rom, sumH, PMF.map_comp]
    refine Lift.map_coin ((lift_ro h.tabs (hq q rfl) s).mono ?_)
    rintro a b _ ⟨e, T, rfl, -⟩
    exact ⟨e, { h' with tabs := T }⟩
  · simp only [lazyQ, rom, sumH, PMF.map_comp, h.logs]
    exact Lift.coin_map _ _ _ _ fun x _ => ⟨rfl, { h' with logs := rfl }⟩

open Classical in
theorem Tabs.set {kid} {hon : S.H.Tag → S.P.Ct → Option ((S.Ω → S.Key) × S.H.Dig)} {L L'}
    {tag ct} {κ : S.Ω → S.Key} {d : S.H.Dig}
    (h1 : ∀ t c e, ¬ (t = tag ∧ c = ct) → hon t c = some e → L.get (honQ ω kid t c e.1) = some e.2)
    (h2 : ∀ q, q ≠ honQ ω kid tag ct κ → (∀ t c e, ¬ (t = tag ∧ c = ct) → hon t c = some e →
      q ≠ honQ ω kid t c e.1) → L.get q = L'.get q)
    (hd : L.get (honQ ω kid tag ct κ) = some d) :
    Tabs ω kid (fun t c => if t = tag ∧ c = ct then some (κ, d) else hon t c) L L' := by
  refine ⟨fun t c e he => ?_, fun q hq => h2 q (hq tag ct (κ, d) (by simp)) fun t c e n he =>
    hq t c e (by rw [if_neg n]; exact he)⟩
  split_ifs at he with n
  · obtain ⟨rfl, rfl⟩ := n; cases he; exact hd
  · exact h1 t c e n he

open Classical in
theorem Tabs.set' {kid hon L L'} (h : Tabs ω kid hon L L') {tag ct} {κ : S.Ω → S.Key} {d : S.H.Dig}
    (hκ : ∀ e, hon tag ct = some e → e.1 = κ) (hd : L.get (honQ ω kid tag ct κ) = some d) :
    Tabs ω kid (fun t c => if t = tag ∧ c = ct then some (κ, d) else hon t c) L L' := by
  refine Tabs.set (fun t c e _ he => h.own t c e he) (fun q a b => h.other q fun t c e he => ?_) hd
  by_cases n : t = tag ∧ c = ct
  · obtain ⟨rfl, rfl⟩ := n; rw [hκ e he]; exact a
  · exact b t c e n he

theorem Fixed.read {κ : S.Ω → S.Key} (h : Fixed ρ κ) (c : Cons ρ ω) : κ (read ρ) = κ ω := by
  rw [Suite.read, h _ ω, c.fill_self]

open Classical in
theorem lift_hon (V : ValidBets S ε₁ εT) {kid hon L L'} (h : Tabs ω kid hon L L') {s : BS S.JM}
    (c : Cons s.ρ ω) (tag ct x m) (hκ : ∀ e, hon tag ct = some e → e.1 = keyAt x m) :
    Lift ω (roH (honQ ω kid tag ct (keyAt x m)) L)
      (honHash kid tag ct (keyAt x m) s.ρ L' (hon tag ct)) s fun a b ρ => a.1 = b.1 ∧ ρ = s.ρ ∧
      Tabs ω kid (fun t c => if t = tag ∧ c = ct then some (keyAt x m, b.1) else hon t c)
        a.2 b.2 := by
  cases he : hon tag ct with
  | some e =>
    have g := h.own tag ct e he
    rw [hκ e he] at g
    rw [roH_some g]
    exact Lift.pure ⟨rfl, rfl, h.set' hκ g⟩
  | none =>
    have hq : ∀ t c e, hon t c = some e →
        honQ ω kid tag ct (keyAt x m) ≠ honQ ω kid t c e.1 := fun t c e a b => by
      simp only [HQ.hc.injEq] at b
      obtain ⟨-, rfl, rfl, -⟩ := b
      simp [he] at a
    unfold honHash
    split_ifs with hF
    · rw [hF.read c]
      refine (lift_ro h hq s).mono ?_
      rintro a b _ ⟨e, T, rfl, g⟩
      exact ⟨e, rfl, T.set' hκ (e ▸ g)⟩
    · refine Lift.right (Tri.bet (V.hon s.ρ x m L' kid tag ct hF)) ?_
      rintro _ s₁ ⟨e₁, hφ⟩
      rw [roH_none ((h.other _ hq).trans (not_not.1 hφ))]
      refine Lift.map ((Lift.coin _ s₁).mono ?_)
      rintro a _ _ ⟨rfl, rfl, -⟩
      refine ⟨rfl, e₁, Tabs.set (fun t c e _ a => ?_) (fun q a b => ?_) (by simp)⟩
      · rw [Log.get_cons_ne (hq t c e a).symm]; exact h.own t c e a
      · rw [Log.get_cons_ne a]
        refine h.other q fun t c e g => b t c e ?_ g
        rintro ⟨rfl, rfl⟩; simp [he] at g

theorem verifyExt_seen {ext : S.Ext} {tag h req} {s : S.ExtState} {m Lc}
    (ho : (some m, Lc) ∈ (verifyExt ext k tag h req s).support) :
    ∀ m', s.seen tag req.ct = some m' → m' = m := by
  intro m' e
  simp only [verifyExt, PMF.support_map, Set.mem_image, Prod.mk.injEq] at ho
  obtain ⟨o, -, ho, -⟩ := ho
  split_ifs at ho
  simpa [e] using ho

theorem lift_eval (V : ValidBets S ε₁ εT) (ext : S.Ext) {s : BS S.JM} (h : SInv ω k σ t s.ρ)
    (tag req) : Lift ω (realO ω ext k (.eval tag req) σ) (idealO ε₁ εT ext k (.eval tag req) t) s
      fun a b ρ => a.1 = b.1 ∧ SInv ω k a.2 b.2 ρ := by
  simp only [realO, idealO]
  refine Lift.right (tri_revT V h.ri k.kid tag) ?_
  rintro _ s₁ ⟨rfl, r₁, x₁, k₁⟩
  have h₁ := h.step t.a t.b (r₁.mono le_rfl (Nat.le_succ _)) x₁
  cases hh : S.H.toH (ω (.ht k.kid tag)) with
  | none => exact Lift.pure ⟨rfl, h₁⟩
  | some x =>
    have ev : verifyExt ext k tag x req σ = verifyExt ext k tag x req t.s := by
      simp only [verifyExt, h.logs, h.seen]
    simp only [ev]
    refine (Lift.coin _ s₁).bind ?_
    rintro ⟨om, Lc⟩ _ s₂ ⟨rfl, e₂, hs⟩
    rcases om with _ | m
    · exact Lift.pure ⟨rfl, e₂ ▸ { h₁ with logs := by simp [h.logs] }⟩
    · refine Lift.right (Tri.reveal _ s₂) ?_
      rintro _ s₃ ⟨rfl, e₃⟩
      rw [← e₃]
      rw [e₂] at e₃
      set pts := Finset.univ.image fun i => m.2 (S.P.main i) / m.1 (S.P.main i) with hpts
      have r₃ : RI ω s₃.ρ (t.n + 1) (t.n + 1) :=
        e₃ ▸ h₁.ri.show_sym fun j ⟨a, _, e⟩ => ⟨_, e⟩
      have ey : (keyAt x m (read s₃.ρ)).1 = (keyAt x m ω).1 := by
        funext i
        simp only [keyAt, symb]
        rw [e₃, read_show h₁.ri.cons]
        exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i), rfl⟩
      have hκ : ∀ e, t.hon tag req.ct = some e → e.1 = keyAt x m := fun e he => by
        obtain ⟨x', m', a, b, c⟩ := h.key _ _ e he
        rw [hh] at a; cases a
        rw [c, verifyExt_seen hs m' b]
      have base : ∀ (L L' : Log S.HQ S.HR) hon, Tabs ω k.kid hon L L' →
          (∀ t' c e, hon t' c = some e → (t' = tag ∧ c = req.ct ∧ e.1 = keyAt x m) ∨
            (¬ (t' = tag ∧ c = req.ct) ∧ t.hon t' c = some e)) →
          SInv ω k (σ.next tag req.ct m (L, Lc, σ.logs.2.2)) { t with
            s := t.s.next tag req.ct m (L', Lc, t.s.logs.2.2)
            rev := Function.update t.rev tag (t.rev tag ∪ pts), n := t.n + 1, hon := hon }
            s₃.ρ := by
        intro L L' hon T hk
        refine ⟨by simp [ExtState.next, h.cnt], by simp [ExtState.next, h.seen],
          by simp [ExtState.next, h.logs], T, fun t' c e he => ?_, r₃, fun t' => ?_,
          fun y a c => ?_⟩
        · rcases hk t' c e he with ⟨rfl, rfl, e'⟩ | ⟨n, e'⟩
          · exact ⟨x, m, hh, by simp [ExtState.next], e'⟩
          · obtain ⟨x', m', a, b, c⟩ := h.key _ _ e e'
            exact ⟨x', m', a, by simp only [ExtState.next, if_neg n, b], c⟩
        · by_cases e : t' = tag
          · subst e
            simp only [ExtState.next, Function.update_self, add_mul, one_mul]
            refine (Finset.card_union_le _ _).trans (add_le_add (h.card _) ?_)
            exact Finset.card_image_le.trans (by simp)
          · simpa [ExtState.next, Function.update_of_ne e] using h.card t'
        · rw [e₃] at c ⊢
          rcases show_ne_none.1 c with ⟨a', ha, e⟩ | c
          · cases e
            exact ⟨tag, show_ne_none.2 (Or.inr k₁), hh, by simp [ha]⟩
          · obtain ⟨t', u, v, w⟩ := h₁.own y a c
            refine ⟨t', show_ne_none.2 (Or.inr u), v, ?_⟩
            by_cases e : t' = tag
            · subst e; simp only [Function.update_self]; exact Finset.mem_union_left _ w
            · simpa [Function.update_of_ne e] using w
      rw [ey]
      split_ifs with hn
      · refine Lift.pure ⟨rfl, base _ _ _ h.tabs fun t' c e he => ?_⟩
        by_cases n : t' = tag ∧ c = req.ct
        · obtain ⟨rfl, rfl⟩ := n; exact Or.inl ⟨rfl, rfl, hκ e he⟩
        · exact Or.inr ⟨n, he⟩
      · refine (lift_hon V h.tabs r₃.cons tag req.ct x m hκ).bind
          (k := fun o => PMF.pure _) ?_
        rintro a b s₄ ⟨e, e₄, T⟩
        refine Lift.pure ⟨by simp [e], e₄ ▸ base _ _ _ T fun t' c e he => ?_⟩
        split_ifs at he with n
        · cases he; exact Or.inl ⟨n.1, n.2, rfl⟩
        · exact Or.inr ⟨n, he⟩

theorem lift_hc (V : ValidBets S ε₁ εT) (ext : S.Ext) {s : BS S.JM} (h : SInv ω k σ t s.ρ)
    (kid tag ct y c) : Lift ω (lazyQ (.inl (.hc kid tag ct y c)) σ)
      (idealO ε₁ εT ext k (.hash (.inl (.hc kid tag ct y c))) t) s
      fun a b ρ => a.1 = b.1 ∧ SInv ω k a.2 b.2 ρ := by
  simp only [idealO]
  split
  · rename_i he
    refine lift_lazy h _ ?_
    rintro _ ⟨rfl⟩ t' c' e a b
    simp only [HQ.hc.injEq] at b
    obtain ⟨rfl, rfl, rfl, -⟩ := b
    simp [a] at he
  · rename_i e he
    split_ifs at he with hk
    subst hk
    refine Lift.right (Tri.peek s) ?_
    rintro _ s₁ ⟨rfl, e₁⟩
    split_ifs with hF
    · have g := h.tabs.own _ _ e he
      have : e.1 ω = (y, c) := (hF.1.read h.ri.cons).symm.trans hF.2
      replace g : σ.logs.1.get (.hc k.kid tag ct y c) = some e.2 := by
        obtain ⟨rfl, rfl⟩ : (e.1 ω).1 = y ∧ (e.1 ω).2 = c := by simp [this]
        exact g
      have e' : lazyQ (.inl (.hc k.kid tag ct y c)) σ = PMF.pure (e.2, σ) := by
        simp only [lazyQ, rom, sumH, ro_of_some _ g, PMF.pure_map]
      rw [e']
      exact Lift.pure ⟨rfl, e₁ ▸ h.step _ _ (h.ri.mono (Nat.le_succ _) (Nat.le_succ _)) (.refl _)⟩
    · obtain ⟨x, m, -, -, ek⟩ := h.key _ _ e he
      refine Lift.right (Tri.bet (by rw [e₁, ek]; exact V.hc s.ρ x m (y, c))) ?_
      rintro _ s₂ ⟨e₂, hφ⟩
      refine lift_lazy (by rw [e₂, e₁]; exact h) _ ?_
      rintro _ ⟨rfl⟩ t' c' e' a b
      simp only [HQ.hc.injEq] at b
      obtain ⟨-, rfl, rfl, b⟩ := b
      rw [he] at a; cases a
      have b' : e.1 ω = (y, c) := Prod.ext b.1.symm b.2.symm
      by_cases fx : Fixed s.ρ e.1
      · exact hF ⟨fx, (fx.read h.ri.cons).trans b'⟩
      · exact hφ ⟨fx, b'⟩

theorem Lift.pure_map {α β β' : Type} {a : α} {c : S.MB β} {s : BS S.JM} {v : β → β'}
    {Q : α → β' → Part S.JM → Prop} (h : Tri ω c s fun b ρ => Q a (v b) ρ) :
    Lift ω (PMF.pure a) (v <$> c) s Q :=
  Lift.right (k' := fun b => Comp.pure (v b)) h fun _ _ hq => Lift.pure hq

theorem lift_step (V : ValidBets S ε₁ εT) (ext : S.Ext) (q : S.OQ) (σ : S.ExtState) (t : S.IState)
    (s : BS S.JM) (h : SInv ω k σ t s.ρ) : Lift ω (realO ω ext k q σ) (idealO ε₁ εT ext k q t) s
      fun a b ρ => a.1 = b.1 ∧ SInv ω k a.2 b.2 ρ := by
  rcases q with (q | q) | ⟨tag, req⟩ | ⟨tag, input, out⟩
  · cases q with
    | expA => exact lift_lazy h _ (by rintro _ ⟨rfl⟩; simp)
    | kid => exact lift_lazy h _ (by rintro _ ⟨rfl⟩; simp)
    | hc => exact lift_hc V ext h _ _ _ _ _
    | h1 kid tag input =>
      exact Lift.pure_map ((tri_revX V h.ri kid tag input).mono fun b ρ u =>
        ⟨u.1.symm, h.step _ _ (u.2.1.mono (Nat.le_succ _) le_rfl) u.2.2.1⟩)
    | ht kid tag =>
      exact Lift.pure_map ((tri_revT V h.ri kid tag).mono fun b ρ u =>
        ⟨u.1.symm, h.step _ _ (u.2.1.mono le_rfl (Nat.le_succ _)) u.2.2.1⟩)
    | h2 kid tag input F =>
      exact Lift.pure_map ((tri_h2I V h.ri kid tag input F).mono fun b ρ u =>
        ⟨u.1.symm, h.step _ _ u.2.1 u.2.2⟩)
  · exact lift_lazy h _ (by simp)
  · exact lift_eval V ext h tag req
  · exact Lift.pure_map ((tri_checkI V h.ri k.kid tag input out).mono fun b ρ u =>
      ⟨u.1.symm, h.step _ _ u.2.1 u.2.2.1⟩)

end Sylvanite.Suite
