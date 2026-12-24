import Gyre.Reshare.Proof.Order
/-! # The record of a run is well formed -/
noncomputable section
namespace Gyre.Reshare
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header opensOf Valid Twin walk together)
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p} {s : State p} {g N : ℕ}

theorem Basic.holder (B : Basic Γ H E ω s) {sid : Sid p} {V k} (h : (sid, V, k) ∈ s.first) {n} (hn : n ∈ sid.1.name) :
    ∃ j v, s.stored j n = some v := by
  obtain ⟨-, -, j, v, hs⟩ := B.first.2 sid V k h
  obtain ⟨x, hx, -⟩ := B.said j sid _ hs
  exact ⟨j, B.holds' hx hn⟩
/-- A stored name that descends from the counted key generation has the protected root. -/
theorem Counted.root (I : Inv Γ H E ω s) (h : Counted Γ H E g N ω s) {n i} (hn : Descends g s n) (hi : (s.stored i n).isSome) :
    s.Protects n.root := by
  obtain ⟨c, r, M, V, rho, t, j, hg, fit, hj, hp, -⟩ := h.key
  rwa [root_unique I hi hj hn.2 fit (Option.some.inj (hn.1.symm.trans hg))]
theorem Basic.born_head (G : Γ.Good) (B : Basic Γ H E ω s) (hL : ¬ Lucky Γ H E ω s) {j c r M V rho t v}
    (hd : (j, .born c r M V rho t, v) ∈ s.disk) (fit : c.Fit) : lockView Γ H E s (⟨.keygen c, r⟩, M) <+: V ∧
      LockedAt Γ H E (⟨.keygen c, r⟩, M) (lockView Γ H E s (⟨.keygen c, r⟩, M)) ∧ (skeleton Γ H E (⟨.keygen c, r⟩, M) V).2 = true := by
  obtain ⟨-, x, hx, hv, -⟩ := B.stored j _ v hd
  have kind : (skeleton Γ H E (⟨.keygen c, r⟩, M) V).1.front.1 = 7 := by
    rw [kind_eq G ω, (B.born_spec G hL hd fit ω).2.1]; rfl
  obtain ⟨D, h, W, rfl⟩ := ne_nil_of_kind (V := V) (by rw [kind]; simp)
  have lk : (skeleton Γ H E (⟨.keygen c, r⟩, M) (.dealt D h :: W)).2 = true :=
    locked_of_kind (guarded_bare _ D) (.inr kind)
  obtain ⟨L, hL', a⟩ := exists_lockedAt lk
  rw [B.lockView_eq G hL (sid := (⟨.keygen c, r⟩, M)) fit hx (hv ▸ hL') a]
  exact ⟨hL', a, lk⟩
theorem LockedAt.ne_nil {sid : Sid p} {L : View p} (a : LockedAt Γ H E sid L) : L ≠ [] := by
  rintro rfl; cases a.1

theorem calls_mem {β : Type} [DecidableEq β] (X : List (β × View p × ℕ)) (l : List (β × ℕ)) {c}
    (h : c ∈ X.foldl (fun l x => l ++ (List.range x.2.2).map fun i => (x.1, (l.filter (·.1 = x.1)).length + i)) l) :
    c ∈ l ∨ ∃ x ∈ X, x.1 = c.1 ∧ x.2.2 ≠ 0 := by
  induction X generalizing l with
  | nil => exact .inl h
  | cons x X ih =>
    rcases ih _ h with h | ⟨y, hy, e⟩
    · rcases List.mem_append.1 h with h | h
      · exact .inl h
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
        exact .inr ⟨x, by simp, rfl, by have := List.mem_range.1 hi; omega⟩
    · exact .inr ⟨y, by simp [hy], e⟩
theorem Basic.reshare_first (B : Basic Γ H E ω s) {old new r M V k} (h : ((⟨.reshare old new, r⟩, M), V, k) ∈ s.first) :
    k = 0 ∧ ∃ i, (i, (⟨.reshare old new, r⟩, M), .shares V []) ∈ s.said := by
  obtain ⟨-, hk, j, v, hs⟩ := B.first.2 _ V k h
  obtain ⟨x, -, -, -, hv⟩ := B.said j _ _ hs
  obtain rfl : v = [] := by simpa using hv
  obtain ⟨_, D, hd, -, -, rfl, hn, -⟩ := B.giver hs
  have e : skeleton Γ H E (⟨.reshare old new, r⟩, M) [.dealt D hd, .echoed, .echoed] = _ := tell_run 0 0 old hn
  rw [e] at hk
  exact ⟨hk, j, hs⟩
theorem hopefulFormed : HopefulFormed := by
  rintro p Γ G H E g N π ω s₀ ⟨h₀, s, h₁, rfl, hC⟩
  have hL := hC.1
  have B := (reaches p Γ G H E ω).2 s (h₀.trans h₁)
  have I := B.inv G hL
  obtain ⟨c₀, r₀, M₀, V₀, rho₀, t₀, i₀, hg, fit₀, hi₀, hp₀, eb⟩ := hC.key
  have uses : ∀ b ∈ (record Γ H E g s).uses, b.sid.1.name.isSome := by
    intro b hb
    obtain ⟨sid, V, k, -, ⟨n, hn, -⟩, rfl⟩ := mem_uses.1 hb
    exact Option.isSome_iff_exists.2 ⟨n, hn⟩
  have core : ∀ b ∈ (record Γ H E g s).batches, b = used Γ H E s b.sid ∧ LockedAt Γ H E b.sid b.view ∧
      (b.sid.1.Ok ∧ ∀ i, (b.sid.2 i).isSome → i ∈ b.sid.1.com.members) ∧ ∃ D h V j,
      b.view = .dealt D h :: V ∧ b.sid.1.com.T ≤ #D ∧ ∀ i, if i ∈ D then (b.sid.2 i).isSome ∧ ∃ k ∈ h i,
        if i ∈ p.C then b.sid.1.com.cut k.sigma = k.sigma ∧ ∃ v ∈ k.points, j ∈ passing b.sid k v
        else (∃ y ∈ s.member b.sid i, y.own = some k) ∧ k = header (rowsOf b.sid) (dealt ω b.sid.1.com ((b.sid.2 i).getD 0)) k.gamma
        else h i = none := by
    intro b hb
    obtain ⟨sid, V, k, hf, fit, rfl⟩ := hC.mem_batches hb
    obtain ⟨j, x, hx, hV₁, hV₂, a⟩ := B.used_view G hL fit hf
    have hV := hV₁.trans hV₂
    obtain ⟨D, h, U, o, e₁, -⟩ := a.shape
    obtain ⟨D', h', U', e₂, -, hT, ht⟩ := B.tested sid j x hx (by rintro e; rw [e, e₁] at hV; simp at hV)
    rw [e₁, e₂] at hV
    obtain ⟨e, -⟩ := List.cons_prefix_cons.1 hV
    cases e
    exact ⟨rfl, a, ⟨(B.listed hx).1, (B.listed hx).2.1⟩, D, h, _, j, e₁, hT, ht⟩
  have dealer : ∀ b ∈ (record Γ H E g s).batches, ∀ i m, b.Deals i m →
      ∃ y, s.procs[m]? = some y ∧ y.party = i ∧ y.task = b.sid.1 ∧ y.members = some b.sid.2 := by
    rintro b hb i m ⟨D, h, V, e, hi, hC', hm⟩
    obtain ⟨-, -, -, D', h', V', j, e', -, ht⟩ := core b hb
    rw [e] at e'
    cases e'
    have := ht i
    rw [if_pos hi] at this
    obtain ⟨-, k, -, hk⟩ := this
    rw [if_neg hC'] at hk
    obtain ⟨⟨y, hy, -⟩, -⟩ := hk
    obtain ⟨n, hn, hy⟩ := member_spec hy
    rw [hm] at hn
    cases hn
    exact ⟨y, hy⟩
  have sids : (record Γ H E g s).uses.map (·.sid) =
      ((s.first.reverse.filter fun x => OnLine g s x.1).map (·.1)).eraseDups := by
    simp only [record, List.map_map]
    rw [show ((·.sid) ∘ used Γ H E s) = id from rfl, List.map_id]
  refine ⟨⟨used Γ H E s (⟨.keygen c₀, r₀⟩, M₀), c₀, by simp only [record, hg]; rfl, rfl⟩, uses, fun b hb => ?_, ?_, ?_,
    fun b hb => ?_, fun b hb b' hb' i i' m d d' => ?_, ?_⟩
  · obtain ⟨sid, V, k, hf, fit, rfl⟩ := hC.mem_batches hb
    refine ⟨(core _ hb).2.2.1.1, fit, fun old new hk => ?_⟩
    rw [eb] at hb
    rcases List.mem_cons.1 hb with e | hb
    · rw [e] at hk; cases hk
    obtain ⟨sid', -, -, -, ⟨n, hn, hd⟩, e⟩ := mem_uses.1 hb
    obtain rfl : sid = sid' := congrArg Used.sid e
    obtain rfl : old = n := by
      have : sid.1.name = some old := by simp only [Task.name, show sid.1.kind = _ from hk]
      exact Option.some.inj (this.symm.trans hn)
    obtain ⟨j, v, hv⟩ := B.holder hf hn
    exact (hC.root I hd (by rw [hv]; rfl)).2 _ hf old new hk rfl hd.2
  · intro l b r e n hn
    rw [eb] at e
    cases l with
    | nil => cases e; cases hn
    | cons a l =>
      obtain ⟨ea, e'⟩ := List.cons.inj e
      subst ea
      replace e : (record Γ H E g s).uses = l ++ b :: r := e'
      obtain ⟨sid, V, k, hf, ⟨n', hn', hd⟩, rfl⟩ := mem_uses.1 (show b ∈ (record Γ H E g s).uses by rw [e]; simp)
      obtain rfl : n = n' := Option.some.inj (hn.symm.trans hn')
      obtain ⟨j, v, hv⟩ := B.holder hf hn
      cases n with
      | born c r' M V' rho t =>
        have := Option.some.inj (hd.1.symm.trans hg)
        cases this
        obtain ⟨a, b, -⟩ := B.born_head G hL (stored_mem hv) fit₀
        exact ⟨_, List.mem_cons_self, rfl, head_of_prefix a b.ne_nil⟩
      | moved old c r' M V' =>
        have e₁ := sids
        rw [e, List.map_append, List.map_cons] at e₁
        obtain ⟨L₁, L₂, e₂, hL₁⟩ := eraseDups_split _ _ _ _ e₁.symm
        obtain ⟨X₁, X₂, e₃, rfl, e₄⟩ := List.map_eq_append_iff.1 e₂
        obtain ⟨y, X₃, rfl, ey, -⟩ := List.map_eq_cons_iff.1 e₄
        obtain ⟨A, A', e₅, rfl, e₆⟩ := List.filter_eq_append_iff.1 e₃
        obtain ⟨u, w, rfl, hu, -⟩ := List.filter_eq_cons_iff.1 e₆
        have e₇ : s.first = w.reverse ++ y :: (A ++ u).reverse := by
          rw [← List.reverse_reverse s.first, e₅]; simp
        have hm := Reached.ordered G (h₀.trans h₁) hL _ _ _ e₇ old c r' M V' (by rw [ey]; exact hn) hd.2
        have on : OnLine g s (⟨.reshare old c, r'⟩, M) := ⟨old, rfl, hd.1, hd.2.1⟩
        rcases List.mem_append.1 (List.mem_reverse.1 hm) with hm' | hm'
        · obtain ⟨b', hb', eb'⟩ := List.mem_map.1 (hL₁ _ (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hm', by simpa using on⟩, rfl⟩))
          refine ⟨b', List.mem_cons_of_mem _ hb', eb', ?_⟩
          have hb'' : b' ∈ (record Γ H E g s).batches := by rw [eb, e]; simp [hb']
          obtain ⟨-, -, -, a, -, lk⟩ := B.used_view G hL on.fit (show (_, V', 0) ∈ s.first by rw [e₇]; simp [hm'])
          rw [(core b' hb'').1, eb']
          exact head_of_prefix a lk.ne_nil
        · exact (hu _ hm' (by simpa using on)).elim
  · rw [eb, List.map_cons, List.nodup_cons]
    refine ⟨fun h => ?_, sids ▸ Engine.nodup_eraseDups _⟩
    obtain ⟨b, hb, e⟩ := List.mem_map.1 h
    have := uses b hb
    rw [e] at this; cases this
  · obtain ⟨-, a, ⟨-, hM⟩, D, h, V, j, e, hT, ht⟩ := core b hb
    refine ⟨D, h, V, e, hT, fun i hi => ?_, a.1, a.2, fun i hi hC => ?_, fun i hi hC => ?_⟩ <;> have := ht i <;>
      rw [if_pos hi] at this <;> obtain ⟨hs, k, hk, hc⟩ := this
    · exact hM i hs
    · rw [if_neg hC] at hc
      obtain ⟨⟨y, hy, -⟩, e⟩ := hc
      obtain ⟨n, hn, hy, -⟩ := member_spec hy
      exact ⟨⟨k, hk, by rw [e]; rfl⟩, n, hn, (B.honest n y hy).2.1⟩
    · rw [if_pos hC] at hc
      obtain ⟨-, v, hv, -⟩ := hc
      exact ⟨k, hk, by rw [show k.points = some v from hv]; rfl⟩
  · obtain ⟨y, hy, a₁, a₂, a₃⟩ := dealer b hb i m d
    obtain ⟨y', hy', b₁, b₂, b₃⟩ := dealer b' hb' i' m d'
    rw [hy] at hy'
    cases hy'
    have e : b.sid = b'.sid := Prod.ext (a₂.symm.trans b₂) (Option.some.inj (a₃.symm.trans b₃))
    exact ⟨by rw [(core b hb).1, (core b' hb').1, e], a₁.symm.trans b₁⟩
  · obtain ⟨c₁, c₂, -⟩ := Engine.calls_fold (s.first.reverse.filter fun x => OnLine g s x.1) [] (by simp)
    refine ⟨c₁, c₂.trans_le ?_, fun c hc => ?_⟩
    · refine le_trans ?_ hC.2.1
      rw [List.length_nil, zero_add, ← List.sum_reverse (s.first.map _), ← List.map_reverse]
      exact (List.filter_sublist.map _).sum_le_sum (by simp)
    · obtain ⟨⟨⟨⟨kind, r⟩, M⟩, V, k⟩, hx, e, hk⟩ := (calls_mem _ _ hc).resolve_left (by simp)
      have hf := List.mem_reverse.1 (List.mem_filter.1 hx).1
      have on : OnLine g s (⟨kind, r⟩, M) := by simpa using (List.mem_filter.1 hx).2
      refine ⟨_, mem_uses.2 ⟨_, V, k, hf, on, rfl⟩, e, ?_⟩
      cases kind with
      | keygen => obtain ⟨_, hn, -⟩ := on; cases hn
      | sign => rfl
      | reshare => exact (hk (B.reshare_first hf).1).elim
end Gyre.Reshare
