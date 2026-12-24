import LedgerRules.LaneRowChains
/-! The entry that a witness passed against is the one on the chain, with its height and coinbase flag. No hypothesis on hashes. -/
set_option linter.deprecated false
set_option linter.unusedSectionVars false
namespace Lane
variable {W E : Type} [DecidableEq W] {P : Par W E}
def Item.isCb : Item W E → Bool | .cb .. => true | _ => false
def IsNew (P : Par W E) (y : Nat) (l : List (Item W E)) (e : Ent W) : Prop :=
  e.ht = y ∧ ∃ i ∈ l, e.cb = i.isCb ∧ (e.id, (⟨0, e.v, e.d, e.w⟩ : Out W)) ∈ itemIds P y i
theorem file_new {mu cb j l s s'} (h : file P mu cb j l s = some s') : ∀ e ∈ s'.U, e ∈ s.U ∨
    (e.ht = s.ht ∧ e.cb = cb ∧ (e.id, (⟨0, e.v, e.d, e.w⟩ : Out W)) ∈ idsOf P mu j l) := by
  induction l generalizing j s with
  | nil => simp [file] at h; subst h; exact fun _ => .inl
  | cons o r ih =>
    unfold file at h
    split at h; · cases h
    split at h <;> rename_i hk
    · obtain ⟨id, h1, h2⟩ := Option.bind_eq_some_iff.mp h
      split at h2; · cases h2
      intro e he
      rcases ih h2 e he with c | ⟨a, c, d⟩
      · rcases List.mem_cons.mp c with rfl | c
        · exact .inr ⟨rfl, rfl, List.mem_append_left _ (by simp [h1, ← hk])⟩
        · exact .inl c
      · exact .inr ⟨a, c, List.mem_append_right _ d⟩
    · exact fun e he => (ih h e he).imp_right fun ⟨a, c, d⟩ => ⟨a, c, List.mem_append_right _ d⟩
theorem step_new {s s' it} (h : step P s it = some s') : ∀ e ∈ s'.U, e ∈ s.U ∨ IsNew P s.ht [it] e := by
  cases it with
  | tx x =>
    simp only [step, apply, Option.bind_eq_some_iff] at h
    obtain ⟨mu, hm, a, ha, _, _, f⟩ := h
    split at f; rotate_left; · cases f
    exact fun e he => (file_new f e he).imp (fun c => (spend_spec ha).1.subset (List.mem_append_right _ c))
      fun ⟨a, c, d⟩ => ⟨a, _, .head _, c, by simpa [itemIds, Item.eff, Item.outs, hm] using d⟩
  | cb o c =>
    simp only [step, close, Option.bind_eq_some_iff] at h
    obtain ⟨mu, hm, f⟩ := h
    split at f; rotate_left; · cases f
    obtain ⟨s1, f1, e⟩ := Option.bind_eq_some_iff.mp f; have k := file_new f1; cases e
    exact fun e he => (k e he).imp_right fun ⟨a, c, d⟩ => ⟨a, _, .head _, c, by simpa [itemIds, Item.eff, Item.outs, hm] using d⟩
theorem block_new {Q : Ent W → Prop} {s s' l o c} (h : run P s (blockItems l o c) = some s') (q : ∀ e, IsNew P s.ht (blockItems l o c) e → Q e) (V : ∀ e ∈ s.U, Q e) :
    (∀ e ∈ s'.U, Q e) ∧ ∀ t ∈ l, ∃ a b, ((∀ e ∈ a.U, Q e) ∧ a.ht = s.ht) ∧ apply P a t = some b := by
  induction l generalizing s with
  | nil => obtain ⟨s1, a, b⟩ := Option.bind_eq_some_iff.mp h; cases b; exact ⟨fun e he => (step_new a e he).elim (V e) (q e), nofun⟩
  | cons x r ih =>
    obtain ⟨s1, a, b⟩ := Option.bind_eq_some_iff.mp h
    have ht := (apply_total P a).2
    obtain ⟨u, v⟩ := ih b (fun e ⟨a, i, m, d⟩ => q e (ht ▸ ⟨a, i, .tail _ m, d⟩)) fun e he => (step_new a e he).elim (V e)
      fun ⟨a, i, m, d⟩ => q e ⟨a, i, List.mem_singleton.mp m ▸ .head _, d⟩
    exact ⟨u, List.forall_mem_cons.mpr ⟨⟨s, s1, ⟨V, rfl⟩, a⟩, ht ▸ v⟩⟩
end Lane
namespace LedgerRules.ChainCircuits.TransparentLane
open _root_.Lane
variable {W E : Type} [DecidableEq W] {o : Ops W} {c : Cf W E}
/-- e is an open output of a section x in a block of ch: that block's height, cb iff x is the coinbase -/
def Born (c : Cf W E) (ch : List (LBlk W)) (e : Ent Nat) : Prop := ∃ y r, y :: r <:+ ch ∧ e.ht = 1 + r.length ∧
  ∃ x ∈ (reads c).secs y, e.cb = x.1.2.1 ∧ (e.id, (⟨0, e.v, e.d, e.w⟩ : Out Nat)) ∈ idsX c x
theorem laneBuilt_born (on : c.off = 0) {ch s} (h : (laneBuilt o c).Run ch s) : (∀ e ∈ s.U, Born c ch e) ∧ ∀ y r b, y :: r <:+ ch → c.dec y.1 = some b →
    ∀ t ∈ txs c b y.2.1, ∃ mu, hMu c.P t.eff = some mu ∧ ∀ q ∈ t.ins, ∃ e, e.id = q.id ∧ Born c (y :: r) e ∧ keyOk c.P (1 + r.length) mu e q = true := by
  induction h with
  | nil => exact ⟨nofun, by simp⟩
  | @cons ch s y s' _ a ih =>
    obtain ⟨b, A⟩ := block_ok on a
    obtain ⟨ord, pm, rn⟩ := A.run
    have ht := A.ht.1.symm.trans A.ht.2
    obtain ⟨u, v⟩ := block_new (Q := Born c (y :: ch)) rn (fun e ⟨e1, i, m, e3, e4⟩ => ⟨y, ch, List.suffix_refl _, e1.trans ht, by
        rw [secs_eq A.dec, ← A.ht.1] at *
        rcases List.mem_append.mp m with m | m
        · obtain ⟨t, m1, rfl⟩ := List.mem_map.mp m
          rcases List.mem_append.mp (pm.subset m1) with m2 | m2
          · obtain ⟨⟨h, _ | x⟩, m3, rfl⟩ := List.mem_map.mp m2
            · simp [itemIds, Item.outs, Sec.tx, nil, idsOf] at e4
            · exact ⟨_, List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, m3, rfl⟩), e3, e4⟩
          · obtain ⟨x, m3, rfl⟩ := List.mem_map.mp m2
            exact ⟨_, List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem m3)), e3, e4⟩
        · cases List.mem_singleton.mp m; exact ⟨_, List.mem_append_right _ (List.mem_append_right _ (.head _)), e3, e4⟩⟩)
      fun e he => let ⟨z, r, a, k⟩ := ih.1 e he; ⟨z, r, a.trans (List.suffix_cons ..), k⟩
    refine ⟨u, fun z r b' e d t m => ?_⟩
    rcases List.suffix_cons_iff.1 e with e | e
    · cases e; cases A.dec.symm.trans d
      obtain ⟨a, _, ⟨v1, v2⟩, f⟩ := v t (pm.symm.subset m)
      simp only [_root_.Lane.apply, Option.bind_eq_some_iff] at f
      obtain ⟨mu, hm, z, hz, _⟩ := f
      exact ⟨mu, hm, fun q hq => let ⟨e, e1, e2, e3⟩ := spend_each hz q hq
        ⟨e, e2, v1 e ((spend_spec hz).1.subset (List.mem_append_left _ e1)), ht ▸ v2 ▸ e3⟩⟩
    · exact ih.2 z r b' e d t m
/-- maturity of coinbase outputs -/
theorem key_mature {P : _root_.Lane.Par Nat E} {y mu e q} (h : keyOk P y mu e q = true) (cb : e.cb = true) : e.ht + P.wait ≤ y := by
  unfold keyOk opens at h
  split at h; · simp at h
  split at h <;> simp_all
#print axioms laneBuilt_born
#print axioms key_mature
end LedgerRules.ChainCircuits.TransparentLane
