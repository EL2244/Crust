import GyreHelped.Links.Proof.Follow.FactsIdeal
/-! # Runs that count, coins, equal views and stored keys in the ideal game -/
noncomputable section
namespace GyreHelped.Links
open Classical Finset Function Common Common.Channels Polynomial GyreHelped.Engine
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {k : ℕ}
variable {Q : Type} {R : Q → Type} {H : Bytes → Out} {E : Rho → Mat} {sl : Key.Slots L} {ω : Table p L}

/-- A run counts once an honest helper has made or accepted a sealed list in it. -/
structure Born (s : Engine.State p L) : Prop where
  said : ∀ a r V v, (a, .sealed r V v) ∈ s.said → r ∈ s.born
  view : ∀ x ∈ s.keys, ∀ V ps, V ++ [.sealed ps] <+: x.view → x.run ∈ s.born
theorem born_key {s : Engine.State p L} (hb : Born s) {n : ℕ} {x : Engine.Proc p 1} {j} (hm : x ∈ s.keys) (hh : j ∉ p.Ch)
    (mv : Engine.Move p L) {mk : Marks p 1} (he : mk.echo = .keyEcho x.run) (hs : mk.sealOf = some (.sealed x.run)) (cv sent)
    (c : Plan 1 Fq (KeyOut p L sl)) (f : List (List Fq) × Engine.Proc p 1 × Log p → List (List Fq)) (s₀ : Engine.State p L)
    (h : s₀.keys = s.keys ∧ (∀ r ∈ s.born, r ∈ s₀.born) ∧ (∀ a r V v, (a, .sealed r V v) ∈ s₀.said → (a, .sealed r V v) ∈ s.said) ∧
      (x.halted = false → (∃ m v f, mv = .send m ∧ c = .sealed v f) → x.run ∈ s₀.born)) :
    Leaves (fun y => Born y.2) ((fun y => (f y, { s₀ with keys := s₀.keys.set n y.2.1, said := y.2.2 })) <$>
      stepPlan (Q := Q) (R := R) mk j cv sent c mv x s₀.said) := by
  obtain ⟨f1, f2, f3, f4⟩ := h
  refine leaves_map _ (leaves_mono (leaves_and (stepPlan_seals _ _ _ _ _ _ _ _) (stepPlan_stepped _ _ _ _ _ _ _ _))
    fun y ⟨hy, st⟩ => ⟨fun a r V v h => ?_, fun z hz V ps hV => ?_⟩)
  · rcases st.log.2 _ h with h' | ⟨-, ⟨e, -⟩ | ⟨f, _, _, hf, -, e⟩⟩
    · exact f2 _ (hb.said _ _ _ _ (f3 _ _ _ _ h'))
    · rw [he] at e; cases e
    · rcases hy.1 _ h with h' | e' | ⟨h1, m, v', f', h2, h3, -⟩
      · exact f2 _ (hb.said _ _ _ _ (f3 _ _ _ _ h'))
      · rw [he] at e'; cases e'
      · cases hs.symm.trans hf; cases e; exact f4 h1 ⟨_, _, _, h2, h3⟩
  · rcases List.mem_or_eq_of_mem_set hz with hz | rfl
    · exact f2 _ (hb.view z (f1 ▸ hz) V ps hV)
    · rw [st.grows.1.same.2.1]
      rcases st.view with e | ⟨⟨i, e⟩, -⟩ <;> rw [e] at hV
      · exact f2 _ (hb.view x hm V ps hV)
      · rcases prefix_snoc hV with hV | ⟨rfl, rfl⟩
        · exact f2 _ (hb.view x hm V ps hV)
        · obtain ⟨f, v, hf, h⟩ := hy.2 ps e hh
          cases hs.symm.trans hf
          exact f2 _ (hb.said _ _ _ _ (f3 _ _ _ _ h))
theorem born_proc {s : Engine.State p L} (hc : Engine.Core E sl ω s) (hb : Born s) (mv : Engine.Move p L) (n : PId) :
    Leaves (fun y => Born y.2) (Engine.procStep (Q := Q) (R := R) E sl (fun _ _ _ _ v => v) ω mv n s) := by
  unfold Engine.procStep
  split
  · split
    · split
      · refine leaves_map _ (leaves_mono (stepPlan_seals _ _ _ _ _ _ _ _) fun y hy => ⟨fun a r V v h => ?_, hb.view⟩)
        rcases hy.1 _ h with h | h | ⟨-, _, _, _, -, -, h⟩
        · exact hb.said _ _ _ _ h
        · cases h
        · exact (h rfl).elim
      · exact hb
    · exact hb
  · split
    swap; · exact hb
    rename_i n x hx
    have hm := List.mem_of_getElem? hx
    split
    · rename_i j hj
      have hh : j ∉ p.Ch := by have := (hc.key x hm).honest; rwa [hj] at this
      refine born_key hb hm hh mv rfl rfl _ _ _ _ _ ?_
      split
      · split_ifs with c
        · exact ⟨rfl, fun _ h => h, fun _ _ _ _ h => h, fun h _ => c.resolve_left (by simp [h])⟩
        · exact ⟨rfl, fun _ h => List.mem_append_left _ h, fun _ _ _ _ h => h, fun _ _ => by simp⟩
      · split_ifs
        · exact ⟨rfl, fun _ h => h, fun _ _ _ _ h => h, fun _ ⟨_, _, _, h, _⟩ => by cases h⟩
        · exact ⟨rfl, fun _ h => h, fun _ _ _ _ h => by simpa using h, fun _ ⟨_, _, _, h, _⟩ => by cases h⟩
      · rename_i h1 _
        exact ⟨rfl, fun _ h => h, fun _ _ _ _ h => h, fun _ ⟨_, _, _, h, h'⟩ => (h1 _ _ _ h h').elim⟩
    · split
      · refine leaves_pure _ ?_
        split_ifs
        · exact ⟨hb.said, fun z hz V ps hV => (List.mem_or_eq_of_mem_set hz).elim (fun hz => hb.view z hz V ps hV)
            fun e => by subst e; exact hb.view x hm V ps hV⟩
        · exact hb
      · exact hb
theorem reached_born {s : Engine.State p L} (h : Reached H E sl ω s) : Born s := by
  induction h with
  | refl => exact ⟨fun _ _ _ _ h => by simp [Engine.State.empty] at h, fun _ h => by simp [Engine.State.empty] at h⟩
  | tail hr hn ih =>
    obtain ⟨mv, r, hp⟩ := hn
    refine Leaves.of_possible (P := fun y : mv.Reply × Engine.State p L => Born y.2) ?_ hp
    cases e : procOf mv with
    | some n => exact answer_proc e _ (born_proc (Reached.core hr) ih mv n)
    | none =>
      refine leaves_mono (answer_aside (Reached.core hr) e) fun y a => ⟨fun b r V v h => ?_, fun x hx V ps hV => ?_⟩
      · rcases a.said _ h with h | ⟨_, h⟩
        · exact a.born ▸ ih.said _ _ _ _ h
        · cases h
      · rcases a.keys x hx with hx | e
        · exact a.born ▸ ih.view x hx V ps hV
        · rw [e] at hV; simp at hV
theorem born_of_last {s : Engine.State p L} (hb : Born s) {x} (hx : x ∈ s.keys) {V o} (hV : V <+: x.view)
    (h : x.keyAt E sl ω V = .echo (.pass o) ∨ x.keyAt E sl ω V = .pass o) : x.run ∈ s.born := by
  obtain ⟨U, ps, hU⟩ := sealed_prefix (V := V) (by rw [(last_counts h).2]; omega)
  exact hb.view x hx U ps (hU.trans hV)
theorem exists_honest (ok : p.Ok) : ∃ a : Fin p.M, a ∉ p.Ch := by
  obtain ⟨a, ha⟩ := card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) ok.h_lt_honest)
  exact ⟨a, Setup.mem_honest.1 ha⟩
theorem born_of_key (ok : p.Ok) {s : Engine.State p L} (h : Reached H E sl ω s) {i r}
    (hk : (holderKey E sl ω s i r).isSome) : r ∈ s.born := by
  unfold holderKey at hk
  dsimp only at hk
  split_ifs at hk
  · rw [Option.isSome_map] at hk
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 hk
    obtain ⟨x, hx, ho⟩ := Option.bind_eq_some_iff.1 ho
    obtain ⟨W, hW, e⟩ := Luck.firstPass_some ho
    exact (keyProc_mem hx).2.2 ▸ born_of_last (reached_born h) (keyProc_mem hx).1 hW (.inr e)
  · simp at hk
  · cases hy : s.accepted.find? (fun y => y.1 = i ∧ y.2.1 = r) with
    | none => rw [hy] at hk; simp at hk
    | some y =>
      obtain ⟨rfl, rfl⟩ : y.1 = i ∧ y.2.1 = r := by simpa using List.find?_some hy
      obtain ⟨a, ha⟩ := exists_honest ok
      have c := Reached.core h
      obtain ⟨x, hx, hV, o, ho⟩ := (c.said _ _ (c.accepted y.1 y.2.1 y.2.2 (List.mem_of_find?_eq_some hy) a ha)).2
      exact (keyProc_mem hx).2.2 ▸ born_of_last (reached_born h) (keyProc_mem hx).1 hV (.inl ho)

/-! ## Coins -/
theorem coins_key (X : Ctx p L κ) {s : Engine.State p L} (hc : Engine.Core X.E X.sl X.ω s) (h : Coins X s) {n : ℕ}
    {x : Engine.Proc p 1} {j} (hm : x ∈ s.keys) (mv : Engine.Move p L) {mk : Marks p 1}
    (he : mk.coin = fun V t => (.inr (x.run, V), t)) (cv sent) (f : List (List Fq) × Engine.Proc p 1 × Log p → List (List Fq))
    (s₀ : Engine.State p L) (hs : s₀.keys = s.keys ∧ s₀.batches = s.batches) :
    Coins X (eval X.ora ((fun y => (f y, { s₀ with keys := s₀.keys.set n y.2.1, said := y.2.2 })) <$>
      stepPlan mk j cv sent (x.keyAt X.E X.sl X.ω x.view) mv x s₀.said)).2 := by
  rw [eval_map]
  refine ⟨fun z hz => h.batch z (hs.2 ▸ hz), fun z hz V r hV => ?_⟩
  rcases List.mem_or_eq_of_mem_set hz with hz | e
  · exact h.key z (hs.1 ▸ hz) V r hV
  have st := eval_leaves X.ora (stepPlan_stepped (Q := Empty) (R := fun _ => Unit) mk j cv sent (x.keyAt X.E X.sl X.ω x.view) mv x s₀.said)
  have co := stepPlan_coin (Q := Empty) (R := fun _ => Unit) mk j cv sent (x.keyAt X.E X.sl X.ω x.view) mv x s₀.said X.ora r
  rw [← e] at st co
  have g := st.grows.1
  rw [keyAt_stable X.E X.sl X.ω g (hc.key x hm).counted (takesIn_mono (st.before hV)), g.same.2.1]
  rcases st.view with e | ⟨⟨i, e⟩, -⟩
  · exact h.key x hm V r (e ▸ hV)
  · rw [e] at hV
    rcases prefix_snoc hV with hV | ⟨rfl, rfl⟩
    · exact h.key x hm V r hV
    · rw [he] at co; exact co e
theorem coins_proc (X : Ctx p L κ) {s : Engine.State p L} (hc : Engine.Core X.E X.sl X.ω s) (h : Coins X s) (mv n) :
    Coins X (eval X.ora (Engine.procStep X.E X.sl (fun _ _ _ _ v => v) X.ω mv n s)).2 := by
  unfold Engine.procStep
  split
  · split
    swap; · exact h
    rename_i n x hx
    split
    swap; · exact h
    rename_i j ns hj hn
    rw [eval_map]
    refine ⟨fun z hz ns' hn' V r hV => ?_, h.key⟩
    rcases List.mem_or_eq_of_mem_set hz with hz | e
    · exact h.batch z hz ns' hn' V r hV
    have st := eval_leaves X.ora (stepPlan_stepped (Q := Empty) (R := fun _ => Unit)
      { echo := .echo ⟨x.run, x.task, ns⟩, sealOf := none, coin := fun V t => (.inl (⟨x.run, x.task, ns⟩, V), t) } j
      (fun k => (x.held X.ω (.inl (x.task, ns)) x.view k).2) (fun k nm cnt => (List.finRange p.M).map
        (Deal.sent p.toGeometry cnt (Proc.streams X.ω { x with dealNamed := x.dealNamed ++ [nm] } (.inl (x.task, ns)) k) j))
      (x.signAt X.E X.ω x.view) mv x s.said)
    have co := stepPlan_coin (Q := Empty) (R := fun _ => Unit)
      { echo := .echo ⟨x.run, x.task, ns⟩, sealOf := none, coin := fun V t => (.inl (⟨x.run, x.task, ns⟩, V), t) } j
      (fun k => (x.held X.ω (.inl (x.task, ns)) x.view k).2) (fun k nm cnt => (List.finRange p.M).map
        (Deal.sent p.toGeometry cnt (Proc.streams X.ω { x with dealNamed := x.dealNamed ++ [nm] } (.inl (x.task, ns)) k) j))
      (x.signAt X.E X.ω x.view) mv x s.said X.ora r
    rw [← e] at st co
    obtain ⟨g, hn2⟩ := st.grows
    have hb := st.before hV
    have hv := st.view
    clear st e
    obtain ⟨dn, cn, tn, gt, vw, hl, rfl⟩ := g.upd hn2
    obtain rfl : ns = ns' := Option.some.inj (hn.symm.trans hn')
    rw [signAt_stable X.E X.ω g (hc.batch _ x hx).counted (takesIn_mono hb)]
    have old := h.batch x (List.mem_of_getElem? hx) ns hn V r
    rcases hv with e | ⟨⟨i, e⟩, -⟩
    · exact old (e ▸ hV)
    · rw [e] at hV
      rcases prefix_snoc hV with hV | ⟨rfl, rfl⟩
      · exact old hV
      · exact co e
  · split
    swap; · exact h
    rename_i n x hx
    have hm := List.mem_of_getElem? hx
    split
    · rename_i j hj
      refine coins_key X hc h hm mv rfl _ _ _ _ ?_
      split <;> (try split_ifs) <;> exact ⟨rfl, rfl⟩
    · rename_i i hi
      split
      · rw [eval_pure]
        split_ifs
        · refine ⟨h.batch, fun z hz V r hV => ?_⟩
          rcases List.mem_or_eq_of_mem_set hz with hz | rfl
          · exact h.key z hz V r hV
          · have := ((hc.key x hm).holder (by rw [hi]; rfl)).1
            dsimp only at hV; rw [this] at hV; simp at hV
        · exact h
      · exact h
theorem coins_step (X : Ctx p L κ) {I} (mv) (hr : Reached X.H X.E X.sl X.ω I) (h : Coins X I) : Coins X (X.ideal mv I).2 := by
  rw [ideal_state]
  cases e : procOf mv with
  | some n => rw [answer_proc_eval _ e]; exact coins_proc X (Reached.core hr) h mv n
  | none =>
    have a := eval_leaves X.ora (answer_aside (H := X.H) (Q := Empty) (R := fun _ => Unit) (Reached.core hr) e)
    refine ⟨fun x hx ns hn V r hV => ?_, fun x hx V r hV => ?_⟩
    · rcases a.batches x hx with hx | e
      · exact h.batch x hx ns hn V r hV
      · rw [e] at hV; simp at hV
    · rcases a.keys x hx with hx | e
      · exact h.key x hx V r hV
      · rw [e] at hV; simp at hV
end GyreHelped.Links
