import GyreHelped.Links.Proof.Follow.FactsInv
/-! # Equal views, stored keys, and what stays of the log's ties -/
noncomputable section
namespace GyreHelped.Links
open Classical Finset Function Common Common.Channels Polynomial GyreHelped.Engine
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {X : Ctx p L κ}

theorem same_key {I} (hc : Coins X I) {r a b x y V W} (hx : I.keyProc (.inl a) r = some x) (hy : I.keyProc (.inl b) r = some y)
    (hV : V <+: x.view) (hW : W <+: y.view) (e : Input.hashed V = Input.hashed W)
    (f : (∃ k, x.keyAt X.E X.sl X.ω V = .echo k) ∨ ∃ v k, x.keyAt X.E X.sl X.ω V = .sealed v k)
    (f' : (∃ k, y.keyAt X.E X.sl X.ω W = .echo k) ∨ ∃ v k, y.keyAt X.E X.sl X.ω W = .sealed v k) : V = W := by
  have one {a x V} (hx : I.keyProc (.inl a) r = some x) (hV : V <+: x.view)
      (f : (∃ k, x.keyAt X.E X.sl X.ω V = .echo k) ∨ ∃ v k, x.keyAt X.E X.sl X.ω V = .sealed v k) :
      Tossed (Luck.keySkel p X.E X.sl) (fun W t => X.g (.inr (.coin (.inr (r, W), t)))) ([] ++ V) ∧
        Firm (((Luck.keySkel p X.E X.sl).run []).run V) := by
    obtain ⟨h1, h2, h3⟩ := keyProc_mem hx
    refine ⟨fun U c hU => ?_, ?_⟩
    · obtain ⟨t, k, e1, e2⟩ := hc.key x h1 U c (hU.trans hV)
      exact ⟨t, _, by rw [← Luck.keyAt_skel X.E X.sl X.ω h2, e1]; rfl, h3 ▸ e2⟩
    · rw [Plan.run_nil, ← Luck.keyAt_skel X.E X.sl X.ω h2]
      rcases f with ⟨k, f⟩ | ⟨v, k, f⟩ <;> rw [f] <;> trivial
  exact same_view _ _ V W [] (one hx hV f).1 (one hy hW f').1 e (one hx hV f).2 (one hy hW f').2
theorem same_batch {I} (hr : Reached X.H X.E X.sl X.ω I) (hc : Coins X I) {R a b x y V W} (hx : I.member R a = some x)
    (hy : I.member R b = some y) (hV : V <+: x.view) (hW : W <+: y.view) (e : Input.hashed V = Input.hashed W)
    (f : ∃ k, x.signAt X.E X.ω V = .echo k) (f' : ∃ k, y.signAt X.E X.ω W = .echo k) : V = W := by
  have one {a y V} (hy : I.member R a = some y) (hV : V <+: y.view) (f : ∃ k, y.signAt X.E X.ω V = .echo k) :
      Tossed (Luck.signSkel R.task (X.E x.pk.1)) (fun W t => X.g (.inr (.coin (.inl (R, W), t)))) ([] ++ V) ∧
        Firm (((Luck.signSkel R.task (X.E x.pk.1)).run []).run V) := by
    obtain ⟨h0, h1, h2, h3, h4⟩ := member_iff.1 hy
    have sk (U) := Luck.signAt_skel X.E X.ω h1 h2 U
    rw [Luck.member_pk (Reached.basic hr) hx hy] at sk
    have sk' (U) : ((y.signAt X.E X.ω U).map id fun _ => ()).map Luck.nil id = (Luck.signSkel R.task (X.E x.pk.1)).run U := by
      rw [sk U, h4]
    refine ⟨fun U c hU => ?_, ?_⟩
    · obtain ⟨t, k, e1, e2⟩ := hc.batch y (List.mem_of_getElem? h0) _ h2 U c (hU.trans hV)
      refine ⟨t, _, by rw [← sk', e1]; rfl, ?_⟩
      rw [e2, h3, h4]
    · obtain ⟨k, f⟩ := f
      rw [Plan.run_nil, ← sk', f]; trivial
  exact same_view _ _ V W [] (one hx hV f).1 (one hy hW f').1 e (one hx hV f).2 (one hy hW f').2

section Stable
variable {H : Bytes → Out} {E : Rho → Mat} {sl : Key.Slots L} {ω : Table p L} {I I' : Engine.State p L}
theorem last_grows (hc : Engine.Core E sl ω I) (e : Extends I I') {j r x V o} (hx : I.keyProc (.inl j) r = some x) (hV : V <+: x.view)
    (ho : x.keyAt E sl ω V = .echo (.pass o)) : ∃ x', I'.keyProc (.inl j) r = some x' ∧ V <+: x'.view ∧
      x'.keyAt E sl ω V = .echo (.pass o) ∧ x'.maskStreams ω = x.maskStreams ω ∧ x'.party = x.party := by
  obtain ⟨x', hx', g⟩ := e.keyProc hx
  have c := (hc.keyProc hx).counted
  refine ⟨x', hx', hV.trans g.view, (keyAt_stable E sl ω g c (takesIn_mono hV)).trans ho, ?_, g.same.1⟩
  have := takesIn_mono hV
  rw [(last_counts (.inl ho)).1] at this
  unfold Engine.Proc.maskStreams
  rw [stream_stable ω g c _ (by omega), g.same.1]
theorem holderKey_stable (hc : Engine.Core E sl ω I) (e : Extends I I') {i r k} (h : holderKey E sl ω I i r = some k) :
    holderKey E sl ω I' i r = some k := by
  unfold holderKey at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢
  · obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [helperKey_stable E sl ω e (fun x hx => (hc.key x hx).counted) ho]; rfl
  · obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
    rw [find_prefix e.accepted hy, Option.bind_some, ← h]
    obtain ⟨rfl, rfl⟩ : y.1 = i ∧ y.2.1 = r := by simpa using List.find?_some hy
    have kept (a : Fin p.M) (ha : a ∉ p.Ch) : ∃ x x' o, I.keyProc (.inl a) y.2.1 = some x ∧ I'.keyProc (.inl a) y.2.1 = some x' ∧
        x.keyAt E sl ω y.2.2.view = .echo (.pass o) ∧ x'.keyAt E sl ω y.2.2.view = .echo (.pass o) ∧
        x'.maskStreams ω = x.maskStreams ω := by
      obtain ⟨x, hx, hV, o, ho⟩ := (hc.said _ _ (hc.accepted y.1 y.2.1 y.2.2 (List.mem_of_find?_eq_some hy) a ha)).2
      obtain ⟨x', h1, -, h2, h3, -⟩ := last_grows hc e hx hV ho
      exact ⟨x, x', o, hx, h1, ho, h2, h3⟩
    cases hb : (p.J 1).toList.head? with
    | none => rfl
    | some b =>
      obtain ⟨x, x', o, h1, h2, h3, h4, -⟩ := kept b (mem_J_honest (Finset.mem_toList.1 (List.mem_of_mem_head? hb)))
      simp only [Option.bind_some, h1, h2, h3, h4, Option.map_some]
      refine congrArg (fun w => some (shares sl w, o.rho, o.t))
        (congrArg₂ Deal.holderShare (funext fun a => ?_) (funext fun a => ?_)) <;> by_cases ha : a ∈ p.Ch
      all_goals first
        | (simp only [ha, if_true]; done)
        | (obtain ⟨z, z', o', g1, g2, g3, g4, g5⟩ := kept a ha
           simp only [ha, if_false, Option.bind_some, g1, g2, g3, g4, g5, Option.map_some])
end Stable

variable {w w' : St p L κ}
theorem Named.mono (le : w.c.Le w'.c) {r V kid pk} (h : Named X w r V kid pk) : Named X w' r V kid pk :=
  let ⟨dg, h1, h2, h3⟩ := h; ⟨dg, le.hashed _ h1, h2, le.get _ _ h3⟩
theorem last_mono (hr : Reached X.H X.E X.sl X.ω w.I) (le : w.c.Le w'.c) (e : Extends w.I w'.I) {j r V kid x o}
    (h : LastEcho X w j r V kid x o) : ∃ x', LastEcho X w' j r V kid x' o ∧ x'.toHolders X.sl X.ω o = x.toHolders X.sl X.ω o := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨x', a1, a2, a3, a4, a5⟩ := last_grows (Reached.core hr) e h1 h2 h3
  refine ⟨x', ⟨a1, a2, a3, h4.mono le, e.said.subset h5, fun hj => le.kids _ _ (h6 hj)⟩, ?_⟩
  unfold Engine.Proc.toHolders
  rw [a4, a5]
theorem vouch_mono (hr : Reached X.H X.E X.sl X.ω w.I) (le : w.c.Le w'.c) (e : Extends w.I w'.I) {r j b z}
    (h : Vouches X w r j b z) : Vouches X w' r j b z := by
  cases z with
  | echo rid dg => obtain ⟨R, V, h1, h2, h3⟩ := h; exact ⟨R, V, le.get _ _ h1, le.get _ _ h2, e.said.subset h3⟩
  | keyEcho r' dg => obtain ⟨h0, V, h1, h2⟩ := h; exact ⟨h0, V, le.get _ _ h1, e.said.subset h2⟩
  | «sealed» r' dg v => obtain ⟨h0, V, h1, h2⟩ := h; exact ⟨h0, V, le.get _ _ h1, e.said.subset h2⟩
  | kid r' kid =>
    obtain ⟨h0, V, x, o, h1⟩ := h
    obtain ⟨x', h2, -⟩ := last_mono hr le e h1
    exact ⟨h0, V, x', o, h2⟩
  | toHolder r' kid pk y m =>
    obtain ⟨h0, i, V, x, o, h1, h2, h3, h4, h5, h6⟩ := h
    obtain ⟨x', a, b⟩ := last_mono hr le e h2
    exact ⟨h0, i, V, x', o, h1, a, h3, b ▸ h4, b ▸ h5, e.said.subset h6⟩
  | label lab => obtain ⟨lb, h1, h2⟩ := h; exact ⟨lb, le.label h1, e.said.subset h2⟩
theorem runOf_kids (h : Wire X w) {r k} (hk : w.c.kids r = some k) : w.c.runOf k.1 = some r := by
  unfold Core.runOf
  cases e : (List.finRange p.runs).find? fun r => (w.c.kids r).map (·.1) = some k.1 with
  | none => simpa [hk] using List.find?_eq_none.1 e r (List.mem_finRange r)
  | some r' =>
    obtain ⟨k', h1, h2⟩ : ∃ k', w.c.kids r' = some k' ∧ k'.1 = k.1 := by simpa using List.find?_some e
    obtain ⟨dg, pk, a1, a2⟩ := h.kids r k hk
    obtain ⟨dg', pk', b1, b2⟩ := h.kids r' k' h1
    have := h.inj _ b1 _ a1 (b2.trans (h2.trans a2.symm))
    cases this; rfl
end GyreHelped.Links
