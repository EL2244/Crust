import Sylvanite.Proof.Math.Uc.RefuseT9Cli
/-! The coupling for the delivery of a response. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final.Uc
open Model Sylvanite.Comp Privacy
variable {Q A O F Leak : Type} [DecidableEq Q] [Field F] [DecidableEq F] [Fintype A] [Nonempty A]
  [Fintype O] [Nonempty O]
  {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} {P : Shape S C O F} {U : Aux P} {bytes : O → Bytes}
  {free : Q → Prop} {v : Bool} {lim : ℕ∞} {n m : ℕ} {α β γ δ : Type} {H : Q → A}

namespace T9
variable (hs : Static U bytes free) (ha : Apart U) (hl : Laws U bytes H) {g g' : GLow C F}
  {b b' : Books F} {s s' : Hyb C} {k k' : Low P}

theorem settle_val {f : Fn} {pre e resp} {ls : List (Option Bytes)}
    (h1 : (∃ i ∈ f.owner e.ref, ((i, e.tag, e.req), resp) ∈ f.answers) → ls = e.inputs.map fun _ => none)
    (h2 : ls.length = e.inputs.length) (h3 : v → ∀ l ∈ ls, l = none) :
    f.settle pre v e resp (some ls) = ((f.owner e.ref).elim (some f) fun i =>
      if f.served pre i e.tag (pre e.req) then some f else f.spend i e.tag (ls.count none)).map
      (ls.map (f.index e.ref), ·) := by
  have g : ls.length = e.inputs.length ∧ (v → ls.all (· = none)) := ⟨h2, by simpa using h3⟩
  unfold Fn.settle
  dsimp only
  by_cases c : (f.owner e.ref).any fun i => ((i, e.tag, e.req), resp) ∈ f.answers
  on_goal 1 => rw [if_pos c, ← h1 (by simpa [Option.any_eq_true] using c)]
  on_goal 2 => rw [if_neg c]
  all_goals
    simp only [Option.bind_eq_bind, Option.bind_some, guard, if_pos g, Option.pure_def]
    cases f.owner e.ref with
    | none => rfl
    | some i =>
      dsimp only [Option.elim_some]
      split_ifs
      · rfl
      · cases f.spend i e.tag (ls.count none) <;> rfl

theorem spend_zero (f : Fn) (i t) : f.spend i t 0 = some f := by
  simp [Fn.spend]

theorem Rel.close {k : Keys P} (h : Rel P H s k b g) {j j' : ℕ} {e ge st' tt u}
    (x : s.f.sessions[j]?.join = some e) (a2 : b.number[j]?.join = some j')
    (a3 : g.1.sessions[j']?.join = some ge) (on : ∀ r o, May H (C.finish st' r) o → o.1.2 = none)
    (c : Calm P g.2 u) : Rel P H
      { s with
        f := { s.f with sessions := s.f.sessions.set j (some { e with isOpen := false }) }
        sessions := Function.update s.sessions j (some (ge.ck, st')) } k
      { b with f.sessions := b.f.sessions.set j (some { e with isOpen := false }) }
      ({ g.1 with sessions := g.1.sessions.set j' (some { ge with st := st' }), tested := tt }, u) :=
  { h with
    f := by simp [h.f, strip], starts := by simp [h.starts], numLen := by simp [h.numLen]
    late := h.calm c
    sess := fun i e' y => by
      by_cases c : j = i
      · subst c
        have l := (List.getElem?_eq_some_iff.1 (Option.join_eq_some_iff.1 x)).1
        have l' := (List.getElem?_eq_some_iff.1 (Option.join_eq_some_iff.1 a3)).1
        obtain rfl : { e with isOpen := false } = e' := by simpa [l] using y
        obtain ⟨ge', j'', -, b2, b3, b4, b5, -, b7⟩ := h.sess j e x
        cases a2.symm.trans b2; cases a3.symm.trans b3
        exact ⟨{ ge with st := st' }, j', Function.update_self .., a2, by simp [l'], b4, b5, fun _ => on, b7⟩
      · obtain ⟨ge', j'', b1, b2, b3, b4⟩ := h.sess i e' (by simpa [List.getElem?_set_ne c] using y)
        refine ⟨ge', j'', (Function.update_of_ne (Ne.symm c) ..).trans b1, b2, ?_, b4⟩
        have : j' ≠ j'' := fun z => c (h.numInj _ _ _ a2 (z ▸ b2))
        simpa [List.getElem?_set_ne this] using b3 }

theorem gplain_bind (c : Comp Q (fun _ => A) α) (f : α → Comp Q (fun _ => A) β) :
    gplain (F := F) (c >>= f) = gplain c >>= fun a => gplain (f a) := subst_bind ..

include ha hl in
theorem may_foreign {k₀ r t} {xs : List (Bytes × C.Dev)} {ys} {u u' : GTrace Q F}
    {c : Bytes → Option F} (hc : ∀ x, Gives H (P.symbol k₀ r t x) (c x))
    (h : May H (rtr (gplain (xs.mapM fun xd : Bytes × C.Dev => do
        let some c ← P.symbol k₀ r t xd.1 | Pure.pure []
        (fun a => bytes (P.split a).1) <$> Comp.ask (P.last (r, t, xd.1, P.dev xd.2 * c)))) u) (ys, u')) :
    ys = (xs.map fun a => (c a.1).map fun c => val P bytes H r t a.1 (P.dev a.2 * c)).map (·.getD []) ∧
      ∀ q a, .plain q ∈ u' → P.read q = some a → .plain q ∈ u ∨ a.1 = r := by
  induction xs generalizing u ys with
  | nil => cases of_pure (H := H) h; exact ⟨rfl, fun _ _ x _ => .inl x⟩
  | cons a xs ih =>
    rw [List.mapM_cons, gplain_bind, rtr_bind] at h
    replace h := may_bind.1 h; obtain ⟨⟨y, u₁⟩, h, e⟩ := h
    rw [gplain_bind, rtr_bind] at e
    replace e := may_bind.1 e; obtain ⟨⟨ys, u₂⟩, e, e'⟩ := e
    cases of_pure (H := H) e'
    obtain ⟨rfl, b1⟩ := ih e
    rw [gplain_bind, rtr_bind] at h
    clear e
    replace h := may_bind.1 h; obtain ⟨⟨o, u₃⟩, h, e⟩ := h
    replace h := may_rtr_plain ((ha.symbol ..).mono fun _ => .inl) h; obtain ⟨h, w⟩ := h
    have eo := Gives.eq (hc a.1) h
    have cl : ∀ q a, RQ.plain q ∈ u₃ → P.read q = some a → RQ.plain q ∈ u := fun q a x y =>
      (calm_of w q x).resolve_right (by simp [y])
    rcases o with _ | z
    · cases of_pure (H := H) e
      exact ⟨by simp [← eo], fun q a x y => (b1 q a x y).imp_left (cl q a · y)⟩
    · cases of_pure (H := H) (a := (_, RQ.plain _ :: u₃)) e
      refine ⟨by simp [← eo, val], fun q a' x y => (b1 q a' x y).elim (fun x => ?_) .inr⟩
      rcases List.mem_cons.1 x with x | x
      · cases x
        obtain ⟨_, g, z'⟩ := hl.symbol k₀ r t a.1
        cases Gives.eq g h
        rw [(z' z rfl).2] at y; cases y; exact .inr rfl
      · exact .inl (cl q a' x y)

include hs ha hl in
theorem finish_step (hm : m = 0 ∨ S.nOut = 1) {j resp} (hi : HybInv U H (s, k)) (nb : ¬ k.1.1.Bad)
    (h : Rel P H s k.1.1 b g) : Lift (Good P m H) 0
    ((low U (hybCall U bytes v lim (.cli (.finish j resp) : Call free) s) k).eval H)
    ((glow U bytes (bookCall P bytes lim n m (.cli (.finish j resp) : Call free) b) g).eval H) := by
  have e1 : b.f.sessions = s.f.sessions := by rw [h.f]; rfl
  have e2 : b.f.rejected = s.f.rejected := by rw [h.f]; rfl
  have ow : ∀ ss r, Fn.owner { b.f with sessions := ss } r = s.f.owner r := by rw [h.f]; exact fun _ _ => rfl
  simp only [hybCall, bookCall, ow]
  rw [e1]
  rcases he : s.f.sessions[j]?.join with _ | e
  · exact Lift.pure (.inr (.inr ⟨rfl, h⟩))
  obtain ⟨ge, j', a1, a2, a3, a4, a5, a6, -⟩ := h.sess j e he
  simp only [a1, a2]
  by_cases cl : lim ≤ s.f.rejected
  · rw [if_pos cl, if_pos (e2 ▸ cl)]; exact Lift.pure (.inr (.inr ⟨rfl, h⟩))
  rw [if_neg cl, if_neg (e2 ▸ cl)]
  obtain ⟨hh, er, l₀, st₀, gs, ho⟩ := hi.2.1.sess j e _ _ (Option.join_eq_some_iff.1 he) a1
  choose c hc using fun x => hl.symbol (U.keyOf ge.ck) e.ref e.tag x
  have len : ∀ {l d st'}, May H (C.finish ge.st resp) ((l, some d), st') →
      e.isOpen ∧ d.length = e.inputs.length ∧ e.inputs.length = S.nOut := fun x => by
    have op : e.isOpen := by
      by_contra op; cases a6 (by simpa using op) _ _ x
    exact ⟨op, by simpa using hl.honest.devs _ _ _ _ _ _ gs _ _ _ _ (ho op ▸ x),
      by simpa using (hl.start _ _ _ _ _ gs).1⟩
  rw [low_bind, eval_bind]
  rcases eo : s.f.owner e.ref with _ | i
  · simp only [glow_map]
    erw [glow_op]
    simp only [ghost, a3]
    erw [Functor.map_map, gplain_bind, rtr_bind, map_bind, eval_bind]
    refine lift_heads (head_plain _ k g.2) ?_
    rintro ⟨⟨⟨l, d⟩, st'⟩, k₁⟩ x ⟨_, u⟩ y rfl z hz z' hz'
    obtain ⟨gf, e₁, -⟩ := may_plain (Avoids.false _) x
    have r := h.close (tt := g.1.tested) he a2 a3 (fun _ _ => hl.honest.once _ _ _ _ gf _ _ _)
      (calm_of (may_rtr_plain (ha.finish ..) y).2)
    dsimp only at e₁
    rw [← e₁, e1] at r
    replace hz' := may_map.1 hz'; obtain ⟨w, hz', rfl⟩ := hz'
    rcases d with _ | d
    · cases may_pure.1 hz; cases of_pure (H := H) hz'
      exact .inr (.inr ⟨rfl, { r with f := by simp [h.f, strip] }⟩)
    simp only [low_bind] at hz
    replace hz := may_bind.1 hz; obtain ⟨⟨ys, k₂⟩, x₂, hz⟩ := hz
    cases may_pure.1 hz
    obtain ⟨e₂, rfl⟩ := may_outputs' ha hl (fun x => (hc x).1) x₂
    dsimp only at hz'
    erw [gplain_bind, rtr_bind] at hz'
    replace hz' := may_bind.1 hz'; obtain ⟨⟨ys', u₂⟩, y₂, hz'⟩ := hz'
    cases of_pure (H := H) hz'
    obtain ⟨-, l1, l2⟩ := len gf
    rw [← er, a4, (a5 eo).1, (a5 eo).2] at y₂
    simp only [Option.isSome_none, Bool.false_eq_true, if_false] at y₂
    rw [List.take_of_length_le (by simp [l1, l2])] at y₂
    obtain ⟨rfl, tr⟩ := may_foreign ha hl (fun x => (hc x).1) y₂
    by_cases dv : v ∧ ∃ a ∈ d, a ≠ C.one
    · exact .inl (.inl (.inr (.inr (.inl (.inr dv)))))
    refine .inr (.inr ⟨rfl, ?_⟩)
    have st := settle_val (v := v) (pre := S.reqId) (resp := resp) (ls := d.map fun d => P.label (P.dev d))
      (f := { s.f with sessions := s.f.sessions.set j (some { e with isOpen := false }) }) (e := e)
      (fun ⟨i, x, _⟩ => by cases eo.symm.trans x) (by simp [l1]) fun hv => by
        simp only [hv, true_and, not_exists, not_and, not_not] at dv
        simpa [Shape.label, hs.dev_one] using dv
    have eo' : Fn.owner { s.f with sessions := s.f.sessions.set j (some { e with isOpen := false }) } e.ref =
      none := eo
    rw [eo'] at st
    dsimp only at e₂ ⊢
    simp only [Option.map_some, st, e₂]
    exact { r with
      maul := by simpa [eo'] using h.maul
      ok := by simpa using h.ok
      late := fun q a x y => (tr q a x y).elim (r.late q a · y) fun z => by
        rw [z]; exact ⟨e₁ ▸ .inl (er ▸ List.mem_map_of_mem (f := Prod.fst) hh.2.1),
          List.idxOf?_eq_none_iff.1 eo⟩ }
  simp only [glow_bind]
  erw [glow_op]
  simp only [ghost, a3]
  erw [rtr_map, Functor.map_map, bind_map_left, eval_bind]
  refine lift_heads (head_plain _ k g.2) ?_
  rintro ⟨⟨⟨l, d⟩, st'⟩, k₁⟩ x ⟨_, u⟩ y rfl z hz z' hz'
  obtain ⟨gf, e₁, -⟩ := may_plain (Avoids.false _) x
  have cl' := calm_of (may_rtr_plain (ha.finish ..) y).2
  have r := fun tt => h.close (tt := tt) he a2 a3 (fun _ _ => hl.honest.once _ _ _ _ gf _ _ _) cl'
  dsimp only at e₁
  rw [← e₁, e1] at r
  rcases d with _ | d
  · cases may_pure.1 hz; cases of_pure (H := H) hz'
    exact .inr (.inr ⟨rfl, { r _ with f := by simp [h.f, strip] }⟩)
  simp only [low_bind] at hz
  replace hz := may_bind.1 hz; obtain ⟨⟨ys, k₂⟩, x₂, hz⟩ := hz
  cases may_pure.1 hz
  obtain ⟨e₂, rfl⟩ := may_outputs' ha hl (fun x => (hc x).1) x₂
  obtain ⟨op, l1, l2⟩ := len gf
  clear x₂ hz x y
  by_cases dv : v ∧ ∃ a ∈ d, a ≠ C.one
  · exact .inl (.inl (.inr (.inr (.inl (.inr dv)))))
  by_cases zr : ∃ a ∈ e.inputs.zip d, c a.1 = none
  · exact .inl (.inl (.inr (.inr (.inr (.inl (.inr (by simpa using zr)))))))
  by_cases od : (∃ i ∈ s.f.owner e.ref, ((i, e.tag, e.req), resp) ∈ s.f.answers) ∧
      (d.map fun d => P.label (P.dev d)) ≠ e.inputs.map fun _ => none
  · exact .inl (.inl (.inl (.inr ⟨⟨op, od.1⟩, by simpa using od.2⟩)))
  have st := settle_val (v := v) (pre := S.reqId) (resp := resp) (ls := d.map fun d => P.label (P.dev d))
    (f := { s.f with sessions := s.f.sessions.set j (some { e with isOpen := false }) }) (e := e)
    (fun x => not_not.1 fun y => od ⟨x, y⟩) (by simp [l1]) fun hv => by
      simp only [hv, true_and, not_exists, not_and, not_not] at dv
      simpa [Shape.label, hs.dev_one] using dv
  have eo' : Fn.owner { s.f with sessions := s.f.sessions.set j (some { e with isOpen := false }) } e.ref =
    some i := eo
  rw [eo', Option.elim_some] at st
  obtain ⟨⟨sk, i'⟩, fr, ei⟩ := Option.map_eq_some_iff.1 ((owner_eq hi _).symm.trans eo)
  obtain rfl : i' = i := ei
  obtain ⟨rf, pk, gk⟩ := findRef_some fr
  have ek : U.keyOf ge.ck = P.key sk := Option.some.inj (hi.1.own nb _ _ _ _ hh.2.1 (er ▸ fr))
  have sy : ∀ a ∈ e.inputs.zip d, Sym P H k.1.1.servers (i', e.tag, a.1) (some (e.ref, (c a.1).getD 0)) := by
    intro a m
    have := sym_of gk (rf ▸ ek ▸ (hc a.1).1)
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 fun z => zr ⟨a, m, z⟩
    simpa [hw, rf] using this
  have outs : ∀ {n' s₁ b₁ g₁ ys b' g'}, Rel P H s₁ k₁.1.1 b₁ g₁ →
      May H (glow U bytes (bookOuts P bytes n' i' e.ref e.tag (e.inputs.zip (d.map P.dev)) b₁) g₁)
        ((ys, b'), g') →
      ys = ((e.inputs.zip d).map fun a => (c a.1).map fun c =>
        val P bytes H e.ref e.tag a.1 (P.dev a.2 * c)).map (·.getD []) ∧ Rel P H s₁ k₂.1.1 b' g' := by
    intro n' s₁ b₁ g₁ ys b' g' r x
    have sy' : ∀ a ∈ e.inputs.zip (d.map P.dev),
        Sym P H k₁.1.1.servers (i', e.tag, a.1) (some (e.ref, (c a.1).getD 0)) := fun a m => by
      rw [List.zip_map_right] at m
      obtain ⟨a', m', rfl⟩ := List.mem_map.1 m
      exact e₁ ▸ sy a' m'
    obtain ⟨rfl, fr⟩ := may_bookOuts ha hl (c := fun x => (c x).getD 0) (r.srv ▸ sy') x
    refine ⟨?_, e₂ ▸ r.frame fr ?_⟩
    · rw [List.zip_map_right, List.map_map, List.map_map]
      refine List.map_congr_left fun a m => ?_
      obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 fun z => zr ⟨a, m, z⟩
      simp [hw]
    · rintro _ ⟨a, m, rfl⟩
      exact ⟨by simp [e₁, gk], fun y => by cases Sym.unique hl y (sy' a m)⟩
  have bf : ({ b.f with sessions := s.f.sessions.set j (some { e with isOpen := false }) } : Fn) =
      strip { s.f with sessions := s.f.sessions.set j (some { e with isOpen := false }) } := by
    rw [h.f]; rfl
  simp only [Option.map_some, bf] at hz'
  obtain ⟨⟨a', b'⟩, g'⟩ := z'
  dsimp only at e₂ ⊢
  simp only [Option.map_some, st, eo', Option.isSome_some, true_and]
  generalize hf : ({ s.f with sessions := s.f.sessions.set j (some { e with isOpen := false }) } : Fn) = f
    at hz' ⊢
  have r' : ∀ tt, Rel P H { s with f := f, sessions := Function.update s.sessions j (some (ge.ck, st')) }
      k₁.1.1 { b with f := strip f } ({ g.1 with
        sessions := g.1.sessions.set j' (some { ge with st := st' }), tested := tt }, u) := fun tt => by
    subst hf; exact { r tt with f := rfl }
  have fk : (strip f).keys = b.f.keys := by subst hf; rw [h.f]; rfl
  have lz : (e.inputs.zip (d.map P.dev)).length = S.nOut := by simp [l1, l2]
  by_cases h1 : ∀ δ ∈ d.map P.dev, δ = 1
  · have h2 : ¬ ∃ a ∈ d, P.dev a ≠ 1 := by simpa using h1
    have : (d.map fun d => P.label (P.dev d)).count none = S.nOut := by
      rw [List.count_eq_length.2, List.length_map, l1, l2]
      simpa [Shape.label] using h1
    rw [if_pos h1, strip_spend, show (strip f).served S.reqId = f.served S.reqId from rfl,
      List.take_of_length_le lz.le] at hz'
    rw [this, if_neg h2]
    have sp : ∀ f', (if f.served S.reqId i' e.tag (S.reqId e.req) then some f else f.spend i' e.tag S.nOut) =
        some f' → f' = { f with tickets := f'.tickets } := fun f' x => by
      split_ifs at x
      exacts [by cases x; rfl, spend_eq x]
    rw [show (if f.served S.reqId i' e.tag (S.reqId e.req) then some (strip f) else
      (f.spend i' e.tag S.nOut).map strip) = (if f.served S.reqId i' e.tag (S.reqId e.req) then some f
        else f.spend i' e.tag S.nOut).map strip by split_ifs <;> rfl] at hz'
    generalize (if f.served S.reqId i' e.tag (S.reqId e.req) then some f else f.spend i' e.tag S.nOut) = o
      at hz' sp ⊢
    rcases o with _ | f'
    · cases of_pure (H := H) hz'
      exact .inr (.inl (h.end rfl fk rfl rfl cl'))
    simp only [Option.map_some, glow_map] at hz'
    replace hz' := may_map.1 hz'; obtain ⟨⟨⟨ys, b₂⟩, g₂⟩, hz', e'⟩ := hz'
    cases e'
    rw [sp f' rfl] at hz' ⊢
    obtain ⟨rfl, z⟩ := outs (s₁ := { s with
      f := { f with tickets := f'.tickets }, sessions := Function.update s.sessions j (some (ge.ck, st')) })
      (by exact { r' _ with f := rfl }) hz'
    exact .inr (.inr ⟨rfl, { z with ok := by simpa using h.ok }⟩)
  have h2 : ∃ a ∈ d, P.dev a ≠ 1 := by simpa using h1
  rw [if_neg h1, h.maul] at hz'
  rw [if_pos h2]
  by_cases h3 : m ≤ s.mauled
  · exact .inl (.inl (.inr (.inr (.inr (.inr (Nat.lt_succ_of_le h3))))))
  have n1 : S.nOut = 1 := hm.resolve_left fun z => h3 (z ▸ Nat.zero_le _)
  have : (d.map fun d => P.label (P.dev d)).count none = 0 := by
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 (l1.trans (l2.trans n1))
    simp [Shape.label, show P.dev x ≠ 1 by simpa using h2]
  rw [if_neg h3, List.take_of_length_le (lz.trans n1).le, glow_map] at hz'
  rw [this, spend_zero, ite_self]
  replace hz' := may_map.1 hz'; obtain ⟨⟨⟨ys, b₂⟩, g₂⟩, hz', e'⟩ := hz'
  cases e'
  obtain ⟨rfl, z⟩ := outs (s₁ := { s with
    f := f, sessions := Function.update s.sessions j (some (ge.ck, st')), mauled := s.mauled + 1 })
    (by exact { r' _ with maul := rfl }) hz'
  exact .inr (.inr ⟨rfl, { z with ok := by simpa using h.ok }⟩)

end T9
end Sylvanite.Final.Uc
