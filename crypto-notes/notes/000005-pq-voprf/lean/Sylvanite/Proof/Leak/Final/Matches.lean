import Sylvanite.Proof.Leak.Final.Traced
import Sylvanite.Proof.Impl.Final.Meets
import Sylvanite.Spec.Leak.Extra
/-! Conditions on the calls and their traces under which the traced scheme refines `S.addLeak E`. -/
open Aeneas Aeneas.Std

namespace Sylvanite.Impl.Code
open Final Bridge Leak
variable {L : Type} (c : Calls) (t : Traces c) (S : Scheme Bytes (RB Bytes Block) L)
  (E : View → Comp Bytes (RB Bytes Block) (L → Seen)) (H : Bytes → Block)

/-- On the view `v`, `E` completes `l` to the flag `b` and the trace `τ`. -/
def Ends (v : View) (l : L) (b : Bool) (τ : Trace) : Prop := ∃ f, Val H (E v) f ∧ f l = some (b, τ)

structure Calls.Matches (body : S.CK → Bytes → List Bytes → Bytes → L × Option (Bytes × S.St)) where
  sk : c.SK → S.SK × Bytes → Prop
  ck : c.CK → S.CK → Prop
  st : c.St → S.St × Mark → Prop
  seed : ∀ s ∈ S.seed.support, Fits s
  derive : ∀ m ∈ S.master.support, ∀ l, ∃ s ∈ S.seed.support,
    Val H ((c.scheme S).derive m l) s ∧ Val H (S.derive m l) s
  names : ∀ a b, sk a b → c.secret a = S.secret b.1 ∧ c.ref a = S.ref b.1
  cref : ∀ a b, ck a b → c.cref a = S.cref b
  shorten : ∀ pk r a, c.validate pk r = .ok (.Ok a) → ∃ o, Val H (S.shorten (bv pk)) o ∧ Gives Eq (c.shorten pk) o
  generate : ∀ s, bv s ∈ S.seed.support → ∃ l o, Val H (S.keyGen (bv s)) (l, o) ∧
    Gives (fun a b => sk a.1 b ∧ a.2 = b.2) (c.generate s) o ∧ Ends E H .keyGen l true (t.generate s)
  blindEval : ∀ a b x r, sk a b → ∃ l o, Val H (S.blindEval b.1 (bv x) (bv r)) (l, o) ∧
    Gives Eq (c.blindEval a x r) o ∧ Ends E H (.request b.2 (bv x) (bv r)) l true (t.blindEval a x r)
  evaluate : ∀ a b x y, sk a b → ∃ l o, Val H (S.evaluate b.1 (bv x) (bv y)) (l, o) ∧
    Gives Eq (c.evaluate a x y) o ∧ Ends E H (.value x.length y.length) l true (t.evaluate a x y)
  verify : ∀ a b x y z, sk a b → ∃ l v, Val H (S.verify b.1 (bv x) (bv y) (bv z)) (l, v) ∧
    c.verify a x y z = .ok v ∧ Ends E H (.check x.length y.length z.length) l true (t.verify a x y z)
  upkeep : ∀ a b, sk a b → ∃ l pk, Val H (S.upkeep b.1) (l, some pk) ∧ c.upkeep a = .ok (.Ok pk) ∧
    Ends E H (.upkeep b.2 (S.ref b.1)) l true (t.upkeep a)
  validate : ∀ pk r, ∃ l o, Val H (S.validate (bv pk) (r.map bv)) (l, o) ∧ Gives ck (c.validate pk r) o ∧
    Ends E H (.load (.full (bv pk) (r.map bv))) l true (t.validate pk r)
  stored : ∀ sh r, ∃ l o, Val H (S.stored (bv sh) (bv r)) (l, o) ∧ Gives ck (c.stored sh r) o ∧
    Ends E H (.load (.short (bv sh) (bv r))) l true (t.stored sh r)
  blindLaw : ∀ k x xs, (S.blind k x xs).eval (R := RB Bytes Block) H = S.seed.map (body k x xs)
  blind : ∀ a b x xs rnd, ck a b → bv rnd ∈ S.seed.support →
    Gives (fun u v => u.1 = v.1 ∧ st u.2 (v.2, x.length, (bvs xs).map List.length, false)) (c.blind a x xs rnd)
      (body b (bv x) (bvs xs) (bv rnd)).2 ∧
    ∃ f, (f = true ↔ ∃ e, c.blind a x xs rnd = .ok (.Err e) ∧ c.invalid e) ∧
      Ends E H (.blind x.length ((bvs xs).map List.length)) (body b (bv x) (bvs xs) (bv rnd)).1 f (t.blind a x xs rnd)
  finalize : ∀ a b r, st a b → ∃ l o x a' b', Val H (S.finalize b.1 (bv r)) ((l, o), b') ∧
    c.finalize a r = .ok (x, a') ∧ Gives Eq (.ok x) o ∧ st a' (b', b.2.1, b.2.2.1, true) ∧
    Ends E H (.finalize b.2 (bv r)) l true (t.finalize a r)
  /- Strings that cannot be passed. -/
  longEval : ∀ a b x r, sk a b → ¬ Fits x ∨ ¬ Fits r → ∃ l, Val H (S.blindEval b.1 x r) (l, none) ∧
    Ends E H (.request b.2 x r) l true []
  longValue : ∀ k x y, ¬ Fits x ∨ ¬ Fits y → ∃ l, Val H (S.evaluate k x y) (l, none) ∧
    Ends E H (.value x.length y.length) l true []
  longCheck : ∀ k x y z, ¬ Fits x ∨ ¬ Fits y ∨ ¬ Fits z → ∃ l, Val H (S.verify k x y z) (l, false) ∧
    Ends E H (.check x.length y.length z.length) l true []
  longKey : ∀ pk r, ¬ Fits pk ∨ (∃ x ∈ r, ¬ Fits x) → ∃ l, Val H (S.validate pk r) (l, none) ∧
    Ends E H (.load (.full pk r)) l true []
  longShort : ∀ sh r, ¬ Fits sh ∨ ¬ Fits r → ∃ l, Val H (S.stored sh r) (l, none) ∧
    Ends E H (.load (.short sh r)) l true []
  longBlind : ∀ k x xs r, slice x = none ∨ vecs xs = none → (body k x xs r).2 = none ∧
    Ends E H (.blind x.length (xs.map List.length)) (body k x xs r).1 true []
  longFinal : ∀ a b r, st a b → ¬ Fits r → ∃ l b', Val H (S.finalize b.1 r) ((l, none), b') ∧
    st (c.spend a) (b', b.2.1, b.2.2.1, true) ∧ Ends E H (.finalize b.2 r) l true []

variable {c t S E H}

theorem len_bv (s : Str) : (bv s).length = s.length := by simp [bv, bytesV]

theorem val_completed {α} {v p l} {a : α} {b τ} (h : Val H p (l, a)) (e : Ends E H v l b τ) :
    Val H (completed E v p) (some (b, τ), a) := by
  obtain ⟨f, hf, e⟩ := e
  show (completed E v p).eval _ = _
  simp only [completed, Comp.eval_bind, Comp.eval_map, h, hf, PMF.pure_bind, PMF.pure_map, e]

theorem val_map {α β} {p : Comp Bytes (RB Bytes Block) α} {a} (f : α → β) (h : Val H p a) :
    Val H (f <$> p) (f a) := by
  show (f <$> p).eval _ = _
  rw [Comp.eval_map, h, PMF.pure_map]

theorem Gives.seen {α β ε : Type} {rel : α → β → Prop} {x : Result (core.result.Result α ε)} {o} (τ)
    (h : Gives rel x o) : Both rel (seen (some τ) (Code.plain (some x))) (some (true, τ), o) :=
  ⟨by rw [Code.seen, h.plain.1]; rfl, h.plain.2⟩

theorem Gives.seen_eq {α ε : Type} {x : Result (core.result.Result α ε)} {o} (τ)
    (h : Gives Eq x o) : Code.seen (some τ) (Code.plain (some x)) = (some (true, τ), o) := by
  rw [h.plain_eq]; rfl

theorem on₂_both {α β} (f : Str → Str → α) (g : Str → Str → β) (a b) :
    ((¬ Fits a ∨ ¬ Fits b) ∧ on₂ f a b = none ∧ on₂ g a b = none) ∨
    ∃ x y, bv x = a ∧ bv y = b ∧ on₂ f a b = some (f x y) ∧ on₂ g a b = some (g x y) := by
  rcases slice_cases a with ⟨h, e⟩ | ⟨-, x, e, hx⟩
  · exact .inl ⟨.inl h, by simp [on₂, e], by simp [on₂, e]⟩
  rcases slice_cases b with ⟨h, e'⟩ | ⟨-, y, e', hy⟩
  · exact .inl ⟨.inr h, by simp [on₂, e'], by simp [on₂, e']⟩
  · exact .inr ⟨x, y, hx, hy, by simp [on₂, e, e'], by simp [on₂, e, e']⟩

noncomputable def Calls.Matches.refines {body} (m : c.Matches t S E H body) :
    (c.traced t S).Refines (S.addLeak E) H where
  sk := m.sk
  ck := m.ck
  st := m.st
  consts := ⟨rfl, rfl, rfl, rfl, rfl⟩
  derive := m.derive
  keyGen s hs := by
    obtain ⟨x, ex, rfl⟩ := slice_of_fits (m.seed s hs)
    obtain ⟨l, o, v, g, e⟩ := m.generate x hs
    refine coupled_of (val_map _ rfl) (val_map _ (val_completed v e)) ?_
    rw [ex]
    obtain ⟨h1, h2⟩ := g.seen (t.generate x)
    refine ⟨h1, ?_⟩
    exact (fun {u : Option (c.SK × Bytes)} (h : Option.Rel (fun a b => m.sk a.1 b ∧ a.2 = b.2) u o) =>
      show Option.Rel (fun a b => m.sk a.1 b.1 ∧ a.2 = b.2) u (o.map fun k => (k, k.2)) by
        cases h with
        | none => exact .none
        | some h => exact .some h) h2
  names := m.names
  blindEval a b x q h := by
    refine (val_map _ rfl).trans (Eq.symm ?_)
    rcases on₂_both (c.blindEval a) (t.blindEval a) x q with ⟨n, e, e'⟩ | ⟨x, y, rfl, rfl, e, e'⟩ <;> rw [e, e']
    · obtain ⟨l, v, d⟩ := m.longEval a b x q h n; exact val_completed v d
    · obtain ⟨l, o, v, g, d⟩ := m.blindEval a b x y h
      rw [g.seen_eq]; exact val_completed v d
  evaluate a b x q h := by
    refine (val_map _ rfl).trans (Eq.symm ?_)
    rcases on₂_both (c.evaluate a) (t.evaluate a) x q with ⟨n, e, e'⟩ | ⟨x, y, rfl, rfl, e, e'⟩ <;> rw [e, e']
    · obtain ⟨l, v, d⟩ := m.longValue b.1 x q n; exact val_completed v d
    · obtain ⟨l, o, v, g, d⟩ := m.evaluate a b x y h
      rw [g.seen_eq]; exact val_completed v (by rw [len_bv, len_bv]; exact d)
  verify a b x y z h := by
    refine (val_map _ rfl).trans (Eq.symm ?_)
    have no := fun n => (m.longCheck b.1 x y z n).elim fun _ d => val_completed d.1 d.2
    unfold on₂
    rcases slice_cases x with ⟨n, e⟩ | ⟨-, x', e, rfl⟩
    · rw [e]; exact no (.inl n)
    rcases slice_cases y with ⟨n, e'⟩ | ⟨-, y', e', rfl⟩
    · rw [e, e']; exact no (.inr (.inl n))
    rcases slice_cases z with ⟨n, e''⟩ | ⟨-, z', e'', rfl⟩
    · rw [e, e', e'']; exact no (.inr (.inr n))
    obtain ⟨l, v, hv, ev, d⟩ := m.verify a b x' y' z' h
    rw [e, e', e'']; dsimp only; rw [ev, value_ok]
    exact val_completed hv (by rw [len_bv, len_bv, len_bv]; exact d)
  upkeep a b h := by
    obtain ⟨l, pk, v, e, d⟩ := m.upkeep a b h
    refine (val_map _ rfl).trans (Eq.symm ?_)
    rw [Gives.seen_eq (o := some pk) _ (.inr ⟨pk, pk, e, rfl, rfl⟩)]; exact val_completed v d
  validate pk q := by
    rcases q with _ | q
    · rcases slice_cases pk with ⟨n, e⟩ | ⟨-, x, e, rfl⟩
      · obtain ⟨l, v, d⟩ := m.longKey pk none (.inl n)
        refine coupled_of (val_map _ rfl) (val_completed v d) ?_
        simp only [Calls.validateOn, e]; exact ⟨rfl, .none⟩
      · obtain ⟨l, o, v, g, d⟩ := m.validate x none
        refine coupled_of (val_map _ rfl) (val_completed v d) ?_
        simp only [Calls.validateOn, e]; exact g.seen _
    · rcases on₂_both (fun pk r => c.validate pk (some r)) (fun pk r => t.validate pk (some r)) pk q with
        ⟨n, e, e'⟩ | ⟨x, y, rfl, rfl, e, e'⟩
      · obtain ⟨l, v, d⟩ := m.longKey pk (some q) (n.imp id fun n => ⟨q, rfl, n⟩)
        refine coupled_of (val_map _ rfl) (val_completed v d) ?_
        simp only [Calls.validateOn, Option.elim_some, e, e']; exact ⟨rfl, .none⟩
      · obtain ⟨l, o, v, g, d⟩ := m.validate x (some y)
        refine coupled_of (val_map _ rfl) (val_completed v d) ?_
        simp only [Calls.validateOn, Option.elim_some, e, e']; exact g.seen _
  shorten pk q l a ha := by
    have ha : (l, some a) = _ := (PMF.mem_support_pure_iff _ _).1
      ((val_map (H := H) (p := (c.scheme S).validate pk q) _ rfl) ▸ ha)
    have ha := plain_some_ok (l := (plain (c.validateOn pk q)).1) (x := c.validateOn pk q) (a := a)
      (Prod.ext rfl (congrArg Prod.snd ha :))
    obtain ⟨-, e⟩ | ⟨x, q', rfl, rfl, ex, e⟩ := c.validateOn_cases pk q
    · cases e.symm.trans ha
    replace e := Option.some.inj (e.symm.trans ha)
    obtain ⟨o, v, g⟩ := m.shorten x q' a e
    show PMF.pure (plain ((slice _).map _)).2 = _
    rw [ex, Option.map_some, g.plain_eq]; exact v.symm
  stored sh q := by
    rcases on₂_both c.stored t.stored sh q with ⟨n, e, e'⟩ | ⟨x, y, rfl, rfl, e, e'⟩
    · obtain ⟨l, v, d⟩ := m.longShort sh q n
      refine coupled_of (val_map _ rfl) (val_completed v d) ?_
      rw [e, e']; exact ⟨rfl, .none⟩
    · obtain ⟨l, o, v, g, d⟩ := m.stored x y
      refine coupled_of (val_map _ rfl) (val_completed v d) ?_
      rw [e, e']; exact g.seen _
  cref := m.cref
  blind a b x xs h := by
    have key : ∀ rnd ∈ S.seed.support, ∃ fl τ, Ends E H (.blind x.length (xs.map List.length)) (body b x xs rnd).1 fl τ ∧
        Both (fun (u : Bytes × c.St) (v : Bytes × S.St × Mark) => u.1 = v.1 ∧ m.st u.2 v.2)
          (seen ((vecs xs).bind fun v => on₂ (t.blind a · v) x rnd) (c.blindOn a x xs rnd))
          (some (fl, τ), (body b x xs rnd).2.map (Prod.map id (·, x.length, xs.map List.length, false))) := by
      intro rnd hr
      obtain ⟨z, ez, rfl⟩ := slice_of_fits (m.seed rnd hr)
      unfold Calls.blindOn on₂
      rcases slice_cases x with ⟨-, e⟩ | ⟨-, x', e, rfl⟩
      · obtain ⟨n, d⟩ := m.longBlind b x xs (bv z) (.inl e)
        exact ⟨_, _, d, by rw [e, n]; cases vecs xs <;> exact ⟨rfl, .none⟩⟩
      rcases vecs_cases xs with ⟨e', -⟩ | ⟨v, e', rfl⟩
      · obtain ⟨n, d⟩ := m.longBlind b _ xs (bv z) (.inr e')
        exact ⟨_, _, d, by rw [e, e', n]; exact ⟨rfl, .none⟩⟩
      obtain ⟨g, fl, k, d⟩ := m.blind a b x' v z h hr
      refine ⟨_, _, by rw [len_bv]; exact d, ?_⟩
      rw [e, e', ez, len_bv]
      rcases g with ⟨er, e1, e2⟩ | ⟨u, y, e1, e2, hxy⟩
      · simp only [e1, Result.ok.injEq, core.result.Result.Err.injEq, exists_eq_left'] at k
        refine ⟨?_, by simp only [e1, seen, shown, value_ok, e2]; exact .none⟩
        simp only [e1, seen, shown, value_ok, Option.map_some, Option.bind_some, Option.getD_some]
        rw [Bool.eq_iff_iff.2 k]
      · simp only [e1, Result.ok.injEq, reduceCtorEq, false_and, exists_false, iff_false] at k
        refine ⟨?_, by simp only [e1, seen, shown, value_ok, e2]; exact .some hxy⟩
        simp [e1, seen, shown, value_ok, k]
    obtain ⟨r₀, h₀⟩ := S.seed.support_nonempty
    obtain ⟨-, -, ⟨f, hf, -⟩, -⟩ := key r₀ h₀
    have e1 : ((c.traced t S).blind a x xs).eval (R := RB Bytes Block) H = S.seed.map fun rnd =>
        seen ((vecs xs).bind fun v => on₂ (t.blind a · v) x rnd) (c.blindOn a x xs rnd) :=
      (Comp.eval_map ..).trans (by rw [Comp.eval_coin]; rfl)
    have e2 : ((S.addLeak E).blind b x xs).eval (R := RB Bytes Block) H = S.seed.map fun rnd =>
        (f (body b x xs rnd).1, (body b x xs rnd).2.map (Prod.map id (·, x.length, xs.map List.length, false))) := by
      refine (Comp.eval_map ..).trans ?_
      simp only [completed, Comp.eval_bind, Comp.eval_map, hf, PMF.pure_map, m.blindLaw]
      rw [show ∀ (p : PMF _) (g : _ → Seen × Option (Bytes × S.St)), (p.bind fun r => PMF.pure (g r)) = p.map g
        from fun _ _ => rfl, PMF.map_comp, PMF.map_comp]
      rfl
    refine e1 ▸ e2 ▸ coupled_map _ fun rnd hr => ?_
    obtain ⟨fl, τ, ⟨f', hf', d⟩, k⟩ := key rnd hr
    obtain rfl : f' = f := by simpa using congrArg PMF.support (hf'.symm.trans hf)
    rw [d]; exact k
  finalize a b q h := by
    rcases slice_cases q with ⟨n, e⟩ | ⟨-, y, e, rfl⟩
    · obtain ⟨l, b', v, s, d⟩ := m.longFinal a b q h n
      refine coupled_of (val_map _ rfl) (val_map _ (val_completed (val_map _ v) d)) ?_
      simp only [e]; exact ⟨rfl, s⟩
    · obtain ⟨l, o, x, a', b', v, ex, g, s, d⟩ := m.finalize a b y h
      refine coupled_of (val_map _ rfl) (val_map _ (val_completed (val_map _ v) d)) ?_
      simp only [e, ex, value_ok]; exact ⟨g.seen_eq _, s⟩
  fn _ _ _ _ := rfl

end Sylvanite.Impl.Code
