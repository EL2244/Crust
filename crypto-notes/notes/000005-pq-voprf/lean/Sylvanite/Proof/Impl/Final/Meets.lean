import Sylvanite.Spec.Code.Final.Meets
import Sylvanite.Proof.Impl.HashView
import Sylvanite.Proof.Math.Oracle.Basic
import Sylvanite.Spec.Val
/-! What the entry points must compute for their scheme to refine a specification. -/
open Aeneas Aeneas.Std

namespace Sylvanite.Impl.Code
open Final Bridge

abbrev bvs (l : Strs) : List Bytes := l.val.map fun v => bytesV v.val

theorem slice_of_fits {b} (h : Fits b) : ∃ s, slice b = some s ∧ bv s = b :=
  ⟨_, dif_pos h, by simp [bv, bytesV, Function.comp_def]⟩

theorem slice_cases (b) : (¬ Fits b ∧ slice b = none) ∨ Fits b ∧ ∃ s, slice b = some s ∧ bv s = b := by
  by_cases h : Fits b
  · exact .inr ⟨h, slice_of_fits h⟩
  · exact .inl ⟨h, dif_neg h⟩

theorem fits_bv (s : Str) : Fits (bv s) := by simp [Fits, bv, bytesV]

theorem fits_of_le {b : Bytes} (h : b.length < 2 ^ 32) : Fits b := by
  have : 2 ^ 32 - 1 ≤ Usize.max := by
    rw [Usize.max_def]; cases System.Platform.numBits_eq <;> simp_all [Usize.numBits]
  unfold Fits; omega

theorem mapM_vec (l : List Bytes) : (l.mapM vec = none ∧ ∃ x ∈ l, ¬ Fits x) ∨
    ∃ v, l.mapM vec = some v ∧ v.map (fun v => bytesV v.val) = l := by
  induction l with
  | nil => exact .inr ⟨[], rfl, rfl⟩
  | cons a l ih =>
    rcases slice_cases a with ⟨h, e⟩ | ⟨-, s, e, hs⟩
    · exact .inl ⟨by simp [vec, e], a, by simp, h⟩
    · rcases ih with ⟨e', x, hx, h⟩ | ⟨v, e', hv⟩
      · exact .inl ⟨by simp [e'], x, by simp [hx], h⟩
      · exact .inr ⟨⟨s⟩ :: v, by simp [vec, e, e'] , by rw [List.map_cons, hv]; exact congrArg (· :: l) hs⟩

theorem vecs_cases (l : List Bytes) : (vecs l = none ∧ (2 ^ 32 ≤ l.length ∨ ∃ x ∈ l, ¬ Fits x)) ∨
    ∃ v, vecs l = some v ∧ bvs v = l := by
  unfold vecs
  rcases mapM_vec l with ⟨e, h⟩ | ⟨v, e, hv⟩
  · exact .inl ⟨by simp [e], .inr h⟩
  · rw [e, Option.bind_some]
    split_ifs with c
    · exact .inr ⟨_, rfl, by simpa [bvs] using hv⟩
    · refine .inl ⟨rfl, .inl ?_⟩
      by_contra n
      have : l.length = v.length := by rw [← hv]; simp
      have := @fits_of_le (List.replicate v.length 0) (by simp; omega)
      exact c (by simpa [Fits] using this)

/-- The call returns, and its result matches `o`. -/
def Gives {α β ε : Type} (rel : α → β → Prop) (x : Result (core.result.Result α ε)) (o : Option β) :
    Prop :=
  (∃ e, x = .ok (.Err e) ∧ o = none) ∨ ∃ a b, x = .ok (.Ok a) ∧ o = some b ∧ rel a b

theorem Gives.plain {α β ε : Type} {rel : α → β → Prop} {x : Result (core.result.Result α ε)} {o}
    (h : Gives rel x o) : Both rel (plain (some x)) (noAttempt 0, o) := by
  rcases h with ⟨e, rfl, rfl⟩ | ⟨a, b, rfl, rfl, h⟩
  · exact ⟨by simp [Code.plain, shown, value_ok, noAttempt], by simp [Code.plain, shown, value_ok]⟩
  · exact ⟨by simp [Code.plain, shown, value_ok, noAttempt],
      by simpa [Code.plain, shown, value_ok] using h⟩

theorem Gives.plain_eq {α ε : Type} {x : Result (core.result.Result α ε)} {o}
    (h : Gives Eq x o) : Code.plain (some x) = (noAttempt 0, o) := by
  obtain ⟨h1, h2⟩ := h.plain
  exact Prod.ext h1 (by generalize (Code.plain _).2 = u at h2; cases h2 <;> simp_all)

theorem both_none {α β : Type} {rel : α → β → Prop} {ε : Type} :
    Both rel (Code.plain (ε := ε) none) (noAttempt 0, none) := ⟨rfl, .none⟩

theorem coupled_pure {α β : Type} {r : α → β → Prop} {a b} (h : r a b) :
    Coupled r (PMF.pure a) (PMF.pure b) :=
  ⟨PMF.pure (a, b), PMF.pure_map .., PMF.pure_map .., fun x hx => by
    obtain rfl : x = (a, b) := by simpa using hx
    exact h⟩

theorem coupled_of {α β : Type} {r : α → β → Prop} {p p' a b} (e : p = PMF.pure a)
    (e' : p' = PMF.pure b) (h : r a b) : Coupled r p p' := e ▸ e' ▸ coupled_pure h

theorem coupled_map {α β γ : Type} {r : α → β → Prop} (p : PMF γ) {f g}
    (h : ∀ x ∈ p.support, r (f x) (g x)) : Coupled r (p.map f) (p.map g) :=
  ⟨p.map fun x => (f x, g x), PMF.map_comp .., PMF.map_comp .., fun x hx => by
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
    exact h y hy⟩

variable (c : Calls) (S : Scheme Bytes (RB Bytes Block) ℕ) (H : Bytes → Block)

/-- The value of a program of the specification. -/
abbrev Val {α} (p : Comp Bytes (RB Bytes Block) α) (a : α) : Prop :=
  p.eval (R := RB Bytes Block) H = PMF.pure a

/-- The specification refuses strings that do not fit,
and Blind is a function of a seed. -/
structure Refuses (body : S.CK → Bytes → List Bytes → Bytes → ℕ × Option (Bytes × S.St))
    (spent : S.St) : Prop where
  seed : ∀ s ∈ S.seed.support, Fits s
  derive : ∀ m ∈ S.master.support, ∀ l, ∃ s ∈ S.seed.support, Val H (S.derive m l) s
  master : ∀ s ∈ S.master.support, Fits s
  blindEval : ∀ k t r, ¬ Fits t ∨ ¬ Fits r → Val H (S.blindEval k t r) (0, none)
  evaluate : ∀ k t x, ¬ Fits t ∨ ¬ Fits x → Val H (S.evaluate k t x) (0, none)
  verify : ∀ k t x y, ¬ Fits t ∨ ¬ Fits x ∨ ¬ Fits y → Val H (S.verify k t x y) (0, false)
  validate : ∀ pk r, ¬ Fits pk ∨ (∃ x ∈ r, ¬ Fits x) → Val H (S.validate pk r) (0, none)
  stored : ∀ sh r, ¬ Fits sh ∨ ¬ Fits r → Val H (S.stored sh r) (0, none)
  blind : ∀ k t xs, (S.blind k t xs).eval (R := RB Bytes Block) H = S.seed.map (body k t xs)
  blindLong : ∀ k t xs r, ¬ Fits t ∨ 2 ^ 32 ≤ xs.length ∨ (∃ x ∈ xs, ¬ Fits x) →
    body k t xs r = (0, none)
  finalize : ∀ st r, ¬ Fits r → Val H (S.finalize st r) ((0, none), spent)

/-- Each entry point computes its call of the specification. -/
structure Calls.Meets (body : S.CK → Bytes → List Bytes → Bytes → ℕ × Option (Bytes × S.St))
    (spent : S.St) where
  sk : c.SK → S.SK → Prop
  ck : c.CK → S.CK → Prop
  st : c.St → S.St → Prop
  derive : ∀ m l, bv m ∈ S.master.support → ∃ s ∈ S.seed.support,
    c.derive m l = .ok (.Ok s) ∧ Val H (S.derive (bv m) (bv l)) s
  generate : ∀ s, bv s ∈ S.seed.support → ∃ o, Val H (S.keyGen (bv s)) (0, o) ∧
    Gives (fun a b => sk a.1 b.1 ∧ a.2 = b.2) (c.generate s) o
  names : ∀ a b, sk a b → c.secret a = S.secret b ∧ c.ref a = S.ref b
  blindEval : ∀ a b t r, sk a b → ∃ o, Val H (S.blindEval b (bv t) (bv r)) (0, o) ∧
    Gives Eq (c.blindEval a t r) o
  evaluate : ∀ a b t x, sk a b → ∃ o, Val H (S.evaluate b (bv t) (bv x)) (0, o) ∧
    Gives Eq (c.evaluate a t x) o
  verify : ∀ a b t x y, sk a b → ∃ v, Val H (S.verify b (bv t) (bv x) (bv y)) (0, v) ∧
    c.verify a t x y = .ok v
  upkeep : ∀ a b, sk a b → ∃ pk, Val H (S.upkeep b) (0, some pk) ∧ c.upkeep a = .ok (.Ok pk)
  validate : ∀ pk r, ∃ o, Val H (S.validate (bv pk) (r.map bv)) (0, o) ∧ Gives ck (c.validate pk r) o
  shorten : ∀ pk r a, c.validate pk r = .ok (.Ok a) → ∃ o, Val H (S.shorten (bv pk)) o ∧
    Gives Eq (c.shorten pk) o
  stored : ∀ sh r, ∃ o, Val H (S.stored (bv sh) (bv r)) (0, o) ∧ Gives ck (c.stored sh r) o
  cref : ∀ a b, ck a b → c.cref a = S.cref b
  blind : ∀ a b t xs rnd, ck a b → bv rnd ∈ S.seed.support →
    Gives (fun x y => x.1 = y.1 ∧ st x.2 y.2) (c.blind a t xs rnd)
      (body b (bv t) (bvs xs) (bv rnd)).2 ∧
    ((body b (bv t) (bvs xs) (bv rnd)).1 = 0 ↔ ∃ e, c.blind a t xs rnd = .ok (.Err e) ∧ c.invalid e)
  finalize : ∀ a b r, st a b → ∃ o x a', Val H (S.finalize b (bv r)) ((0, o), spent) ∧
    c.finalize a r = .ok (x, a') ∧ Gives Eq (.ok x) o ∧ st a' spent
  spend : ∀ a b, st a b → st (c.spend a) spent

variable {c S H}

theorem on₂_cases {α} (f : Str → Str → α) (a b) : ((¬ Fits a ∨ ¬ Fits b) ∧ on₂ f a b = none) ∨
    ∃ x y, bv x = a ∧ bv y = b ∧ on₂ f a b = some (f x y) := by
  rcases slice_cases a with ⟨h, e⟩ | ⟨-, x, e, hx⟩
  · exact .inl ⟨.inl h, by simp [on₂, e]⟩
  rcases slice_cases b with ⟨h, e'⟩ | ⟨-, y, e', hy⟩
  · exact .inl ⟨.inr h, by simp [on₂, e']⟩
  · exact .inr ⟨x, y, hx, hy, by simp [on₂, e, e']⟩

theorem Calls.validateOn_cases (c : Calls) (pk r) :
    ((¬ Fits pk ∨ ∃ x ∈ r, ¬ Fits x) ∧ c.validateOn pk r = none) ∨ ∃ x y, bv x = pk ∧
      Option.map bv y = r ∧ slice pk = some x ∧ c.validateOn pk r = some (c.validate x y) := by
  rcases slice_cases pk with ⟨h, e⟩ | ⟨-, x, e, hx⟩
  · exact .inl ⟨.inl h, by cases r <;> simp [Calls.validateOn, on₂, e]⟩
  rcases r with _ | r
  · exact .inr ⟨x, none, hx, rfl, e, by simp [Calls.validateOn, e]⟩
  rcases slice_cases r with ⟨h, e'⟩ | ⟨-, y, e', hy⟩
  · exact .inl ⟨.inr ⟨r, rfl, h⟩, by simp [Calls.validateOn, on₂, e']⟩
  · exact .inr ⟨x, some y, hx, congrArg some hy, e, by simp [Calls.validateOn, on₂, e, e']⟩

theorem val_leak {α} {p : Comp Bytes (RB Bytes Block) (ℕ × α)} {n a} (h : Val H p (n, a)) :
    (Prod.map noAttempt id <$> p).eval (R := RB Bytes Block) H = PMF.pure (noAttempt n, a) := by
  rw [Comp.eval_map, h, PMF.pure_map]; rfl

theorem plain_some_ok {α ε} {x : Option (Result (core.result.Result α ε))} {l a}
    (h : (l, some a) = plain x) : x = some (.ok (.Ok a)) := by
  rcases x with _ | x
  · cases h
  · simp only [plain, Option.elim, shown, value] at h
    have : ∀ y, x.match = .ok y → x = .ok y := fun y e => by
      revert e; refine x.cases (motive := fun x => x.match = .ok y → x = .ok y) ?_ ?_ ?_ <;> simp
    split at h <;> rename_i e <;> try cases h
    split at e <;> cases e
    exact congrArg some (this _ ‹_›)

/-- **The code refines the specification.** -/
noncomputable def Calls.Meets.refines {body spent} (m : c.Meets S H body spent)
    (r : Refuses S H body spent) : (c.scheme S).Refines (S.mapLeak noAttempt) H where
  sk := m.sk
  ck := m.ck
  st := m.st
  consts := ⟨rfl, rfl, rfl, rfl, rfl⟩
  derive a ha l := by
    by_cases hl : Fits l
    swap
    · obtain ⟨s, hs, v⟩ := r.derive a ha l
      exact ⟨s, hs, (congrArg (Comp.eval _) (if_neg hl)).trans v, v⟩
    obtain ⟨x, ex, rfl⟩ := slice_of_fits (r.master a ha)
    obtain ⟨y, ey, rfl⟩ := slice_of_fits hl
    obtain ⟨s, hs, e, v⟩ := m.derive x y ha
    exact ⟨s, hs, by simp [Calls.scheme, hl, on₂, ex, ey, e, plain, shown, value_ok], v⟩
  keyGen s hs := by
    obtain ⟨x, ex, rfl⟩ := slice_of_fits (r.seed s hs)
    obtain ⟨o, v, g⟩ := m.generate x hs
    refine coupled_of rfl (val_leak v) ?_
    rw [ex]; exact g.plain
  names := m.names
  blindEval a b t q h := by
    show PMF.pure (plain _) = _
    rcases on₂_cases (c.blindEval a) t q with ⟨n, e⟩ | ⟨x, y, rfl, rfl, e⟩ <;> rw [e]
    · exact (val_leak (r.blindEval b t q n)).symm
    · obtain ⟨o, v, g⟩ := m.blindEval a b x y h
      rw [g.plain_eq]; exact (val_leak v).symm
  evaluate a b t q h := by
    show PMF.pure (plain _) = _
    rcases on₂_cases (c.evaluate a) t q with ⟨n, e⟩ | ⟨x, y, rfl, rfl, e⟩ <;> rw [e]
    · exact (val_leak (r.evaluate b t q n)).symm
    · obtain ⟨o, v, g⟩ := m.evaluate a b x y h
      rw [g.plain_eq]; exact (val_leak v).symm
  verify a b t x y h := by
    show PMF.pure _ = _
    rcases slice_cases t with ⟨n, e⟩ | ⟨-, t', e, rfl⟩
    · rw [e]; exact (val_leak (r.verify b t x y (.inl n))).symm
    rcases slice_cases x with ⟨n, e'⟩ | ⟨-, x', e', rfl⟩
    · rw [e, e']; exact (val_leak (r.verify b _ x y (.inr (.inl n)))).symm
    rcases slice_cases y with ⟨n, e''⟩ | ⟨-, y', e'', rfl⟩
    · rw [e, e', e'']; exact (val_leak (r.verify b _ _ y (.inr (.inr n)))).symm
    obtain ⟨v, hv, ev⟩ := m.verify a b t' x' y' h
    rw [e, e', e'']; dsimp only; rw [ev, value_ok]; exact (val_leak hv).symm
  upkeep a b h := by
    obtain ⟨pk, v, e⟩ := m.upkeep a b h
    show PMF.pure _ = (Prod.map noAttempt id <$> S.upkeep b).eval (R := RB Bytes Block) H
    rw [Comp.eval_map, v, PMF.pure_map, e]; simp only [plain, Option.elim, shown, value_ok]; rfl
  validate pk q := by
    rcases c.validateOn_cases pk q with ⟨n, e⟩ | ⟨x, y, rfl, rfl, -, e⟩
    · refine coupled_of rfl (val_leak (r.validate pk q n)) ?_
      rw [e]; exact both_none
    · obtain ⟨o, v, g⟩ := m.validate x y
      refine coupled_of rfl (val_leak v) ?_
      rw [e]; exact g.plain
  shorten pk q l a ha := by
    have ha := plain_some_ok ((PMF.mem_support_pure_iff _ _).1 ha)
    obtain ⟨-, e⟩ | ⟨x, q', rfl, rfl, ex, e⟩ := c.validateOn_cases pk q
    · cases e.symm.trans ha
    replace e := Option.some.inj (e.symm.trans ha)
    obtain ⟨o, v, g⟩ := m.shorten x q' a e
    show PMF.pure (plain ((slice _).map _)).2 = _
    rw [ex, Option.map_some, g.plain_eq]; exact v.symm
  stored sh q := by
    rcases on₂_cases c.stored sh q with ⟨n, e⟩ | ⟨x, y, rfl, rfl, e⟩
    · refine coupled_of rfl (val_leak (r.stored sh q n)) ?_
      rw [e]; exact both_none
    · obtain ⟨o, v, g⟩ := m.stored x y
      refine coupled_of rfl (val_leak v) ?_
      rw [e]; exact g.plain
  cref := m.cref
  blind a b t xs h := by
    have e1 : ((c.scheme S).blind a t xs).eval (R := RB Bytes Block) H =
        S.seed.map (c.blindOn a t xs) := (Comp.eval_map ..).trans (by rw [Comp.eval_coin]; rfl)
    have e2 : ((S.mapLeak noAttempt).blind b t xs).eval (R := RB Bytes Block) H =
        S.seed.map (Prod.map noAttempt id ∘ body b t xs) :=
      (Comp.eval_map ..).trans (by rw [r.blind, PMF.map_comp])
    refine e1 ▸ e2 ▸ coupled_map _ fun rnd hr => ?_
    unfold Calls.blindOn
    obtain ⟨z, ez, rfl⟩ := slice_of_fits (r.seed rnd hr)
    have no : ∀ h', Both (fun (x : Bytes × c.St) (y : Bytes × S.St) =>
        x.1 = y.1 ∧ m.st x.2 y.2) (some true, none)
        ((Prod.map noAttempt id ∘ body b t xs) (bv z)) := fun h' => by
      rw [Function.comp_apply, r.blindLong b t xs _ h']; exact ⟨rfl, .none⟩
    rcases slice_cases t with ⟨n, e⟩ | ⟨-, t', e, rfl⟩
    · rw [e]; exact no (.inl n)
    rcases vecs_cases xs with ⟨e', n⟩ | ⟨v, e', rfl⟩
    · rw [e, e']; exact no (.inr n)
    rw [e, e', ez]
    obtain ⟨g, k⟩ := m.blind a b t' v z h hr
    rcases g with ⟨er, e1, e2⟩ | ⟨x, y, e1, e2, hxy⟩
    · simp only [e1, Result.ok.injEq, core.result.Result.Err.injEq, exists_eq_left'] at k
      refine ⟨?_, by simp only [e1, shown, value_ok, Function.comp_apply, Prod.map_snd, id, e2]; exact .none⟩
      simp only [e1, shown, value_ok, Function.comp_apply, Prod.map_fst, noAttempt]
      congr 1; rw [Bool.eq_iff_iff, ← k]; simp
    · simp only [e1, Result.ok.injEq, reduceCtorEq, false_and, exists_false, iff_false] at k
      refine ⟨?_, by simp only [e1, shown, value_ok, Function.comp_apply, Prod.map_snd, id, e2]; exact .some hxy⟩
      simp [e1, shown, value_ok, noAttempt, k]
  finalize a b q h := by
    show Coupled _ (PMF.pure _) ((Prod.map (Prod.map noAttempt id) id <$> S.finalize b q).eval _)
    rcases slice_cases q with ⟨n, e⟩ | ⟨-, y, e, rfl⟩ <;> rw [e, Comp.eval_map]
    · rw [r.finalize b q n, PMF.pure_map]; exact coupled_pure ⟨rfl, m.spend a b h⟩
    · obtain ⟨o, x, a', v, ex, g, hs⟩ := m.finalize a b y h
      rw [v, PMF.pure_map]; dsimp only; rw [ex, value_ok]
      exact coupled_pure ⟨g.plain_eq, hs⟩
  fn _ _ _ _ := rfl

end Sylvanite.Impl.Code
