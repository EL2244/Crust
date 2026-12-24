import Proof.Top.Trunk
import Proof.Top.Twin
/-!
# The checker for trees, with leakage

It does what `walk` does, and requires that what each test, comparison and call leaks is public: equal in two runs whose
inputs have the same leakage. `D` lists pieces of atoms that are known to be public; a piece of length 0 stands for its whole atom.
-/
namespace PQ.Top
open NistP.Edge Isa.Sym

structure Open (N : Type) where
  sig : List Nat → Sig
  str : St N → List Seg → Str → Bool
  cond : St N → List Seg → Cond N → Bool
  shows : List Nat → List Arg → St N → List Seg → Bool
  /-- The pieces that are public in each iteration of a loop. -/
  enter : St N → List Seg → List Str → List Seg

variable {N L : Type} [DecidableEq N]

def Open.view (Q : Open N) (S : St N) (D : List Seg) (E : Names) : In × Bool → Bool
  | (.part l _ _, true) => (E.solid l).any (Q.str S D)
  | (.part _ (some ix) _, false) => (E.solid [.seg ix.s]).any (Q.str S D)
  | _ => true

def Open.args (Q : Open N) (S : St N) (D : List Seg) : List Arg → List Bool → Bool
  | .part l :: r, true :: f => l.solid && Q.str S D l && Q.args S D r f
  | _ :: _, true :: _ => false
  | _ :: r, false :: f => Q.args S D r f
  | _, _ => true

def quiet (R : Rules N L) (Q : Open N) : Tree → St N → Names → List Seg → Option (St N × List (Leaf N))
  | .leaf c vals, S, E, _ => (all E.str vals).map fun v => (S, [⟨c, S, v⟩])
  | .call tag ins rest, S, E, D =>
    (all E.arg ins).bind fun a =>
      if (ins.zip (Q.sig tag).inWord).all (Q.view S D E) && Q.args S D a (Q.sig tag).inPublic && Q.shows tag a S D then
        (R.call tag a S).bind fun x => quiet R Q rest x.1 (E.push x.2) D else none
  | .bin o t a b rest, S, E, D =>
    (E.solid a).bind fun a => (E.solid b).bind fun b =>
      match a, b with
      | [.const u 8], [.const v 8] =>
        (o.eval t (u % 2 ^ 64) (v % 2 ^ 64)).bind fun r => quiet R Q rest S (E.push [[.const r 8]]) D
      | a, b =>
        if !compares o || (Q.str S D a && Q.str S D b) || (binWord S o t a b).any (fun z => z.2 && Q.cond S D z.1) then
          let x := S.intern ⟨.bin o t a b, binWord S o t a b⟩; quiet R Q rest x.2 (E.push [atom x.1 8]) D else none
  | .cast s t a rest, S, E, D =>
    (E.solid a).bind fun a => let x := S.intern ⟨.cast s t a, castWord S s t a⟩; quiet R Q rest x.2 (E.push [atom x.1 8]) D
  | .test c yes no, S, E, D =>
    (E.solid c).bind fun c =>
      match (S.zero c).1.value S.known with
      | some true => quiet R Q no S E D
      | some false => quiet R Q yes S E D
      | none => if Q.str S D c || Q.cond S D (S.zero c).1 then
          (quiet R Q yes { S with known := assume (S.zero c).1 false S.known } E D).bind fun a =>
            (quiet R Q no { S with known := assume (S.zero c).1 true S.known } E D).map fun b => (S, a.2 ++ b.2) else none
  | .upTo ix bound rest, S, E, D => (E.solid [.seg ix]).bind fun x => if R.upTo S x bound then quiet R Q rest S E D else none
  | .sub t rest, S, E, D => (quiet R Q t S E D).bind fun y => (R.join y.1 y.2).bind fun x => quiet R Q rest x.1 (E.push x.2) D
  | .most code t rest, S, E, D => (quiet R Q t S E D).bind fun y => (R.join y.1 (y.2.filter (·.code == code))).bind fun x =>
      (quiet R Q rest x.1 (E.push x.2) D).map fun z => (y.1, z.2 ++ y.2.filter (·.code != code))
  | .loop code init body, S, E, D =>
    (all E.str init).bind fun v => (R.enter S v).bind fun x => (quiet R Q body x.1 (E.push x.2.1) (Q.enter S D v)).bind fun y =>
      if y.2.all fun l => l.code != code || R.again x.2.2 l.st l.vals then some (S, y.2.filter (·.code != code)) else none
  | .stuck _, _, _, _ => none

theorem quiet_walk {R : Rules N L} {Q : Open N} (T : Tree) : ∀ {S E D ls}, quiet R Q T S E D = some ls → walk R T S E = some ls := by
  induction T with
  | leaf => exact id
  | call _ _ _ ih =>
    intro S E D ls e
    simp only [quiet, walk, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at e ⊢
    obtain ⟨a, e1, -, x, e2, e⟩ := e; exact ⟨a, e1, x, e2, ih e⟩
  | bin _ _ _ _ _ ih =>
    intro S E D ls e
    simp only [quiet, walk, Option.bind_eq_some_iff] at e ⊢
    obtain ⟨a, e1, b, e2, e⟩ := e
    refine ⟨a, e1, b, e2, ?_⟩
    split at e
    · obtain ⟨r, e3, e⟩ := Option.bind_eq_some_iff.1 e; exact Option.bind_eq_some_iff.2 ⟨r, e3, ih e⟩
    · split
      · rename_i h; exact (h _ _ rfl rfl).elim
      · exact ih (Option.ite_none_right_eq_some.1 e).2
  | cast _ _ _ _ ih =>
    intro S E D ls e
    simp only [quiet, walk, Option.bind_eq_some_iff] at e ⊢
    obtain ⟨a, e1, e⟩ := e; exact ⟨a, e1, ih e⟩
  | test _ _ _ i1 i2 =>
    intro S E D ls e
    simp only [quiet, walk, Option.bind_eq_some_iff] at e ⊢
    obtain ⟨c, e1, e⟩ := e
    refine ⟨c, e1, ?_⟩
    split at e <;> rename_i h <;> simp only [h]
    · exact i2 e
    · exact i1 e
    · obtain ⟨a, e2, e⟩ := Option.bind_eq_some_iff.1 (Option.ite_none_right_eq_some.1 e).2
      obtain ⟨b, e3, rfl⟩ := Option.map_eq_some_iff.1 e
      simp [i1 e2, i2 e3]
  | upTo _ _ _ ih =>
    intro S E D ls e
    simp only [quiet, walk, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at e ⊢
    obtain ⟨a, e1, u, e⟩ := e; exact ⟨a, e1, u, ih e⟩
  | sub _ _ i1 i2 =>
    intro S E D ls e
    simp only [quiet, walk, Option.bind_eq_some_iff] at e ⊢
    obtain ⟨a, e1, x, e2, e⟩ := e; exact ⟨a, i1 e1, x, e2, i2 e⟩
  | most _ _ _ i1 i2 =>
    intro S E D ls e
    simp only [quiet, walk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e ⊢
    obtain ⟨a, e1, x, e2, y, e, h⟩ := e; exact ⟨a, i1 e1, x, e2, y, i2 e, h⟩
  | loop _ _ _ ih =>
    intro S E D ls e
    simp only [quiet, walk, Option.bind_eq_some_iff] at e ⊢
    obtain ⟨a, e1, x, e2, y, e, h⟩ := e; exact ⟨a, e1, x, e2, y, ih e, h⟩
  | stuck => exact fun e => nomatch e

/-- Two valuations of the atoms: both are valid, they agree on the pieces `D`, and `A` relates them. -/
structure Both (Y Y' : Sem N) (A : List Bytes → List Bytes → Prop) (S : St N) (D : List Seg) (τ υ : List Bytes) : Prop where
  one : Inv Y τ S
  two : Inv Y' υ S
  same : ∀ s ∈ D, s.a < τ.length ∧ Str.bytes τ [.seg s] = Str.bytes υ [.seg s] ∧ (s.n = 0 → τ.getD s.a [] = υ.getD s.a [])
  look : A τ υ

structure Open.Ok (Q : Open N) (R : Rules N L) (Y Y' : Sem N) (M M' : List Nat → Meaning) (A : List Bytes → List Bytes → Prop) : Prop where
  grows : ∀ {τ υ ρ π}, A τ υ → A (τ ++ ρ) (υ ++ π)
  sig : ∀ {tag a S x}, R.call tag a S = some x → (M tag).sig.params = (Q.sig tag).params ∧ (M' tag).sig.params = (Q.sig tag).params
  str : ∀ {S D x τ υ}, Q.str S D x = true → Both Y Y' A S D τ υ → x.below τ.length = true → x.bytes τ = x.bytes υ
  cond : ∀ {S D c τ υ}, Q.cond S D c = true → Both Y Y' A S D τ υ → c.under Y.below τ.length = true → (c.Holds Y τ ↔ c.Holds Y' υ)
  shows : ∀ {tag a S D τ υ i j}, Q.shows tag a S D = true → Both Y Y' A S D τ υ → Args τ a i → Args υ a j → (M tag).shows i = (M' tag).shows j
  loop : ∀ {S D init S' φ l τ υ v w}, R.enter S init = some (S', φ, l) → Both Y Y' A S D τ υ → Mts τ init v → Mts υ init w →
    ∃ J : List Bytes → List Bytes → Prop, J v w ∧ ∀ v w, J v w → ∃ ρ π, Both Y Y' A S' (Q.enter S D init) (τ ++ ρ) (υ ++ π) ∧
      Mts (τ ++ ρ) φ v ∧ Mts (υ ++ π) φ w ∧ ∀ S'' u ρ' π' v' w', R.again l S'' u = true → Inv Y (τ ++ ρ ++ ρ') S'' →
        Inv Y' (υ ++ π ++ π') S'' → Mts (τ ++ ρ ++ ρ') u v' → Mts (υ ++ π ++ π') u w' → J v' w'

def Ends2 (Y Y' : Sem N) (τ υ : List Bytes) (ls : List (Leaf N)) (c : Nat) (v w : List Bytes) : Prop :=
  ∃ l ∈ ls, ∃ ρ π, l.code = c ∧ Inv Y (τ ++ ρ) l.st ∧ Inv Y' (υ ++ π) l.st ∧ Mts (τ ++ ρ) l.vals v ∧ Mts (υ ++ π) l.vals w

theorem Twin.mono {M M' T} : ∀ {σ τ} {Φ Ψ : Nat → List Bytes → List Bytes → Prop}, Twin M M' T σ τ Φ → (∀ c v w, Φ c v w → Ψ c v w) →
    Twin M M' T σ τ Ψ := by
  induction T with
  | leaf => exact fun h k => k _ _ _ h
  | call _ _ _ ih => exact fun h k i j a b => ⟨(h i j a b).1, fun o u x y z w => ih ((h i j a b).2 o u x y z w) k⟩
  | bin _ _ _ _ _ ih => exact fun h k r u a b c d => ⟨(h r u a b c d).1, ih (h r u a b c d).2 k⟩
  | cast _ _ _ _ ih => exact fun h k => ih h k
  | test _ _ _ i1 i2 =>
    intro _ _ _ _ h k; simp only [Twin] at h ⊢
    refine ⟨h.1, ?_⟩
    have h := h.2
    split <;> rename_i c <;> simp only [c, ite_true, ite_false] at h
    · exact i2 h k
    · exact i1 h k
  | upTo _ _ _ ih => exact fun h k a b => ih (h a b) k
  | sub _ _ i1 i2 => exact fun h k => i1 h fun _ _ _ x => i2 x k
  | most _ _ _ i1 i2 =>
    refine fun h k => i1 h fun c v w x => ?_
    split <;> rename_i e <;> simp only [e, ite_true, ite_false] at x
    · exact i2 x k
    · exact k _ _ _ x
  | loop _ _ _ i1 =>
    refine fun ⟨J, j, h⟩ k => ⟨J, j, fun φ ψ hj => i1 (h φ ψ hj) fun c v w x => ?_⟩
    split <;> rename_i e <;> simp only [e, ite_true, ite_false] at x
    · exact x
    · exact k _ _ _ x
  | stuck => exact fun h _ => h

variable {Y Y' : Sem N} {A : List Bytes → List Bytes → Prop} {Q : Open N} {R : Rules N L} {M M' : List Nat → Meaning}
  {S S' : St N} {D : List Seg} {τ υ ρ π σ κ : List Bytes}

omit [DecidableEq N] in
theorem Both.len (h : Both Y Y' A S D τ υ) : τ.length = υ.length := h.one.n.symm.trans h.two.n

theorem Both.grow (ok : Q.Ok R Y Y' M M' A) (h : Both Y Y' A S D τ υ) (a : Inv Y (τ ++ ρ) S') (b : Inv Y' (υ ++ π) S') :
    Both Y Y' A S' D (τ ++ ρ) (υ ++ π) :=
  ⟨a, b, fun s hs => ⟨by have := (h.same s hs).1; simp; omega, by
    have lt := (h.same s hs).1
    rw [Str.bytes_mono (by simpa [Str.below] using lt), Str.bytes_mono (by simpa [Str.below, ← h.len] using lt), (h.same s hs).2.1],
    fun z => by rw [getD_old (h.same s hs).1, getD_old (h.len ▸ (h.same s hs).1), (h.same s hs).2.2 z]⟩, ok.grows h.look⟩

omit [DecidableEq N] in
theorem Ends2.later {ls c v w} (h : Ends2 Y Y' (τ ++ ρ) (υ ++ π) ls c v w) : Ends2 Y Y' τ υ ls c v w :=
  let ⟨l, m, ρ', π', a⟩ := h; ⟨l, m, ρ ++ ρ', π ++ π', by rwa [← List.append_assoc, ← List.append_assoc]⟩

omit [DecidableEq N] in
theorem Ends2.sub {ls ls' c v w} (h : Ends2 Y Y' τ υ ls c v w) (k : ∀ l ∈ ls, l ∈ ls') : Ends2 Y Y' τ υ ls' c v w :=
  let ⟨l, m, a⟩ := h; ⟨l, k l m, a⟩

def Past2 (Y Y' : Sem N) (A : List Bytes → List Bytes → Prop) (D : List Seg) (τ υ : List Bytes) (y : St N × List (Leaf N)) (c : Nat)
    (v w : List Bytes) : Prop := ∃ ρ π, Both Y Y' A y.1 D (τ ++ ρ) (υ ++ π) ∧ Ends2 Y Y' (τ ++ ρ) (υ ++ π) y.2 c v w

omit [DecidableEq N] in
theorem Past2.later {y c v w} (h : Past2 Y Y' A D (τ ++ ρ) (υ ++ π) y c v w) : Past2 Y Y' A D τ υ y c v w :=
  let ⟨ρ', π', a⟩ := h; ⟨ρ ++ ρ', π ++ π', by rwa [← List.append_assoc, ← List.append_assoc]⟩
omit [DecidableEq N] in
theorem Past2.ends {y c v w} (h : Past2 Y Y' A D τ υ y c v w) : Ends2 Y Y' τ υ y.2 c v w := let ⟨_, _, a⟩ := h; a.2.later
omit [DecidableEq N] in
theorem Past2.here {ls c v w} (h : Both Y Y' A S D τ υ) (e : Ends2 Y Y' τ υ ls c v w) : Past2 Y Y' A D τ υ (S, ls) c v w :=
  ⟨[], [], by simpa using h, by simpa using e⟩

theorem solid_same (ok : Q.Ok R Y Y' M M' A) (h : Both Y Y' A S D τ υ) {E} (r : Named τ σ E) (r' : Named υ κ E) {l : Str}
    (e : (E.solid l).any (Q.str S D) = true) : l.nat σ = l.nat κ := by
  obtain ⟨x, e1, e2⟩ := (Option.any_eq_true ..).1 e
  rw [(r.solid e1).2, (r'.solid e1).2, Str.nat, Str.nat, ok.str e2 h (r.solid e1).1]

omit [DecidableEq N] in
theorem args_same (ok : Q.Ok R Y Y' M M' A) (h : Both Y Y' A S D τ υ) : ∀ {a f i j}, Q.args S D a f = true → Args τ a i → Args υ a j →
    ((i.zip f).filter (·.2)).map (·.1) = ((j.zip f).filter (·.2)).map (·.1)
  | [], _, [], [], _, _, _ => rfl
  | _ :: _, [], _ :: _, _ :: _, _, _, _ => rfl
  | x :: _, false :: _, _ :: _, _ :: _, e, a, b => by
    have := args_same ok h (by cases x <;> exact e) a.2 b.2
    simpa using this
  | .part l :: _, true :: _, _ :: _, _ :: _, e, a, b => by
    simp only [Open.args, Bool.and_eq_true] at e
    have := args_same ok h e.2 a.2 b.2
    simp only [List.zip_cons_cons, List.filter_cons, ite_true, List.map_cons, this]
    rw [Mt.eq a.1 e.1.1, Mt.eq b.1 e.1.1, ok.str e.1.2 h a.1.below]
  | .whole _ :: _, true :: _, _ :: _, _ :: _, e, _, _ | .at .. :: _, true :: _, _ :: _, _ :: _, e, _, _ => nomatch e

theorem quiet_sound (okR : R.Ok Y M) (okR' : R.Ok Y' M') (ok : Q.Ok R Y Y' M M' A) (T : Tree) : ∀ {S E D ls τ υ σ κ}, quiet R Q T S E D = some ls →
    Both Y Y' A S D τ υ → Named τ σ E → Named υ κ E → Twin M M' T σ κ (Past2 Y Y' A D τ υ ls) := by
  induction T with
  | leaf c vals =>
    intro S E D ls τ υ σ κ e h r r'
    obtain ⟨v, e0, rfl⟩ := Option.map_eq_some_iff.1 e
    exact .here h ⟨_, List.mem_singleton.2 rfl, [], [], rfl, by simpa using h.one, by simpa using h.two, by simpa using r.strs' e0,
      by simpa using r'.strs' e0⟩
  | call tag ins rest ih =>
    intro S E D ls τ υ σ κ e h r r' i j hi hj
    obtain ⟨a, e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨c, e⟩ := Option.ite_none_right_eq_some.1 e
    obtain ⟨x, e2, e⟩ := Option.bind_eq_some_iff.1 e
    simp only [Bool.and_eq_true, List.all_eq_true] at c
    have sg := ok.sig e2
    refine ⟨?_, fun o u p1 s1 p2 s2 => ?_⟩
    · simp only [seenAt, Meaning.seen, Sig.inPublic, Sig.inWord, sg.1, sg.2, Prod.mk.injEq]
      refine ⟨by rw [ok.shows c.2 h (r.args e1 hi) (r'.args e1 hj)]; exact congrArg (· ++ _) (args_same ok h c.1.2 (r.args e1 hi) (r'.args e1 hj)),
        List.map_congr_left fun y hy => ?_⟩
      have := c.1.1 y hy
      rcases y with ⟨⟨l, _ | ix, n⟩ | _, _ | _⟩
      · rfl
      · exact solid_same ok h r r' this
      · exact congrArg (ix.scale * ·) (solid_same ok h r r' this)
      · exact solid_same ok h r r' this
      · rfl
      · rfl
    · obtain ⟨ρ, h1, m1⟩ := (okR.call e2 h.one (r.args e1 hi)).2 o p1 s1
      obtain ⟨π, h2, m2⟩ := (okR'.call e2 h.two (r'.args e1 hj)).2 u p2 s2
      exact (ih e (h.grow ok h1 h2) ((r.mono ρ).push m1) ((r'.mono π).push m2)).mono fun _ _ _ => Past2.later
  | bin o t a b rest ih =>
    intro S E D ls τ υ σ κ e h r r' w u hw lt hu lu
    obtain ⟨a', e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨b', e2, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨ba, ea⟩ := r.solid e1
    obtain ⟨bb, eb⟩ := r.solid e2
    obtain ⟨ba', ea'⟩ := r'.solid e1
    obtain ⟨bb', eb'⟩ := r'.solid e2
    rw [ea, eb] at hw
    rw [ea', eb'] at hu
    split at e
    · obtain ⟨w', e3, e⟩ := Option.bind_eq_some_iff.1 e
      rw [nat_const, nat_const, show 256 ^ 8 = 2 ^ 64 from rfl, e3] at hw hu
      cases hw; cases hu
      exact ⟨fun _ => rfl, ih e h (r.push (l := [_]) (v := [_]) ⟨Mt.const _ 8, trivial⟩) (r'.push (l := [_]) (v := [_]) ⟨Mt.const _ 8, trivial⟩)⟩
    · obtain ⟨c, e⟩ := Option.ite_none_right_eq_some.1 e
      have step {Y : Sem N} {τ w} (h : Inv Y τ S) (ba : a'.below τ.length = true) (bb : b'.below τ.length = true)
          (hw : o.eval t (a'.nat τ) (b'.nat τ) = some w) (lt : w < 2 ^ 64) :=
        h.internMt (e := ⟨.bin o t a' b', binWord S o t a' b'⟩) (x := word w) (k := 8)
          ⟨by simp [Node.below, ba, bb], ⟨w, hw, rfl⟩, fun z hz => ⟨by simp [word], by rw [little_of_word lt]; exact h.binWord ba bb hw hz⟩⟩
          (fun y ⟨w', a, b⟩ => by rw [hw] at a; cases a; exact b) (by simp [word])
      obtain ⟨ρ, h1, m1⟩ := step h.one ba bb hw lt
      obtain ⟨π, h2, m2⟩ := step h.two ba' bb' hu lu
      refine ⟨fun cmp => ?_, (ih e (h.grow ok h1 h2) ((r.mono ρ).push (l := [_]) (v := [_]) ⟨m1, trivial⟩)
        ((r'.mono π).push (l := [_]) (v := [_]) ⟨m2, trivial⟩)).mono fun _ _ _ => Past2.later⟩
      simp only [cmp, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, Option.any_eq_true] at c
      rcases c with c | ⟨z, hz, bit, c⟩
      · rw [Str.nat, Str.nat, ok.str c.1 h ba, ok.str c.2 h bb] at hw
        exact Option.some.inj (hw.symm.trans hu)
      · have z1 := h.one.binWord ba bb hw hz
        have z2 := h.two.binWord ba' bb' hu hz
        have := (z1.2.1.trans (ok.cond c h z1.1)).trans z2.2.1.symm
        have := z1.2.2 bit; have := z2.2.2 bit; omega
  | cast s t a rest ih =>
    intro S E D ls τ υ σ κ e h r r'
    obtain ⟨a', e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨ba, ea⟩ := r.solid e1
    obtain ⟨ba', ea'⟩ := r'.solid e1
    have step {Y : Sem N} {τ} (h : Inv Y τ S) (ba : a'.below τ.length = true) := h.internMt (e := ⟨.cast s t a', castWord S s t a'⟩) (k := 8)
      ⟨ba, rfl, fun z hz => ⟨by simp [word], h.castWord ba hz⟩⟩ (fun y a => a) (by simp [word])
    obtain ⟨ρ, h1, m1⟩ := step h.one ba
    obtain ⟨π, h2, m2⟩ := step h.two ba'
    rw [Twin, ea, ea']
    exact (ih e (h.grow ok h1 h2) ((r.mono ρ).push (l := [_]) (v := [_]) ⟨m1, trivial⟩)
      ((r'.mono π).push (l := [_]) (v := [_]) ⟨m2, trivial⟩)).mono fun _ _ _ => Past2.later
  | test c yes no i1 i2 =>
    intro S E D ls τ υ σ κ e h r r'
    obtain ⟨c', e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨bc, ec⟩ := r.solid e1
    obtain ⟨bc', ec'⟩ := r'.solid e1
    have z := h.one.zero bc
    have z' := h.two.zero bc'
    rw [Twin, ec, ec']
    split at e
    · have a := z.2.1.2 ((h.one.known.value ‹_›).2 rfl)
      rw [ite_eq_left a]; exact ⟨iff_of_true a (z'.2.1.2 ((h.two.known.value ‹_›).2 rfl)), i2 e h r r'⟩
    · have a : ¬ c'.nat τ = 0 := fun c => Bool.noConfusion ((h.one.known.value ‹_›).1 (z.2.1.1 c))
      rw [ite_eq_right a]
      exact ⟨iff_of_false a fun c => Bool.noConfusion ((h.two.known.value ‹_›).1 (z'.2.1.1 c)), i1 e h r r'⟩
    · obtain ⟨c, e⟩ := Option.ite_none_right_eq_some.1 e
      obtain ⟨a, e2, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨b, e3, rfl⟩ := Option.map_eq_some_iff.1 e
      have same : c'.nat τ = 0 ↔ c'.nat υ = 0 := by
        rcases Bool.or_eq_true .. ▸ c with c | c
        · rw [Str.nat, Str.nat, ok.str c h bc]
        · exact (z.2.1.trans (ok.cond c h z.1)).trans z'.2.1.symm
      refine ⟨same, ?_⟩
      split <;> rename_i q
      · exact (i2 e3 ⟨⟨h.one.n, h.one.tab, h.one.known.assume z.1 (by simpa using z.2.1.1 q)⟩,
          ⟨h.two.n, h.two.tab, h.two.known.assume z'.1 (by simpa using z'.2.1.1 (same.1 q))⟩, h.same, h.look⟩ r r').mono
          fun _ _ _ k => .here h (k.ends.sub fun _ => List.mem_append_right _)
      · exact (i1 e2 ⟨⟨h.one.n, h.one.tab, h.one.known.assume z.1 (by simpa using mt z.2.1.2 q)⟩,
          ⟨h.two.n, h.two.tab, h.two.known.assume z'.1 (by simpa using mt z'.2.1.2 (mt same.2 q))⟩, h.same, h.look⟩ r r').mono
          fun _ _ _ k => .here h (k.ends.sub fun _ => List.mem_append_left _)
  | upTo ix bound rest ih =>
    intro S E D ls τ υ σ κ e h r r' _ _
    obtain ⟨x, e1, e⟩ := Option.bind_eq_some_iff.1 e
    exact ih (Option.ite_none_right_eq_some.1 e).2 h r r'
  | sub t rest i1 i2 =>
    intro S E D ls τ υ σ κ e h r r'
    obtain ⟨l, e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨x, e2, e⟩ := Option.bind_eq_some_iff.1 e
    refine (i1 e1 h r r').mono fun c v w ⟨ρ0, π0, h0, f, hf, ρ, π, ec, a, b, m1, m2⟩ => ?_
    obtain ⟨ρ, h1, m1⟩ := okR.join e2 h0.one ⟨f, hf, ρ, ec, a, m1⟩
    obtain ⟨π, h2, m2⟩ := okR'.join e2 h0.two ⟨f, hf, π, ec, b, m2⟩
    exact (i2 e (h0.grow ok h1 h2) (((r.mono ρ0).mono ρ).push m1) (((r'.mono π0).mono π).push m2)).mono fun _ _ _ a => a.later.later
  | most code t rest i1 i2 =>
    intro S E D ls τ υ σ κ e h r r'
    obtain ⟨l, e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨x, e2, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨y, e3, rfl⟩ := Option.map_eq_some_iff.1 e
    refine (i1 e1 h r r').mono fun c v w ⟨ρ0, π0, h0, f, hf, ρ, π, ec, a, b, m1, m2⟩ => ?_
    split
    · obtain ⟨ρ, h1, m1⟩ := okR.join e2 h0.one ⟨f, List.mem_filter.2 ⟨hf, by simp [*]⟩, ρ, ec, a, m1⟩
      obtain ⟨π, h2, m2⟩ := okR'.join e2 h0.two ⟨f, List.mem_filter.2 ⟨hf, by simp [*]⟩, π, ec, b, m2⟩
      exact (i2 e3 (h0.grow ok h1 h2) (((r.mono ρ0).mono ρ).push m1) (((r'.mono π0).mono π).push m2)).mono fun _ _ _ k =>
        ⟨ρ0, π0, h0, k.ends.later.sub fun _ => List.mem_append_left _⟩
    · exact ⟨ρ0, π0, h0, f, List.mem_append_right _ (List.mem_filter.2 ⟨hf, by simp [*]⟩), ρ, π, ec, a, b, m1, m2⟩
  | loop code init body ih =>
    intro S E D ls τ υ σ κ e h r r'
    obtain ⟨v, e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨x, e2, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨l, e3, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨c, e⟩ := Option.ite_none_right_eq_some.1 e
    cases e
    obtain ⟨J, j0, hJ⟩ := ok.loop e2 h (r.strs' e1) (r'.strs' e1)
    refine ⟨J, j0, fun φ ψ j => ?_⟩
    obtain ⟨ρ, π, b, m1, m2, k⟩ := hJ φ ψ j
    refine (ih e3 b ((r.mono ρ).push m1) ((r'.mono π).push m2)).mono fun c' v w p => ?_
    obtain ⟨f, hf, ρ', π', ec, a1, a2, n1, n2⟩ := p.ends
    split
    · exact k _ _ _ _ _ _ (by simpa [*] using List.all_eq_true.1 c f hf) a1 a2 n1 n2
    · exact .here h (Ends2.later ⟨f, List.mem_filter.2 ⟨hf, by simp [*]⟩, ρ', π', ec, a1, a2, n1, n2⟩)
  | stuck => exact fun e => nomatch e

end PQ.Top
