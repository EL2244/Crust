import Proof.Top.Quiet
/-! # The checker in stages: a long tree is checked in several kernel evaluations -/
namespace PQ.Top
open NistP.Edge Isa.Sym

variable {N L : Type} [DecidableEq N]

/-- What is left to check; K holds the enclosing loops. -/
structure Stage (N L : Type) where
  t : Tree
  S : St N
  E : Names
  D : List Seg
  K : List (Nat × L)

def closes (R : Rules N L) (fin : Leaf N → Bool) : List (Nat × L) → Leaf N → Bool
  | [], l => fin l
  | x :: K, l => if l.code = x.1 then R.again x.2 l.st l.vals else closes R fin K l

def Stage.Holds (R : Rules N L) (Q : Open N) (fin : Leaf N → Bool) (c : Stage N L) : Prop :=
  ∃ y, quiet R Q c.t c.S c.E c.D = some y ∧ ∀ l ∈ y.2, closes R fin c.K l = true

/-- Goes through n joins at `most` nodes, and stops after the next. -/
def stage (R : Rules N L) (Q : Open N) (fin : Leaf N → Bool) : Tree → St N → Names → List Seg → List (Nat × L) → Nat → Option (Option (Stage N L))
  | .leaf c vals, S, E, _, K, _ => (all E.str vals).bind fun v => if closes R fin K ⟨c, S, v⟩ then some none else none
  | .call tag ins rest, S, E, D, K, n =>
    (all E.arg ins).bind fun a =>
      if (ins.zip (Q.sig tag).inWord).all (Q.view S D E) && Q.args S D a (Q.sig tag).inPublic && Q.shows tag a S D then
        (R.call tag a S).bind fun x => stage R Q fin rest x.1 (E.push x.2) D K n else none
  | .bin o t a b rest, S, E, D, K, n =>
    (E.solid a).bind fun a => (E.solid b).bind fun b =>
      match a, b with
      | [.const u 8], [.const v 8] =>
        (o.eval t (u % 2 ^ 64) (v % 2 ^ 64)).bind fun r => stage R Q fin rest S (E.push [[.const r 8]]) D K n
      | a, b =>
        if !compares o || (Q.str S D a && Q.str S D b) || (binWord S o t a b).any (fun z => z.2 && Q.cond S D z.1) then
          let x := S.intern ⟨.bin o t a b, binWord S o t a b⟩; stage R Q fin rest x.2 (E.push [atom x.1 8]) D K n else none
  | .cast s t a rest, S, E, D, K, n =>
    (E.solid a).bind fun a => let x := S.intern ⟨.cast s t a, castWord S s t a⟩; stage R Q fin rest x.2 (E.push [atom x.1 8]) D K n
  | .test c yes no, S, E, D, K, n =>
    (E.solid c).bind fun c =>
      match (S.zero c).1.value S.known with
      | some true => stage R Q fin no S E D K n
      | some false => stage R Q fin yes S E D K n
      | none => if Q.str S D c || Q.cond S D (S.zero c).1 then
          (stage R Q fin no { S with known := assume (S.zero c).1 true S.known } E D K n).bind fun b =>
            (stage R Q fin yes { S with known := assume (S.zero c).1 false S.known } E D K n).bind fun a =>
              match a, b with
              | a, none => some a
              | none, b => some b
              | _, _ => none
        else none
  | .upTo ix bound rest, S, E, D, K, n => (E.solid [.seg ix]).bind fun x => if R.upTo S x bound then stage R Q fin rest S E D K n else none
  | .sub t rest, S, E, D, K, n => (quiet R Q t S E D).bind fun y => (R.join y.1 y.2).bind fun x => stage R Q fin rest x.1 (E.push x.2) D K n
  | .most code t rest, S, E, D, K, n => (quiet R Q t S E D).bind fun y => (R.join y.1 (y.2.filter (·.code == code))).bind fun x =>
      if (y.2.filter (·.code != code)).all (closes R fin K) then
        match n with
        | 0 => some (some ⟨rest, x.1, E.push x.2, D, K⟩)
        | n + 1 => stage R Q fin rest x.1 (E.push x.2) D K n
      else none
  | .loop code init body, S, E, D, K, n =>
    (all E.str init).bind fun v => (R.enter S v).bind fun x => stage R Q fin body x.1 (E.push x.2.1) (Q.enter S D v) ((code, x.2.2) :: K) n
  | .stuck _, _, _, _, _, _ => none

variable {R : Rules N L} {Q : Open N} {fin : Leaf N → Bool}

theorem stage_ok (t : Tree) : ∀ {S E D K n r}, stage R Q fin t S E D K n = some r → (∀ c, r = some c → c.Holds R Q fin) →
    Stage.Holds R Q fin ⟨t, S, E, D, K⟩ := by
  induction t with
  | leaf =>
    intro S E D K n r e _
    simp only [stage, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at e
    obtain ⟨v, e1, e2, -⟩ := e
    exact ⟨(S, [⟨_, S, v⟩]), by simp only [quiet, e1, Option.map_some], fun l hl => List.mem_singleton.1 hl ▸ e2⟩
  | call _ _ _ ih =>
    intro S E D K n r e h
    simp only [stage, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at e
    obtain ⟨a, e1, o, x, e2, e⟩ := e
    obtain ⟨y, q, k⟩ := ih e h
    exact ⟨y, by simp only [quiet, e1, Option.bind_some, o, ite_true, e2]; exact q, k⟩
  | bin _ _ _ _ _ ih =>
    intro S E D K n r e h
    simp only [stage, Option.bind_eq_some_iff] at e
    obtain ⟨a, e1, b, e2, e⟩ := e
    split at e
    · obtain ⟨w, e3, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨y, q, k⟩ := ih e h
      exact ⟨y, by simp only [quiet, e1, e2, Option.bind_some, e3]; exact q, k⟩
    · obtain ⟨o, e⟩ := Option.ite_none_right_eq_some.1 e
      obtain ⟨y, q, k⟩ := ih e h
      refine ⟨y, ?_, k⟩
      simp only [quiet, e1, e2, Option.bind_some]
      rw [ite_eq_left o]; exact q
  | cast _ _ _ _ ih =>
    intro S E D K n r e h
    simp only [stage, Option.bind_eq_some_iff] at e
    obtain ⟨a, e1, e⟩ := e
    obtain ⟨y, q, k⟩ := ih e h
    exact ⟨y, by simp only [quiet, e1, Option.bind_some]; exact q, k⟩
  | test _ _ _ i1 i2 =>
    intro S E D K n r e h
    simp only [stage, Option.bind_eq_some_iff] at e
    obtain ⟨c, e1, e⟩ := e
    split at e <;> rename_i z
    · obtain ⟨y, q, k⟩ := i2 e h; exact ⟨y, by simp only [quiet, e1, Option.bind_some, z]; exact q, k⟩
    · obtain ⟨y, q, k⟩ := i1 e h; exact ⟨y, by simp only [quiet, e1, Option.bind_some, z]; exact q, k⟩
    · obtain ⟨o, e⟩ := Option.ite_none_right_eq_some.1 e
      obtain ⟨b, e2, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨a, e3, e⟩ := Option.bind_eq_some_iff.1 e
      have : (∀ c, a = some c → c.Holds R Q fin) ∧ ∀ c, b = some c → c.Holds R Q fin := by
        split at e <;> cases e
        · exact ⟨h, nofun⟩
        · exact ⟨nofun, h⟩
      obtain ⟨y, q, k⟩ := i1 e3 this.1
      obtain ⟨y', q', k'⟩ := i2 e2 this.2
      dsimp only at q q'
      exact ⟨(S, y.2 ++ y'.2), by simp only [quiet, e1, Option.bind_some, z, o, ite_true, q, q', Option.map_some],
        fun l hl => (List.mem_append.1 hl).elim (k l) (k' l)⟩
  | upTo _ _ _ ih =>
    intro S E D K n r e h
    simp only [stage, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at e
    obtain ⟨a, e1, o, e⟩ := e
    obtain ⟨y, q, k⟩ := ih e h
    exact ⟨y, by simp only [quiet, e1, Option.bind_some, o, ite_true]; exact q, k⟩
  | sub _ _ _ ih =>
    intro S E D K n r e h
    simp only [stage, Option.bind_eq_some_iff] at e
    obtain ⟨a, e1, x, e2, e⟩ := e
    obtain ⟨y, q, k⟩ := ih e h
    exact ⟨y, by simp only [quiet, e1, Option.bind_some, e2]; exact q, k⟩
  | most _ _ rest _ ih =>
    intro S E D K n r e h
    simp only [stage, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at e
    obtain ⟨a, e1, x, e2, o, e⟩ := e
    obtain ⟨y, q, k⟩ : Stage.Holds R Q fin ⟨rest, x.1, E.push x.2, D, K⟩ := by
      split at e
      · exact h _ (Option.some.inj e).symm
      · exact ih e h
    dsimp only at q
    exact ⟨_, by simp only [quiet, e1, Option.bind_some, e2, q, Option.map_some]; rfl,
      fun l hl => (List.mem_append.1 hl).elim (k l) (List.all_eq_true.1 o l)⟩
  | loop code _ _ ih =>
    intro S E D K n r e h
    simp only [stage, Option.bind_eq_some_iff] at e
    obtain ⟨v, e1, x, e2, e⟩ := e
    obtain ⟨y, q, k⟩ := ih e h
    dsimp only at q
    refine ⟨(S, y.2.filter (·.code != code)), ?_, fun l hl => ?_⟩
    · simp only [quiet, e1, Option.bind_some, e2, q]
      refine ite_eq_left (List.all_eq_true.2 fun l hl => ?_)
      have := k l hl
      by_cases z : l.code = code <;> simp_all [closes]
    · have := k l (List.mem_filter.1 hl).1
      have z : l.code ≠ code := by simpa using (List.mem_filter.1 hl).2
      simpa [closes, z] using this
  | stuck => exact fun e => nomatch e

end PQ.Top
