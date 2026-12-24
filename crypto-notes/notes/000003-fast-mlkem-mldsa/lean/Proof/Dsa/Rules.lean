import Proof.Dsa.Loop
/-! # All rules of the checker -/
namespace PQ.Dsa
open Spec Spec.Dsa Math.Dsa Top
open Spec.Keccak (little)
variable [π : Perm]

variable (T : Target) (P : Params) (cm : List Nat → Common)

def isLength (s : S) (x : Str) (a : Nat) : Bool := look (.sat (.inr (.fact .len [x] [a]))) s.known == some true

/-- What is known of x < 256. -/
def isByte (s : S) (x : Str) : Option Bool :=
  (look (.lt x c256) s.known).orElse fun _ => s.known.findSome? fun
    | (.zero g, v) => match binOf s g with
      | some (.gt, t, y, [.const 255 8]) => if isU64 t && y == x then some v else none
      | _ => none
    | _ => none

/-- What is known of x ≤ 1, for an int x. -/
def isBit (s : S) (x : Str) : Option Bool :=
  if look (.lt x (const 4294967296 8)) s.known = some true then s.known.findSome? fun
    | (.zero g, v) => match binOf s g with
      | some (.gt, t, y, [.const 1 8]) => match s.tab.get (atomOf y) with
        | some ⟨.cast a b z, _⟩ => if !t.signed && a.bits == 32 && b.bits == 32 && z == x && y == atom (atomOf y) 8 then some v else none
        | _ => none
      | _ => none
    | _ => none
  else none

def messageOk (s : S) : List Arg → Bool
  | [_, .part d, .whole c, .part n, .whole t, .part m] =>
    (d.solid && (d == const 0 8 || isBit s d == some true)) && n.solid && m.solid && isLength s n c && isLength s m t && isByte s n == some true
  | _ => false

def carry (tag : List Nat) (n : Nat) (args : List Arg) (s : S) : Option (S × List Str) :=
  match args.drop n with
  | [.part a, .part b] =>
    let x := plain (sizes T P cm tag) tag (args.take n) s
    let y := x.1.absorb a b
    if a.len = 200 then some (y.2, x.2 ++ [y.1, sub y.1 0 168]) else none
  | _ => none

def simply (tag : List Nat) (args : List Arg) (s : S) : Option (S × List Str) := some (plain (sizes T P cm tag) tag args s)

def callRule : List Nat → List Arg → S → Option (S × List Str)
  | [100, _] => sampler 0
  | [101] => sampler P.η
  | [102, len] => fun args s => challenger (P.lam / 4) args
      (if len = 136 then (commit T P cm s (sub (base s (partAt args 0)) 0 (P.lam / 4))).getD s else s)
  | [103] => simply T P cm [103]
  | [104] => simply T P cm [104]
  | [105] => simply T P cm [105]
  | [106] => simply T P cm [106]
  | [107] => simply T P cm [107]
  | [108] => simply T P cm [108]
  | [109, f] => simply T P cm [109, f]
  | [110, f] => simply T P cm [110, f]
  | [111] => simply T P cm [111]
  | [112, f] => simply T P cm [112, f]
  | [113] => simply T P cm [113]
  | [114] => simply T P cm [114]
  | [115] => simply T P cm [115]
  | [116, f] => simply T P cm [116, f]
  | [117] => simply T P cm [117]
  | [118] => fun args s => match args with
    | [.part b] => (acceptance T P cm s b).bind (simply T P cm [118] args)
    | _ => none
  | [119] => simply T P cm [119]
  | [120] => fun args s => if messageOk s args then simply T P cm [120] args s else none
  | [121] => carry T P cm [107] 2
  | [122] => carry T P cm [108] (2 * P.l)
  | tag => commonRule (cm tag)

/-- The conditions that are kept after a rejected attempt. -/
def lasting (s : S) : Cond N × Bool → Bool
  | (.sat (.inr (.fact op _ _)), _) => op == .rows || op == .inr || op == .len || op == .link
  | (.lt x _, _) => (s.ext (atomOf x)).isNone
  | (.zero x, _) => (binOf s x).isSome
  | _ => false

def forget (s : S) : S := { s with known := s.known.filter (lasting s) }

def joinRule (s : S) (ls : List (Leaf N)) : Option (S × List Str) :=
  (joinBy facts guess s ls).map fun x =>
    match ls with
    | l :: _ :: _ :: _ => match refusal T P cm l.st with
      | some r => if r.2.all (·.below s.n) && ls.all fun l => refusal T P cm l.st == some r then (learn (forget x.1) (.rej r.1) r.2, x.2) else x
      | none => x
    | _ => x

def rules : Rules N Head where
  call := callRule T P cm
  upTo := upToRule P.τ
  join := joinRule T P cm
  enter := enter P
  again := again P

variable {T P cm} {s : S} {τ : List Bytes}

variable {π}

theorem isLength_ok (h : Fine T P cm τ s) {x a} (e : isLength s x a = true) : x.nat τ = (τ.getD a []).length :=
  (h.known.look (eq_of_beq e)).2 rfl

theorem isByte_ok (h : Fine T P cm τ s) {x v} (e : isByte s x = some v) : x.nat τ < 256 ↔ v = true := by
  unfold isByte at e
  cases q : look (.lt x c256) s.known with
  | some w => rw [q] at e; cases e; exact lt256 (h.known.look q)
  | none =>
    rw [q] at e
    obtain ⟨c, hc, e⟩ := List.exists_of_findSome?_eq_some e
    split at e
    · split at e
      · rename_i b
        simp only [Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq, Option.some.injEq, isU64, Bool.not_eq_true'] at e
        obtain ⟨⟨u, rfl⟩, rfl⟩ := e
        obtain ⟨⟨r, c1, c2⟩, -⟩ := binOf_ok h b
        simp only [NistP.Edge.Op.eval, NistP.Edge.Ty.val, u.1.2, Bool.false_eq_true, false_and, ite_false, nat_c8, Option.some.injEq] at c1
        rw [← (h.known _ hc).2, Cond.Holds, c2, ← c1]
        constructor
        · intro y; rw [decide_eq_false (by omega)]; rfl
        · intro y; refine Classical.byContradiction fun n => ?_
          rw [decide_eq_true (by omega)] at y; cases y
      · cases e
    · cases e

theorem isBit_ok (h : Fine T P cm τ s) {x v} (e : isBit s x = some v) : x.nat τ ≤ 1 ↔ v = true := by
  simp only [isBit, Option.ite_none_right_eq_some] at e
  have lt : x.nat τ < 4294967296 := by have := (h.known.look e.1).2 rfl; rwa [Cond.Holds, const, nat_c8] at this
  obtain ⟨c, hc, e⟩ := List.exists_of_findSome?_eq_some e.2
  split at e
  · split at e
    · rename_i y b
      split at e
      · rename_i q
        simp only [Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq, Option.some.injEq, Bool.not_eq_true'] at e
        obtain ⟨⟨⟨⟨⟨u, a1⟩, a2⟩, rfl⟩, ey⟩, rfl⟩ := e
        obtain ⟨⟨r, c1, c2⟩, -⟩ := binOf_ok h b
        have k := (h.tab _ _ q).2.sat
        replace k : τ.getD (atomOf y) [] = word _ := k
        rw [ey, Str.nat, atom, bytes_seg (by rw [k]; simp [word]), k, part, List.drop_zero,
          List.take_of_length_le (by simp [word]), little_word'] at c1
        simp only [NistP.Edge.Op.eval, NistP.Edge.Ty.val, NistP.Edge.Ty.pat, u, a1, a2, Bool.false_eq_true, false_and, ite_false, nat_c8,
          Option.some.injEq] at c1
        rw [← (h.known _ hc).2, Cond.Holds, c2, ← c1]
        constructor
        · intro y; rw [decide_eq_false (by split <;> omega)]; rfl
        · intro y; refine Classical.byContradiction fun n => ?_
          rw [decide_eq_true (by split <;> omega)] at y; cases y
      · cases e
    · cases e
  · cases e

theorem sized_ok (h : Fine T P cm τ s) {tag args i o} (k : Args τ args i) (p : (table T P cm tag).post i o)
    (l : o.map (·.length) = (table T P cm tag).sig.outSizes) :
    ∃ ρ, Fine T P cm (τ ++ ρ) (plain (sizes T P cm tag) tag args s).1 ∧ Mts (τ ++ ρ) (plain (sizes T P cm tag) tag args s).2 o := by
  have := plain_ok h k p l
  rwa [table_sig tag] at this

theorem simply_ok {tag} (pre : ∀ i, (table T P cm tag).pre i) : Sound (sem T P (table T P cm)).sponge (simply T P cm tag) (table T P cm tag) :=
  fun e h k => by cases e; exact ⟨pre _, fun o p l => sized_ok h k p l⟩

theorem carry_ok {tag n} (pre : ∀ i, (table T P cm tag).pre i) (hn : (table T P cm tag).sig.inSizes.length = n)
    (st : (table T P cm tag).sig.status = false) :
    Sound (sem T P (table T P cm)).sponge (carry T P cm tag n) (carrying (table T P cm tag)) := by
  intro args s s' outs τ i e h k
  unfold carry at e
  split at e
  · rename_i a b q
    simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨l, rfl, rfl⟩ := e
    obtain ⟨k1, k2⟩ := k.split n
    refine ⟨pre _, fun o p len => ?_⟩
    have sz : (carrying (table T P cm tag)).sig.outSizes = (table T P cm tag).sig.outSizes ++ [200, 168] := by
      simp [carrying, Sig.outSizes, st, Param.both, Param.input, Param.output]
    simp only [carrying, hn] at p
    obtain ⟨ρ, h1, m⟩ := sized_ok h k1 p.1 (by rw [List.map_take, len, sz]; simp)
    rw [q] at k2
    have g : ∀ j, i[n + j]! = (i.drop n)[j]! := fun j => by simp
    rw [g 1, ← Nat.add_zero n, g 0] at p
    generalize i.drop n = r at *
    match r, k2 with
    | [x, y], ⟨kx, ky, _⟩ =>
      obtain ⟨ρ', h2, m2⟩ := h1.absorb (x := Keccak.lanes x) (length_lanes _)
        (by rw [stateBytes_lanes ((Mt.length kx).trans l)]; exact Mt.mono kx ρ) (Mt.mono ky ρ)
      refine ⟨ρ ++ ρ', by rwa [← List.append_assoc], ?_⟩
      rw [← List.take_append_drop (table T P cm tag).sig.outSizes.length o, p.2, ← List.append_assoc]
      exact (m.mono _).append ⟨m2, (m2.part 0 168).norm, trivial⟩
  · cases e

theorem call_ok (v : Valid P) (tag : List Nat) : Sound (sem T P (table T P cm)).sponge (callRule T P cm tag) (table T P cm tag) := by
  have z : P.η ≠ 0 := by rcases v with rfl | rfl | rfl <;> decide
  unfold callRule
  split
  · exact @fun _ _ _ _ _ _ e h k => sampler_ok (kind := 0) (μ := sample T 0 _) (fun _ h => h)
      (fun _ _ h => by simp only [reader, found, ite_true]; exact h) rfl e h k
  · exact @fun _ _ _ _ _ _ e h k => sampler_ok (kind := P.η) (μ := eta T 0 P.η) (fun _ h => h) (fun _ _ h => by simp only [reader, found, z, ite_false]; exact h)
      (by simp only [room, z]; rfl) e h k
  · intro args s s' outs τ i e h k
    refine challenger_ok e ?_ k
    split
    · cases q : commit T P cm s _ with
      | none => exact h
      | some => exact commit_ok h q
    · exact h
  iterate 15 exact @fun _ _ _ _ _ _ e h k => simply_ok (by exact fun _ => trivial) e h k
  · intro args s s' outs τ i e h k
    dsimp only at e
    split at e
    · obtain ⟨s1, e1, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨h1, so, le, -⟩ := acceptance_ok v h e1
      cases e
      match i, k with
      | [x], k => exact ⟨by rw [Mt.eq k.1 so]; exact le, fun o p l => sized_ok h1 k p l⟩
    · cases e
  · exact @fun _ _ _ _ _ _ e h k => simply_ok (by exact fun _ => trivial) e h k
  · intro args s s' outs τ i e h k
    dsimp only at e
    split at e
    · cases e
      refine ⟨?_, fun o p l => sized_ok h k p l⟩
      rename_i q
      unfold messageOk at q
      split at q
      · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at q
        match i, k with
        | [_, d, c, n, t, m], ⟨_, kd, kc, kn, kt, km, _⟩ =>
          have a := isLength_ok h q.1.1.2
          have b := isLength_ok h q.1.2
          have y := (isByte_ok h q.2).2 rfl
          rw [Mt.eq kd q.1.1.1.1.1.1, Mt.eq kn q.1.1.1.1.2, Mt.eq km q.1.1.1.2, kc.2, kt.2]
          exact ⟨q.1.1.1.1.1.2.elim (fun z => z ▸ (nat_c8 0).trans_lt (by decide)) fun z => Nat.lt_of_le_of_lt ((isBit_ok h z).2 rfl) (by decide), a, a ▸ y, b⟩
      · cases q
    · cases e
  · exact @fun _ _ _ _ _ _ e h k => carry_ok (tag := [107]) (fun _ => trivial) rfl rfl e h k
  · exact @fun _ _ _ _ _ _ e h k => carry_ok (tag := [108]) (fun _ => trivial) (show (table T P cm [108]).sig.inSizes.length = 2 * P.l by simp [table, Meaning.total, commitRow, sig, Sig.inSizes, polys, Param.output, scratch, Param.scratch]; omega) rfl e h k
  · rw [table]
    · exact @fun _ _ _ _ _ _ e h k => commonRule_ok 0 _ e h k
    all_goals assumption

theorem rules_ok (v : Valid P) : (rules T P cm).Ok (sem T P (table T P cm)).sponge (table T P cm) where
  call e h k := call_ok v _ e h k
  upTo e h _ := upToRule_ok v h e
  join {s ls s' u τ c w} e h k := by
    obtain ⟨x, e1, e⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨ρ, h1, m⟩ := joinBy_ok (S' := x.1) (u := x.2) facts_ok e1 h k
    split at e
    · split at e
      · split at e
        · cases e
          rename_i r _ q
          simp only [Bool.and_eq_true, List.all_eq_true (p := fun l : Leaf N => _), beq_iff_eq, h.n] at q
          obtain ⟨l, hl, ρ', -, hl', -⟩ := k
          have := refusal_ok v hl' (q.2 l hl)
          rw [vals_mono q.1, ← vals_mono (ρ := ρ) q.1] at this
          exact ⟨ρ, learn_ok (s := forget x.1) ⟨h1.n, h1.tab, fun e he => h1.known e (List.mem_filter.1 he).1⟩ (List.all_eq_true.2 fun y hy => Str.below_le (by simp) (List.all_eq_true.1 q.1 y hy)) this, m⟩
        · cases e; exact ⟨ρ, h1, m⟩
      · cases e; exact ⟨ρ, h1, m⟩
    · cases e; exact ⟨ρ, h1, m⟩
  loop e h m := loop_ok v e h m

end PQ.Dsa
