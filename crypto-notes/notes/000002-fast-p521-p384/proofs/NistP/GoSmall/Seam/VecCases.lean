import NistP.GoSmall.Seam.VecBase
import NistP.GoSmall.Seam.VecWeave
/-! # The forms of calls that `vector` takes -/
namespace NistP.GoSmall.Seam
open Isa Words Trace Trace.Link Trace.Link.Tie

theorem consts : ∀ {l : List Trace.Arg} {o}, Trace.numbers l = some o → (l.all fun | .const _ => true | _ => false) → l = o.map .const
  | [], _, e, _ => by cases e; rfl
  | .const n :: l, o, e, c => by
    simp only [Trace.numbers, List.mapM_cons, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨r, e, rfl⟩ := e
    rw [List.map_cons, ← consts e (by simpa using c)]
  | .int _ :: _, _, _, c | .dat _ :: _, _, _, c | .cell _ :: _, _, _, c | .cells .. :: _, _, _, c | .tab .. :: _, _, _, c | .items _ :: _, _, _, c => by simp at c

def rowArgs (w : ℕ) : List Trace.Arg := .items 12 :: (List.range 12).map fun j => .cells (w + 1032 * j) 1032

theorem pairs_space {big} {k : Trace.Call} {σ r} (g : grouped k) (e : (Trace.pairs big).space k.args = some (σ, r)) : ∃ w, k.args = rowArgs w ++ r ∧ ∀ i, σ i = w + i := by
  obtain ⟨_, args, _, _⟩ := k
  dsimp only at e ⊢
  have sz : (Trace.pairs big).size = 12384 := rfl
  have st : (Trace.pairs big).stride = 1032 := rfl
  have fs : (Trace.pairs big).first = 0 := rfl
  have as : (Trace.pairs big).aside = 0 := rfl
  simp only [Vector.space, sz, st, fs, as, Nat.sub_zero, Nat.reduceDiv] at e
  split at e <;> obtain ⟨c, e⟩ := Option.ite_none_right_eq_some.1 e <;> split at e <;> simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at e
  · simp [grouped, c] at g
  · obtain ⟨t, rfl, rfl⟩ := e
    exact ⟨_, by rw [rowArgs, ← t, List.take_append_drop], fun i => by simp⟩

variable {F : Forms} {C : Curve} {lanes arm : Bool} {k : Trace.Call} {P : Link.Plan}

theorem Crosses.of {h : Pair C F} {T} {p : Prop} (a : ∀ known c, F.act known k = some c → p) (H : p → Crosses h lanes T k P) : Crosses h lanes T k P :=
  (Classical.em p).elim H fun n => ⟨fun _ => ⟨⟨[], []⟩, ⟨"", [], [], [], false, .none⟩, none, [], [], default⟩, fun _ => ⟨none, fun _ _ _ m => nomatch m⟩, fun _ _ _ _ _ _ _ _ _ x => absurd (a _ _ x) n⟩

theorem vector_cases (h : Pair C F) (nm : k.name ∈ F.vec.names) (tag : ∃ r i, F.vec.tag = r ++ [.int i]) (e : vector F lanes k = some P) (tx : texted C.toParams F P) (gd : good C.toParams F P k.count) (td : tidy arm k) (no : ¬ P.rel matches .unit .. | .look ..) :
    (∃ l n v f, k = ⟨F.vec.format ++ ".split", F.vec.tag ++ [.cells l n, v], f, 0⟩ ∧ (v matches .dat _ | .const _) ∧ vectors F (.split n) ≠ [] ∧
      P = ⟨.split n, [.cells (Link.span l n), .words v], [Link.span l n], 0, Link.span (l + F.vec.planes) (n - F.vec.planes)⟩) ∨
    (∃ l n f, k = ⟨F.vec.format ++ ".merge", F.vec.tag ++ [.cells l n], f, 1⟩ ∧ vectors F (.merge n) ≠ [] ∧ P = ⟨.merge n, [.cells (Link.span l n)], [], 9, Link.span l n⟩) ∨
    (∃ x n y m t len d f, k = ⟨F.vec.format ++ ".entry", F.vec.tag ++ [.cells x n, .cells y m, .tab t 0 len, d], f, 0⟩ ∧ (d matches .dat _ | .const _ | .int _) ∧ (∀ i, d = .int i → 0 ≤ i ∧ i < 2 ^ 63) ∧
      (0 < n → x + n ≤ y ∨ y + n ≤ x) ∧ (∀ known c, F.act known k = some c → m = n) ∧ vectors F (.entry n len) ≠ [] ∧ P = ⟨.entry n len, [.cells (Link.span x n), .cells (Link.span y n), .table t 0 len, .word d], [Link.span x n, Link.span y n], 0, []⟩) ∨
    ∃ σ r a n x y o, k.name = F.vec.name ++ ".woven" ∧ F.vec.space k.args = some (σ, r) ∧ weaving r = some (a, n, x, y, o) ∧ k.count = 1 ∧ F.vec.woven ∧ n = 2 * F.vec.planes * o.length ∧
      (F.vec.planes, x, y, o) ∈ wovenCalls ∧ (a + n ≤ σ 0 ∨ σ 0 + F.vec.size ≤ a) ∧ P = ⟨.weave x y o, [.cells ((List.range F.vec.size).map σ)], [], n, Link.span a n⟩ := by
  obtain ⟨name, args, f, c⟩ := k
  obtain ⟨tr, ti, tag⟩ := tag
  have en : ending args.reverse := (Bool.and_eq_true_iff.1 (tidy_typed td)).1
  have own {l} (ne : l ≠ []) (c : (if args.take F.vec.tag.length = F.vec.tag then args.drop F.vec.tag.length else []) = l) : args = F.vec.tag ++ l := by
    split at c
    · rename_i t; rw [← c]; conv_rhs => lhs; rw [← t]
      exact (List.take_append_drop ..).symm
    · exact absurd c.symm ne
  simp only [vector] at e
  cases lanes; · cases e
  simp only [Bool.not_true, Bool.false_eq_true, if_false] at e
  split at e
  · rename_i v; split at e; swap; · cases e
    rename_i l n x w
    obtain ⟨⟨rfl, s, -⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
    obtain rfl := own (by simp) w
    subst v
    refine .inl ⟨l, n, x, f, rfl, ?_, by simpa [texted, texts] using tx, rfl⟩
    cases x <;> first | rfl | (cases s; done) | simp [tag, ending] at en
  split at e
  · rename_i _ v; split at e; swap; · cases e
    rename_i l n w
    obtain ⟨⟨rfl, -⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
    obtain rfl := own (by simp) w
    subst v
    exact .inr (.inl ⟨l, n, f, rfl, by simpa [texted, texts] using tx, rfl⟩)
  split at e
  · rename_i u u' v; split at e; swap; · cases e
    rename_i x n y m t len d w
    obtain ⟨⟨rfl, -, -, -, sd, -⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
    have w' := w
    subst v
    unfold halves at w
    split at w
    · rename_i q
      obtain rfl := own (by simp) q
      cases w
      exfalso; revert en; rw [tag]
      simp only [List.append_assoc, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      rcases d with (_ | _) | _ | _ | _ | _ | _ | _ <;> exact Bool.false_ne_true
    · obtain rfl := own (by simp) w
      refine .inr (.inr (.inl ⟨x, n, y, m, t, len, d, f, rfl, (by cases d <;> first | rfl | cases sd), fun i hi => ?_, fun n0 => ?_, fun known c q => ?_, by simpa [texted, texts] using tx, rfl⟩))
      · subst hi
        refine ⟨?_, of_decide_eq_true sd⟩
        cases i
        · exact Int.natCast_nonneg _
        · simp [ending] at en
      · have := (Bool.and_eq_true_iff.1 gd).1
        simp only [Link.apart, decide_eq_true_eq, List.flatten_cons, List.flatten_nil, List.append_nil, List.nodup_append] at this
        by_contra z
        exact this.2.2 (max x y) (List.mem_map.2 ⟨max x y - x, List.mem_range.2 (by omega), by omega⟩) (max x y) (List.mem_map.2 ⟨max x y - y, List.mem_range.2 (by omega), by omega⟩) rfl
      · have q := act_vec h nm (by simp) q
        rw [Vector.act, if_neg (not_not.2 nm), if_neg u, if_neg u', if_pos rfl, w'] at q
        exact (Option.ite_none_right_eq_some.1 q).1.1.symm
  obtain ⟨-, e⟩ := Option.ite_none_left_eq_some.1 e
  split at e
  · rename_i v
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Prod.exists] at e
    obtain ⟨σ, r, e1, a, m, x, y, o, e2, ⟨c1, c2, c3, c4, c5, -, -⟩, rfl⟩ := e
    exact .inr (.inr (.inr ⟨σ, r, a, m, x, y, o, v, e1, e2, c1, c2, c3, c4, c5, rfl⟩))
  obtain ⟨-, e⟩ := Option.ite_none_left_eq_some.1 e
  split at e <;> simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Prod.exists] at e
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := e; exact absurd rfl no
  · obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := e; exact absurd rfl no

theorem woven_args {big σ r a n x y o} (td : tidy arm k) (e : (Trace.pairs big).space k.args = some (σ, r)) (v : weaving r = some (a, n, x, y, o)) :
    ∃ w, k.args = rowArgs w ++ .cells a n :: .int x :: .int y :: .items o.length :: o.map .const ∧ ∀ i, σ i = w + i := by
  obtain ⟨w, q, s⟩ := pairs_space (tidy_grouped td) e
  refine ⟨w, ?_, s⟩
  have ls : Seam.listed r = true := by have := (Bool.and_eq_true_iff.1 (tidy_typed td)).2; rw [q] at this; exact this
  unfold weaving at v
  split at v; swap; · cases v
  obtain ⟨o', e1, ⟨⟩⟩ := Option.map_eq_some_iff.1 v
  rw [q]
  simp only [Seam.listed, Bool.and_eq_true, Nat.beq_eq] at ls
  obtain rfl := consts e1 ls.2
  rw [← ls.1, List.length_map]; rfl

end NistP.GoSmall.Seam
