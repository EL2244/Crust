import Graupel.Adaptive.Keygen.Proof.RoundsBack.Parts.Plan
import Graupel.Adaptive.Keygen.Proof.Rounds.Lays
/-! # Part (b) on real messages: the game for h and the cell on the table samplers -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Part
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs)
open Graupel.Keygen.Whole.Mirror (with_left)
open Net (Seat Base Far string settle_eq party_inj)
open Rounds (Joint Move tracked moves fell Both Link Fronts Held Matched tracked_eq upper state)
open scoped ENNReal
set_option exponentiation.threshold 512
variable {T N : ℕ} {J : Joint N} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {h : Seat N}

/-! ## The layer over any steps of the parties -/
variable (loads c h) in
abbrev Steps := Rounds.Parts T J F (Two (Rounds.Upper.Ans T J loads F c h) (MoulinUnaided.EngineWire.Tosses.Call.Ans (J.plan ∅)))
/-- The pass of h in the static game, after a move from u to w. -/
def passing (u w : Rounds.Front J) : Rounds.Under T J loads F c h Prop :=
  if u.went h.party = none ∧ w.went h.party ≠ none then (· = none) <$> Rounds.static T J loads F c h (.pass 0 ()) else pure False
def layered (P : Steps loads c h (T := T) (J := J) (F := F)) (x : Move T J F) (u : Prop × Rounds.Front J × Finset Party) :
    Rounds.Under T J loads F c h (x.Ans T J F × Prop × Rounds.Front J × Finset Party) := do
  let r ← agreeing P x u.2; let refused ← passing u.2.1 r.2.1
  pure (r.1, u.1 ∨ refused ∨ x = .late (.fall h.party) ∧ #u.2.2 + 1 < T, r.2)
theorem serving_eq (s) : serving T loads F c J h s = layered (far T loads F c J h s) := by
  funext x u
  unfold serving layered passing
  refine congrArg _ (funext fun r => ?_)
  split_ifs <;> rfl
variable (loads c h) in
/-- The steps on the table samplers. -/
def tabled (s : Crs (Base N)) : Steps loads c h (T := T) (J := J) (F := F) := let P := Rounds.far T J loads F c h s
  { P with enter := fun j i k => if j ≠ h then P.enter j i k else pure () }
theorem moves_tabled (s C u) {x : Move T J F} (ne : ∀ i t, x ≠ .pass h i t) :
    moves 1 (tabled loads c h s) C x u = moves 1 (Rounds.far T J loads F c h s) C x u := by
  rcases x with (_ | _ | _ | ⟨_, _ | _⟩ | _ | _ | _) | _ | _ | _ | ⟨j, i, t⟩ | _ | _ | _ | _ <;> try rfl
  have q : j ≠ h := by rintro rfl; exact ne _ _ rfl
  simp only [moves, tabled, if_pos q]

/-! ## What a move keeps -/
section
variable {Q α β σ : Type} {R : Q → Type}
/-- All results that can occur meet P. -/
def Yields (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw l k => ∀ b ∈ l.support, Yields P (k b)
  | .ask _ k => ∀ v, Yields P (k v)
theorem leaves_true (p : Prog Q R α) : Yields (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b
  | ask x k ih => exact ih
theorem leaves_bind {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (e : Yields P p) (k : ∀ a, P a → Yields P' (f a)) :
    Yields P' (p >>= f) := by
  induction p with
  | ret a => exact k a e
  | draw l g ih => exact fun b m => ih b (e b m)
  | ask x g ih => exact fun v => ih v (e v)
theorem leaves_map {P : β → Prop} (p : Prog Q R α) {f : α → β} (k : ∀ a, P (f a)) : Yields P (f <$> p) := leaves_bind (leaves_true p) fun a _ => k a
theorem Yields.law {P : α → Prop} {p : Prog Q R α} (e : Yields P p) {g : (x : Q) → σ → PMF (R x × σ)} {s} :
    ∀ r ∈ (lawWith g p s).support, P r.1 := by
  induction p generalizing s with
  | ret a => exact fun r m => by rw [(PMF.mem_support_pure_iff ..).1 m]; exact e
  | draw l k ih => exact fun r m => let ⟨b, q, m⟩ := (PMF.mem_support_bind_iff ..).1 m; ih b (e b q) r m
  | ask x k ih => exact fun r m => let ⟨b, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; ih b.1 (e b.1) r m
end
theorem settle_length {w : Net.World N} {j i d p} (k : Seat N) : ∀ r ∈ (w.settle j i d p).support, (r.2.runs k).length = (w.runs k).length := by
  intro r m
  rw [settle_eq] at m
  obtain ⟨⟨(_ | _) | _, l⟩, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m <;>
    simp only [Net.World.after, Net.World.put, update_apply] <;> split_ifs with q <;> simp [q]
/-- The run of h is the only one, and h goes on by its own pass alone. -/
theorem moves_keep (hN : N ≤ 128) (s C) (x : Move T J F) (u : Rounds.Front J) (one : (u.world.runs h).length ≤ 1) :
    Yields (fun r => (r.2.world.runs h).length ≤ 1 ∧ ((∀ i t, x ≠ .pass h i t) → r.2.went h.party = u.went h.party))
      (moves 1 (Rounds.own T J F s) C x u) := by
  have stay {α : Type} (a : α) : Yields (fun r : α × Rounds.Front J => (r.2.world.runs h).length ≤ 1 ∧
      ((∀ i t, x ≠ .pass h i t) → r.2.went h.party = u.went h.party)) (pure (a, u) : Prog _ (Two (Wire.Call.Ans J.late T N F) (Rounds.Below.Ans J)) _) :=
    ⟨one, fun _ => rfl⟩
  have keep {α β : Type} (p : Prog _ (Two (Wire.Call.Ans J.late T N F) (Rounds.Below.Ans J)) β) (f : β → α) :
      Yields (fun r : α × Rounds.Front J => (r.2.world.runs h).length ≤ 1 ∧
        ((∀ i t, x ≠ .pass h i t) → r.2.went h.party = u.went h.party)) ((fun y => (f y, u)) <$> p) := leaves_map _ fun _ => ⟨one, fun _ => rfl⟩
  rcases x with x | j | ⟨j, i, ns⟩ | ⟨j, i, r, held, t, names⟩ | ⟨j, i, t⟩ | x | z | j | ⟨y, j⟩
  · rcases x with x | x | x | ⟨i, _ | _⟩ | x | x | _
    case order.begin =>
      simp only [moves]
      cases u.went i
      exacts [stay _, keep _ id]
    case seat => exact stay _
    all_goals exact keep _ id
  · simp only [moves]
    split_ifs with l
    · exact stay _
    intro r m
    refine ⟨((settle_length h r m).trans_le ?_), fun _ => rfl⟩
    simp only [Net.World.fresh, update_apply]
    split_ifs with q
    · subst q; simp only [List.length_append, List.length_singleton]; omega
    · exact one
  · simp only [moves]
    split_ifs
    · exact stay _
    exact fun _ _ _ => ⟨one, fun _ => rfl⟩
  · simp only [moves]
    rcases Option.bind _ _ with _ | ⟨a, e, ns⟩
    · exact stay _
    dsimp only [Option.elim_some]
    generalize (if a.dg = [] then ns else r.nonces) = ns'
    generalize (if a.dg = [] then names else (u.lines j i).names) = names'
    split_ifs
    · exact stay _
    refine leaves_bind (leaves_true _) fun ok _ => ?_
    split_ifs
    swap
    · exact stay _
    refine leaves_bind (leaves_true _) fun y _ => ?_
    cases y
    · exact stay _
    exact leaves_bind (P := fun y : _ × Net.World N => (y.2.runs h).length ≤ 1) (fun y m => (settle_length h y m).trans_le one) fun y l =>
      leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => ⟨l, fun _ => rfl⟩
  · simp only [moves]
    rcases Option.bind _ _ with _ | ⟨a, k⟩
    · exact stay _
    dsimp only [Option.elim_some]
    split_ifs
    · exact stay _
    refine leaves_bind (leaves_true _) fun ok _ => ?_
    split_ifs
    swap
    · exact stay _
    exact leaves_map _ fun _ => ⟨one, fun ne => update_of_ne (fun q => ne i t (by rw [party_inj hN q])) ..⟩
  · exact keep _ id
  · simp only [moves]; split_ifs; exacts [keep _ some, stay _]
  · exact stay _
  · simp only [moves]; split_ifs; exacts [keep _ some, stay _]
variable {s : Crs (Far N h)} {u u' : Rounds.Front J} {τ W ps b z} {C : Finset Party}
theorem agreed_iff (e : Fronts h u u' τ W b z) (j i) : Agreed u'.world C j i ↔ Agreed u.world C j i := by
  have own (k : ℕ) : ((u'.world.runs h)[k]?.map fun a => (a.dg, a.kept.isSome)) = (u.world.runs h)[k]?.map fun a => (a.dg, a.kept.isSome) := by
    rcases run : (u.world.runs h)[k]? with _ | a
    · rw [List.getElem?_eq_none_iff.2 (e.net.len.1 ▸ List.getElem?_eq_none_iff.1 run)]
    obtain ⟨a', _, run', -, twin⟩ := e.net.each k a run
    rw [run', Option.map_some, Option.map_some, twin.dg, (e.kept k a a' run run').1]
  have all (k : Seat N) : (u'.world.runs k).map (fun a => (a.dg, a.kept.isSome)) = (u.world.runs k).map fun a => (a.dg, a.kept.isSome) := by
    by_cases q : k = h
    · subst q; exact List.ext_getElem? fun m => by rw [List.getElem?_map, List.getElem?_map, own]
    · rw [(e.net.others k q).1]
  have form (w : Net.World N) : Agreed w C j i ↔ ∃ a ∈ ((w.runs j).map fun a => (a.dg, a.kept.isSome))[i]?,
      ∀ k : Seat N, k.party ∉ C → (a.1, true) ∈ (w.runs k).map fun a => (a.dg, a.kept.isSome) := by
    simp only [Agreed, List.getElem?_map, Option.mem_def, Option.map_eq_some_iff, List.mem_map, Prod.mk.injEq]
    exact ⟨fun ⟨a, p, q⟩ => ⟨_, ⟨a, p, rfl⟩, q⟩, fun ⟨_, ⟨a, p, rfl⟩, q⟩ => ⟨a, p, q⟩⟩
  simp only [form, all]

/-! ## The pass of h -/
theorem static_pass (hN : N ≤ 128) (e : Fronts h u u' τ W false z) {i : ℕ} {a : Net.Run N} {k} (run : (u.world.runs h)[i]? = some a)
    (kept : a.kept = some k) (v t g) : lawWith (upper T J loads F c 1 h) (Rounds.static T J loads F c h (.pass i ()))
      (z, g, state loads c 1 s { W with passed := [] } false v t) = .pure (some (), z, g, state loads c 1 s { W with passed := [i] } true
        (true, update v.2.1 h.party { v.2.1 h.party with held := Rounds.rows (string s) h k, round := 22 }, v.2.2) t) := by
  have net := e.net
  obtain ⟨a', p, run', far', twin⟩ := net.each i a run
  have tag := (e.kept i a a' run run').2 (by rw [kept]; rfl)
  have three := (Net.first_of (p := fun x => x.party = h ∧ x.dg = Net.named N h a.dg) far' (decide_eq_true ⟨twin.party, twin.digest⟩) fun j x q f => by
    obtain ⟨y, q'⟩ := net.up net.len.2 q
    obtain ⟨_, _, -, same, t⟩ := net.each j y q'
    cases q.symm.trans same
    exact net.index q' run (net.tagged _ _ tag).1 (Net.named_injective (t.digest.symm.trans (of_decide_eq_true f).2) ▸ List.suffix_rfl)
      List.suffix_rfl).1
  have ended := twin.kept k kept
  rcases kept' : p.kept with _ | k₂ <;> rw [kept'] at ended
  · exact ended.elim
  obtain ⟨out, o⟩ := Option.isSome_iff_exists.1 ended.2.2
  have right := Rounds.remote_pass (loads := loads) (c := c) (n := 1) hN s { W with passed := [] } v t a.dg far' three twin.party twin.digest kept'
    (ended.2.1.symm.trans o) rfl (net.tag_iff.2 tag)
  refine (Rounds.law_static ..).trans ((congrArg (PMF.map _) right).trans ((PMF.pure_map ..).trans ?_))
  simp only [Rounds.rows, o, Option.elim_some, ended.1]
  rfl
theorem pass_own (hN : N ≤ 128) (e : Fronts h u u' τ W b z) (new : b = false → ps = []) (one : (u.world.runs h).length ≤ 1) (i t) :
    Both loads c 1 (Link loads c 1 s { W with passed := ps } b z) (fun r r' x x' => ¬ r'.2 ∧ Rounds.After loads c 1 s r r'.1 x x')
      (moves 1 (Rounds.own T J F (string s)) C (.pass h i t) u)
      (moves 1 (tabled loads c h (string s)) C (.pass h i t) u' >>= fun r => (r, ·) <$> passing u' r.2) := by
  have stay : Both loads c 1 (Link loads c 1 s { W with passed := ps } b z) (fun r r' x x' => ¬ r'.2 ∧ Rounds.After loads c 1 s r r'.1 x x')
      (pure (false, u)) ((pure (false, u') : Rounds.Under T J loads F c h _) >>= fun r => (r, ·) <$> passing u' r.2) := by
    rw [pure_bind, passing, if_neg fun q => q.2 q.1]
    exact .pure fun _ _ k => ⟨id, rfl, _, _, _, _, _, e, new, k⟩
  simp only [moves, e.lines, e.went]
  rcases run : (u.world.runs h)[i]? with _ | a
  · rw [List.getElem?_eq_none_iff.2 (e.net.len.1 ▸ List.getElem?_eq_none_iff.1 run)]
    exact stay
  obtain ⟨a', p, run', -, twin⟩ := e.net.each i a run
  obtain ⟨same, -⟩ := e.kept i a a' run run'
  simp only [run', Option.bind_some]
  rcases kept : a.kept with _ | k <;> rcases kept' : a'.kept with _ | k' <;> rw [kept, kept'] at same <;> cases same
  · exact stay
  simp only [Option.map_some, Option.elim_some, twin.dg]
  split_ifs with l
  · exact stay
  rw [LawfulMonad.bind_assoc]
  refine (Rounds.keeps_tested _ _ _ _ _ _ _).bind fun _ _ => .cases ?_
  rintro rfl
  split_ifs
  swap
  · exact stay
  have fresh : ¬ (u.went h.party).isSome := fun f => l (.inr f)
  obtain rfl : b = false := e.gone.trans (Bool.eq_false_iff.2 fresh)
  obtain rfl := new rfl
  obtain rfl : i = 0 := by have := (List.getElem?_eq_some_iff.1 run).1; omega
  rintro _ _ ⟨v, t, g, rfl, rfl⟩
  have left : lawWith (Rounds.lower T J loads F c h) ((Rounds.own T J F (string s)).enter h 0 k) (v, Keygen.Whole.Start.merge t g, z) = .pure ((),
      (true, update v.2.1 h.party { v.2.1 h.party with held := Rounds.rows (string s) h k, round := 22 }, v.2.2), Keygen.Whole.Start.merge t g, z) := by
    refine (lawWith_call ..).trans ((congrArg (PMF.map _ <| lawWith _ · _) (if_pos rfl)).trans ?_)
    exact PMF.pure_map ..
  simp only [tabled, ne_eq, not_true_eq_false, if_false, map_pure, pure_bind, passing, e.went, update_self, Option.not_isSome_iff_eq_none.1 fresh,
    reduceCtorEq, not_false_eq_true, and_self, if_true]
  rw [lawWith_map, lawWith_map, lawWith_map, left, static_pass hN e run kept, PMF.pure_map, PMF.pure_map, PMF.pure_map]
  exact Coupled.pure ⟨nofun, rfl, τ, W, [0], true, z, ⟨rfl, rfl, e.net, e.kept, e.tidy, by simp⟩, nofun, _, t, g, rfl, rfl⟩

/-! ## One move -/
/-- The results of a move, where the third part says that the static game refused the pass. -/
theorem move_both (hN : N ≤ 128) (x : Move T J F) {y y'} (e : Matched loads c 1 s ((u, C), y) ((u', C), y')) (one : (u.world.runs h).length ≤ 1) :
    Coupled (fun r r' => r.1.1 = r'.1.1.1 ∧ r.1.2.2 = fell x r.1.1 C ∧ ¬ r'.1.2 ∧ (r.1.2.1.world.runs h).length ≤ 1 ∧
        Matched loads c 1 s (r.1.2, r.2) (r'.1.1.2, r'.2)) 1 0
      (lawWith (Rounds.lower T J loads F c h) (agreeing (Rounds.own T J F (string s)) x (u, C)) y)
      (lawWith (upper T J loads F c 1 h) (agreeing (tabled loads c h (string s)) x (u', C) >>= fun r => (r, ·) <$> passing u' r.2.1) y') := by
  obtain ⟨-, safe, τ, W, ps, b, z, fronts, new, link⟩ := id e
  have other (ne : ∀ i t, x ≠ .pass h i t) : Coupled (fun r r' => r.1.1 = r'.1.1.1 ∧ r.1.2.2 = fell x r.1.1 C ∧ ¬ r'.1.2 ∧
        (r.1.2.1.world.runs h).length ≤ 1 ∧ Matched loads c 1 s (r.1.2, r.2) (r'.1.1.2, r'.2)) 1 0
      (lawWith (Rounds.lower T J loads F c h) (tracked 1 (Rounds.own T J F (string s)) x (u, C)) y)
      (lawWith (upper T J loads F c 1 h) (tracked 1 (tabled loads c h (string s)) x (u', C) >>= fun r => (r, ·) <$> passing u' r.2.1) y') := by
    have base := Rounds.matched_step hN x _ _ e
    have same : tracked 1 (tabled loads c h (string s)) x (u', C) = tracked 1 (Rounds.far T J loads F c h (string s)) x (u', C) := by
      simp only [tracked_eq, moves_tabled _ _ _ ne]
    rw [same, lawWith_seq]
    intro G G' le rel
    rw [one_mul, add_zero, mean_bind]
    refine (with_left (Coupled.of_map base) (I := fun r => r.1.2.2 = fell x r.1.1 C ∧ (r.1.2.1.world.runs h).length ≤ 1 ∧
      r.1.2.1.went h.party = u.went h.party) (fun r m => by
        rw [tracked_eq] at m
        obtain ⟨a, q, rfl⟩ := mem_lawWith_map.1 m
        have := (moves_keep hN _ C x u one).law _ q
        exact ⟨rfl, this.1, this.2 ne⟩) G _ le fun r r' q => ?_).trans_eq ((add_zero _).trans (one_mul _))
    obtain ⟨⟨q₁, q₂, q₃⟩, ⟨⟨⟩⟩ | ⟨q₄, q₅⟩⟩ := q
    obtain ⟨_, _, _, _, _, f, -⟩ := q₅.2.2
    have went : r'.1.2.1.went h.party = u'.went h.party := (congrFun f.went _).trans (q₃.trans (congrFun fronts.went _).symm)
    rw [passing, if_neg fun l => l.2 (went.trans l.1), map_pure, lawWith_pure, mean_pure]
    exact rel _ _ ⟨q₄, q₁, id, q₂, q₅⟩
  rcases x with x | j | ⟨j, i, ns⟩ | ⟨j, i, r, held, t, names⟩ | ⟨j, i, t⟩ | x | w | j | ⟨w, j⟩
  case pass =>
    simp only [agreeing, agreed_iff fronts]
    split_ifs
    swap
    · rw [pure_bind, passing, if_neg fun q => q.2 q.1]
      exact Coupled.pure ⟨rfl, rfl, id, one, e⟩
    by_cases q : j = h
    swap
    · exact other fun _ _ f => q (Move.pass.inj f).1
    subst q
    have := with_left (pass_own (C := C) hN fronts new one i t _ _ link) (fun r m => ((moves_keep hN _ C (.pass j i t) u one).law _ m).1)
    simp only [tracked_eq, lawWith_map, bind_map_left]
    have shape (p : Rounds.Under T J loads F c j (Bool × Rounds.Front J)) :
        (p >>= fun r => ((r.1, r.2, C), ·) <$> passing u' r.2 : Rounds.Under T J loads F c j ((Bool × Rounds.Front J × Finset Party) × Prop)) =
        (fun r => ((r.1.1, r.1.2, C), r.2)) <$> (p >>= fun r => (r, ·) <$> passing u' r.2) :=
      Eq.symm ((Prog.bind_assoc ..).trans (congrArg _ (funext fun r => Prog.bind_assoc ..)))
    erw [shape, lawWith_map]
    exact Coupled.map (this.mono (fun r r' q => ⟨q.2.2.1, rfl, q.2.1, q.1, rfl, safe, q.2.2.2⟩) le_rfl le_rfl)
  all_goals exact other nofun
end Graupel.Adaptive.Keygen.RoundsBack.Part
