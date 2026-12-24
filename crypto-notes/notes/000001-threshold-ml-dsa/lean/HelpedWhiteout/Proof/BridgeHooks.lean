import HelpedWhiteout.Proof.BridgeQuiet
/-! # The calls that reach the sessions have one value under both hosts, where the sessions' tests pass -/
noncomputable section
namespace HelpedWhiteout.Bridge
open Common Common.Hop Classical Finset Function Plan
variable {G : Setting} {α β : Type} {g : Table G} {c : Drawn G} {J : Core G} {l : List (Word G)}

/-! ## Cells and sums -/
theorem noDraw_cellOf (x : Cell G) : NoDraw (cellOf x) := by unfold cellOf; split_ifs <;> exact fun _ => trivial
theorem noDraw_own (x : Point G) : NoDraw (ownCall x) := by
  cases x
  exacts [fun _ => trivial, fun _ => trivial, fun _ => trivial, noDraw_cellOf _]
theorem cell_known {x : Cell G} (h : Known x.ends) : eval g (cellOf x) = g (.inl (.cell x)) := by rw [cellOf, if_pos (.inl h)]; rfl
theorem cell_hidden {x : Cell G} (h : ¬ Known x.ends) (n : ∀ u, x ≠ .word u) : eval g (cellOf x) = g (.inr (.cell x)) := by
  rw [cellOf, if_neg (not_or.2 ⟨h, not_exists.2 n⟩)]; rfl
theorem known_pair {i j : Party G} (h : i ∉ G.C) : Known (min i j, max i j) ↔ j ∈ G.C := by
  rcases le_total i j with e | e <;> simp [Known, e, h]
theorem sum_split {n : ℕ} {V : Type} [AddCommMonoid V] (S C : Finset (Fin n)) {u v v' : Fin n → V} (h : ∀ j ∈ S, j ∉ C → u j = v j)
    (h' : ∀ j ∈ S, j ∈ C → u j = v' j) : ∑ j ∈ S, u j = ∑ j ∈ S \ C, v j + ∑ j ∈ S ∩ C, v' j := by
  rw [← sum_inter_add_sum_sdiff S C u, add_comm]
  exact congrArg₂ _ (sum_congr rfl fun j m => h j (mem_sdiff.1 m).1 (mem_sdiff.1 m).2)
    (sum_congr rfl fun j m => h' j (mem_inter.1 m).1 (mem_inter.1 m).2)
theorem signed_split {n : ℕ} {V : Type} [AddCommGroup V] (S C : Finset (Fin n)) (i : Fin n) {u v v' : Fin n → V}
    (h : ∀ j ∈ S, j ∉ C → u j = v j) (h' : ∀ j ∈ S, j ∈ C → u j = v' j) : signed S i u = signed (S \ C) i v + signed (S ∩ C) i v' := by
  have e (p : Fin n → Prop) [DecidablePred p] : ∑ j ∈ S with p j, u j = ∑ j ∈ S \ C with p j, v j + ∑ j ∈ S ∩ C with p j, v' j := by
    rw [sum_split (S.filter p) C (fun j m => h j (mem_filter.1 m).1) fun j m => h' j (mem_filter.1 m).1]
    congr 2 <;> ext j <;> simp only [mem_filter, mem_sdiff, mem_inter] <;> tauto
  simp only [signed, e]; abel

/-! ## The front's own calls -/
theorem serve_side (p : Prog (Side G) Side.Ans α) (t : Inner G) :
    (p.via side).serve below t = (·, t) <$> p.via fun z => (call (Sum.inl z) : OnBoth G _) := by
  rw [serve_via]; exact serve_still (fun z : Side G => (call (Sum.inl z) : OnBoth G z.Ans)) p t
theorem serve_handsOut (x : Label G) (S) (t : Inner G) : (handsOut (fun x => side (.cell x)) x S).serve below t =
    (·, t) <$> handsOut (fun x => (call (Sum.inl (Side.cell x)) : OnBoth G x.Ans)) x S := by
  have := serve_side (handsOut (fun x => (call (Side.cell x) : Prog (Side G) Side.Ans x.Ans)) x S) t
  simpa only [handsOut, Common.via_map, via_row, via_call] using this
theorem serve_handsIn (I S) (i : Party G) (rq ct) (t : Inner G) : (handsIn (fun x => side (.cell x)) I S i rq ct).serve below t =
    (·, t) <$> handsIn (fun x => (call (Sum.inl (Side.cell x)) : OnBoth G x.Ans)) I S i rq ct := by
  have := serve_side (handsIn (fun x => (call (Side.cell x) : Prog (Side G) Side.Ans x.Ans)) I S i rq ct) t
  simpa only [handsIn, Common.via_bind, Common.via_pure, via_row, via_call] using this
theorem serve_session (y : Sessions.Call G) (t : Inner G) : (session y).serve below t = second (innerHost y t) := serve_call ..
theorem eval_second (p : Prog (Sessions.Point G) Sessions.Point.Ans α) : eval g (second p) = eval (fun z => g (.inr z)) p := eval_via ..
theorem noDraw_second {p : Prog (Sessions.Point G) Sessions.Point.Ans α} (h : NoDraw p) : NoDraw (second p : OnBoth G α) :=
  noDraw_via h fun _ _ => trivial

/-! ## Lend -/
theorem pair_lend {j : Party G} {b : Shape G} {k : ℕ} (h : J.L.Fits b ∧ j ∈ (b.M \ b.S) \ G.C ∧ (b.rid, k, j) ∉ J.L.lent) :
    Pair g c (call (Hook.lend j b k)) J Never fun _ J' =>
      J' = { J with L := { J.L with shapes := b :: J.L.shapes, lent := (b.rid, k, j) :: J.L.lent } } := by
  refine .call fun l => ?_
  have hj : j ∉ G.C := (mem_sdiff.1 h.2.1).2
  simp only [leftHost, rightHost, Law.nest, strictly, outer, serve_map, serve_call, serve_seq, serve_pure, serve_session (.lend j b k), serve_handsOut,
    hiddenHost, real, Drawn.right, Drawn.left, Drawn.inner, innerHost, Sessions.step, if_pos h, Sessions.real, StateT.run]
  refine .eval (noDraw_map _ (noDraw_map _ (noDraw_via (noDraw_map _ (noDraw_lent _ (by exact fun _ _ => trivial) _ _)) noDraw_own)))
    (noDraw_map _ (noDraw_map _ (noDraw_bind (noDraw_second (noDraw_map _ (noDraw_map _ (noDraw_map _
      (noDraw_lent _ (by exact fun _ _ => trivial) _ _))))) fun _ => noDraw_bind (noDraw_map _ (noDraw_handsOut (by exact fun _ _ => trivial) _ _))
      fun _ => trivial))) (.inr ?_)
  simp only [eval_map, eval_bind, eval_pure, eval_second, eval_via, eval_lent, eval_call, eval_handsOut, Option.getD_some, ownCall]
  refine ⟨?_, l, _, rfl, rfl, rfl⟩
  rw [cell_hidden (by simp [Known, Cell.ends, hj]) (by simp), sub_sub]
  exact congrArg (fun v => (_, _ - v)) (sum_split b.S G.C (fun i _ n => cell_hidden (x := .hand (b.rid, k, j) i)
    (mt (known_pair hj).1 n) (by simp)) fun i _ n => cell_known (x := .hand (b.rid, k, j) i) ((known_pair hj).2 n))

/-! ## Commit and Reveal -/
theorem pair_commit {p : ℕ} {i : Party G} {b : Shape G} {k : ℕ} (h : J.L.Fits b ∧ i ∈ b.S \ G.C ∧ J.L.token (b.rid, k, i) = none) :
    Pair g c (call (Hook.commit p i b k)) J Never fun o J' => ∃ v, J' = ⟨update J.mine (p, b.rid, k, i) v,
      { J.L.put (b.rid, k, i) ⟨o, none, false⟩ with shapes := b :: J.L.shapes }, update J.tok (b.rid, k, i) v⟩ := by
  refine .call fun l => ?_
  simp only [leftHost, rightHost, Law.nest, strictly, outer, serve_map, serve_call, serve_session (.commit i b k),
    hiddenHost, real, Drawn.right, Drawn.left, Drawn.inner, innerHost, Sessions.step, if_pos h, Sessions.real, StateT.run]
  exact .draw fun y _ => .draw fun sd _ => .eval (fun _ => trivial) (fun _ => trivial) (.inr ⟨rfl, l, _, ⟨_, rfl⟩, rfl, rfl⟩)
theorem pair_reveal {p : ℕ} {i : Party G} {b : Shape G} {rq : Request G} {t} (e : J.L.token (rq.rid, rq.k, i) = some t)
    (h : J.L.Fits b ∧ b.rid = rq.rid ∧ t.bound = none ∧ t.sent.1 = rq.L i ∧ ∀ j ∈ (b.M \ b.S) \ G.C, (rq.rid, rq.k, j) ∈ J.L.lent)
    (s : J.mine (p, rq.rid, rq.k, i) = J.tok (rq.rid, rq.k, i)) :
    Pair g c (call (Hook.reveal p i b rq)) J Never fun _ J' => J' = { J with
      L := { J.L.put (rq.rid, rq.k, i) { t with bound := rq } with bound := (i, b, rq) :: J.L.bound } } := by
  refine .call fun l => ?_
  simp only [leftHost, rightHost, Law.nest, strictly, outer, serve_map, serve_call, serve_session (.bind i b rq),
    hiddenHost, real, Drawn.right, Drawn.left, Drawn.inner, innerHost, Sessions.step, e, Option.elim, if_pos h, Sessions.real, StateT.run]
  exact .pure (.inr ⟨congrArg Prod.snd s, l, _, rfl, rfl, rfl⟩)

/-! ## Answer -/
theorem pair_answer {p : ℕ} {i : Party G} {b : Shape G} {rq : Request G} {t} (sd) (e : J.L.token (b.rid, rq.k, i) = some t)
    (e' : t.bound = some rq) (h : J.L.Fits b ∧ ¬ t.spent) (hi : i ∉ G.C) (s : J.mine (p, rq.rid, rq.k, i) = J.tok (rq.rid, rq.k, i)) :
    Pair g c (call (Hook.answer p i b rq sd)) J Never fun o J' => J' = { J with
      L := { J.L.put (b.rid, rq.k, i) { t with spent := true } with charged := (o.toList.map fun o => (rq, o.1)) ++ J.L.charged } } := by
  refine .call fun l => ?_
  simp only [leftHost, rightHost, Law.nest, strictly, outer, serve_map, serve_call, serve_seq, serve_session (.answer i b rq.k sd),
    hiddenHost, real, Drawn.right, Drawn.left, Drawn.inner, innerHost, Sessions.step, e, e', Option.elim, if_pos h, Sessions.real, StateT.run]
  refine .eval (noDraw_map _ (noDraw_map _ (noDraw_via (noDraw_bind (noDraw_challenged _ (by exact fun _ _ => trivial)
      (by exact fun _ _ _ => trivial) _ _ _) ?_) noDraw_own)))
    (noDraw_map _ (noDraw_map _ (noDraw_bind (noDraw_second (noDraw_map _ (noDraw_map _ (noDraw_map _ (noDraw_bind
      (noDraw_challenged _ (by exact fun _ _ => trivial) (by exact fun _ _ _ => trivial) _ _ _) ?_))))) ?_))) (.inr ?_)
  · rintro (_ | ⟨ct, d⟩); · trivial
    dsimp only; split_ifs; exacts [noDraw_bind (noDraw_handsIn (by exact fun _ _ => trivial) ..) fun _ => trivial, trivial]
  · rintro (_ | ⟨ct, d⟩); · trivial
    dsimp only; split_ifs; exacts [noDraw_bind (noDraw_handsIn (by exact fun _ _ => trivial) ..) fun _ => trivial, trivial]
  · rintro ⟨_ | _ | ⟨ct, d, z⟩, u⟩; · trivial
    · trivial
    simp only [Option.join_some]; split_ifs; swap; · trivial
    rw [serve_seq, serve_handsIn]
    exact noDraw_bind (noDraw_map _ (noDraw_handsIn (by exact fun _ _ => trivial) ..)) fun _ => trivial
  simp only [eval_map, eval_bind, eval_second, eval_via, eval_challenged, eval_call, ownCall]
  generalize challengeAt _ _ _ _ _ _ = o
  rcases o with _ | ⟨ct, d⟩
  · exact ⟨rfl, l, _, rfl, rfl, rfl⟩
  by_cases pk : G.Peak d
  swap
  · simp only [if_neg pk, eval_pure, Option.join_some]
    exact ⟨rfl, l, _, rfl, rfl, rfl⟩
  simp only [if_pos pk, eval_pure, eval_bind, Option.join_some, serve_seq, serve_handsIn, eval_map, serve_pure, eval_handsIn, eval_call]
  refine ⟨?_, l, _, rfl, rfl, rfl⟩
  have hand (j : Party G) : Known (Cell.hand (rq.rid, rq.k, j) i).ends ↔ j ∈ G.C := by
    rw [← known_pair hi, min_comm, max_comm]; rfl
  have mask (j : Party G) : Known (Cell.mask rq ct (min i j) (max i j)).ends ↔ j ∈ G.C := by
    rw [← known_pair hi, Cell.ends, min_eq_left min_le_max, max_eq_right min_le_max]
  have e1 := sum_split (V := Share G) (b.M \ b.S) G.C (fun j _ n => cell_hidden (g := g) (mt (hand j).1 n) (by simp))
    fun j _ n => cell_known ((hand j).2 n)
  have e2 := signed_split (V := Share G) b.S G.C i (fun j _ n => cell_hidden (g := g) (mt (mask j).1 n) (by simp))
    fun j _ n => cell_known ((mask j).2 n)
  rw [s, e1, e2]
  congr 2; abel
end HelpedWhiteout.Bridge
