import Refine.Pingo.Proof.Bound.Draws
/-! # The loop of Score -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
namespace Bound
open ControlFlow
theorem _root_.Refine.Glaze.Runs.map' {α β γ : Type} {x : Result α} {y : Option β} {k : α → Result γ} {Q : α → β → Prop} {R : γ → β → Prop}
    (h : Runs x y Q) (hk : ∀ a b, Q a b → k a ⦃ r => R r b ⦄) : Runs (x >>= k) y R := by
  rw [← Option.bind_fun_some y]
  exact Runs.bind h fun a b _ q => Runs.some (hk a b q)
variable {Γ : Family} [Keys] {key : key.Key} {K : Signer Γ} {O : Outside} {live}
theorem scored_runs (c : Ctx key K O live) (b : Usize) (drawn) (mu : Bytes)
    (t : pingo.key.Turn) (part) (ht : key.turns.val[b.val % Γ.turns]? = some (some t)) (hp : K.part (b.val % Γ.turns) = some part)
    (pid tr : Bytes) (a : List Attempt) (hd : DrawnIs K O pid tr b.val drawn a) (s : Slot Γ) (hs : K.slot b.val = some s)
    (l : List ℕ) (picks : alloc.vec.Vec (Option Pick)) (hq : Sr.Picked O mu l a picks.val) (f : Flow) (d) (g : Gives d f 0) (out : alloc.vec.Vec U8)
    (h2 : out.val = []) (m : Bytes) :
    Runs (session.bound.scored key t picks drawn d out)
      (a.zipIdx.foldlM (fun (y : List (Option (Pick × ℤ) × ℕ) × ℕ) (z : Attempt × ℕ) =>
        match if z.1.void then none else O.steer mu ((l.drop (1536 * z.2)).take 1536) with
        | none => (pure (y.1 ++ [(none, 0)], y.2) : P _)
        | some c => do
          let n ← ends (Signer.scoreOf Γ part.2 c z.1.latent f y.2)
          let v ← orElse .Own n.1
          pure (y.1 ++ [(some (c, v), (Coin.shown v (Coin.mask K.j (K.bit pid b.val z.2 s) : ℕ)).val)], n.2)) ([], 0) m).run
      fun r y => r.2.1 = drawn ∧ match y with
        | .ok z => ∃ x, r.1 = .Ok x ∧ Sr.After K a pid b.val s K.size x.picks.val x.scores.val.val x.sent.val r.2.2.2.val z.1.1
        | .error e => r.1 = .Err e := by
  obtain ⟨d1, -, -, d4, d5, -, d7, d8⟩ := hd
  have mx := c.words.max
  have sz := c.size
  unfold session.bound.scored session.bound.scored_loop
  simp only [Cm.arc, bind_tc_ok, zeroize.Zeroizing.new]
  refine Runs.map' (Q := fun r y => match y with
    | .ok z => ∃ x, r.1 = .Ok x ∧ Sr.After K a pid b.val s K.size x.picks.val x.scores.val.val x.sent.val r.2.2.val z.1.1
    | .error e => r.1 = .Err e) ?_ fun ⟨_, _, _⟩ _ h => (spec_ok _).2 ⟨rfl, h⟩
  refine Runs.list_loop a _ _ (fun k x y => Gives x.1 f y.2 ∧ Sr.After K a pid b.val s k (picks.val.take k) x.2.2.1.val.val x.2.2.2.val x.2.1.val y.1)
    _ _ (by simp [d4]) _ _ m ⟨g, by dsimp only; rw [h2]; exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ _ h => nomatch (List.getElem?_nil.symm.trans h)⟩⟩ ?_ ?_
  · rintro k it it' ⟨d, out, scores, sent⟩ ⟨y, i⟩ hk e ⟨g, af⟩
    dsimp only at g af ⊢
    have l2 : scores.val.val.length = k.val := by simpa [ints, af.1] using congrArg List.length af.2.2.1
    have l3 : sent.val.length = k.val := by simpa [nats, af.1] using congrArg List.length af.2.2.2.1
    have l4 : out.val.length = 2 * k.val := by
      rw [← bytes_length, af.2.2.2.2.1, Nm.flat_length _ 2 (fun _ => Nm.two_length _), af.1]
    simp only [session.bound.scored_loop.body, e, bind_tc_ok, Cm.arc, uncurry_apply_pair]
    have l1 : k.val < picks.val.length := hq.1 ▸ hk
    refine Runs.step ?_; step as ⟨q, eq⟩
    obtain ⟨ep, tq⟩ := hq.2 k.val hk
    have tk := hq.take hk
    rw [getElem!_pos picks.val _ l1, ← eq] at ep tq tk
    rw [← ep, tk]
    clear ep eq
    rcases q with _ | p
    · refine Runs.some ?_
      simp only [lift, bind_tc_ok, Cm.deref_mut, uncurry_apply_pair]
      step with extend_spec out (core.num.U16.to_le_bytes 0#u16).to_slice (by simp; omega) as ⟨o1, ho⟩
      step as ⟨s1, hs1⟩
      step as ⟨t1, ht1⟩
      refine ⟨_, rfl, g, ?_⟩
      simp only [ho, hs1, ht1]
      exact af.snoc none 0#i64 0#u16 _ rfl (Sr.two_bytes _) fun _ _ h => nomatch h
    have lt : k.val < drawn.latents.val.length := by rw [d5]; simpa using hk
    dsimp only
    refine Runs.step ?_; step as ⟨x, ex⟩
    obtain rfl : x = a[k.val].latent := by simp [ex, d5]
    obtain ⟨-, _, _, _, _, -, -, -, -, -, -, lg, bg⟩ := d8 k.val _ (List.getElem?_eq_getElem hk)
    simp only [run_bind, run_ends, Option.bind_eq_bind, Option.bind_map]
    refine Runs.bind (Sr.score_runs c g t part ht hp p _ (tq p rfl).1 lg bg) ?_
    rintro ⟨o, d'⟩ ⟨z, i'⟩ - ⟨eo, g', ro⟩
    dsimp only at eo g' ro
    subst eo
    rcases o with _ | n
    · simp only [uncurry_apply_pair, core.option.Option.ok_or, bind_tc_ok, branch_err, residual_err]
      exact Runs.ok (by simp)
    simp only [uncurry_apply_pair, core.option.Option.ok_or, bind_tc_ok, branch_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    refine Runs.some ?_
    have su := d7 s hs
    have ls : k.val < drawn.sums.val.val.length := by have := congrArg List.length su; simp at this; omega
    step as ⟨z, ez⟩
    have nz : nats z.val = List.ofFn fun l => Coin.bitSum K.j (K.bit pid b.val k.val s l) := by
      have := congrArg (·[k.val]?) su
      simp only [List.getElem?_map, List.getElem?_eq_getElem ls, List.getElem?_range (d1 ▸ hk), Option.map_some] at this
      rw [ez]; exact Option.some.inj this
    step with (makes c.laws c.words _ _ c.isKey.row.2).2.2 _ _ _ z nz as ⟨mask, em⟩
    have sb : params.SCORE_BITS.val = 13 := by simp [params.SCORE_BITS]
    simp only [lift, bind_tc_ok]
    step as ⟨j1, ej1⟩
    have vj : j1.val = 8192 := by rw [ej1, sb]; simp [Nat.shiftLeft_eq, U16.size, U16.numBits]
    step as ⟨j2, ej2⟩
    simp only [_root_.ct.open, bind_tc_ok, Cm.deref_mut, uncurry_apply_pair]
    generalize ho : (core.num.U16.wrapping_sub (IScalar.hcast .U16 n) mask &&& j2) = o
    have vo := Sr.shown_val n mask _ o rfl j2 (by omega) (by rw [ho])
    step with extend_spec out (core.num.U16.to_le_bytes o).to_slice (by simp; omega) as ⟨o1, ho1⟩
    step as ⟨s1, hs1⟩
    step as ⟨t1, ht1⟩
    rw [em] at vo
    refine ⟨_, rfl, g', ?_⟩
    simp only [ho1, hs1, ht1, ← vo]
    refine af.snoc (some (p, n.val)) n o _ rfl (Sr.two_bytes _) ?_
    rintro _ _ ⟨⟩
    exact ⟨(tq p rfl).1, (ro _ rfl).1, fun x hx => by cases hp.symm.trans hx; exact (ro _ rfl).2, vo, fun z hz => by
      cases (List.getElem?_eq_getElem hk).symm.trans hz; exact (tq p rfl).2⟩
  · rintro it it' ⟨d, out, scores, sent⟩ y e ⟨-, af⟩
    rw [List.take_of_length_le hq.1.le] at af
    simp only [session.bound.scored_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, _, rfl, d1 ▸ af⟩

end Bound
end Refine.Pingo
