import Refine.MoulinUnaided.Proof.ToolsToss
/-! # Commitments to tosses with numbers up to 7 -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Classical
variable [X : Ext] {c : coins.Coins} {C : Coins} {n : channel.Channel} {ch : Chan}

theorem tosses_drawn {t a k} (hn : ChannelIs n ch) (hp : ch.party) (h : CoinsIs c C) (ht : TossesIs ch t a k [] none) (hk : a + k ≤ 8) :
    toss.Tosses.draw t n c ⦃ r => Ends (fun y z => bytes y.val = z.1 ∧ y.val.length = 128 * k ∧ z.2.length = k ∧
      TossesIs ch r.2 a k z.2 none) r.1 (tossing calls ch C (List.range' a k)) ⦄ := by
  obtain ⟨t1, t2, t3, -, -⟩ := ht
  have t3 : t.openings.val = [] := by simpa [owned] using t3
  cases e : C.key .early with
  | none =>
    unfold toss.Tosses.draw
    refine spec_bind (Pₘ := fun y => y = (t, alloc.vec.Vec.new U8, decide (k = 0))) ?_ ?_
    · refine index_loop _ (fun j y => y = (t, alloc.vec.Vec.new U8, decide (j = 0))) _ _ t.count _ (by simp) rfl ?_ ?_
      · rintro j it it' _ hj en rfl
        simp only [toss.Tosses.draw_loop.body, en, plumb]
        refine spec_bind (U8.add_spec (by scalar_tac)) fun i hi => ?_
        refine spec_bind (draw_one_spec hn hp h t (by simp [t3]) (i := i) (by scalar_tac) _ (by simp)) fun r hr => ?_
        rw [e] at hr
        subst hr
        simp only [plumb, core.result.Result.is_ok]
        exact spec.ret ⟨_, rfl, by simp⟩
      · rintro it it' _ en rfl
        simp only [toss.Tosses.draw_loop.body, en, plumb]
        exact spec.ret ⟨_, rfl, by rw [t2]⟩
    rintro _ rfl
    simp only [plumb]
    rcases k with _ | k
    · simp [check_eq, branch_ok, tossing, Ends, TossesIs, t1, t2, t3, owned, pure, Except.pure, Bind.bind, Except.bind]
    · simp [check_eq, branch_err, residual_err, tossing, Ends, Coins.bytes, Coins.stream, e, due, List.range'_succ, pure,
        Except.pure, Bind.bind, Except.bind, Functor.map, Except.map]
  | some key =>
    let f (s : String) (i : ℕ) := (calls.prf key (purpose "draw") [ascii s, le 2 i]).first 64
    let cm (i : ℕ) := commit calls ch.sid (ch.parties.number ch.place) (tossName i) (f "piece" i) (f "toss-rnd" i)
    have lc (i) : (cm i).length = 128 := by simp [cm, f, commit, veil, xor, first_length]
    have model (l : List ℕ) : tossing calls ch C l = .ok (l.flatMap cm, l.map (f "toss-rnd")) := by
      have (l : List ℕ) : l.mapM (fun ι => do
          let piece ← C.bytes calls .early "piece" ι []; let rnd ← C.bytes calls .early "toss-rnd" ι []
          pure (commit calls ch.sid (ch.parties.number ch.place) (tossName ι) piece rnd, rnd)) =
          Except.ok (l.map fun i => (cm i, f "toss-rnd" i)) := by
        induction l with
        | nil => rfl
        | cons i l ih => rw [List.mapM_cons, ih]; simp only [Coins.bytes, Coins.stream, e]; rfl
      rw [tossing, this]; simp [ok_bind, List.flatMap_map, pure, Except.pure]
    rw [model]
    unfold toss.Tosses.draw
    let I (j : ℕ) (y : toss.Tosses × alloc.vec.Vec U8 × Bool) := y.2.2 = true ∧ bytes y.2.1.val = (List.range' a j).flatMap cm ∧
      ∃ v, y.1 = { t with openings := v } ∧ owned v.val = (List.range' a j).map (f "toss-rnd")
    refine spec_bind (Pₘ := I k) ?_ ?_
    · refine index_loop _ I _ _ t.count _ (by simp) ⟨rfl, rfl, _, rfl, by simp [owned, t3]⟩ ?_ ?_
      · rintro j it it' ⟨_, y, _⟩ hj en ⟨rfl, hy, v, rfl, hv⟩
        have lv : v.val.length = j.val := by simpa [owned] using congrArg List.length hv
        have ly : y.val.length = 128 * j.val := by simpa [flatMap_length lc] using congrArg List.length hy
        simp only [toss.Tosses.draw_loop.body, en, plumb]
        refine spec_bind (U8.add_spec (by scalar_tac)) fun i hi => ?_
        have hi : i.val = a + j.val := by scalar_tac
        refine spec_bind (draw_one_spec hn hp h _ (by dsimp only; omega) (i := i) (by omega) y (by omega)) ?_
        rintro ⟨r, t', y'⟩ hr
        rw [e, hi] at hr
        obtain ⟨rfl, h1, v', rfl, h2⟩ := hr
        simp only [plumb, core.result.Result.is_ok]
        refine spec.ret ⟨_, rfl, rfl, ?_, v', rfl, ?_⟩ <;> rw [List.range'_concat]
        · rw [h1, List.flatMap_append, ← hy]; simp [cm, f]
        · rw [h2, List.map_append, ← hv]; simp [f]
      · rintro it it' y en hy
        simp only [toss.Tosses.draw_loop.body, en, plumb]
        exact spec.ret ⟨_, rfl, t2 ▸ hy⟩
    rintro ⟨_, y, _⟩ ⟨rfl, hy, v, rfl, hv⟩
    simp only [plumb, check_eq, if_true, branch_ok]
    exact spec.ret ⟨hy, by simpa [flatMap_length lc] using congrArg List.length hy, by simp, t1, t2, hv,
      fun z hz => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 hz; exact first_length _ _, nofun⟩
end Refine.MoulinUnaided.Wire
