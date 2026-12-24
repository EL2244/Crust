import Refine.Yedoma.Statement.Pieces
import Refine.Yedoma.Proof.Basics
import Refine.Yedoma.Proof.Sets
import Refine.SeedEngine.Proof.Digits
/-! # The code of pieces and numbers follows the steps -/
namespace Refine.Yedoma.Pieces
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust yedoma Builder ControlFlow
open _root_.seed_engine.program (Wire Public)
open Refine.SeedEngine (bit Words64)
open Common (q)

theorem of_answers {σ α : Type} {fits : Prop} {f : σ → Result (α × σ)} {s r} (h : answers fits f s = some r) : fits ∧ f s = ok r := by
  unfold answers at h; split at h <;> simp_all [returns_eq_some]
theorem of_changes {σ : Type} {fits : Prop} {f : σ → Result σ} {s r} (h : changes fits f s = some r) : fits ∧ f s = ok r.2 := by
  unfold changes at h; split at h <;> simp_all [returns_eq_some, Prod.ext_iff]
theorem of_reads {σ α β : Type} {f : σ → Result β} {g : β → Option α} {s a t} (h : reads f g s = some (a, t)) :
    ∃ b, f s = ok b ∧ g b = some a ∧ t = s := by
  simp only [reads, Option.map_eq_some_iff, Option.bind_eq_some_iff, returns_eq_some, Prod.mk.injEq] at h
  obtain ⟨_, ⟨b, e, g⟩, h, h'⟩ := h
  exact ⟨b, e, h ▸ g, h'.symm⟩
theorem of_under {cap : ℕ} {k : Usize} {n} (h : under cap k = some n) : k.val = n ∧ n < cap := by
  unfold under at h; split at h <;> simp at h; omega
theorem of_on [Engine] {α : Type} {x : Build.Makes α} {c : gates.Builder} {a b} (h : on x (.of c) = some (a, b)) :
    ∃ p, x c.program = some (a, p) ∧ b = .of { c with program := p } := by
  simp only [on, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
  obtain ⟨_, p, e, rfl, rfl⟩ := h
  exact ⟨p, e, rfl⟩
theorem of_bind {α β : Type} {x : Result α} {f : α → Result β} {b} (h : x >>= f = ok b) : ∃ a, x = ok a ∧ f a = ok b := by
  induction x using Result.cases with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis i k => have := congrArg Result.match h; simp at this
  | div => have := congrArg Result.match h; simp at this
/-- A value in Option, as a step on no state. -/
def bare {α : Type} (x : Option α) : Does Unit α := fun _ => x.map (·, ())
theorem lift_mapM {α γ : Type} {g : γ → Option α} {l : List γ} {m : List α} (h : l.mapM g = some m) :
    (l.mapM fun c => bare (g c)) () = some (m, ()) := by
  induction l generalizing m with
  | nil => cases h; rfl
  | cons c l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨a, e, m', e', rfl⟩ := h
    exact run_mapM_cons.2 ⟨a, (), by simp [bare, e], m', (), ih e', rfl⟩
theorem size_le (count parts k : ℕ) (h : k < parts) : size count parts k ≤ count :=
  (Nat.sub_le _ _).trans (Nat.div_le_of_le_mul (by rw [mul_comm parts]; exact Nat.mul_le_mul_left _ h))
theorem digits_snoc (y : List ℕ) (b : Bool) (h : Nat.ofDigits 2 y < 2 ^ y.length) :
    Nat.ofDigits 2 (y ++ [b.toNat]) = Nat.ofDigits 2 y ||| b.toNat <<< y.length ∧ Nat.ofDigits 2 (y ++ [b.toNat]) < 2 ^ (y.length + 1) := by
  rw [Nat.ofDigits_append, Nat.ofDigits_singleton, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq, pow_succ]
  cases b <;> simp <;> omega

theorem number_follows {S : Type} (I : sign.Shown S) (s : S) (digits : Slice Public) (lane : Usize) :
    Tells (layout.number I s digits lane) (number (.of (I.bits s) (I.residues s)) digits.val lane.val) fun k x =>
      k.val = x ∧ x < 2 ^ digits.val.length := by
  intro x h
  unfold number at h
  split at h <;> [skip; cases h]
  rename_i len
  obtain ⟨m, e, rfl⟩ := Option.map_eq_some_iff.1 h
  have run := lift_mapM e
  have hm := mapM_length run
  unfold layout.number layout.number_loop
  refine map_follows _ _ digits.val (fun x y _ => x.val = Nat.ofDigits 2 y ∧ Nat.ofDigits 2 y < 2 ^ y.length) _ _ _ (by simp) run (by simp) ?_ ?_
  · rintro i it it' out y t z u hi e hy ⟨h1, h2⟩ run
    simp only [bare, Replies.of, someWords, Option.map_eq_some_iff, Option.bind_eq_some_iff, returns_eq_some, Option.ite_none_right_eq_some,
      Option.some.injEq, Prod.mk.injEq] at run
    obtain ⟨_, ⟨_, ⟨w, ew, -, rfl⟩, hl, rfl⟩, rfl, -⟩ := run
    simp only [layout.number_loop.body, e, bind_tc_ok]
    step as ⟨p, hp⟩
    simp only [hp, ew, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    step as ⟨f, hf⟩
    step as ⟨g, hg⟩
    step as ⟨j, hj⟩
    step as ⟨o, ho⟩
    have hb' : f.val = (bit w.val lane.val).toNat := by
      rw [SeedEngine.Proof.bit_eq, hf, UScalar.val_and, hd, hb, hc, ← ha, getElem!_pos _ _ (ha ▸ hl), Nat.toNat_testBit,
        Nat.shiftRight_eq_div_pow]
      exact Nat.and_one_is_mod _
    have snoc := digits_snoc y (bit w.val lane.val) h2
    refine ⟨_, rfl, ?_, by simpa using snoc.2⟩
    have hg' : g.val = (bit w.val lane.val).toNat := by
      rw [hg, UScalar.cast_val_eq, hb']; cases bit w.val lane.val <;> rfl
    have : (bit w.val lane.val).toNat <<< i.val < 2 ^ 32 := by
      have : 2 ^ i.val < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) (by omega)
      rw [Nat.shiftLeft_eq]; cases bit w.val lane.val <;> simp; omega
    rw [ho, UScalar.val_or, h1, hj, hg', Nat.mod_eq_of_lt (by simpa [U32.size, U32.numBits] using this), ← hy, snoc.1]
  · rintro it it' out e ⟨h1, h2⟩
    simp only [layout.number_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h1, hm ▸ h2⟩

variable [X : Engine]
theorem latest_follows (c : gates.Builder) (l : Slice Public) :
    Tells (layout.latest c l) (latest l.val (.of c)) fun k x => k.val = x.1 ∧ x.1 < late ∧ x.2 = .of c := by
  rintro ⟨r, b⟩ run
  unfold layout.latest layout.latest_loop
  refine list_follows _ _ l.val (fun _ x y t => x.val = y ∧ y < late ∧ t = .of c) _ _ _ _ (by simp) run ⟨rfl, by decide, rfl⟩ ?_ ?_
  · rintro i it it' out y t z u - hi e ⟨rfl, h2, rfl⟩ h run
    obtain ⟨a, t, e0, run⟩ := run_map.1 run
    cases run
    obtain ⟨_, e1, rfl⟩ := of_on e0
    obtain ⟨k, ek, hk, rfl⟩ := of_reads e1
    obtain ⟨rfl, hk⟩ := of_under hk
    simp only [layout.latest_loop.body, e, bind_tc_ok]
    step as ⟨p, hp⟩
    simp only [Nat.sub_zero, show (0#usize : Usize).val = 0 from rfl] at ek
    simp only [hp, yedoma.seed_engine.program.Program.ready_public, ek, bind_tc_ok]
    split <;> simp only [spec_ok] <;> exact ⟨_, rfl, by scalar_tac, by simpa using ⟨h2, hk⟩⟩
  · rintro it it' out e h
    simp only [layout.latest_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h⟩

theorem pieces_follows (W : Words64) (c : gates.Builder) (parts members count r : Usize) :
    Follows (layout.pieces c parts members count r) (pieces parts.val members.val count.val r.val (.of c)) Lists IsBuilder := by
  intro l t run
  obtain ⟨_, _, e0, run⟩ := run_bind.1 run
  cases e0
  obtain ⟨_, _, e0, run⟩ := run_bind.1 run
  obtain ⟨⟨h1, h2, h3, h4⟩, e0⟩ := run_need.1 e0
  cases e0
  unfold layout.pieces layout.pieces_loop
  refine map_follows _ _ _ (fun x y t => x.2.val = y ∧ IsBuilder x.1 t ∧ x.1.preparers = c.preparers) _ _ _ (by simp) run
    ⟨rfl, rfl, rfl⟩ ?_ ?_
  · rintro i it it' ⟨c', out⟩ y t z u hi e hy ⟨rfl, rfl, hU⟩ run
    simp only [List.getElem_range, List.length_range] at run hi
    obtain ⟨w, t, e0, run⟩ := run_bind.1 run
    obtain ⟨p, e1, rfl⟩ := of_on e0
    have ew := (of_answers e1).2
    obtain ⟨v, t, e0, run⟩ := run_bind.1 run
    obtain ⟨p', e2, rfl⟩ := of_on e0
    have ev := (of_answers e2).2
    cases run
    have := usize_big
    have b1 : count.val * (i.val + 1) ≤ lanes * 32 := Nat.mul_le_mul h3.le (by omega)
    have b2 : count.val * i.val ≤ count.val * (i.val + 1) := Nat.mul_le_mul_left _ (by omega)
    have b3 := Nat.div_le_div_right (c := parts.val) b2
    have b4 : lanes * 32 ≤ Usize.max := by simp only [lanes]; omega
    simp only [layout.pieces_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a1, g1⟩
    step with Usize.mul_spec (x := count) (y := a1) (by rw [g1]; omega) as ⟨a2, g2⟩
    step as ⟨a3, g3⟩
    step with Usize.mul_spec (x := count) (y := i) (by omega) as ⟨a4, g4⟩
    step as ⟨a5, g5⟩
    step with Usize.sub_spec (x := a3) (y := a5) (by rw [g3, g5, g2, g4, g1]; exact b3) as ⟨a6, g6⟩
    have e6 : word (size count.val parts.val i.val) = a6 := by rw [← word_of_val a6, g6, g3, g5, g2, g4, g1, size]
    simp only [e6, word_of_val] at ew
    simp only [yedoma.seed_engine.program.Program.given, ew, bind_tc_ok, seed_engine.program.Form.impl.linear]
    simp only [uncurry_apply_pair]
    step with panel_spec W c'.preparers i members (.inr (hU ▸ h4)) (by omega) as ⟨U, gU⟩
    have ev' : X.program_open p ⟨alloc.vec.Vec.new _, some w, none⟩ U 0#usize = ok (v, p') := by
      rw [gU, hU, ← word_of_val 0#usize, ← vec_of_val (alloc.vec.Vec.new _)]; exact ev
    simp only [yedoma.seed_engine.program.Program.open, ev', bind_tc_ok]
    step as ⟨o, ho⟩
    exact ⟨_, rfl, ho, rfl, hU⟩
  · rintro it it' ⟨c', out⟩ e h
    simp only [layout.pieces_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h.1, h.2.1⟩

theorem give_follows (r : X.Run) (l : Slice (Wire × Public)) (form : Slice U32) :
    Moves (layout.give_pieces r l form) (give l.val (nats form.val) r) Eq := by
  intro t run
  obtain ⟨n, _, run, e0⟩ := run_bind.1 run
  cases e0
  unfold layout.give_pieces layout.give_pieces_loop
  refine list_follows _ _ l.val (fun _ x y t => x.1 = t ∧ x.2.val = y) _ _ _ _ (by simp) run ⟨rfl, rfl⟩ ?_ ?_
  · rintro i it it' ⟨r, a⟩ y t z u - hi e ⟨rfl, rfl⟩ h run
    simp only [Nat.sub_zero, show (0#usize : Usize).val = 0 from rfl] at run h
    obtain ⟨n, t, e0, run⟩ := run_bind.1 run
    obtain ⟨k, ek, hk, rfl⟩ := of_reads e0
    obtain ⟨rfl, -⟩ := of_under hk
    obtain ⟨_, _, e1, run⟩ := run_bind.1 run
    obtain ⟨hl, e1⟩ := run_need.1 e1
    cases e1
    obtain ⟨_, t', e1, run⟩ := run_bind.1 run
    cases run
    obtain ⟨-, eg⟩ := of_changes e1
    obtain ⟨P, eP, ek⟩ := of_bind ek
    simp only [nats, List.length_map] at hl
    simp only [layout.give_pieces_loop.body, e, bind_tc_ok, uncurry_apply_pair, yedoma.seed_engine.run.Run.impl.plan, eP]
    step as ⟨w, p, hw⟩
    obtain rfl : w = l.val[i.val].1 := by rw [← hw]
    simp only [yedoma.seed_engine.program.Plan.count, ek, bind_tc_ok]
    step as ⟨w', p', hw'⟩
    obtain rfl : w' = l.val[i.val].1 := by rw [← hw']
    step as ⟨j, hj⟩
    step as ⟨s, hs, hs'⟩
    step as ⟨v, hv⟩
    have : vec (List.map word32 (List.take k.val (List.drop a.val (nats form.val)))) = v := by
      rw [nats, ← List.map_drop, ← List.map_take, ← nats, words_of_nats, ← vec_of_val v]
      rw [show v.val = s.val from hv ▸ rfl, hs, hj, List.slice, Nat.add_sub_cancel_left]
    simp only [this] at eg
    simp only [yedoma.seed_engine.run.Run.give_residues, eg, bind_tc_ok]
    step as ⟨j', hj'⟩
    exact ⟨_, rfl, rfl, hj'⟩
  · rintro it it' ⟨r, a⟩ e h
    simp only [layout.give_pieces_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h.1⟩

theorem opened_follows (r : X.Run) (l : Slice (Wire × Public)) :
    Tells (layout.opened r l) (opened (replies r) l.val) fun v x => nats v.val = x ∧ (∀ a ∈ x, a < q) ∧ x.length < 2 ^ 29 := by
  intro x h
  unfold opened at h
  split at h <;> [skip; cases h]
  rename_i len
  obtain ⟨m, e, rfl⟩ := Option.map_eq_some_iff.1 h
  have run := lift_mapM e
  have hm := mapM_length run
  unfold layout.opened layout.opened_loop
  refine map_follows _ _ l.val (fun x y _ => nats x.val = y.flatten ∧ (∀ a ∈ y.flatten, a < q) ∧ y.flatten.length ≤ y.length * (2 ^ 24 - 1))
    _ _ _ (by simp) run (by simp [nats]) ?_ ?_
  · rintro i it it' out y t z u hi e hy ⟨h1, h2, h3⟩ run
    simp only [bare, replies, Replies.of, someUnder, Option.map_eq_some_iff, Option.bind_eq_some_iff, returns_eq_some,
      Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at run
    obtain ⟨_, ⟨w, ew, ⟨hw, hq⟩, rfl⟩, rfl, -⟩ := run
    have hl : lanes = 2 ^ 24 := rfl
    have : out.val.length = y.flatten.length := by rw [← h1]; simp [nats]
    have := usize_big
    simp only [layout.opened_loop.body, e, bind_tc_ok]
    step as ⟨a, p, hp⟩
    have : p = l.val[i.val].2 := by rw [← hp]
    simp only [this, yedoma.seed_engine.run.Run.public_residues, ew, bind_tc_ok]
    step with extend_spec' core.clone.CloneU32 (fun _ => rfl) out w (by omega) as ⟨o, ho⟩
    refine ⟨_, rfl, by simp [ho, ← h1, nats], fun a m => ?_, by simp [nats]; simp at h3; omega⟩
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append] at m
    rcases m with m | m
    · exact h2 a m
    · obtain ⟨b, m', rfl⟩ := List.mem_map.1 m; exact hq b m'
  · rintro it it' out e ⟨h1, h2, h3⟩
    simp only [layout.opened_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h1, h2, by omega⟩

omit X in
theorem _root_.Refine.Yedoma.Proof.piecesFollow : PiecesFollow := fun W _ =>
  ⟨latest_follows, pieces_follows W, fun r l => ⟨give_follows r l, opened_follows r l⟩, fun _ => number_follows⟩

end Refine.Yedoma.Pieces
