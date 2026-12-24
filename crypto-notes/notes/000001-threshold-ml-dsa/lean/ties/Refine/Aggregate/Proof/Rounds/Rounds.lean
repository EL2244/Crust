import Refine.Aggregate.Proof.Field.Points
import Refine.Aggregate.Proof.Laws
import Refine.Aggregate.Proof.Rounds.Base
import Refine.Aggregate.Proof.Rounds.MathNonce
import Refine.Aggregate.Proof.Rounds.MathTx
import Refine.Aggregate.Proof.Rounds.WordsBase
import Rust.AggregateVerify.Funs.OuterRounds
open Aggregate.Reader aggregate_verify aggregate_verify.outer.rounds aggregate_verify.subfield

namespace Refine.Aggregate.Rounds
open Aeneas Aeneas.Std Result Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading
open Aggregate.Iop.Fields (E2 E4)
open aggregate_verify.outer.rounds (Rounds)

theorem wds_take (l : List U64) (n : ℕ) : wds (l.take n) = (wds l).take n := List.map_take
theorem wds_drop (l : List U64) (n : ℕ) : wds (l.drop n) = (wds l).drop n := List.map_drop
theorem wds_vals (l : List U64) : (wds l).map Fin.val = l.map (·.val) := by simp [wds]
theorem pt_wds (l : List U64) (i : ℕ) (h : i < l.length) : pt (wds l) i = wd l[i] := by simp [pt, wds, h]
theorem check_eq (b : Bool) (s : base.Check) : base.check b s = ok (if b then .Ok () else .Err (.Check s)) := by
  cases b <;> simp [base.check]
theorem took_word {w : List U64} {r : List Word} {n i : ℕ} (h : wds w = r.take n) (hl : w.length = n) (hi : i < n) :
    wd w[i]! = pt r i := by
  rw [← pt_take r hi, ← h, pt_wds w i (by omega), getElem!_pos w i (by omega)]
theorem meets_mono {α ε σ A : Type} {Rep : σ → Tx → Prop} {R R' : α → A → Prop} {r : core.result.Result α ε} {s : σ}
    {o : Option (A × Tx)} (h : Meets Rep R r s o) (hR : ∀ a v, R a v → R' a v) : Meets Rep R' r s o := by
  cases r <;> cases o <;> first | exact h | exact ⟨hR _ _ h.1, h.2⟩
theorem map_eq_ofFn {a : List (Array U64 2#usize)} {n : ℕ} {v : Fin n → E2} (hl : a.length = n)
    (h : ∀ i : Fin n, toE2 a[i.val]! = v i) : a.map toE2 = List.ofFn v := by
  subst hl
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < a.length := by simpa using h1
  rw [List.getElem_map, List.getElem_ofFn, ← h ⟨i, hi⟩, getElem!_pos a i hi]

variable [X : aggregate_verify.Ext] {g : Cell Srt → Val} {I : Implements X g} {bits : ℕ} {tr : outer.rounds.Rounds} {t : Tx}

structure Rep (I : Implements X g) (bits : ℕ) (tr : outer.rounds.Rounds) (t : Tx) : Prop where
  link : I.Rep tr.chain t.link
  block : wds tr.block.val = t.block
  bits : tr.block_bits.val = bits
  taken : tr.taken.val = t.taken
  rest : wds tr.rest.val = t.rest
  fits : t.Fits
  size : t.block.length ≤ 1024

abbrev Gives {α A : Type} (I : Implements X g) (bits : ℕ) (R : α → A → Prop) (x : α) (tr : outer.rounds.Rounds)
    (o : Option (A × Tx)) : Prop := Meets (ε := base.Error) (Rep I bits) R (.Ok x) tr o

def start (b : Cls) (bits : ℕ) (proof : List Word) : Tx :=
  ⟨⟨b, none, 0, 0, []⟩, proof.take ((bits + 63) / 64), 0, proof.drop ((bits + 63) / 64), fun _ _ => none, fun _ => none⟩
def Starts (bits : ℕ) (proof : List Word) : Prop :=
  (bits + 63) / 64 ≤ proof.length ∧ Nat.ofDigits (2 ^ 64) ((proof.take ((bits + 63) / 64)).map Fin.val) < 2 ^ bits

def Paired (a : List (Array U64 2#usize)) (n : ℕ) (f : ℕ → Word) : Prop :=
  a.length = n ∧ ∀ i < n, toE2 a[i]! = e2 (f (2 * i), f (2 * i + 1))

theorem Rep.rest_length (h : Rep I bits tr t) : tr.rest.length = t.rest.length := by rw [← h.rest, wds_length]

theorem new_spec (I : Implements X g) (κ : Array U64 8#usize) (hκ : fn κ = I.key) (b : U8) (bits : Usize) (proof : Slice U64)
    (h : proof.length + bits.val + 63 < 65535) : Rounds.keyed κ b bits proof ⦃ r => match r with
      | .Ok tr => Starts bits.val (wds proof.val) ∧ Rep I bits.val tr (start (byte b) bits.val (wds proof.val))
      | .Err _ => ¬ Starts bits.val (wds proof.val) ⦄ := by
  unfold Rounds.keyed
  step as ⟨m, hm⟩
  have hm' : m.val = (bits.val + 63) / 64 := by simpa using hm
  by_cases c : m.val ≤ proof.length
  · step as ⟨s0, s1, o, ho, l0, l1, v0, v1⟩
    subst ho
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step as ⟨u, hu⟩
    have key : Starts bits.val (wds proof.val) ↔ bits.val % 64 = 0 ∨ ∃ x, (s0.val.map (·.val)).getLast? = some x ∧
        x >>> (bits.val % 64) = 0 := by
      rw [← block_lt _ (by simp only [List.mem_map]; rintro _ ⟨x, _, rfl⟩; exact x.bv.isLt) _ (by simp; scalar_tac), Starts,
        ← hm', ← wds_take, wds_vals, ← v0, wds_length, and_iff_right c]
    have spare : (if u = 0#usize then ok 0#u64 else do
        let i2 ← s0.len - 1#usize
        let i3 ← s0.index_usize i2
        i3 >>> u : Result U64) ⦃ x => x = 0#u64 ↔ Starts bits.val (wds proof.val) ⦄ := by
      split
      · simp only [WP.spec_ok, true_iff, key]
        left; scalar_tac
      · step as ⟨i2, h2⟩
        step as ⟨i3, h3⟩
        step as ⟨x, hx, _⟩
        have hne : s0.val ≠ [] := by intro e; simp [e] at h2 l0; scalar_tac
        have : (s0.val.map (·.val)).getLast? = some i3.val := by
          rw [List.getLast?_map, List.getLast?_eq_getElem?, h3, List.getElem?_eq_getElem (by scalar_tac)]
          simp only [Option.map_some, Option.some.injEq]
          congr 2
          scalar_tac
        rw [key, this, ← hu]
        constructor
        · rintro rfl; exact .inr ⟨_, rfl, hx.symm⟩
        · rintro (e | ⟨_, ⟨⟩, e⟩) <;> scalar_tac
    step with spare as ⟨x, hx⟩
    rw [check_eq]
    by_cases e : x = 0#u64
    · simp only [e, decide_true, if_true, bind_tc_ok]
      step with I.root κ b hκ as ⟨ch, hc⟩
      refine ⟨hx.1 e, hc, by rw [v0, wds_take, hm']; rfl, rfl, rfl, by rw [v1, wds_drop, hm']; rfl, fits_start _ _ _ _ _ ?_,
        ?_⟩ <;> simp only [start, List.length_drop, List.length_take, wds_length] <;> scalar_tac
    · simpa [e, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] using fun o => e (hx.2 o)
  · rw [core.slice.Slice.split_at_checked_none _ _ (by scalar_tac)]
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, bind_tc_ok, WP.spec_ok, Starts, wds_length]
    exact fun o => c (hm' ▸ o.1)

@[step] theorem absorb_spec (h : Rep I bits tr t) (w : Slice U64) (hf : t.link.fresh)
    (hw : t.link.msg.length + w.length + t.rest.length + 2 ≤ Nw) :
    tr.absorb w ⦃ tr' => Rep I bits tr' { t with link.msg := t.link.msg ++ wds w.val } ⦄ := by
  unfold Rounds.absorb
  step with I.absorb_words w h.link (by omega) as ⟨c, hc⟩
  exact ⟨hc, h.block, h.bits, h.taken, h.rest, h.fits.absorb hf _ (by simpa using hw), h.size⟩

theorem hint_cases (h : Rep I bits tr t) (n : Usize) : tr.hint n ⦃ r tr' =>
    if n.val ≤ t.rest.length then ∃ w, r = .Ok w ∧ wds w.val = t.rest.take n.val ∧ w.length = n.val ∧
      Rep I bits tr' { t with rest := t.rest.drop n.val } else ∃ e, r = .Err e ⦄ := by
  unfold Rounds.hint
  have hl := h.rest_length
  by_cases c : n.val ≤ t.rest.length
  · step as ⟨s0, s1, o, ho, l0, l1, v0, v1⟩
    subst ho
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, if_pos c]
    exact ⟨s0, rfl, by rw [v0, wds_take, h.rest], l0,
      ⟨h.link, h.block, h.bits, h.taken, by rw [v1, wds_drop, h.rest], h.fits.drop _, h.size⟩⟩
  · rw [core.slice.Slice.split_at_checked_none _ _ (by scalar_tac)]
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, c,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

theorem words_cases (h : Rep I bits tr t) (n : Usize) : tr.words n ⦃ r tr' =>
    if n.val ≤ t.rest.length then ∃ w, r = .Ok w ∧ wds w.val = t.rest.take n.val ∧ w.length = n.val ∧
      Rep I bits tr' (t.took n.val) else ∃ e, r = .Err e ⦄ := by
  unfold Rounds.words
  step with hint_cases h n as ⟨r, tr1, hr⟩
  by_cases c : n.val ≤ t.rest.length
  · rw [if_pos c] at hr
    obtain ⟨w, rfl, h1, h2, h3⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Rounds.absorb]
    step with I.absorb_words w h3.link (by show t.link.msg.length + w.length ≤ Nw; have := h.fits.msg; omega)
      as ⟨ch, hc⟩
    rw [if_pos c]
    exact ⟨w, rfl, h1, h2, ⟨by rw [h1] at hc; exact hc, h3.block, h3.bits, h3.taken, h3.rest, h.fits.took c, h.size⟩⟩
  · rw [if_neg c] at hr
    obtain ⟨e, rfl⟩ := hr
    simp [core.result.Result.Insts.CoreOpsTry.branch, c,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

@[step] theorem hint_spec (h : Rep I bits tr t) (n : Usize) : tr.hint n ⦃ r tr' =>
    Meets (Rep I bits) (fun w l => wds w.val = l ∧ w.length = n.val) r tr' ((hint n.val).on g t) ⦄ := by
  refine WP.spec_mono (hint_cases h n) ?_
  rintro ⟨r, tr'⟩ hr
  simp only [Aggregate.on_hint] at hr ⊢
  split_ifs at hr ⊢
  · obtain ⟨w, rfl, h1, h2, h3⟩ := hr
    exact ⟨⟨h1, h2⟩, h3⟩
  · obtain ⟨e, rfl⟩ := hr
    trivial

@[step] theorem words_spec (h : Rep I bits tr t) (n : Usize) : tr.words n ⦃ r tr' =>
    Meets (Rep I bits) (fun w l => wds w.val = l ∧ w.length = n.val) r tr' ((Ref.words n.val).on g t) ⦄ := by
  refine WP.spec_mono (words_cases h n) ?_
  rintro ⟨r, tr'⟩ hr
  simp only [on_words] at hr ⊢
  split_ifs at hr ⊢
  · obtain ⟨w, rfl, h1, h2, h3⟩ := hr
    exact ⟨⟨h1, h2⟩, h3⟩
  · obtain ⟨e, rfl⟩ := hr
    trivial

theorem meets_recv {α M : Type} {d : Decode M} {n : ℕ} (hd : d.w = n) {P : α → Prop} {R : α → M → Prop}
    {r : core.result.Result α base.Error} {tr' : outer.rounds.Rounds}
    (hr : if n ≤ t.rest.length then ∃ w, r = .Ok w ∧ P w ∧ Rep I bits tr' (t.took n) else ∃ e, r = .Err e)
    (hP : ∀ w, P w → R w (rd d (pt t.rest))) : Meets (Rep I bits) R r tr' ((recv d).on g t) := by
  rw [on_recv, hd]
  split_ifs at hr ⊢
  · obtain ⟨w, rfl, h1, h3⟩ := hr
    exact ⟨hP w h1, h3⟩
  · obtain ⟨e, rfl⟩ := hr
    trivial

theorem array_cases (h : Rep I bits tr t) (N : Usize) : Rounds.array N tr ⦃ r tr' =>
    if N.val ≤ t.rest.length then ∃ w, r = .Ok w ∧ wds w.val = t.rest.take N.val ∧ Rep I bits tr' (t.took N.val)
    else ∃ e, r = .Err e ⦄ := by
  unfold Rounds.array
  step with words_cases h N as ⟨r, tr1, hr⟩
  by_cases c : N.val ≤ t.rest.length
  · rw [if_pos c] at hr
    obtain ⟨w, rfl, h1, h2, h3⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step as ⟨r1, hr1⟩
    cases r1 with
    | Ok a =>
      simp only [core.result.Result.map_err, bind_tc_ok, WP.spec_ok, if_pos c]
      exact ⟨a, rfl, by rw [hr1.1, h1], h3⟩
    | Err e => exact absurd h2 hr1
  · rw [if_neg c] at hr
    obtain ⟨e, rfl⟩ := hr
    simp [core.result.Result.Insts.CoreOpsTry.branch, c, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

@[step] theorem digest_spec (h : Rep I bits tr t) :
    tr.digest ⦃ r tr' => Meets (Rep I bits) (fun d v => fn d = v) r tr' ((recv quad).on g t) ⦄ := by
  unfold Rounds.digest
  refine WP.spec_mono (array_cases h 4#usize) ?_
  rintro ⟨r, tr'⟩ hr
  exact meets_recv (n := (4#usize).val) rfl hr fun w h1 => funext fun j =>
    (took_word h1 (by simp) j.isLt).trans (rd_quad _ j).symm

theorem read_loop_spec (tr : outer.rounds.Rounds) (N : Usize) (w : Slice U64) (out : Array S2 N)
    (hw : w.length = 2 * N.val) : Rounds.read_loop ⟨0#usize, N⟩ tr w out ⦃ y => ∃ a, y = (tr.chain, tr.block,
      tr.block_bits, tr.taken, tr.rest, a) ∧ ∀ i < N.val, toE2 a.val[i]! = e2 (wd w.val[2 * i]!, wd w.val[2 * i + 1]!) ⦄ := by
  unfold Rounds.read_loop
  refine range_loop _ N (fun k (a : Array S2 N) =>
    ∀ i < k, toE2 a.val[i]! = e2 (wd w.val[2 * i]!, wd w.val[2 * i + 1]!)) _ ?_ ?_ _ _ (by simp) (by simp)
  · intro i it it' a hi ha e
    simp only [Rounds.read_loop.body, e, bind_tc_ok]
    step*
    refine ⟨_, rfl, fun j hj => ?_⟩
    by_cases c : j = i.val
    · subst c
      simp_lists [*]
      rfl
    · rw [← ha j (by omega), a_post, Array.set_val_eq]
      congr 1
      simp_lists
  · intro it it' a ha e
    simp only [Rounds.read_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, a, rfl, ha⟩

theorem read_spec {M : Type} (d : Decode M) (h : Rep I bits tr t) (N : Usize) (hd : d.w = 2 * N.val)
    (hN : 2 * N.val ≤ Usize.max) : Rounds.read N tr ⦃ r tr' =>
      Meets (Rep I bits) (fun a v => ∃ f, v = rd d f ∧ Paired a.val N.val f) r tr' ((recv d).on g t) ⦄ := by
  unfold Rounds.read
  step as ⟨n, hn⟩
  step with words_cases h n as ⟨r, tr1, hr⟩
  rw [on_recv, hd, ← hn]
  by_cases c : n.val ≤ t.rest.length
  · rw [if_pos c] at hr
    obtain ⟨w, rfl, h1, h2, h3⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, if_pos c]
    obtain ⟨_, e, a, rfl, ha⟩ := WP.spec_imp_exists (read_loop_spec tr1 N w
      (Array.repeat N (Array.repeat 2#usize 0#u64)) (by omega))
    simp only [e, bind_tc_ok, WP.spec_ok]
    refine ⟨⟨_, rfl, by simp, fun i hi => ?_⟩, h3⟩
    rw [ha i hi, took_word h1 h2 (by omega), took_word h1 h2 (by omega)]
  · rw [if_neg c] at hr
    obtain ⟨e, rfl⟩ := hr
    simp [core.result.Result.Insts.CoreOpsTry.branch, c, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, Meets]

@[step] theorem read_two_spec (h : Rep I bits tr t) : Rounds.read 2#usize tr ⦃ r tr' =>
    Meets (Rep I bits) (fun a v => v = (toE2 a.val[0]!, toE2 a.val[1]!)) r tr' ((recv (two e2)).on g t) ⦄ := by
  refine WP.spec_mono (read_spec (two e2) h 2#usize rfl (by scalar_tac)) ?_
  rintro ⟨r, tr'⟩ hr
  dsimp only [WP.uncurry'] at hr ⊢
  refine meets_mono hr ?_
  rintro a v ⟨f, rfl, -, hf⟩
  rw [rd_two, hf 0 (by decide), hf 1 (by decide)]

@[step] theorem read_three_spec (h : Rep I bits tr t) : Rounds.read 3#usize tr ⦃ r tr' => Meets (Rep I bits)
    (fun a v => v = (toE2 a.val[0]!, toE2 a.val[1]!, toE2 a.val[2]!)) r tr' ((recv (three e2)).on g t) ⦄ := by
  refine WP.spec_mono (read_spec (three e2) h 3#usize rfl (by scalar_tac)) ?_
  rintro ⟨r, tr'⟩ hr
  dsimp only [WP.uncurry'] at hr ⊢
  refine meets_mono hr ?_
  rintro a v ⟨f, rfl, -, hf⟩
  rw [rd_three, hf 0 (by decide), hf 1 (by decide), hf 2 (by decide)]

@[step] theorem read_four_spec (h : Rep I bits tr t) : Rounds.read 4#usize tr ⦃ r tr' => Meets (Rep I bits)
    (fun a v => v = (toE2 a.val[0]!, toE2 a.val[1]!, toE2 a.val[2]!, toE2 a.val[3]!)) r tr'
    ((recv (four e2)).on g t) ⦄ := by
  refine WP.spec_mono (read_spec (four e2) h 4#usize rfl (by scalar_tac)) ?_
  rintro ⟨r, tr'⟩ hr
  dsimp only [WP.uncurry'] at hr ⊢
  refine meets_mono hr ?_
  rintro a v ⟨f, rfl, -, hf⟩
  rw [rd_four, hf 0 (by decide), hf 1 (by decide), hf 2 (by decide), hf 3 (by decide)]

theorem read_n_loop_spec (n : Usize) (w : Slice U64) (hw : w.length = 2 * n.val) (out : alloc.vec.Vec S2)
    (ho : out.val = []) : Rounds.read_n_loop ⟨0#usize, n⟩ w out ⦃ a => a.length = n.val ∧
      ∀ i < n.val, toE2 a.val[i]! = e2 (wd w.val[2 * i]!, wd w.val[2 * i + 1]!) ⦄ := by
  unfold Rounds.read_n_loop
  refine range_loop _ n (fun k (a : alloc.vec.Vec S2) => a.length = k ∧
    ∀ i < k, toE2 a.val[i]! = e2 (wd w.val[2 * i]!, wd w.val[2 * i + 1]!)) _ ?_ ?_ _ _ (by simp) (by simp [ho])
  · intro i it it' v hi ⟨hl, ha⟩ e
    simp only [Rounds.read_n_loop.body, e, bind_tc_ok]
    step*
    refine ⟨_, rfl, by simp [out1_post, hl], fun j hj => ?_⟩
    by_cases c : j = i.val
    · subst c
      simp_lists [*]
      rfl
    · rw [← ha j (by omega), out1_post, List.getElem!_append_left _ _ _ (by scalar_tac)]
  · intro it it' a ha e
    simp only [Rounds.read_n_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, ha⟩

theorem double_cases (n : Usize) : lift (Usize.checked_mul n 2#usize) ⦃ o =>
    (∃ m, o = some m ∧ m.val = 2 * n.val) ∨ (o = none ∧ Usize.max < 2 * n.val) ⦄ := by
  step as ⟨o, ho⟩
  cases o with
  | none => exact .inr ⟨rfl, by simp at ho; omega⟩
  | some m => exact .inl ⟨m, rfl, by simp at ho; omega⟩

theorem read_n_any {M : Type} (d : Decode M) (h : Rep I bits tr t) (n : Usize) (hd : d.w = 2 * n.val) :
    tr.read_n n ⦃ r tr' =>
      Meets (Rep I bits) (fun a v => ∃ f, v = rd d f ∧ Paired a.val n.val f) r tr' ((recv d).on g t) ⦄ := by
  unfold Rounds.read_n
  step with double_cases n as ⟨o, ho⟩
  rcases ho with ⟨m, rfl, hm⟩ | ⟨rfl, hm⟩
  · simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step with hint_cases h m as ⟨r, tr1, hr⟩
    rw [on_recv, hd, ← hm]
    by_cases c : m.val ≤ t.rest.length
    · rw [if_pos c] at hr
      obtain ⟨w, rfl, h1, h2, h3⟩ := hr
      simp only [bind_tc_ok, if_pos c, Bool.false_eq_true, if_false, Rounds.absorb]
      step with I.absorb_words w h3.link (by show t.link.msg.length + w.length ≤ Nw; have := h.fits.msg; omega)
        as ⟨ch, hc⟩
      step with read_n_loop_spec n w (by omega) (alloc.vec.Vec.with_capacity _ n) rfl as ⟨a, hl, ha⟩
      refine ⟨⟨_, rfl, hl, fun i hi => ?_⟩,
        ⟨by rw [h1] at hc; exact hc, h3.block, h3.bits, h3.taken, h3.rest, h.fits.took c, h.size⟩⟩
      rw [ha i hi, took_word h1 h2 (by omega), took_word h1 h2 (by omega)]
    · rw [if_neg c] at hr
      obtain ⟨e, rfl⟩ := hr
      simp [c, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, Meets]
  · have := h.rest_length
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, bind_tc_ok, WP.spec_ok]
    dsimp only [WP.uncurry']
    rw [on_recv, if_neg (by rw [hd]; scalar_tac)]
    trivial

@[step] theorem read_n_spec (h : Rep I bits tr t) (n : Usize) : tr.read_n n ⦃ r tr' =>
    Meets (Rep I bits) (fun a v => a.val.map toE2 = List.ofFn v) r tr' ((recv (reads e2 n.val)).on g t) ⦄ := by
  refine WP.spec_mono (read_n_any (reads e2 n.val) h n (w_reads _)) ?_
  rintro ⟨r, tr'⟩ hr
  dsimp only [WP.uncurry'] at hr ⊢
  refine meets_mono hr ?_
  rintro a v ⟨f, rfl, hl, hf⟩
  exact map_eq_ofFn hl fun i => by rw [rd_reads, hf i i.isLt]

theorem list_loop_spec (tr : outer.rounds.Rounds) (n : Usize) (w : Slice U64) (hw : w.length = 2 * n.val)
    (out : alloc.vec.Vec S2) (ho : out.val = []) : Rounds.list_loop ⟨0#usize, n⟩ tr n w out ⦃ y =>
      ∃ a, y = (tr.chain, tr.block, tr.block_bits, tr.taken, tr.rest, a) ∧ a.length = n.val ∧
        ∀ i < n.val, toE2 a.val[i]! = e2 (wd w.val[i]!, wd w.val[n.val + i]!) ⦄ := by
  unfold Rounds.list_loop
  refine range_loop _ n (fun k (a : alloc.vec.Vec S2) => a.length = k ∧
    ∀ i < k, toE2 a.val[i]! = e2 (wd w.val[i]!, wd w.val[n.val + i]!)) _ ?_ ?_ _ _ (by simp) (by simp [ho])
  · intro i it it' v hi ⟨hl, ha⟩ e
    simp only [Rounds.list_loop.body, e, bind_tc_ok]
    step*
    refine ⟨_, rfl, by simp [out1_post, hl], fun j hj => ?_⟩
    by_cases c : j = i.val
    · subst c
      simp_lists [*]
      rfl
    · rw [← ha j (by omega), out1_post, List.getElem!_append_left _ _ _ (by scalar_tac)]
  · intro it it' a ha e
    simp only [Rounds.list_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, a, rfl, ha⟩

@[step] theorem list_spec (h : Rep I bits tr t) (n : Usize) : tr.list n ⦃ r tr' =>
    Meets (Rep I bits) (fun a v => a.val.map toE2 = List.ofFn v) r tr' ((recv (list e2 n.val)).on g t) ⦄ := by
  unfold Rounds.list
  step with double_cases n as ⟨o, ho⟩
  rcases ho with ⟨m, rfl, hm⟩ | ⟨rfl, hm⟩
  · simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step with words_cases h m as ⟨r, tr1, hr⟩
    rw [on_recv, w_list, ← hm]
    by_cases c : m.val ≤ t.rest.length
    · rw [if_pos c] at hr
      obtain ⟨w, rfl, h1, h2, h3⟩ := hr
      obtain ⟨_, e, a, rfl, hl, ha⟩ := WP.spec_imp_exists (list_loop_spec tr1 n w (by omega)
        (alloc.vec.Vec.with_capacity _ n) rfl)
      simp only [e, bind_tc_ok, WP.spec_ok, if_pos c]
      refine ⟨map_eq_ofFn hl fun i => ?_, h3⟩
      have := i.isLt
      dsimp only
      rw [rd_list, ha i i.isLt, took_word h1 h2 (by omega), took_word h1 h2 (by omega)]
    · rw [if_neg c] at hr
      obtain ⟨e, rfl⟩ := hr
      simp [c, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, Meets]
  · have := h.rest_length
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, bind_tc_ok, WP.spec_ok]
    dsimp only [WP.uncurry']
    rw [on_recv, if_neg (by rw [w_list]; scalar_tac)]
    trivial

@[step] theorem read4_spec (h : Rep I bits tr t) :
    tr.read4 ⦃ r tr' => Meets (Rep I bits) (fun a v => toE4 a = v) r tr' ((recv (map quad e4)).on g t) ⦄ := by
  unfold Rounds.read4
  step with array_cases h 4#usize as ⟨r, tr1, hr⟩
  have := meets_recv (d := map quad e4) (n := (4#usize).val) (R := fun a v => toE4 a = v) rfl hr fun w h1 => by
    rw [rd_map, e4_apply, rd_quad, rd_quad, rd_quad, rd_quad]
    have hw : w.val.length = (4#usize).val := by simp
    rw [← took_word h1 hw (by decide), ← took_word h1 hw (by decide), ← took_word h1 hw (by decide),
      ← took_word h1 hw (by decide)]
    rfl
  cases r <;> simpa [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, Meets] using this

theorem fresh_iff (l : Link) : l.Fresh ↔ l.fresh := or_comm

theorem word_within {s : ℕ} (hk : I.Rep tr.chain t.link) (hs : t.Within s) (hf : t.link.fresh) : tr.word ⦃ w tr' =>
    wd w = valAt (g t.link.next.last) 8 ∧ I.Rep tr'.chain (t.drew (g t.link.next.last) 1).link ∧
      tr'.block = tr.block ∧ tr'.block_bits = tr.block_bits ∧ tr'.taken = tr.taken ∧ tr'.rest = tr.rest ⦄ := by
  unfold Rounds.word
  step with I.squeeze_fresh hk ((fresh_iff _).2 hf) hs.msg_le (hs.next_lt hf) as ⟨w, c, h1, h2⟩
  exact ⟨h1, h2⟩

@[step] theorem word_spec (h : Rep I bits tr t) (hl : Left 1 t) :
    tr.word ⦃ w tr' => Gives I bits (fun a v => wd a = v) w tr' (Ref.word.on g t) ⦄ := by
  by_cases hf : t.link.fresh
  · refine WP.spec_mono (word_within h.link h.fits hf) ?_
    rintro ⟨w, tr'⟩ ⟨h1, h2, h3, h4, h5, h6⟩
    dsimp only [WP.uncurry'] at *
    rw [on_word_fresh hf]
    exact ⟨h1, h2, h3 ▸ h.block, h4 ▸ h.bits, h5 ▸ h.taken, h6 ▸ h.rest, h.fits.drew hf _ _, h.size⟩
  · have hr := Left.read_lt (n := 0) hl hf
    unfold Rounds.word
    step with I.squeeze_next h.link (fun x => hf ((fresh_iff _).1 x)) hr as ⟨w, c, h1, h2⟩
    rw [on_word_open hf hr]
    exact ⟨h1.trans (by simp only [valAt, dif_pos hr]), h2, h.block, h.bits, h.taken, h.rest, h.fits.more _, h.size⟩

theorem Gives.some {α A : Type} {R : α → A → Prop} {x : α} {o : Option (A × Tx)} (h : Gives I bits R x tr o) :
    ∃ y t', o = Option.some (y, t') ∧ R x y ∧ Rep I bits tr t' := by
  cases o with
  | none => exact h.elim
  | some y => exact ⟨y.1, y.2, rfl, h⟩

@[step] theorem chal_spec (h : Rep I bits tr t) (hl : Left 2 t) :
    tr.chal ⦃ z tr' => Gives I bits (fun a v => toE2 a = v) z tr' (Ref.chal.on g t) ⦄ := by
  unfold Rounds.chal
  step with word_spec h (hl.mono (by omega)) as ⟨a, tr1, ha⟩
  obtain ⟨x, t1, e1, rfl, h1⟩ := ha.some
  step with word_spec h1 (left_word e1 hl) as ⟨b, tr2, hb⟩
  obtain ⟨y, t2, e2, rfl, h2⟩ := hb.some
  simp only [Ref.chal, Act.on_bind, e1, e2, Option.bind_some, Act.on_pure]
  exact ⟨rfl, h2⟩

theorem chals_loop_spec (h : Rep I bits tr t) (n : Usize) (hl : Left (2 * n.val) t)
    (out : alloc.vec.Vec S2) (ho : out.val = []) : Rounds.chals_loop ⟨0#usize, n⟩ tr out ⦃ y =>
      ∃ (tr' : outer.rounds.Rounds) (a : alloc.vec.Vec S2),
        y = (tr'.chain, tr'.block, tr'.block_bits, tr'.taken, tr'.rest, a) ∧
        Gives I bits (fun a v => a.val.map toE2 = v ∧ a.length = n.val) a tr' ((Ref.chals n.val).on g t) ⦄ := by
  unfold Rounds.chals_loop
  refine range_loop (σ := outer.rounds.Rounds × alloc.vec.Vec S2) _ n (fun k s => ∃ t', (Ref.chals k).on g t =
    some (s.2.val.map toE2, t') ∧ s.2.length = k ∧ Rep I bits s.1 t') _ ?_ ?_ _ _ (by simp) ⟨t, by simp [ho]; rfl, by simp [ho], h⟩
  · rintro i it it' ⟨tr1, v⟩ hi ⟨t1, e1, l1, h1⟩ e
    simp only [Rounds.chals_loop.body, e, bind_tc_ok]
    have hl1 : Left 2 t1 := left_chals e1 (hl.mono (by omega))
    step with chal_spec h1 hl1 as ⟨z, tr2, hz⟩
    obtain ⟨y, t2, e2, rfl, h2⟩ := hz.some
    step as ⟨v1, hv⟩
    refine ⟨_, rfl, t2, ?_, by simp [hv, l1], h2⟩
    rw [Ref.chals] at e1
    simp only [Ref.chals, times, Act.on_bind, e1, e2, Option.bind_some, Act.on_pure, hv, List.map_append, List.map_singleton]
  · rintro it it' ⟨tr1, v⟩ ⟨t1, e1, l1, h1⟩ e
    simp only [Rounds.chals_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, tr1, v, rfl, by rw [e1]; exact ⟨⟨rfl, l1⟩, h1⟩⟩

@[step] theorem chals_spec (h : Rep I bits tr t) (n : Usize) (hl : Left (2 * n.val) t) : tr.chals n ⦃ z tr' =>
    Gives I bits (fun a v => a.val.map toE2 = v ∧ a.length = n.val) z tr' ((Ref.chals n.val).on g t) ⦄ := by
  unfold Rounds.chals
  obtain ⟨_, e, tr', a, rfl, ha⟩ := WP.spec_imp_exists (chals_loop_spec h n hl (alloc.vec.Vec.with_capacity _ n) rfl)
  simp only [e, bind_tc_ok]
  exact (WP.spec_ok _).2 ha

theorem block_word_spec (tr : outer.rounds.Rounds) (i : Usize) :
    tr.block_word i ⦃ x => x.val = (tr.block.val.map (·.val)).getD i.val 0 ⦄ := by
  unfold Rounds.block_word
  dsimp only
  split
  · step as ⟨x, hx⟩
    have hi : i.val < tr.block.val.length := by scalar_tac
    simp [hx, List.getD_eq_getElem?_getD, hi]
  · have hi : tr.block.val.length ≤ i.val := by scalar_tac
    simp [List.getD_eq_getElem?_getD, hi]

@[step] theorem nonce_spec (h : Rep I bits tr t) (gv : U32) (h0 : gv.val ≠ 0) (hw : gv.val % 64 ≤ 58) :
    tr.nonce gv ⦃ r tr' => Meets (Rep I bits) (fun _ _ => True) r tr' ((Ref.grind gv.val).on g t) ⦄ := by
  unfold Rounds.nonce
  have hb : tr.block.length = t.block.length := by rw [← h.block, wds_length]
  have ht := h.taken
  have f1 := h.size
  have f2 := h.fits.taken
  step as ⟨wi, hwi⟩
  have hwd : wi.val = width gv.val := by rw [hwi, width, if_neg h0]; rfl
  have hw1 : 5 ≤ wi.val ∧ wi.val ≤ 64 := by rw [hwi, Math.Field.nonceWidthN]; split <;> omega
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i3, hi3⟩
  rw [on_grind h0]
  split
  · have : t.short gv.val := ⟨h0, by scalar_tac⟩
    simp [this, Meets]
  · have hs : ¬ t.short gv.val := fun x => by have := x.2; scalar_tac
    step as ⟨i4, hi4⟩
    step with block_word_spec as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    step as ⟨i7, hi7⟩
    step with block_word_spec as ⟨i8, hi8⟩
    step as ⟨i9, hi9, _⟩
    step as ⟨both, hboth⟩
    step as ⟨i10, hi10⟩
    step as ⟨i11, hi11, _⟩
    step as ⟨i12, hi12⟩
    step as ⟨i13, hi13⟩
    step as ⟨i14, hi14, _⟩
    step as ⟨x, hx⟩
    have hall : ∀ y ∈ tr.block.val.map (·.val), y < 2 ^ 64 := by
      simp only [List.mem_map]; rintro _ ⟨y, _, rfl⟩; exact y.bv.isLt
    have h8 : i8.val < 2 ^ 64 := by
      rw [hi8, List.getD_eq_getElem?_getD]
      cases e : (tr.block.val.map (·.val))[i7.val]? with
      | none => simp
      | some y => exact hall y (List.mem_of_getElem? e)
    have hn : wd x = t.nonceWord gv.val := by
      have h9 : i9.val = i8.val <<< 64 := by
        rw [hi9, Nat.mod_eq_of_lt]
        rw [Nat.shiftLeft_eq, show U128.size = 2 ^ 64 * 2 ^ 64 by simp [U128.size, U128.numBits]]
        exact Nat.mul_lt_mul_of_pos_right h8 (by norm_num)
      have h12 : i12.val = i11.val % 2 ^ 64 := by rw [hi12, UScalar.cast_val_eq]; rfl
      have key := nonce_bits _ hall tr.taken.val wi.val hw1.2
      apply Fin.ext
      rw [Tx.nonceWord, Fin.val_ofNat, ← h.block, wds_vals, ← ht, ← hwd, ← key, wd_val, hx, UScalar.val_and, h12, hi11,
        hboth, UScalar.val_or, h9, hi5, hi8, hi7, hi6, hi4, hi10, hi14, hi13, show U64.rMax = 2 ^ 64 - 1 by simp [U64.rMax]]
      exact (Nat.mod_eq_of_lt (lt_of_le_of_lt Nat.and_le_right (lt_of_le_of_lt (Nat.shiftRight_le _ _) (by norm_num)))).symm
    step with I.absorb x h.link (by have := h.fits.msg; omega) as ⟨c1, hc1⟩
    have hk : I.Rep c1 (t.nonced gv.val).link := by
      rw [hn] at hc1
      simpa only [Tx.nonced, if_neg h0] using hc1
    have hwi := Tx.Within.nonced h.fits h0 hs
    step with word_within (tr := { tr with chain := c1, taken := i1 }) hk hwi (fresh_nonced h0 t)
      as ⟨w, tr1, w1, w2, w3, w4, w5, w6⟩
    step as ⟨w', hw'⟩
    step as ⟨b1, hb1⟩
    have hw'' : w' = w := by simpa using hw'
    rw [hw'', ← wd_val, w1] at hb1
    rw [check_eq]
    cases b1
    · have : ¬ passes gv.val (valAt (g (t.nonced gv.val).link.next.last) 8).val := fun x => by simpa using hb1.2 x
      simp [this, Meets]
    · simp only [if_true, bind_tc_ok, WP.spec_ok]
      dsimp only [WP.uncurry']
      rw [if_pos ⟨hs, hb1.1 rfl⟩]
      refine ⟨trivial, w2, w3 ▸ h.block, w4 ▸ h.bits, ?_, w6 ▸ h.rest, hwi.drew (fresh_nonced h0 t) _ _, h.size⟩
      show tr1.taken.val = t.taken + width gv.val
      rw [w5, ← hwd]
      scalar_tac

@[step] theorem pow_spec (h : Rep I bits tr t) (deg : U32) :
    tr.pow deg ⦃ r tr' => Meets (Rep I bits) (fun _ _ => True) r tr' ((Ref.grind (powG deg.val)).on g t) ⦄ := by
  unfold Rounds.pow
  step as ⟨gv, hg⟩
  have hc : Nat.clog 2 deg.val ≤ 32 := (Nat.clog_le_iff_le_pow (by omega)).2 (by scalar_tac)
  rw [← hg]
  exact nonce_spec h gv (by rw [hg, powG]; omega) (by rw [hg, powG]; omega)

@[step] theorem finish_spec (h : Rep I bits tr t) :
    tr.finish ⦃ r => Meets (Rep I bits) (fun _ _ => True) r tr ((need (t.taken = bits ∧ t.rest = [])).on g t) ⦄ := by
  unfold Rounds.finish
  have h1 := h.taken
  have h2 := h.bits
  have h3 := h.rest_length
  rw [on_need]
  split
  · rw [if_neg (by intro x; scalar_tac)]
    simp [Meets]
  · step as ⟨b, hb⟩
    split
    · rw [if_pos ⟨by scalar_tac, List.eq_nil_of_length_eq_zero (by simp_all)⟩]
      exact ⟨trivial, h⟩
    · rw [if_neg (by intro x; simp_all)]
      simp [Meets]

open aggregate_verify.outer.rounds.Rounds.Insts.Aggregate_verifyOuterKeccak_layersFrontTxS2

theorem front_read (h : Rep I bits tr t) :
    Rounds.Insts.Aggregate_verifyOuterKeccak_layersFrontTxS2.read tr ⦃ r tr' => Meets (Rep I bits) (fun a v => toE2 a = v) r tr' (Ref.read.on g t) ⦄ := by
  unfold Rounds.Insts.Aggregate_verifyOuterKeccak_layersFrontTxS2.read
  step with array_cases h 2#usize as ⟨r, tr1, hr⟩
  have := meets_recv (d := Decode.elem e2) (n := (2#usize).val) (R := fun a v => toE2 a = v) rfl hr fun w h1 => by
    have hw : w.val.length = (2#usize).val := by simp
    rw [rd_elem, ← took_word h1 hw (by decide), ← took_word h1 hw (by decide)]
    rfl
  cases r <;> simpa [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, Meets, Ref.read] using this

theorem front_chal (h : Rep I bits tr t) (hl : Left 2 t) :
    chal tr ⦃ r tr' => Meets (Rep I bits) (fun a v => toE2 a = v) r tr' (Ref.chal.on g t) ⦄ := by
  unfold chal
  step with chal_spec h hl as ⟨z, tr1, hz⟩
  exact hz

theorem front_pow (h : Rep I bits tr t) (deg : U32) :
    pow tr deg ⦃ r tr' => Meets (Rep I bits) (fun _ _ => True) r tr' ((Ref.grind (powG deg.val)).on g t) ⦄ := by
  exact pow_spec h deg

theorem front_read_list (h : Rep I bits tr t) (n : Usize) : read_list tr n ⦃ r tr' =>
    Meets (Rep I bits) (fun a v => a.val.map toE2 = List.ofFn v) r tr' ((recv (list e2 n.val)).on g t) ⦄ := by
  exact list_spec h n

end Refine.Aggregate.Rounds
