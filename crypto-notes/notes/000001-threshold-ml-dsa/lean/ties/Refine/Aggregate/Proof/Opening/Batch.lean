import Refine.Aggregate.Proof.Opening.Round
import Refine.Aggregate.Proof.Opening.Switch
open Aggregate.Iop.Compile Aggregate.Iop.Fields Aggregate.Reader Refine.Aggregate.Field Refine.Aggregate.Math Refine.Aggregate.Rounds aggregate_verify.outer.params aggregate_verify.outer.rounds aggregate_verify.outer.steps

namespace Refine.Aggregate.Opening
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading aggregate_verify
open Refine.Aggregate.Math.Opening Refine.Aggregate.Math.Rows Refine.Aggregate.Math.Steps
open Aggregate.Iop.Fields (K E2 E4)
open Refine.Aggregate.Rounds (Rep Gives)

noncomputable def rowRound (k : ℕ) (τk claim : E2) : Act (E2 × E2) :=
  if 5 ≤ k then do
    let (c, r) ← Ref.round (two e2) 3
    pure (claim + r * (r + 1) * c.2 + (r + τk) * c.1, r)
  else do
    let (c, r) ← Ref.round (three e2) 4
    pure (c.1 + r * (claim + c.2.1 + c.2.2) + r ^ 2 * c.2.1 + r ^ 3 * c.2.2, r)

noncomputable def rows (m : ℕ) (τ : ℕ → E2) (ρ : E2) : Act ((ℕ → E2) × E4 × E4 × E4) := do
  let st ← Ref.rowRounds τ m (0, τ)
  let v ← recv ((map quad e4).pair ((map quad e4).pair (map quad e4)))
  need (wl τ st.2 * lam ρ (v.1 * v.2.1 + v.2.2) = st.1)
  pure (st.2, v)

noncomputable def opening (b : Cls) (bits : ℕ) (id st proof : List Word) : Option Tx :=
  let m := (bits + 63) / 64
  if m ≤ proof.length ∧ Nat.ofDigits (2 ^ 64) ((proof.take m).map Fin.val) < 2 ^ bits then
    some ⟨⟨b, none, 0, 0, id ++ 0 :: st.tail⟩, proof.take m, 0, proof.drop m, fun _ _ => none, fun _ => none⟩
  else none

noncomputable def head : Act (Dig × (Fin 5 → E2 × E2) × (Fin 5 → E2 × E2)) := do
  let _ ← recv Decode.word
  let root ← recv quad
  let pt ← Ref.points
  let hv ← recv (Decode.points e2 5)
  pure (root, pt, hv)

def Pinned (S : Sys K E2 E4) : Prop := S.β = β ∧ ∀ ρ e, S.lam ρ e = lam ρ e

section Calls
variable {α ε σ A : Type} {Rp : σ → Tx → Prop} {R : α → A → Prop} {o : Option (A × Tx)}

theorem batch_cases {r : core.result.Result α ε} {s : σ} (h : Meets Rp R r s o) :
    (∃ e, r = .Err e ∧ o = none) ∨ ∃ x y t, r = .Ok x ∧ o = some (y, t) ∧ R x y ∧ Rp s t := by
  rcases r with x | e
  · obtain ⟨y, t, e, h⟩ := meets_ok.1 h
    exact .inr ⟨x, y, t, rfl, e, h⟩
  · exact .inl ⟨e, rfl, meets_err.1 h⟩

theorem batch_ok (x : α) : core.result.Result.Insts.CoreOpsTry.branch (E := ε) (.Ok x) = ok (.Continue x) := rfl
theorem batch_err (e : ε) : core.result.Result.Insts.CoreOpsTry.branch (T := α) (.Err e) = ok (.Break (.Err e)) := rfl
theorem batch_residual (e : ε) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
    α (core.convert.FromSame ε) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

end Calls

theorem batch_high {k : ℕ} (h : 5 ≤ k) (τk claim : E2) : rowRound k τk claim = recv (two e2) >>= fun c =>
    Ref.grind (powG 3) >>= fun _ => Ref.chal >>= fun r => pure (claim + r * (r + 1) * c.2 + (r + τk) * c.1, r) := by
  rw [rowRound, if_pos h, round_eq]
  simp only [bind_assoc, pure_bind]

theorem batch_low {k : ℕ} (h : ¬ 5 ≤ k) (τk claim : E2) : rowRound k τk claim = recv (three e2) >>= fun c =>
    Ref.grind (powG 4) >>= fun _ => Ref.chal >>= fun r =>
      pure (c.1 + r * (claim + c.2.1 + c.2.2) + r ^ 2 * c.2.1 + r ^ 3 * c.2.2, r) := by
  rw [rowRound, if_neg h, round_eq]
  simp only [bind_assoc, pure_bind]

theorem batch_rounds_succ (τ : ℕ → E2) (k : ℕ) (st : E2 × (ℕ → E2)) : Ref.rowRounds τ (k + 1) st =
    rowRound k (τ k) st.1 >>= fun x => Ref.rowRounds τ k (x.1, Function.update st.2 k x.2) := by
  rw [Ref.rowRounds, rowRound]
  split <;> simp only [bind_assoc, pure_bind]

theorem batch_rows (m : ℕ) (τ : ℕ → E2) (ρ : E2) : rows m τ ρ = Ref.rowRounds τ m (0, τ) >>= fun st =>
    recv (map quad e4) >>= fun a => recv (map quad e4) >>= fun b => recv (map quad e4) >>= fun c =>
      need (wl τ st.2 * lam ρ (a * b + c) = st.1) >>= fun _ => pure (st.2, a, b, c) := by
  simp only [rows, recv_pair, bind_assoc, pure_bind]

theorem batch_chals_add (a b : ℕ) :
    Ref.chals (a + b) = Ref.chals a >>= fun x => Ref.chals b >>= fun y => pure (x ++ y) := times_add _ a b

theorem batch_chals_one : Ref.chals 1 = Ref.chal >>= fun x => pure [x] := times_one _

theorem batch_steps {S : Sys K E2 E4} (hp : Pinned S) (rp : ℕ → E2) (s : Fin 64 → E2) (hm : S.ly.m ≤ 35)
    (hsl : S.ly.sl ≤ 30) (hg : S.gm ≠ 0) : Ref.steps456 S rp s =
      Ref.grind (powG (S.ly.m + 7)) >>= fun _ => Ref.chals 6 >>= fun a => Ref.chals S.ly.m >>= fun b =>
      Ref.chal >>= fun c =>
      let δ : ℕ → E2 := pt0 fun i : Fin (S.ly.m + 7) => Aggregate.Reader.pt (a ++ b ++ [c]) i
      rows S.ly.m (drop 6 δ) (drop 6 δ S.ly.m) >>= fun x =>
      Ref.grind S.gm >>= fun _ => Ref.chals 2 >>= fun d => Ref.chal >>= fun e => Ref.chals S.ly.sl >>= fun f =>
      Ref.chals 2 >>= fun h =>
      let rs : ℕ → E2 := pt0 fun i : Fin (S.ly.sl + 5) => Aggregate.Reader.pt (d ++ [e] ++ f ++ h) i
      pure (S.switchClaim δ s + drop 3 rs S.ly.sl * S.rowClaim rs (rs 2) x.2 +
          drop 3 rs (S.ly.sl + 1) * S.stClaim (drop 3 rs),
        S.om0 δ rp x.1 rs (rs 2) (drop 3 rs) (drop 3 rs S.ly.sl) (drop 3 rs (S.ly.sl + 1))) := by
  have c1 : Ref.chals (S.ly.m + 7) = Ref.chals 6 >>= fun a => Ref.chals S.ly.m >>= fun b =>
      Ref.chal >>= fun c => pure (a ++ b ++ [c]) := by
    rw [show S.ly.m + 7 = 6 + S.ly.m + 1 by omega, batch_chals_add, batch_chals_add, batch_chals_one]
    simp only [bind_assoc, pure_bind]
  have c2 : Ref.chals (S.ly.sl + 5) = Ref.chals 2 >>= fun d => Ref.chal >>= fun e => Ref.chals S.ly.sl >>= fun f =>
      Ref.chals 2 >>= fun h => pure (d ++ [e] ++ f ++ h) := by
    rw [show S.ly.sl + 5 = 2 + 1 + S.ly.sl + 2 by omega, batch_chals_add, batch_chals_add, batch_chals_add,
      batch_chals_one]
    simp only [bind_assoc, pure_bind]
  rw [Ref.steps456, ground_eq (powG_ne_zero _) _ (by rw [w_reads]; omega), ground_eq hg _ (by rw [w_reads]; omega)]
  simp only [pull_reads, c1, c2, rows, hp.2, bind_assoc, pure_bind]

theorem batch_table (r : List S2) {n : ℕ} {f : ℕ → E2} (h : Agree n (l2 r) f) :
    Agree (2 ^ n) (Field.eqTab 1 r.length (pt2 r)) (eqv n f) := by
  refine h.table (r := l2 r) ⟨by simp [Field.length_eqTab], fun i hi => ?_⟩
  rw [List.length_map] at hi ⊢
  exact (Field.pt_eqTab 1 _ hi).trans (one_mul _)

theorem batch_agree {n : ℕ} {l : List E2} {f : ℕ → E2} (h : (pt0 fun j : Fin n => Aggregate.Reader.pt l j) = f) (hl : l.length = n) :
    Agree n l f := by
  rw [← h, pt0_pt hl, ← hl]
  exact agree_self l

theorem batch_first {m : ℕ} {a b : List E2} {c : E2} {δ : ℕ → E2}
    (h : (pt0 fun j : Fin (m + 7) => Aggregate.Reader.pt (a ++ b ++ [c]) j) = δ) (ha : a.length = 6) (hb : b.length = m) :
    Agree 6 a δ ∧ Agree m b (drop 6 δ) ∧ c = drop 6 δ m := by
  have e := (batch_agree h (by simp [ha, hb]; omega)).2
  refine ⟨⟨ha, fun i hi => ?_⟩, ⟨hb, fun i hi => ?_⟩, ?_⟩
  · rw [← e i (by omega), List.append_assoc, pt_append, if_pos (by omega)]
  · rw [drop, ← e _ (by omega), pt_append, if_pos (by simp; omega), pt_append, if_neg (by omega)]
    congr 1; omega
  · rw [drop, ← e _ (by omega), pt_append, if_neg (by simp; omega)]
    simp [ha, hb, Aggregate.Reader.pt]

theorem batch_second {n : ℕ} {a b d : List E2} {c : E2} {ρ : ℕ → E2}
    (h : (pt0 fun j : Fin (n + 5) => Aggregate.Reader.pt (a ++ [c] ++ b ++ d) j) = ρ) (ha : a.length = 2) (hb : b.length = n)
    (hd : d.length = 2) : Agree 2 a ρ ∧ c = ρ 2 ∧ Agree n b (drop 3 ρ) ∧ Agree 2 d (drop n (drop 3 ρ)) := by
  have e := (batch_agree h (by simp [ha, hb, hd]; omega)).2
  refine ⟨⟨ha, fun i hi => ?_⟩, ?_, ⟨hb, fun i hi => ?_⟩, ⟨hd, fun i hi => ?_⟩⟩
  · rw [← e i (by omega), List.append_assoc, List.append_assoc, pt_append, if_pos (by omega)]
  · rw [← e 2 (by omega), List.append_assoc, List.append_assoc, pt_append, if_neg (by omega), ha]
    rfl
  · rw [drop, ← e _ (by omega), pt_append, if_pos (by simp; omega), pt_append, if_neg (by simp; omega)]
    congr 1; simp; omega
  · rw [drop, drop, ← e _ (by omega), pt_append, if_neg (by simp; omega)]
    congr 1; simp; omega

theorem batch_short (v : Vec S2) {n : ℕ} (h : v.val.length = n) (hn : n ≤ 31) : (alloc.vec.Vec.deref v).length ≤ 31 := by
  rw [Slice.length, switch_deref, h]
  exact hn

theorem batch_points {B : Type} {t : Tx} (h : t.link.fresh) (k : (Fin 5 → E2 × E2) → Act B) (g) :
    (Ref.points >>= k).on g t = (points >>= k).on g t := by
  rw [Act.on_bind, Act.on_bind, show Ref.points.on g t = points.on g t from congrArg (Calls.on g) (points_eq h)]

theorem batch_head : head = Ref.words 1 >>= fun _ => recv quad >>= fun root => Ref.points >>= fun pt =>
    recv (Decode.points e2 5) >>= fun hv => pure (root, pt, hv) := by
  simp only [head, recv_eq Decode.word, via, w_word, bind_assoc, pure_bind]

variable [X : aggregate_verify.Ext] {g : Cell Srt → Val} {I : Implements X g} {bits : ℕ} {tr : outer.rounds.Rounds} {t : Tx}

@[step] theorem row_round_spec (h : Rounds.Rep I bits tr t) (k : Usize) (τk claim : S2) :
    row_round tr k τk claim ⦃ r tr' => Meets (Rounds.Rep I bits) (fun x y => toE2 x.1 = y.1 ∧ toE2 x.2 = y.2) r tr'
      ((rowRound k.val (toE2 τk) (toE2 claim)).on g t) ⦄ := by
  unfold row_round
  generalize ho : (rowRound k.val (toE2 τk) (toE2 claim)).on g t = o
  split
  · rw [batch_high (by scalar_tac)] at ho
    step with read_two_spec h as ⟨r, tr1, h1⟩
    rcases batch_cases h1 with ⟨e, rfl, e1⟩ | ⟨c, _, t1, rfl, e1, rfl, k1⟩
    · rw [on_bind_none e1] at ho
      simp [batch_err, batch_residual, ← ho, Meets]
    rw [on_bind_some e1] at ho
    clear h1
    simp only [batch_ok, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    step with pow_spec k1 3#u32 as ⟨r, tr2, h2⟩
    rcases batch_cases h2 with ⟨e, rfl, e2⟩ | ⟨_, _, t2, rfl, e2, -, k2⟩
    · replace e2 : (Ref.grind (powG 3)).on g t1 = none := e2
      rw [on_bind_none e2] at ho
      simp [batch_err, batch_residual, ← ho, Meets]
    replace e2 : (Ref.grind (powG 3)).on g t1 = some (_, t2) := e2
    rw [on_bind_some e2] at ho
    clear h2
    simp only [batch_ok, bind_tc_ok]
    step with chal_spec k2 ((left_grind (powG_ne_zero 3) e2).mono (by omega)) as ⟨z, tr3, h3⟩
    obtain ⟨_, t3, e3, rfl, k3⟩ := h3.some
    rw [on_bind_some e3] at ho
    clear h3
    step*
    refine meets_ok.2 ⟨_, _, ho.symm, ⟨?_, rfl⟩, k3⟩
    simp [*]
  · rw [batch_low (by scalar_tac)] at ho
    step with read_three_spec h as ⟨r, tr1, h1⟩
    rcases batch_cases h1 with ⟨e, rfl, e1⟩ | ⟨c, _, t1, rfl, e1, rfl, k1⟩
    · rw [on_bind_none e1] at ho
      simp [batch_err, batch_residual, ← ho, Meets]
    rw [on_bind_some e1] at ho
    clear h1
    simp only [batch_ok, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    step as ⟨w, hw⟩
    step with pow_spec k1 4#u32 as ⟨r, tr2, h2⟩
    rcases batch_cases h2 with ⟨e, rfl, e2⟩ | ⟨_, _, t2, rfl, e2, -, k2⟩
    · replace e2 : (Ref.grind (powG 4)).on g t1 = none := e2
      rw [on_bind_none e2] at ho
      simp [batch_err, batch_residual, ← ho, Meets]
    replace e2 : (Ref.grind (powG 4)).on g t1 = some (_, t2) := e2
    rw [on_bind_some e2] at ho
    clear h2
    simp only [batch_ok, bind_tc_ok]
    step with chal_spec k2 ((left_grind (powG_ne_zero 4) e2).mono (by omega)) as ⟨z, tr3, h3⟩
    obtain ⟨_, t3, e3, rfl, k3⟩ := h3.some
    rw [on_bind_some e3] at ho
    clear h3
    step*
    refine meets_ok.2 ⟨_, _, ho.symm, ⟨?_, rfl⟩, k3⟩
    dsimp only
    rw [← row_low]
    simp [*]

@[step] theorem row_rounds_spec (h : Rounds.Rep I bits tr t) (tau : Slice S2) {m : ℕ} {τ : ℕ → E2} (ht : Agree m (l2 tau.val) τ) :
    row_rounds tr tau ⦃ r tr' => Meets (Rounds.Rep I bits) (fun x y => toE2 x.1 = y.1 ∧ Agree m (l2 x.2.val) y.2) r tr'
      ((Ref.rowRounds τ m (0, τ)).on g t) ⦄ := by
  unfold row_rounds row_rounds_loop
  have hm : tau.val.length = m := by simpa using ht.1
  step with alloc.slice.Slice.to_vec_spec subfield.S2.Insts.CoreCloneClone tau (fun x _ => Field.S2_clone_eq x) as ⟨rx, hrx⟩
  refine loop.spec_decr_nat (fun (x : outer.rounds.Rounds × S2 × Vec S2 × Usize) => x.2.2.2.val) (fun x => x.2.2.2.val ≤ m ∧
    ∃ t1 ρ, (Ref.rowRounds τ m (0, τ)).on g t = (Ref.rowRounds τ x.2.2.2.val (toE2 x.2.1, ρ)).on g t1 ∧
      Rounds.Rep I bits x.1 t1 ∧ Agree m (l2 x.2.2.1.val) ρ) _ _ _ ?_ ⟨by simp [hm], t, τ, by simp [hm], h, ?_⟩
  · rintro ⟨tr1, claim, v, k⟩ ⟨hk, t1, ρ, eq, h1, hv⟩
    dsimp only at hk eq h1 hv
    simp only [row_rounds_loop.body]
    have hvl : v.val.length = m := by simpa using hv.1
    split
    · step as ⟨k1, hk1⟩
      step as ⟨s, hs⟩
      have es : toE2 s = τ k1.val := by rw [hs, ← ht.2 _ (by scalar_tac), switch_pt]
      rw [show k.val = k1.val + 1 by scalar_tac, batch_rounds_succ, ← es] at eq
      step with row_round_spec h1 k1 s claim as ⟨r, tr2, h2⟩
      rcases batch_cases h2 with ⟨e, rfl, e2⟩ | ⟨⟨c, z⟩, y, t2, rfl, e2, ⟨hy1, hy2⟩, h2⟩
      · simp [batch_err, batch_residual, eq, on_bind_none e2, Meets]
      simp only [batch_ok, bind_tc_ok]
      rw [on_bind_some e2, ← hy1, ← hy2] at eq
      step*
      refine ⟨by scalar_tac, ⟨t2, _, eq, h2, ?_⟩, by scalar_tac⟩
      simpa [index_mut_back_post, List.map_set] using hv.set (k := k1.val) (toE2 z)
    · simp only [spec_ok, uncurry'_pair]
      rw [show k.val = 0 by scalar_tac, Ref.rowRounds] at eq
      exact meets_ok.2 ⟨_, _, eq, ⟨rfl, hv⟩, h1⟩
  · subst hrx
    exact ht

@[step] theorem rows_spec (h : Rounds.Rep I bits tr t) (tau : Slice S2) (rho : S2) {m : ℕ} {τ : ℕ → E2}
    (ht : Agree m (l2 tau.val) τ) (hm : 5 ≤ m) :
    outer.steps.rows tr tau rho ⦃ r tr' => Meets (Rounds.Rep I bits) (fun x y => Agree m (l2 x.1.val) y.1 ∧
      (toE4 x.2.val[0]!, toE4 x.2.val[1]!, toE4 x.2.val[2]!) = y.2) r tr' ((rows m τ (toE2 rho)).on g t) ⦄ := by
  unfold outer.steps.rows
  generalize ho : (rows m τ (toE2 rho)).on g t = o
  rw [batch_rows] at ho
  have htl : tau.val.length = m := by simpa using ht.1
  step with row_rounds_spec h tau ht as ⟨r, tr1, h1⟩
  rcases batch_cases h1 with ⟨e, rfl, e1⟩ | ⟨⟨claim, rx⟩, st, t1, rfl, e1, ⟨hc, hx⟩, k1⟩
  · rw [on_bind_none e1] at ho
    simp [batch_err, batch_residual, ← ho, Meets]
  rw [on_bind_some e1] at ho
  clear h1
  simp only [batch_ok, bind_tc_ok]
  dsimp only at hc hx
  have hxl : rx.val.length = m := by simpa using hx.1
  step with read4_spec k1 as ⟨r, tr2, h2⟩
  rcases batch_cases h2 with ⟨e, rfl, e2⟩ | ⟨a, _, t2, rfl, e2, rfl, k2⟩
  · rw [on_bind_none e2] at ho
    simp [batch_err, batch_residual, ← ho, Meets]
  rw [on_bind_some e2] at ho
  clear h2
  simp only [batch_ok, bind_tc_ok]
  step with read4_spec k2 as ⟨r, tr3, h3⟩
  rcases batch_cases h3 with ⟨e, rfl, e3⟩ | ⟨b, _, t3, rfl, e3, rfl, k3⟩
  · rw [on_bind_none e3] at ho
    simp [batch_err, batch_residual, ← ho, Meets]
  rw [on_bind_some e3] at ho
  clear h3
  simp only [batch_ok, bind_tc_ok]
  step with read4_spec k3 as ⟨r, tr4, h4⟩
  rcases batch_cases h4 with ⟨e, rfl, e4⟩ | ⟨c, _, t4, rfl, e4, rfl, k4⟩
  · rw [on_bind_none e4] at ho
    simp [batch_err, batch_residual, ← ho, Meets]
  rw [on_bind_some e4] at ho
  clear h4
  simp only [batch_ok, bind_tc_ok]
  simp only [check_eq]
  step* 19
  step as ⟨found, hfound⟩
  step as ⟨q, hq⟩
  have key : toE2 found = _root_.Aggregate.Iop.wl τ st.2 * lam (toE2 rho) (toE4 a * toE4 b + toE4 c) := by
    rw [hfound, s12_post _ l_post, ← wl_eq hm ht hx, switch_pt _ (by omega), switch_pt _ (by omega), wl_post, s8_post,
      s7_post, switch_eq, switch_deref, s5_post]
    simp [*, List.slice, List.map_take]
  rw [key, hc] at hq
  rw [Act.on_bind, on_need] at ho
  cases q
  · rw [if_neg (by simpa using hq)] at ho
    simp [batch_err, batch_residual, ← ho, Meets]
  · rw [if_pos (hq.1 rfl)] at ho
    simp only [if_true, batch_ok, bind_tc_ok, spec_ok, uncurry'_pair]
    exact meets_ok.2 ⟨_, _, ho.symm, ⟨hx, by simp⟩, k4⟩

@[step] theorem batch_spec (h : Rounds.Rep I bits tr t) (k : Params) (slices : Vec S2) (stmt : Slice U64) {S : Sys K E2 E4}
    (rp : ℕ → E2) {s : Fin 64 → E2} (hS : S.Ok) (hp : Pinned S) (hl : absLayout k.lay = S.ly) (hg : k.gm.val = S.gm)
    (hst : lk stmt.val = S.stmt) (hs : l2 slices.val = List.ofFn s)
    (hb : S.ly.m ≤ 35 ∧ S.ly.sl ≤ 30 ∧ 1 ≤ S.gm % 64 ∧ S.gm < 512) :
    batch tr k slices stmt ⦃ r tr' => Meets (Rounds.Rep I bits) (BatchRel S rp) r tr' ((Ref.steps456 S rp s).on g t) ⦄ := by
  unfold batch
  generalize ho : (Ref.steps456 S rp s).on g t = o
  have hg0 : S.gm ≠ 0 := fun e => by simp [e] at hb
  have m1 : k.lay.mi.val + 5 = S.ly.m := by rw [← hl]; rfl
  have m2 : k.lay.sl.val = S.ly.sl := congrArg Layout.sl hl
  rw [batch_steps hp rp s hb.1 hb.2.1 hg0] at ho
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have v1 : i1.val = S.ly.m := by
    rw [hi1, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)]; omega
  step as ⟨i2, hi2⟩
  have v2 : i2.val = S.ly.m + 7 := by omega
  step with pow_spec h i2 as ⟨r, tr1, h1⟩
  rw [v2] at h1
  rcases batch_cases h1 with ⟨e, rfl, e1⟩ | ⟨_, _, t1, rfl, e1, -, k1⟩
  · rw [on_bind_none e1] at ho
    simp [batch_err, batch_residual, ← ho, Meets]
  rw [on_bind_some e1] at ho
  clear h1
  simp only [batch_ok, bind_tc_ok]
  have l1 := left_grind (powG_ne_zero _) e1
  step with chals_spec k1 6#usize (l1.mono (by simp)) as ⟨a, tr2, h2⟩
  obtain ⟨_, t2, e2, ⟨rfl, la⟩, k2⟩ := h2.some
  replace e2 : (Ref.chals 6).on g t1 = some (_, t2) := e2
  rw [on_bind_some e2] at ho
  clear h2
  have l2' : Left 89 t2 := left_chals e2 l1
  step with two_eq_table_spec (alloc.vec.Vec.deref a) (batch_short a la (by decide)) as ⟨delta, hdelta⟩
  step as ⟨i3, hi3⟩
  have v3 : i3.val = S.ly.m := by omega
  step with chals_spec k2 i3 (l2'.mono (by omega)) as ⟨b, tr3, h3⟩
  rw [v3] at h3
  obtain ⟨_, t3, e3, ⟨rfl, lb⟩, k3⟩ := h3.some
  rw [on_bind_some e3] at ho
  clear h3
  have l3 : Left 2 t3 := left_chals e3 (l2'.mono (by omega))
  step with chal_spec k3 l3 as ⟨rho, tr4, h4⟩
  obtain ⟨_, t4, e4, rfl, k4⟩ := h4.some
  rw [on_bind_some e4] at ho
  clear h4
  dsimp only at ho
  generalize hδ : (pt0 fun j : Fin (S.ly.m + 7) => Aggregate.Reader.pt (l2 a.val ++ l2 b.val ++ [toE2 rho]) j) = δ at ho
  have la : (l2 a.val).length = 6 := by simpa using la
  have lb : (l2 b.val).length = S.ly.m := by simpa using lb
  obtain ⟨a1, a2, a3⟩ := batch_first hδ la lb
  rw [← a3] at ho
  step with rows_spec k4 (alloc.vec.Vec.deref b) rho (by rw [switch_deref]; exact a2) (by omega) as ⟨r, tr5, h5⟩
  rcases batch_cases h5 with ⟨e, rfl, e5⟩ | ⟨⟨rx, v⟩, x, t5, rfl, e5, ⟨hx, hv⟩, k5⟩
  · rw [on_bind_none e5] at ho
    simp [batch_err, batch_residual, ← ho, Meets]
  rw [on_bind_some e5] at ho
  clear h5
  simp only [batch_ok, bind_tc_ok]
  dsimp only at hx hv
  step with nonce_spec k5 k.gm (by omega) (by have := hS.2.2.2.2.2.2.2.2.2.1; omega) as ⟨r, tr6, h6⟩
  rw [hg] at h6
  rcases batch_cases h6 with ⟨e, rfl, e6⟩ | ⟨_, _, t6, rfl, e6, -, k6⟩
  · rw [on_bind_none e6] at ho
    simp [batch_err, batch_residual, ← ho, Meets]
  rw [on_bind_some e6] at ho
  clear h6
  simp only [batch_ok, bind_tc_ok]
  have l6 := left_grind hg0 e6
  step with chals_spec k6 2#usize (l6.mono (by simp)) as ⟨rs, tr7, h7⟩
  obtain ⟨_, t7, e7, ⟨rfl, lrs⟩, k7⟩ := h7.some
  replace e7 : (Ref.chals 2).on g t6 = some (_, t7) := e7
  rw [on_bind_some e7] at ho
  clear h7
  have l7 : Left 97 t7 := left_chals e7 l6
  step with chal_spec k7 (l7.mono (by omega)) as ⟨rh, tr8, h8⟩
  obtain ⟨_, t8, e8, rfl, k8⟩ := h8.some
  rw [on_bind_some e8] at ho
  clear h8
  have l8 : Left 95 t8 := left_chal e8 l7
  step with chals_spec k8 k.lay.sl (l8.mono (by omega)) as ⟨ts, tr9, h9⟩
  rw [m2] at h9
  obtain ⟨_, t9, e9, ⟨rfl, lts⟩, k9⟩ := h9.some
  rw [on_bind_some e9] at ho
  clear h9
  have l9 : Left 4 t9 := left_chals e9 (l8.mono (by omega))
  step as ⟨lam, hlam⟩
  step with chals_spec k9 2#usize l9 as ⟨mm, tr10, h10⟩
  obtain ⟨_, t10, e10, ⟨rfl, lm⟩, k10⟩ := h10.some
  replace e10 : (Ref.chals 2).on g t9 = some (_, t10) := e10
  rw [on_bind_some e10] at ho
  clear h10
  generalize hρ : (pt0 fun j : Fin (S.ly.sl + 5) => Aggregate.Reader.pt (l2 rs.val ++ [toE2 rh] ++ l2 ts.val ++ l2 mm.val) j) = ρ at ho
  have lrs : (l2 rs.val).length = 2 := by simpa using lrs
  have lts : (l2 ts.val).length = S.ly.sl := by simpa using lts
  have lm : (l2 mm.val).length = 2 := by simpa using lm
  obtain ⟨b1, b2, b3, b4⟩ := batch_second hρ lrs lts lm
  have hcoins : Agree 64 (l2 delta.val) (eqv 6 δ) := by
    have := batch_table a.val a1
    rwa [← switch_deref a, ← show _ = _ from hdelta] at this
  step with two_eq_table_spec (alloc.vec.Vec.deref rs) (batch_short rs (by simpa using lrs) (by decide)) as ⟨tr, htr⟩
  step as ⟨w0, hw0⟩
  step as ⟨y0, hy0⟩
  step as ⟨w1, hw1⟩
  step as ⟨y1, hy1⟩
  step as ⟨w2, hw2⟩
  step as ⟨y2, hy2⟩
  step as ⟨sy, hsy⟩
  step as ⟨rw', hrw⟩
  step as ⟨sc, hsc⟩
  step with two_eq_table_spec (alloc.vec.Vec.deref ts) (batch_short ts (by simpa using lts) (by omega)) as ⟨tt, htt⟩
  step as ⟨dk, hdk⟩
  step as ⟨sz, hsz⟩
  step as ⟨dm, hdm⟩
  step as ⟨claim, hclaim⟩
  refine meets_ok.2 ⟨_, _, ho.symm, ⟨?_, ?_, toE2 rh, hlam, fun r p P hr hP => ?_⟩, k10⟩
  · have q1 : Agree 4 (l2 tr.val) (eqv 2 ρ) := by
      have := batch_table rs.val b1
      rwa [← switch_deref rs, ← show _ = _ from htr] at this
    have q2 : Agree (2 ^ S.ly.sl) (l2 tt.val) (eqv S.ly.sl (drop 3 ρ)) := by
      have := batch_table ts.val b3
      rwa [← switch_deref ts, ← show _ = _ from htt] at this
    have key := batch_claim_eq S (x := Aggregate.Circuit.xK) (fun z => hp.1 ▸ β_apply z) (toE2 rh) x.2 hcoins
      (hs ▸ agree_ofFn s) q1 q2 hS.2.2.2.2.2.2.2.1 b4
    dsimp only
    rw [← b2]
    refine Eq.trans ?_ key
    have r1 : toE2 rw' = dotS (l2 tr.val) [S.lam (toE2 rh) x.2.1, S.lam (toE2 rh) x.2.2.1, S.lam (toE2 rh) x.2.2.2] := by
      rw [hrw, switch_dot, switch_deref, hsy, ← hv, hp.2, hp.2, hp.2]
      simp [hy0 _ hlam, hy1 _ hlam, hy2 _ hlam, hw0, hw1, hw2]
    have r2 : toE2 dk = dotS (l2 tt.val) (S.stmt.map (algebraMap K E2)) := by
      rw [hdk, switch_dot, switch_deref, ← hst, List.map_map]
      rfl
    rw [hclaim, hsc, hdm, switch_dot, hsz, ← r1, ← r2, switch_deref, switch_deref, List.length_map, xE]
    simp only [Array.val_to_slice, Array.make, Array.from_val, List.map_cons, List.map_nil]
  · exact ⟨by simpa using hcoins.1, by simpa using hx.1, by simpa using lrs, by simpa using lts, by simpa using lm⟩
  · dsimp only
    rw [← b2]
    exact close_weight_eq S hS _ hcoins hr hx b1 b3 b4 hP

theorem known_words_spec (id : Array U64 8#usize) (w : U64) (stmt : Slice U64) (h1 : 1 ≤ stmt.val.length)
    (h2 : stmt.val.length ≤ 2 ^ 15) :
    known_words id w stmt ⦃ v => v.val = id.val ++ w :: stmt.val.tail ⦄ := by
  unfold known_words
  simp only [lift, bind_tc_ok]
  step as ⟨i1, hi1⟩
  step with Rust.extend_spec' core.clone.CloneU64 (fun _ => rfl) (alloc.vec.Vec.with_capacity U64 i1) id.to_slice
    (by simp [alloc.vec.Vec.with_capacity]; scalar_tac)
    as ⟨k1, hk1⟩
  step with alloc.vec.Vec.push_spec k1 w (by simp_all; scalar_tac) as ⟨k2, hk2⟩
  step as ⟨s1, hs1⟩
  step with Rust.extend_spec' core.clone.CloneU64 (fun _ => rfl) k2 s1 (by simp_all; scalar_tac) as ⟨k3, hk3⟩
  simp_all [List.drop_one]

theorem key_of_spec (I : Implements X g) (cls : U8) (known : Slice U64) (hn : I.named (byte cls) (wds known.val))
    (hl : known.val.length ≤ Nw) : key_of cls known ⦃ κ => fn κ = I.key ⦄ := by
  unfold key_of
  exact I.statement_key cls known hn hl

@[step] theorem start_spec (I : Implements X g) (k : Params) (stack : layout.Stack) (c : Claimed) (proof : Slice U64)
    (hg : Guarded k.lay.sl.val stack.lty.val c) (hsl : k.lay.sl.val ≤ 12) (hty : c.ty.val = 0) (hix : k.ix.val = 0)
    (hb : k.nonce_bits.val ≤ 2 ^ 14) (hp : proof.val.length ≤ 2 ^ 15)
    (hn : I.named (byte c.class) (wds c.id.val ++ 0 :: (wds c.stmt.val).tail)) :
    outer.steps.start k stack c proof ⦃ r =>
      match r, (opening (byte c.class) k.nonce_bits.val (wds c.id.val) (wds c.stmt.val) (wds proof.val)).bind (head.on g) with
      | .Ok x, some y => Rounds.Rep I k.nonce_bits.val x.1 y.2 ∧ (fn x.2.1, pairs5 x.2.2.1, pairs5 x.2.2.2) = y.1
      | .Err _, none => True
      | _, _ => False ⦄ := by
  unfold outer.steps.start
  generalize ho : (opening (byte c.class) k.nonce_bits.val (wds c.id.val) (wds c.stmt.val) (wds proof.val)).bind
    (head.on g) = o
  step with guards_spec k.lay stack c (by omega) as ⟨r, hr⟩
  rw [hr.2 hg]
  simp only [batch_ok, bind_tc_ok]
  obtain ⟨g1, g2, -⟩ := hg
  have g3 : 2 ^ k.lay.sl.val ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) hsl
  simp only [lift, bind_tc_ok]
  step as ⟨i1, hi1, _⟩
  step as ⟨i2, hi2⟩
  have hf : (core.convert.num.FromU64U32.from c.ty).val = c.ty.val := by
    show (c.ty.bv.setWidth 64).toNat = _
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (c.ty.bv.isLt.trans_le (by decide))]; rfl
  have z2 : i2 = 0#u64 := by
    rw [hix] at hi1
    simp at hi1 hi2
    scalar_tac
  subst z2
  step with known_words_spec c.id 0#u64 c.stmt (by omega) (by omega) as ⟨kn, hkn⟩
  have ew : wds kn.val = wds c.id.val ++ 0 :: (wds c.stmt.val).tail := by
    rw [hkn]; simp [wds, List.map_tail]; rfl
  have lk : kn.val.length = 8 + c.stmt.val.length := by
    rw [hkn, List.length_append, List.length_cons, List.length_tail]
    have : c.id.val.length = 8 := by simp
    omega
  step with key_of_spec I c.class kn.deref (by rw [Rust.deref_val, ew]; exact hn)
    (by rw [Rust.deref_val, lk]; simp only [Nw]; omega) as ⟨κ, hκ⟩
  step with new_spec I κ hκ c.class k.nonce_bits proof (by scalar_tac) as ⟨r, hn'⟩
  rcases r with tr0 | e
  swap
  · rw [opening, if_neg (by exact hn')] at ho
    simp [batch_err, batch_residual, ← ho]
  obtain ⟨hn', k0⟩ := hn'
  rw [opening, if_pos (by exact hn'), Option.bind_some, batch_head] at ho
  simp only [batch_ok, bind_tc_ok]
  have hrest : (Rounds.start (byte c.class) k.nonce_bits.val (wds proof.val)).rest.length ≤ 2 ^ 15 := by
    simp only [Rounds.start, List.length_drop, wds_length]; omega
  step with absorb_spec k0 kn.deref (.inr rfl)
    (by simp only [Rounds.start, List.length_nil, Slice.length, Rust.deref_val, lk, Nw] at hrest ⊢; omega) as ⟨trc, kc⟩
  have em : [] ++ wds kn.deref.val = wds c.id.val ++ 0 :: (wds c.stmt.val).tail := by
    rw [Rust.deref_val, ew]; rfl
  simp only [Rounds.start, em] at kc
  generalize (⟨⟨byte c.class, none, 0, 0, wds c.id.val ++ 0 :: (wds c.stmt.val).tail⟩, _, 0, _, _, _⟩ : Tx) = t0 at ho kc
  step with words_spec kc 1#usize as ⟨r, tr1, h1⟩
  rcases batch_cases h1 with ⟨e, rfl, e1⟩ | ⟨_, _, t1, rfl, e1, -, k1⟩
  · replace e1 : (Ref.words 1).on g t0 = none := e1
    rw [on_bind_none e1] at ho
    simp [batch_err, batch_residual, ← ho]
  replace e1 : (Ref.words 1).on g t0 = some (_, t1) := e1
  rw [on_bind_some e1] at ho
  clear h1
  simp only [batch_ok, bind_tc_ok]
  step with digest_spec k1 as ⟨r, tr2, h2⟩
  rcases batch_cases h2 with ⟨e, rfl, e2⟩ | ⟨root, _, t2, rfl, e2, rfl, k2⟩
  · rw [on_bind_none e2] at ho
    simp [batch_err, batch_residual, ← ho]
  rw [on_bind_some e2] at ho
  clear h2
  simp only [batch_ok, bind_tc_ok]
  have hf : t2.link.fresh := by
    rw [on_recv] at e2
    split at e2
    · rw [← (Prod.mk.inj (Option.some.inj e2)).2]
      exact fresh_took (by decide) ‹_›
    · cases e2
  rw [batch_points hf] at ho
  step with draw_spec k2 ((left_fresh hf).mono (by omega)) as ⟨r, tr3, h3⟩
  rcases batch_cases h3 with ⟨e, rfl, e3⟩ | ⟨p, _, t3, rfl, e3, rfl, k3⟩
  · rw [on_bind_none e3] at ho
    simp [batch_err, batch_residual, ← ho]
  rw [on_bind_some e3] at ho
  clear h3
  simp only [batch_ok, bind_tc_ok]
  step with halves_spec k3 as ⟨r, tr4, h4⟩
  rcases batch_cases h4 with ⟨e, rfl, e4⟩ | ⟨hv, _, t4, rfl, e4, rfl, k4⟩
  · rw [on_bind_none e4] at ho
    simp [batch_err, batch_residual, ← ho]
  rw [on_bind_some e4] at ho
  clear h4
  simp only [batch_ok, bind_tc_ok]
  simp [← ho, k4]

end Refine.Aggregate.Opening
