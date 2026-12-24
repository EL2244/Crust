import Sylvanite.Proof.Impl.ReduceForgerGo
/-! The cost of the forger layer on all paths, for any weight that is linear in ticks and meets `Runs`. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce ENNReal

namespace Sylvanite.Impl.Forger
open Final Cost Scheme Comp
variable {cx : params_ctx.Ctx} {S : Scheme Bytes (fun _ => Block) ℕ} {L : S.Last} {X : S.ClientSim}
  {E : S.Echo X} {ε : ℝ≥0∞} {K : ClientCode cx S L X E ε} {u : U128} {c : ℕ}
  {w : (timed.E ⊕ Bytes) ⊕ Srv → ℕ} {a ℓ : ℕ} {ρ : ℕ → ℕ} {α : Type}
  (hr : Runs K u w ρ ℓ) (ha : ∀ n : ℕ, w (.inl (.inl n)) ≤ a * n)
include hr ha

theorem go_last {s} (hc : c < 2 ^ 111) (wf : Wf K u c s)
    (hs : (∃ t, s = .Ready t) ∨ (∃ t m, s = .Last t m) ∨ ∃ t p k, s = .Rest t p k) :
    ((layerEnv (forgerProgram cx u) srvBelow).go (forgerProgram cx u) Env.fuel s false (255#u8, []) []).Bound
      w (ρ (kind 255#u8 s) + a * 2 ^ 17) fun o => ∃ s' x z, o = some (s', ofMsg x) ∧ Wf K u c s' ∧
        Next u 255#u8 z s (s', .Return x) := by
  obtain ⟨z, hz, ez⟩ := toMsg_some (m := []) (by simp [Cost.Short])
  obtain ⟨z', hz', -⟩ := toVec_some (l := u64s []) (by simp)
  have f : In 255#u8 z z' s ∧ isRouted s = false ∧ load z s true = 0 ∧ bump 255#u8 s = 0 ∧
      ∀ s', ¬ Edge 255#u8 s s' := by
    rcases hs with ⟨t, rfl⟩ | ⟨t, m, rfl⟩ | ⟨t, p, k, rfl⟩ <;>
      refine ⟨by simp [In], rfl, by simp [load, ez, size], by simp [bump], fun s' => ?_⟩ <;>
      cases s' <;> simp [Edge]
  obtain ⟨n, en⟩ : ∃ n, Env.fuel = n + 1 := ⟨2 ^ 64 - 1, by norm_num [Env.fuel]⟩
  rw [en]
  erw [Env.go_succ _ (forgerProgram cx u) (m := (255#u8, [])) hz hz']
  refine Bound.bind (n := 0) (P := fun _ => True) ((Bound.ask _).mono (ha 0) fun _ h => h) (fun _ _ => ?_)
    (Nat.zero_add _).le
  have := hr c s _ z z' hc wf f.1
  rw [f.2.1, f.2.2.1, f.2.2.2.1] at this
  refine Bound.bind (m := a * 2 ^ 17) this ?_ (by simp)
  rintro _ ⟨⟨s', x⟩, rfl, wf', nx⟩
  cases x with
  | Draw | Echo | Ask => exact absurd nx.2.1 (f.2.2.2.2 _)
  | Return x =>
    have : size (ofMsg x) ≤ 2 ^ 17 := by
      rcases hs with ⟨t, rfl⟩ | ⟨t, m, rfl⟩ | ⟨t, p, k, rfl⟩ <;> cases s' <;> simp only [Next] at nx
      · rw [nx.2.1 trivial]; simp [size]
      · exact nx.2.2
      · exact nx.2.1
      · exact nx.1
    exact (((Bound.ask _).mono ((ha _).trans (Nat.mul_le_mul_left _ this)) fun _ h => h).map _
      fun _ _ => ⟨s', x, z, rfl, wf', nx⟩)
  | _ => exact nx.elim

theorem finish_rest (hc : c < 2 ^ 111) {n t p k} (wf : Wf K u c (.Rest t p k)) (hn : k.val < n) :
    ((forgerLayer cx u α).finish [] n (.Rest t p k)).Bound w ((k.val + 1) * (ρ 25 + a * 2 ^ 17))
      fun o => ∃ r, o = some r ∧ r.length ≤ k.val ∧ ∀ x ∈ r, size x ≤ 2 ^ 17 := by
  induction n generalizing t p k with
  | zero => omega
  | succ n ih =>
    erw [Layer.finish.eq_2]
    refine Bound.bind (m := k.val * (ρ 25 + a * 2 ^ 17)) (go_last hr ha hc wf
      (.inr (.inr ⟨_, _, _, rfl⟩))) ?_ (by simp only [kind, Nat.succ_mul]; omega)
    rintro _ ⟨s', x, z, rfl, wf', nx⟩
    cases s' <;> simp only [Next] at nx
    dsimp only [Option.elim]
    split
    · exact ⟨[], rfl, by simp⟩
    · have h := nx.2.resolve_left ‹_›
      refine ((ih wf' (by omega)).map _ ?_).mono (Nat.mul_le_mul_right _ h) fun _ h => h
      rintro _ ⟨r, rfl, h1, h2⟩
      exact ⟨_, rfl, by simp; omega, List.forall_mem_cons.2 ⟨nx.1, h2⟩⟩

omit hr ha in
/-- The forgery is short. -/
def Output (c : ℕ) (f : Forgery) : Prop := f.1 < 2 ^ 128 ∧ f.2.1.length < 2 ^ 17 ∧
  f.2.2.length ≤ 1024 * c + 1 ∧ ∀ p ∈ f.2.2, p.1.length < 2 ^ 17 ∧ p.2.length < 2 ^ 17

omit hr ha in
theorem getD_lt (m : List Bytes) (i) {n} (h : size m ≤ n) (hn : 0 < n) : (m.getD i []).length < n := by
  induction m generalizing i n with
  | nil => simpa using hn
  | cons b m ih =>
    replace h : b.length + 1 + size m ≤ n := h
    cases i
    · simp; omega
    · exact ih _ (by omega) hn

omit hr ha in
theorem unnum_lt {b : Bytes} (h : b.length = 16) : unnum b < 2 ^ 128 := by
  have := Nat.ofDigits_lt_base_pow_length (b := 256) (l := b.map BitVec.toNat) (by omega)
    (by simp only [List.mem_map]; rintro _ ⟨x, -, rfl⟩; exact x.isLt)
  rwa [List.length_map, h] at this

theorem finish_ready (hc : c < 2 ^ 111) {t} (wf : StWf K c t) {N} (hN : 1024 * c + 3 ≤ N) {l} (hl : l = []) :
    ((forgerLayer cx u α).finish l N (.Ready t)).Bound w
      (ρ 255 + ρ 24 + (1024 * c + 1) * ρ 25 + (1024 * c + 3) * (a * 2 ^ 17))
      fun o => ∃ r, o = some r ∧ Output c (readForgery r) := by
  have z0 : Output c (readForgery []) := ⟨by decide, by decide, Nat.zero_le _, by simp [readForgery]⟩
  subst hl
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 + 1 := ⟨N - 2, by omega⟩
  erw [Layer.finish.eq_2]
  refine Bound.bind (m := ρ 24 + a * 2 ^ 17 + (1024 * c + 1) * (ρ 25 + a * 2 ^ 17))
    (go_last hr ha (s := .Ready t) hc wf (.inl ⟨_, rfl⟩)) ?_
    (by simp only [kind]; exact le_of_eq (by change ρ 255 + _ + _ = _; ring))
  rintro _ ⟨s', x, z, rfl, wf', nx⟩
  dsimp only [Option.elim]
  split
  · exact ⟨[], rfl, z0⟩
  cases s' <;> simp only [Next] at nx
  · exact absurd (nx.2.1 trivial) ‹_›
  erw [Layer.finish.eq_2]
  refine Bound.map (P := fun o => ∃ r, o = some r ∧ r.length ≤ 1024 * c + 1 ∧ ∀ x ∈ r, size x ≤ 2 ^ 17)
    (Bound.bind (go_last hr ha hc wf' (.inr (.inl ⟨_, _, rfl⟩))) ?_ le_rfl) _ ?_
  · rintro _ ⟨s', y, z, rfl, wf'', ny⟩
    cases s' <;> simp only [Next] at ny
    rename_i k
    have hk : k.val ≤ 1024 * c := by
      rcases ny.2.2 with h | ⟨b, h⟩
      · omega
      · exact wf'.1.paid b _ h
    dsimp only [Option.elim]
    split
    · exact ⟨[], rfl, by simp⟩
    · refine ((finish_rest hr ha hc wf'' (by omega)).map _ ?_).mono
        (Nat.mul_le_mul_right _ (by omega)) fun _ h => h
      rintro _ ⟨r, rfl, h1, h2⟩
      exact ⟨_, rfl, by simp; omega, List.forall_mem_cons.2 ⟨ny.2.1, h2⟩⟩
  · rintro _ ⟨r, rfl, h1, h2⟩
    refine ⟨_, rfl, unnum_lt nx.2.1, getD_lt _ _ nx.2.2 (by norm_num), by simpa [readForgery] using h1, ?_⟩
    simp only [readForgery, List.tail_cons, List.mem_map]
    rintro _ ⟨m, hm, rfl⟩
    exact ⟨getD_lt _ _ (h2 m hm) (by norm_num), getD_lt _ _ (h2 m hm) (by norm_num)⟩

omit hr ha

/-- The weight of a call with opcode `op` and `n` bytes, apart from the call that goes below. -/
def price (a ℓ : ℕ) (ρ : ℕ → ℕ) (op n : ℕ) : ℕ :=
  let e := fun k => ρ k + (ℓ + a) * (n + if op = 8 ∨ op = 9 then 307200 else 1024) + num(2 * digestWords) * a
  a * n + (e op + rest e op) + a * (if op = 1 then 2 ^ 24 + num(digestBytes + 169) else 2 ^ 27 + 2 ^ 26 + 2)

/-- The weight of the call that goes below; `wc n` is that of a test on `n` bytes. -/
def passes (w : Srv → ℕ) (wc : ℕ → ℕ) : Bytes ⊕ Srv → ℕ
  | .inl b => wc b.length
  | .inr (.corrupt i) => w (.corrupt i)
  | .inr (.upkeep i) => w (.upkeep i)
  | .inr (.eval i t r) => w (.eval i t r)
  | _ => 0

/-- The weight above that pays for the weight `w` below. -/
def above (w : (timed.E ⊕ Bytes) ⊕ Srv → ℕ) (a ℓ : ℕ) (ρ wc : ℕ → ℕ) : (timed.E ⊕ Bytes) ⊕ Srv → ℕ
  | .inl (.inl n) => w (.inl (.inl n))
  | .inl (.inr b) => price a ℓ ρ 1 (b.length + 1) + wc b.length
  | .inr q => price a ℓ ρ (srvMsg q).1.val (size (srvMsg q).2) + passes (fun q => w (.inr q)) wc (.inr q)

/-- By how much a call may raise the counters. -/
def uses : (timed.E ⊕ Bytes) ⊕ Srv → ℕ
  | .inl _ => 0
  | .inr (.session ..) | .inr (.start ..) => 64
  | .inr (.key _) | .inr (.eval ..) => 2
  | .inr _ => 0

open Classical in
/-- Calls that the layer cannot take. -/
noncomputable def large : (timed.E ⊕ Bytes) ⊕ Srv → ℕ
  | .inl (.inl _) => 0
  | .inl (.inr b) => if Small (.inl b) then 0 else 1
  | .inr q => if Small (.inr q) then 0 else 1

include hr ha

theorem answer_bound {wc : ℕ → ℕ} (hw : ∀ i t x y n, n < 2 ^ 30 → i < 2 ^ 128 → t.length + x.length ≤ n → y.length = num(digestBytes) →
      w (.inr (.check i t x y)) ≤ wc n) (q : Bytes ⊕ Srv) (hq : Small q) {t C} (wf : StWf K c t)
    (hC : C < 2 ^ 111) (hc : c + room ((srvCodec false).enc q).1 (.Ready t) ≤ C) :
    ((layerEnv (forgerProgram cx u) srvBelow).answer (forgerProgram cx u) (srvCodec false) q
      (some (.Ready t))).Bound w
      (price a ℓ ρ ((srvCodec false).enc q).1.val (size ((srvCodec false).enc q).2) +
        passes (fun q => w (.inr q)) wc q) fun o => ∃ t', o.2 = some (.Ready t') ∧ StWf K C t' := by
  have sh : Cost.Short ((srvCodec false).enc q).2 := by
    rcases q with b | q
    · exact ⟨by simp [srvCodec], by
        simp only [srvCodec, Sum.elim_inl, List.forall_mem_singleton]; exact hq.trans (by norm_num)⟩
    · exact ⟨hq.1.trans (by norm_num), fun b h => (hq.2.1 b h).trans (by norm_num)⟩
  obtain ⟨m, hm, em⟩ := toMsg_some sh
  obtain ⟨z', hz', -⟩ := toVec_some (l := u64s []) (by simp)
  set op := ((srvCodec false).enc q).1 with hop
  have eq : (srvCodec false).enc q = (op, ofMsg m) := by rw [em]
  have val : ∀ (x : U8), op = x ↔ op.val = x.val := fun x => ⟨congrArg _, UScalar.eq_of_val_eq⟩
  refine (go_call hr ha (n := Env.fuel) (T := size (ofMsg m) + if op.val = 8 ∨ op.val = 9 then 307200 else 1024)
    (d := passes (fun q => w (.inr q)) wc q) hC (s := .Ready t) hm hz' wf (.inl ⟨q, hq, eq⟩) rfl hc
    ?_ ?_ ?_ ⟨?_, by simp, by simp⟩ ?_).map _ ?_
  · simp only [left, Env.fuel]; split <;> norm_num
  · simp only [load, slack, left, ← hop, val, if_true]; exact Nat.add_le_add_left (by split <;> split <;> first | omega | contradiction) _
  · rintro q' (⟨e, ho, hs⟩ | ⟨h1, i, t, x, y, rfl, hi, hl, hy⟩)
    · rcases q with b | q
      · exact absurd ho (by rw [show ((srvCodec false).enc (.inl b)).1 = 1#u8 from rfl]; decide)
      · have d1 := dec_srvMsg (s := .Ready t) (.inl ⟨e, ho, hs⟩)
        have d2 := dec_srvMsg (s := .Ready t) (q := q) (.inl ⟨eq, ho, hq⟩)
        rw [e] at d1; rw [show srvMsg q = _ from eq] at d2
        obtain rfl : q' = q := Option.some.inj (d1.symm.trans d2)
        have e1 : (srvMsg q').1 = op := rfl
        rcases q' with (_ | _) | _ | _ | _ | _ | _ | _ | _ | _ <;>
          first | exact le_rfl | exact absurd ho (by simp only [hop, srvCodec, Sum.elim_inr, srvMsg]; decide)
    · rcases q with b | q
      · exact hw _ _ _ _ _ hq hi (by rw [em] at hl; exact hl) hy
      · rcases q with (_ | _) | _ | _ | _ | _ | _ | _ | _ | _ <;>
          exact absurd h1 (by simp only [hop, srvCodec, Sum.elim_inr, srvMsg]; decide)
  · rintro - -
    rcases q with b | (_ | _) | _ | _ | _ | _ | _ | _ | _ | _ <;>
      simp only [srvCodec, Sum.elim_inl, Sum.elim_inr, srvMsg] <;> decide
  · simp only [price, pot, ret, below, asks, ← hop, em, val, show (1#u8 : U8).val = 1 from rfl, List.length_nil, Nat.add_zero, Nat.one_mul]
    refine le_of_eq ?_
    by_cases h : op.val = 1
    · rw [if_pos h, if_pos h, if_pos h]; ring
    · rw [if_neg h, if_neg h, if_neg h]; ring
  · rintro _ ⟨t', r, rfl, h⟩; exact ⟨t', rfl, h⟩

theorem start_bound (hu : u.val < 2 ^ 63) :
    ((layerEnv (forgerProgram cx u) srvBelow).go (forgerProgram cx u) Env.fuel .Fresh false (0#u8, []) []).Bound w
      ((u.val + 2) * (ρ 0 + num(2 * digestWords) * a) + a * 2 ^ 27 + u.val * (a * (2 ^ 26 + 2) + w (.inr (.key none))))
      fun o => ∃ t r, o = some (.Ready t, r) ∧ StWf K 0 t := by
  obtain ⟨z, hz, ez⟩ := toMsg_some (m := []) (by simp [Cost.Short])
  obtain ⟨z', hz', -⟩ := toVec_some (l := u64s []) (by simp)
  refine go_call hr ha (T := 0) (c := 0) (d := w (.inr (.key none))) (by norm_num) (s := .Fresh)
    (m := (0#u8, [])) hz hz' trivial trivial rfl le_rfl ?_ le_rfl (by rintro _ rfl; exact le_rfl)
    ⟨by simp, by simp, by simp⟩ ?_
  · simp only [left, rank, Env.fuel]; omega
  · simp only [pot, ret, asks, below, show size [] = 0 from rfl, List.length_nil, Nat.mul_zero,
      Nat.add_zero, Nat.zero_add, le_refl]

theorem serve_bound {wc : ℕ → ℕ} (hw : ∀ i t x y n, n < 2 ^ 30 → i < 2 ^ 128 → t.length + x.length ≤ n →
      y.length = num(digestBytes) → w (.inr (.check i t x y)) ≤ wc n) {m k t} (hm : m < 2 ^ 111) (q) (hq : large q = 0)
    (h : StWf K c t) (hc : c + (uses q + k) ≤ m) :
    ((layerEnv (forgerProgram cx u) srvBelow).serve (forgerProgram cx u) (srvCodec false) q
      (some (.Ready t))).Bound w (above w a ℓ ρ wc q)
      fun o => ∃ s, o.2 = some s ∧ ∃ t c, s = .Ready t ∧ StWf K c t ∧ c + k ≤ m := by
  rcases q with (x | b) | q
  · exact (Bound.ask _).map _ fun _ _ => ⟨_, rfl, t, c, rfl, h, by simpa [uses] using hc⟩
  · refine (answer_bound hr ha hw (.inl b) (by simpa [large] using hq) h (C := c) (by omega)
      (by simp [room, srvCodec])).mono (le_of_eq (by simp [above, srvCodec, size, passes])) ?_
    rintro _ ⟨t', e, h'⟩; exact ⟨_, e, t', c, rfl, h', by simpa [uses] using hc⟩
  · refine (answer_bound hr ha hw (.inr q) (by simpa [large] using hq) h (C := c + uses (.inr q))
      (by omega) ?_).mono le_rfl ?_
    · rcases q with (_ | _) | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [room, srvCodec, srvMsg, uses]
    · rintro _ ⟨t', e, h'⟩; exact ⟨_, e, t', _, rfl, h', by omega⟩

end Sylvanite.Impl.Forger
