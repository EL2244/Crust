import Refine.Flat.Proof.Steps
import Refine.Flat.Proof.Held
/-! # Runs of steps as folds, and the loops of the code that read the proof -/
noncomputable section
namespace Refine.Flat
open Aeneas Aeneas.Std Result ControlFlow Rust Aggregate.Iop Aggregate.Iop.Inner Tape
open Aggregate.Iop.Fields (K)

/-- The claims that the registered form carries: one link and the sample (point and value), with the message words w. -/
def oneCarry {L : Type} [Field L] [Algebra K L] (B : Bool8 K L) (n : ℕ) (l : Link L) (p₁ : ℕ → L) (v₁ : L)
    (w : ℕ → Aggregate.Circuit.Compact.W) (absorbed : List (List Word)) : Carry L where
  links := 1
  sample := true
  val i := if i = 0 then l.val else v₁
  pl i := if i = 0 then l.pl else p₁
  weight a q := a 6 * Bool8.linkWeight 10 l q + a 5 * B.sampleWeight (drop n p₁) q
  msg := msgAt w
  absorbed := absorbed

variable {σ A : Type}
/-- The steps 0 to n - 1 in turn. -/
def inTurn (step : ℕ → A → Soft σ A) (a : A) : ℕ → Soft σ A
  | 0 => pure a
  | n + 1 => inTurn step a n >>= step n

theorem inTurn_none {step : ℕ → A → Soft σ A} {a : A} {s : σ} {i : ℕ} (h : inTurn step a i s = none) :
    ∀ n, i ≤ n → inTurn step a n s = none := fun n hn => by
  induction hn with
  | refl => exact h
  | step _ ih => exact Soft.bind_none ih _
theorem inTurn_list (step : ℕ → A → Soft σ A) (a : A) :
    ∀ n, inTurn step a n = (List.range n).foldlM (fun x i => step i x) a
  | 0 => rfl
  | n + 1 => by rw [List.range_succ, List.foldlM_append, ← inTurn_list step a n]; simp [inTurn]
theorem many_inTurn [Zero A] (x : Soft σ A) :
    ∀ n, many x n = inTurn (fun i p => x >>= fun y => pure (Function.update p i y)) 0 n
  | 0 => rfl
  | n + 1 => by rw [many, inTurn, many_inTurn x n]
theorem reverse_range (n : ℕ) : (List.range n).reverse = (List.range n).map fun j => n - 1 - j :=
  List.ext_getElem (by simp) fun i _ _ => by simp
theorem along_list {L : Type} [Field L] (round : L → L → Soft σ (L × L)) : ∀ (ks : List ℕ) (st : L × (ℕ → L)),
    along round ks st = ks.foldlM (fun x k => round (x.2 k) x.1 >>= fun o => pure (o.1, Function.update x.2 k o.2)) st
  | [], _ => rfl
  | k :: ks, st => by simp only [along, List.foldlM_cons, bind_assoc, pure_bind, along_list round ks]
theorem along_down {L : Type} [Field L] (round : L → L → Soft σ (L × L)) (n : ℕ) (st : L × (ℕ → L)) :
    along round (List.range n).reverse st = inTurn (fun j x => round (x.2 (n - 1 - j)) x.1 >>= fun o =>
      pure (o.1, Function.update x.2 (n - 1 - j) o.2)) st n := by
  rw [along_list, inTurn_list, reverse_range, List.foldlM_map]
theorem slotRounds_down {L : Type} [Field L] (T : Tape σ L) (ro : ℕ → L) (n : ℕ) (st : (L × L) × (ℕ → L)) :
    T.slotRounds ro (List.range n).reverse st = inTurn (fun j x => T.readEs 4 >>= fun m => T.drawE >>= fun y =>
      pure ((x.1.1 + ro (n - 1 - j) * m 0 + y * (m 0 + m 1 + y * m 1), m 2 + y * (x.1.2 + m 3 + y * m 3)),
        Function.update x.2 (n - 1 - j) y)) st n := by
  have all : ∀ (ks : List ℕ) (st : (L × L) × (ℕ → L)), T.slotRounds ro ks st = ks.foldlM (fun x k => T.readEs 4 >>= fun m =>
      T.drawE >>= fun y => pure ((x.1.1 + ro k * m 0 + y * (m 0 + m 1 + y * m 1), m 2 + y * (x.1.2 + m 3 + y * m 3)),
        Function.update x.2 k y)) st := fun ks => by
    induction ks with
    | nil => exact fun _ => rfl
    | cons k ks ih => exact fun st => by simp only [slotRounds, List.foldlM_cons, bind_assoc, pure_bind, ih]
  rw [all, inTurn_list, reverse_range, List.foldlM_map]

theorem many_zero [Zero A] (x : Soft σ A) : ∀ (n : ℕ) {B : Type} (k : (ℕ → A) → Soft σ B),
    many x n >>= k = many x n >>= fun p => k fun i => if i < n then p i else 0
  | 0, _, k => by simp only [many, pure_bind]; rfl
  | n + 1, _, k => by
    simp only [many, bind_assoc, pure_bind]
    rw [many_zero x n, many_zero x n fun p => x >>= fun y => k fun i => if i < n + 1 then Function.update p n y i else 0]
    refine bind_congr fun p => bind_congr fun y => congrArg k (funext fun i => ?_)
    by_cases e : i = n
    · simp [e]
    · simp only [Function.update_of_ne e]
      split_ifs <;> first | rfl | omega
theorem many_add [Zero A] (x : Soft σ A) (n : ℕ) : ∀ m, many x (n + m) =
    many x n >>= fun p => many x m >>= fun q => pure (Aggregate.Flat.cat n p q)
  | 0 => by
    simp only [many, pure_bind, Nat.add_zero]
    conv_lhs => rw [← bind_pure (many x n), many_zero]
    rfl
  | m + 1 => by
    rw [← Nat.add_assoc, many, many_add x n m]
    simp only [many, bind_assoc, pure_bind]
    refine bind_congr fun p => bind_congr fun q => bind_congr fun y => congrArg pure (funext fun i => ?_)
    by_cases e : i = n + m
    · simp [e, Aggregate.Flat.cat]
    · rw [Function.update_of_ne e, Aggregate.Flat.cat, Aggregate.Flat.cat]
      split
      · rfl
      · rw [Function.update_of_ne (by omega)]

/-- A loop on 0..n whose turns read the proof and may refuse. The state is pack of the range and of w, which holds the
reader rd w. The end y holds the result and the reader. -/
theorem inTurn_loop {S W β α ε τ : Type} {Rep : τ → σ → Prop → Prop} (pack : Span → W → S) (rng : S → Span)
    (hp : ∀ it w, rng (pack it w) = it) (body : S → Result (ControlFlow S β))
    (rd : W → τ) (res : β → core.result.Result α ε) (rd' : β → τ) (step : ℕ → A → Soft σ A) (R : ℕ → W → A → Prop)
    (Q : β → α → A → Prop) (n : Usize) (w : W) (a : A) {s : σ} {m : Prop} (h0 : R 0 w a) (hr : Rep (rd w) s m)
    (hs : ∀ (i : Usize) it it' w a s m, i.val < n.val → nextOf it = ok (some i, it') → R i.val w a → Rep (rd w) s m →
      body (pack it w) ⦃ r => (∃ w', r = cont (pack it' w') ∧ Returns Rep m (R (i.val + 1)) w' (rd w') (step i.val a s)) ∨
        ∃ y e, r = done y ∧ res y = .Err e ∧ step i.val a s = none ⦄)
    (hd : ∀ it it' w a, nextOf it = ok (none, it') → R n.val w a →
      body (pack it w) ⦃ r => ∃ y x, r = done y ∧ res y = .Ok x ∧ Q y x a ∧ rd' y = rd w ⦄) :
    loop body (pack ⟨0#usize, n⟩ w) ⦃ y => Agrees Rep m (Q y) (res y) (rd' y) (inTurn step a n.val s) ⦄ := by
  refine loop.spec_decr_nat (fun x => n.val - (rng x).start.val) (fun x => ∃ it w, x = pack it w ∧ it.end = n ∧
    it.start.val ≤ n.val ∧ Returns Rep m (R it.start.val) w (rd w) (inTurn step a it.start.val s)) _ _ _ ?_
    ⟨_, w, rfl, rfl, by simp, Returns.pure h0 hr⟩
  rintro _ ⟨it, w, rfl, h1, h2, b, s', m', eq, h3, h4⟩
  obtain ⟨⟨o, it'⟩, e, e1, e2⟩ := WP.spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
  rw [h1] at e1 e2
  split at e1
  · obtain ⟨rfl, e1⟩ := e1
    refine WP.spec_mono (hs _ it it' w b s' _ ‹_› e h3 h4) ?_
    rintro _ (⟨w', rfl, h⟩ | ⟨y, e, rfl, h, h'⟩)
    · exact ⟨⟨it', w', rfl, e2, by omega, e1 ▸ h.after eq⟩, by simp only [hp]; omega⟩
    · dsimp only
      rw [h]
      refine Agrees.err.2 (inTurn_none (i := it.start.val + 1) ?_ _ ‹_›)
      rw [inTurn, Soft.bind_some eq, h']; rfl
  · obtain ⟨rfl, -⟩ := e1
    have : it.start.val = n.val := by omega
    rw [this] at eq h3
    refine WP.spec_mono (hd it it' w b e h3) ?_
    rintro _ ⟨y, x, rfl, h, hq, hy⟩
    dsimp only
    rw [h]
    exact Agrees.ok.2 ⟨b, s', m', eq, hq, hy ▸ h4⟩

/-- A call that tests, and the rest. -/
theorem Agrees.tested {α ε τ β B : Type} {Rep : τ → σ → Prop → Prop} {m p q : Prop} [Decidable q] {k : Unit → Soft σ B} {s : σ}
    {e : ε} {x : Result (core.result.Result Unit ε)} {K : core.result.Result Unit ε → Result β}
    {res : β → core.result.Result α ε} {rd : β → τ} {R : β → α → B → Prop} (hq : q ↔ p)
    (hx : x ⦃ r => r = if q then .Ok () else .Err e ⦄)
    (hok : p → K (.Ok ()) ⦃ o => Agrees Rep m (R o) (res o) (rd o) (k () s) ⦄) (herr : K (.Err e) ⦃ o => ∃ e', res o = .Err e' ⦄) :
    (x >>= K) ⦃ o => Agrees Rep m (R o) (res o) (rd o) ((Soft.need p >>= k) s) ⦄ := by
  refine WP.spec_bind hx ?_
  rintro _ rfl
  have := Agrees.need (b := decide q) (by simpa using hq) hok herr
  simpa using this

/-! ## The zerocheck, cut where the code is cut -/

section
open Finset
open Aggregate.Flat (cat)
variable {L : Type} [Field L] [Algebra K L] (T : Tape σ L) (B : Bool8 K L) (n : ℕ) (C : Carry L)
/-- The rounds after the draws of the skip. -/
def middleCore (z : L) (ro rt : ℕ → L) (skip : L) (u : ℕ → L) : Soft σ (Middle L) := do
  let s₁ ← T.slotRounds ro (List.range n).reverse ((skip, ∑ i ∈ range C.count, u i * C.val i), ro)
  let cb ← T.readE
  let mv ← many T.readE C.count
  Soft.need (s₁.1.2 = ∑ i ∈ range C.count, u i * eqPt n (C.pl i) s₁.2 * mv i)
  let s₂ ← along T.eqDiff (List.range 8).reverse (s₁.1.1 + cb, rt)
  let s₃ ← along (fun _ => T.cubic) (List.range 5).reverse (s₂.1, 0)
  let f ← T.readEs 4
  Soft.need ((∑ y ∈ range 32, eqv 5 s₃.2 y * B.zk y) * (f 0 * f 1 + f 2 * f 3) = s₃.1)
  pure ⟨z, cb, rt, s₁.2, s₂.2, s₃.2, f, mv⟩
/-- The last rounds and tests, from the claim left, the value v, the weight of the carried claims and that of the slots. -/
def lastRounds (D : Drawn L) (p : ℕ → L) (left v weight sel : L) : Soft σ Unit := do
  let t ← T.plains 20 (left + (B.rr D p + weight) * v + sel * eqv 19 p 0 * B.kr D)
  let m ← T.readEs 2
  Soft.need (t.1 = B.wrow D t.2 * (v * m 0 + eqv 19 p 0 * (sel * (m 1 + C.msg t.2))))
  let x ← T.drawE
  Soft.need ((1 + x) * m 0 + x * eqv 19 p 0 * m 1 = ∑ i ∈ range (2 ^ 20), ∑ j ∈ range (2 ^ 20),
    eqv 20 t.2 i * eqv 20 (cat 6 (drop 13 p) (cat 13 p fun _ => x)) j * slotTable L B.c i j)
/-- The linear check and the last rounds. -/
def closingRounds (M : Middle L) : Soft σ ((ℕ → L) × (ℕ → L) × L) := do
  let a₁ ← many T.drawE 6
  let a₂ ← many T.drawE C.links
  let a := cat 6 a₁ a₂
  let s ← T.plains 19 (a 0 * M.f 0 + a 1 * M.f 1 + a 2 * M.f 2 + a 3 * M.f 3 + a 4 * M.cb + a 5 * M.moved C.links +
    ∑ i ∈ range C.links, a (6 + i) * M.moved i)
  let v ← T.readE
  lastRounds T B C ⟨B.lag M.z, a, M.rt, M.zt, M.zy⟩ s.2 s.1 v (C.weight a s.2) (∑ j ∈ range B.s, eqv n M.zo j)
  pure (M.zo, s.2, v)
theorem half_cut (gz gk : ℕ) : T.half B n C gz gk = (do
    C.absorbed.forM T.absorb
    T.grindSub gz
    let r₁ ← many T.drawE n
    let r₂ ← many T.drawE 7
    let gs ← T.readList 63
    T.grindSub gk
    let z ← T.drawE
    let u ← many T.drawE C.count
    let M ← middleCore T B n C z (cat n r₁ r₂) (fun k => if k = 0 then B.r0 else cat n r₁ r₂ (n + k - 1))
      (B.skip (fun i => gs i) z) u
    closingRounds T B n C M) := by
  simp only [Tape.half, Tape.middle, Tape.ending, middleCore, closingRounds, lastRounds, many_add, bind_assoc, pure_bind]
end

end Refine.Flat
