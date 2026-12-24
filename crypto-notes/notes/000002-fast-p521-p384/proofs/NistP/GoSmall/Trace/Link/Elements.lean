import NistP.GoSmall.Trace.Link.Base
/-! # The primitives on elements in words -/
namespace NistP.GoSmall.Trace.Link
open Isa NistP.GoSmall.Words
set_option exponentiation.threshold 600
variable {F : Forms} {lanes : Bool} {C : Curve} {h : Pair C F} {R : C.S} {Q : C.Point} {sh : Sums} {Φ : Call → St (impl h lanes) → Option (St (impl h lanes))}

/-- A call without results: it is enough to look at the cells. -/
theorem meets_cells' {k P} (n0 : k.count = 0) (B : Behaves Φ k P)
    (H : ∀ known a ι ν (s : St (impl h lanes)), F.act known k = some a → Before (impl h lanes) (ideal C R Q sh) k a ι ν s → a.outs = [] ∧
      Rel.pre F P.rel (P.ins.map (·.read s.mem s.env)) ∧ ∀ m : ℕ → W, Rel.holds C.toParams F P.rel (P.ins.map (·.read s.mem s.env)) (P.cells.map (List.map m)) →
        (∀ a, a ∉ P.junk → a ∉ P.cells.flatten → m a = s.mem a) →
        (∀ x ∈ a.lanes, rep F C.p x.1.cls (x.1.cells.map m) (x.2.value (ideal C R Q sh) ι ν)) ∧
        ∀ i, i ∉ a.junk → (∀ x ∈ a.lanes, i ∉ x.1.cells) → i ∈ P.junk ∨ i ∈ P.cells.flatten → m i = s.mem i) :
    Meets (impl h lanes) (ideal C R Q sh) Φ k := by
  intro known a ι ν s e b
  obtain ⟨o, p, q⟩ := H known a ι ν s e b
  obtain ⟨t, res, e, r, fr, len, -, old⟩ := B s p
  obtain rfl : res = [] := List.length_eq_zero_iff.1 (len.trans n0)
  obtain ⟨q1, q2⟩ := q t.mem (by simpa using r) fr
  refine ⟨t, e, q1, fun i h1 h2 => ?_, by simp [o], old⟩
  by_cases c : i ∈ P.junk ∨ i ∈ P.cells.flatten
  · exact q2 i h1 h2 c
  · exact fr i (fun x => c (.inl x)) fun x => c (.inr x)

theorem meets_cells {k P} (n0 : k.count = 0) (B : Behaves Φ k P)
    (H : ∀ known a ι ν (s : St (impl h lanes)), F.act known k = some a → Before (impl h lanes) (ideal C R Q sh) k a ι ν s → a.outs = [] ∧
      Rel.pre F P.rel (P.ins.map (·.read s.mem s.env)) ∧ ∀ m : ℕ → W, Rel.holds C.toParams F P.rel (P.ins.map (·.read s.mem s.env)) (P.cells.map (List.map m)) →
        (∀ x ∈ a.lanes, rep F C.p x.1.cls (x.1.cells.map m) (x.2.value (ideal C R Q sh) ι ν)) ∧
        ∀ i, i ∉ a.junk → (∀ x ∈ a.lanes, i ∉ x.1.cells) → i ∈ P.junk ∨ i ∈ P.cells.flatten → m i = s.mem i) :
    Meets (impl h lanes) (ideal C R Q sh) Φ k :=
  meets_cells' n0 B fun known a ι ν s e b => (H known a ι ν s e b).imp_right (.imp_right fun q m r _ => q m r)

macro "act_at" e:ident : tactic => `(tactic| (
  have a1 := splits; have a3 := splits'
  simp only [List.forall_mem_cons, String.reduceAppend] at a1 a3
  simp only [Forms.act, a1, a3, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, show ∀ V, (forms384 V).name = "384" from fun _ => rfl,
    show ∀ V, (forms521 V).name = "521" from fun _ => rfl, show ∀ V, (forms384 V).heaviest = 1 from fun _ => rfl, show ∀ V, (forms521 V).heaviest = 7 from fun _ => rfl, String.reduceAppend, String.reduceEq, if_false, if_true,
    true_and, false_and, or_self, or_true, true_or, or_false, false_or, OfNat.ofNat_ne_one, Option.ite_none_left_eq_some, Option.ite_none_right_eq_some, Option.some.injEq, List.range_one, List.map_cons, List.map_nil] at $e:ident
  clear a1 a3))

theorem length_span (a n) (m : ℕ → W) : ((span a n).map m).length = n := by simp [span]

theorem frame1 {i z c} {e : Elem} {P : Prop} (h2 : ∀ x ∈ [(F.flat z c, e)], i ∉ x.1.cells) (k : i ∈ ([] : List ℕ) ∨ i ∈ [span z F.words].flatten) : P :=
  absurd (show i ∈ span z F.words by simpa using k) (h2 _ List.mem_cons_self)
theorem lane1 {z c} {e : Elem} {m : ℕ → W} {D ι ν} (hc : c < 16 ∨ 32 ≤ c ∧ c < 48) (w : whole F C.p c ((span z F.words).map m) (e.value D ι ν)) :
    ∀ x ∈ [(F.flat z c, e)], rep F C.p x.1.cls (x.1.cells.map m) (x.2.value D ι ν) := List.forall_mem_singleton.2 ((rep_whole hc).2 w)
theorem src {k a ι ν D} {s : St (impl h lanes)} (b : Before (impl h lanes) D k a ι ν s) (x c) (hc : c < 16 ∨ 32 ≤ c ∧ c < 48)
    (m : F.flat x c ∈ a.lanes.flatMap (·.2.srcs) ++ a.outs.flatMap (·.srcs)) : whole F C.p c ((span x F.words).map s.mem) (ν (F.flat x c)) := (rep_whole hc).1 (b.srcs _ m)
theorem heavy (h : Pair C F) : F.heaviest < 16 ∨ 32 ≤ F.heaviest ∧ F.heaviest < 48 := by rcases id h with ⟨-, _, _, rfl⟩ | ⟨-, _, _, rfl⟩ <;> simp only [forms384, forms521] <;> decide

theorem binary_rep (h : Pair C F) {op a b r u v} (B : binary C.toParams F op (a ++ b) r) (la : a.length = F.words) (lb : b.length = F.words)
    (ha : whole F C.p F.heaviest a u) (hb : whole F C.p F.heaviest b v) : whole F C.p 1 r (op u v) := by
  have := B a b rfl la lb
  rcases id h with ⟨-, _, _, rfl⟩ | ⟨-, _, _, rfl⟩ <;> obtain ⟨x, y⟩ := this ha.1 hb.1 <;> exact ⟨x, y.trans (by rw [← ha.2.1, ← hb.2.1]), nofun⟩

theorem meets_mul {z x y f} (B : Behaves Φ ⟨"element" ++ F.name ++ "." ++ "mul", [.cell z, .cell x, .cell y], f, 0⟩
      ⟨.mul, [.cells (span x F.words), .cells (span y F.words)], [span z F.words], 0, []⟩) :
    Meets (impl h lanes) (ideal C R Q sh) Φ ⟨"element" ++ F.name ++ "." ++ "mul", [.cell z, .cell x, .cell y], f, 0⟩ := by
  refine meets_cells rfl B fun known a ι ν s e b => ?_
  have : a = { lanes := [(F.flat z 1, .mul (F.flat x F.heaviest) (F.flat y F.heaviest))] } := by
    rcases id h with ⟨-, _, _, rfl⟩ | ⟨-, _, _, rfl⟩ <;> act_at e <;> exact e.2.symm
  subst this
  refine ⟨rfl, trivial, fun m r => ⟨lane1 (by decide) ?_, fun i _ => frame1⟩⟩
  exact binary_rep h (op := (· * ·)) (by simpa [Rel.holds, Rel.flat, In.read] using r) (length_span ..) (length_span ..) (src b x _ (heavy (by exact h)) (by simp [Elem.srcs, show ∀ V, (forms384 V).heaviest = 1 from fun _ => rfl])) (src b y _ (heavy (by exact h)) (by simp [Elem.srcs, show ∀ V, (forms384 V).heaviest = 1 from fun _ => rfl]))

theorem meets_sub {z x y f} (B : Behaves Φ ⟨"element" ++ F.name ++ "." ++ "sub", [.cell z, .cell x, .cell y], f, 0⟩
      ⟨.sub, [.cells (span x F.words), .cells (span y F.words)], [span z F.words], 0, []⟩) :
    Meets (impl h lanes) (ideal C R Q sh) Φ ⟨"element" ++ F.name ++ "." ++ "sub", [.cell z, .cell x, .cell y], f, 0⟩ := by
  refine meets_cells rfl B fun known a ι ν s e b => ?_
  have : a = { lanes := [(F.flat z 1, .sub (F.flat x F.heaviest) (F.flat y F.heaviest))] } := by
    rcases id h with ⟨-, _, _, rfl⟩ | ⟨-, _, _, rfl⟩ <;> act_at e <;> exact e.2.symm
  subst this
  refine ⟨rfl, trivial, fun m r => ⟨lane1 (by decide) ?_, fun i _ => frame1⟩⟩
  exact binary_rep h (op := (· - ·)) (by simpa [Rel.holds, Rel.flat, In.read] using r) (length_span ..) (length_span ..) (src b x _ (heavy (by exact h)) (by simp [Elem.srcs, show ∀ V, (forms384 V).heaviest = 1 from fun _ => rfl])) (src b y _ (heavy (by exact h)) (by simp [Elem.srcs, show ∀ V, (forms384 V).heaviest = 1 from fun _ => rfl]))

theorem meets_add {z x y f} (B : Behaves Φ ⟨"element" ++ F.name ++ "." ++ "add", [.cell z, .cell x, .cell y], f, 0⟩
      ⟨.add, [.cells (span x F.words), .cells (span y F.words)], [span z F.words], 0, []⟩) :
    Meets (impl h lanes) (ideal C R Q sh) Φ ⟨"element" ++ F.name ++ "." ++ "add", [.cell z, .cell x, .cell y], f, 0⟩ := by
  refine meets_cells rfl B fun known a ι ν s e b => ?_
  rcases id h with ⟨hC, _, _, rfl⟩ | ⟨hC, _, _, rfl⟩ <;> act_at e
  · obtain ⟨-, rfl⟩ := e
    refine ⟨rfl, trivial, fun m r => ⟨lane1 (by omega) ?_, fun i _ => frame1⟩⟩
    exact binary_rep h (op := (· + ·)) (by simpa [Rel.holds, Rel.flat, In.read, show ∀ V, (forms384 V).heaviest = 1 from fun _ => rfl] using r) (length_span ..) (length_span ..) (src b x _ (heavy (by exact h)) (by simp [Elem.srcs, show ∀ V, (forms384 V).heaviest = 1 from fun _ => rfl])) (src b y _ (heavy (by exact h)) (by simp [Elem.srcs, show ∀ V, (forms384 V).heaviest = 1 from fun _ => rfl]))
  · obtain ⟨-, le, rfl⟩ := e
    generalize (if known [x] < 16 then known [x] else 1) = u at *
    generalize (if known [y] < 16 then known [y] else 1) = v at *
    refine ⟨rfl, trivial, fun m r => ⟨lane1 (by omega) ?_, fun i _ => frame1⟩⟩
    have ha := src b x u (by omega) (by simp [Elem.srcs])
    have hb := src b y v (by omega) (by simp [Elem.srcs])
    have w {V c l} (hc : c < 16) : Bounded (forms521 V) C.p c l ↔ Weight c l := by rw [Bounded, if_neg (show ¬ (forms521 V).heaviest = 1 from nofun), if_pos hc]
    simp only [Rel.holds, Rel.flat, List.map, In.read, List.flatten_cons, List.flatten_nil, List.append_nil] at r
    rw [if_neg ((show ∀ V, ¬ (forms521 V).heaviest = 1 from fun _ => nofun) _)] at r
    have := r _ _ rfl (length_span ..) (length_span ..) u v (by omega) ((w (by omega)).1 ha.1) ((w (by omega)).1 hb.1)
    exact ⟨(w (by omega)).2 this.1, (congrArg Nat.cast this.2).trans ((Nat.cast_add ..).trans (congrArg₂ _ ha.2.1 hb.2.1)), by omega⟩

theorem meets_sqr {z x f} (n1 : F.heaviest ≠ 1) (B : Behaves Φ ⟨"element" ++ F.name ++ "." ++ "sqr", [.cell z, .cell x], f, 0⟩ ⟨.sqr, [.cells (span x F.words)], [span z F.words], 0, []⟩) :
    Meets (impl h lanes) (ideal C R Q sh) Φ ⟨"element" ++ F.name ++ "." ++ "sqr", [.cell z, .cell x], f, 0⟩ := by
  refine meets_cells rfl B fun known a ι ν s e b => ?_
  rcases id h with ⟨-, _, _, rfl⟩ | ⟨hC, _, _, rfl⟩
  · exact absurd rfl n1
  act_at e
  obtain ⟨-, rfl⟩ := e
  refine ⟨rfl, trivial, fun m r => ⟨lane1 (by decide) ?_, fun i _ => frame1⟩⟩
  have ha := src b x 7 (by decide) (by simp [Elem.srcs])
  simp only [Rel.holds, Rel.flat, List.map, In.read, List.flatten_cons, List.flatten_nil, List.append_nil] at r
  exact ⟨(r ha.1).1, (r ha.1).2.trans (by rw [sq]; exact congrArg₂ _ ha.2.1 ha.2.1), nofun⟩

theorem set_known {ι v} (p : asks C Q sh "set" [Arg.ideal ι v]) : ∃ n, v.ideal ι = [n] ∧ n < C.p := by
  by_cases c : ∃ n, v.ideal ι = [n]
  · obtain ⟨n, e⟩ := c; exact ⟨n, e, by rw [e] at p; exact p⟩
  · rw [asks] at p <;> simp_all

theorem val_take (n : ℕ) (hn : n < 2 ^ 384) : val 64 ((nine n).take 6) = n := by
  rw [nine, ← List.map_take, List.take_range]; exact (val_range n 6).trans (Nat.mod_eq_of_lt hn)

theorem p_lt (h : Pair C F) : C.p < 2 ^ (if F.heaviest = 1 then 384 else 521) := by rcases id h with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ <;> first | exact (by decide +kernel : P384.p < 2 ^ 384) | exact (by decide +kernel : P521.p < 2 ^ 521)

theorem meets_setWords {z v f} (sv : Small v) (B : Behaves Φ ⟨"element" ++ F.name ++ "." ++ "setWords", [.cell z, v], f, 0⟩ ⟨.setWords, [.words v], [span z F.words], 0, []⟩) :
    Meets (impl h lanes) (ideal C R Q sh) Φ ⟨"element" ++ F.name ++ "." ++ "setWords", [.cell z, v], f, 0⟩ := by
  refine meets_cells rfl B fun known a ι ν s e b => ?_
  have : a = { lanes := [(F.flat z 33, .cast "set" [v])] } := by
    rcases id h with ⟨-, _, _, rfl⟩ | ⟨-, _, _, rfl⟩ <;> act_at e <;> exact e.symm
  subst this
  obtain ⟨n, e, lt⟩ := set_known (b.lanes _ _ _ (.inl List.mem_cons_self))
  obtain ⟨x, l⟩ := number (C := C) b.data (a := v) (by simp) sv e
  refine ⟨rfl, trivial, fun m r => ⟨lane1 (by decide) ?_, fun i _ => frame1⟩⟩
  simp only [Elem.value, Ideal.cast, List.map, e, ideal, gives, List.getD_cons_zero, List.headD_cons]
  simp only [Rel.holds, Rel.flat, List.map, In.read, x, List.flatten_cons, List.flatten_nil, List.append_nil] at r
  have pl := lt.trans (p_lt h)
  rcases id h with ⟨-, _, _, rfl⟩ | ⟨-, _, _, rfl⟩
  · have r : (span z (forms384 _).words).map m = _ := r (length_nine _)
    exact ⟨⟨length_span .., by rw [r, val_take n pl]; exact lt⟩, by rw [r]; exact congrArg _ (val_take n pl), nofun⟩
  · have := r ⟨length_nine _, by rw [val_nine l]; exact pl⟩
    exact ⟨this.1, this.2.trans (by rw [val_nine l]), nofun⟩

theorem val_zeros (a : List W) : val 64 (a ++ [0, 0, 0]) = val 64 a := by induction a <;> simp_all [val]

theorem meets_words {x f} (B : Behaves Φ ⟨"element" ++ F.name ++ "." ++ "words", [.cell x], f, 1⟩ ⟨.words, [.cells (span x F.words)], [], 9, []⟩) :
    Meets (impl h lanes) (ideal C R Q sh) Φ ⟨"element" ++ F.name ++ "." ++ "words", [.cell x], f, 1⟩ := by
  intro known a ι ν s e b
  have : a = { outs := [.get (F.flat x F.heaviest)] } := by
    have e : F.act known _ = _ := e
    rcases id h with ⟨-, _, _, rfl⟩ | ⟨-, _, _, rfl⟩ <;> act_at e <;> exact e.symm
  subst this
  obtain ⟨t, res, e, r, fr, len, out, old⟩ := B s trivial
  obtain ⟨y, rfl⟩ := one_res len
  refine ⟨t, e, by simp, fun i _ _ => fr i (by simp) (by simp), fun j o ho => ?_, old⟩
  match j, ho with
  | 0, ho =>
    cases ho
    rw [(out 0 one_pos).2]
    refine nine_is (F := F) (C := C) (lanes := lanes) (out 0 one_pos).1 ?_
    have ha := src b x _ (heavy h) (by simp [Out.srcs])
    simp only [Rel.holds, Rel.flat, List.map, In.read, List.flatten_cons, List.flatten_nil, List.append_nil, List.nil_append] at r
    rcases id h with ⟨-, _, _, rfl⟩ | ⟨-, _, _, rfl⟩
    · have r : y = _ := r (length_span ..)
      rw [← ha.2.1, List.getElem_cons_zero, r, val_zeros]; exact (ZMod.val_cast_of_lt ha.1.2).symm
    · have := r ha.1
      rw [← ha.2.1, List.getElem_cons_zero, ← ZMod.val_cast_of_lt this.1.2]; exact congrArg _ this.2

theorem sign_known {ι v} (p : asks C Q sh "sign" [Arg.ideal ι v]) : ∃ b : Bool, v.ideal ι = [if b then 2 ^ 64 - 1 else 0] := by
  by_cases c : ∃ n, v.ideal ι = [n]
  · obtain ⟨n, e⟩ := c; rw [e] at p ⊢; rcases p with rfl | rfl; exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  · rw [asks] at p <;> simp_all

theorem minus_one : ((C.p - 1 : ℕ) : C.F) = -1 := by rw [Nat.cast_sub C.p_prime.one_le]; simp

theorem meets_negate {z v f} (B : Behaves Φ ⟨"element" ++ F.name ++ "." ++ "negate", [.cell z, .dat v], f, 0⟩ ⟨.negate, [.cells (span z F.words), .word (.dat v)], [span z F.words], 0, []⟩) :
    Meets (impl h lanes) (ideal C R Q sh) Φ ⟨"element" ++ F.name ++ "." ++ "negate", [.cell z, .dat v], f, 0⟩ := by
  refine meets_cells rfl B fun known a ι ν s e b => ?_
  have : a = { lanes := [(F.flat z 32, .scale (F.flat z 32) "sign" [.dat v])] } := by
    rcases id h with ⟨-, _, _, rfl⟩ | ⟨-, _, _, rfl⟩ <;> act_at e <;> exact e.symm
  subst this
  obtain ⟨n, e⟩ := sign_known (b.lanes _ _ _ (.inr (.inl ⟨_, List.mem_cons_self⟩)))
  obtain ⟨x, -⟩ := number (C := C) b.data (a := .dat v) (by simp) rfl e
  refine ⟨rfl, trivial, fun m r => ⟨lane1 (by decide) ?_, fun i _ => frame1⟩⟩
  have ha := src b z 32 (by decide) (by simp [Elem.srcs])
  simp only [Elem.value, Ideal.cast, List.map, e, ideal, gives, List.getD_cons_zero, List.headD_cons]
  simp only [Rel.holds, Rel.flat, List.map, In.read, x, List.flatten_cons, List.flatten_nil, List.append_nil] at r
  have := r _ n (by cases n <;> rfl) ha.1
  refine ⟨this.1, this.2.trans ?_, nofun⟩
  rw [← ha.2.1]
  cases n
  · simp
  · rw [if_pos rfl, if_neg (by decide), minus_one]; simp only [Bool.toNat_true, Nat.cast_one]; ring_nf

theorem spread_at {step : ℕ} (s0 : 0 < step) (c t : List W) (n : ℕ) (l : t.length = step * (n - 1) + 1) (hc : c.length = n) :
    (List.range n).map (fun j => (spread step c t).getD (step * j) 0) = c := by
  refine List.ext_getElem (by simp [hc]) fun j h1 h2 => ?_
  have : step * j < t.length := by rw [l]; exact Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (by omega))
  simp [spread, List.getD_eq_getElem?_getD, this, Nat.mul_div_cancel_left _ s0, h2]

theorem span_getD {a n k} (hk : k < n) (m : ℕ → W) : ((span a n).map m).getD k 0 = m (a + k) := by simp [span, List.getD_eq_getElem?_getD, hk]

theorem meets_put {x t n step f} (B : Behaves Φ ⟨"element" ++ F.name ++ "." ++ "put", [.cell x, .cells t n, .int (.ofNat step)], f, 0⟩
      ⟨.put step, [.cells (span x F.words), .cells (span t (step * (F.words - 1) + 1))], [span t (step * (F.words - 1) + 1)], 0, []⟩) :
    Meets (impl h lanes) (ideal C R Q sh) Φ ⟨"element" ++ F.name ++ "." ++ "put", [.cell x, .cells t n, .int (.ofNat step)], f, 0⟩ := by
  refine meets_cells rfl B fun known a ι ν s e b => ?_
  have : 0 < step ∧ a = { lanes := [(⟨(List.range F.words).map (t + step * ·), 34⟩, .scale (F.flat x F.heaviest) "set" [.const 1])] } := by
    rcases id h with ⟨-, _, _, rfl⟩ | ⟨-, _, _, rfl⟩ <;> act_at e <;> exact ⟨e.1.1, e.2.symm⟩
  obtain ⟨s0, rfl⟩ := this
  refine ⟨rfl, trivial, fun m r => ?_⟩
  have ha := src b x _ (heavy h) (by simp [Elem.srcs])
  simp only [Rel.holds, Rel.flat, List.map, In.read, List.flatten_cons, List.flatten_nil, List.append_nil] at r
  have r := r _ _ rfl (length_span ..)
  obtain ⟨k, lk, hk, e⟩ : ∃ k, k.length = F.words ∧ whole F C.p 34 k (ν (F.flat x F.heaviest)) ∧
      (span t (step * (F.words - 1) + 1)).map m = spread step k ((span t (step * (F.words - 1) + 1)).map s.mem) := by
    rcases id h with ⟨-, _, _, rfl⟩ | ⟨-, _, _, rfl⟩
    · exact ⟨_, length_span .., ⟨ha.1, ha.2.1, fun _ => ha.1.2⟩, r (length_span ..)⟩
    · obtain ⟨k, k1, k2, k3⟩ := r ha.1
      exact ⟨k, k1.1.1, ⟨k1.1, k2.trans ha.2.1, fun _ => k1.2⟩, k3⟩
  refine ⟨?_, fun i _ h2 c => ?_⟩
  · simp only [List.forall_mem_singleton, Elem.value, Ideal.cast, List.map, Arg.ideal, ideal, gives, List.getD_cons_zero, List.headD_cons, Nat.cast_one, mul_one, List.map_map]
    convert (rep_whole (by decide)).2 hk using 1
    rw [← spread_at s0 k _ _ (length_span ..) lk, ← e]
    exact List.map_congr_left fun j hj => (span_getD (Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (by simp at hj; omega))) m).symm
  · simp only [List.not_mem_nil, false_or, List.flatten_cons, List.flatten_nil, List.append_nil, span, List.mem_map, List.mem_range] at c
    obtain ⟨j, hj, rfl⟩ := c
    rw [← span_getD hj m, e, ← span_getD hj s.mem]
    have : j % step ≠ 0 := fun z => h2 _ List.mem_cons_self (List.mem_map.2 ⟨j / step, List.mem_range.2 (by
      have : 0 < F.words := by rcases id h with ⟨-, _, _, rfl⟩ | ⟨-, _, _, rfl⟩ <;> simp only [forms384, forms521] <;> decide
      have := Nat.div_le_of_le_mul (Nat.le_of_lt_succ hj); omega), by rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero z)]⟩)
    simp [spread, List.getD_eq_getElem?_getD, span, hj, this]

end NistP.GoSmall.Trace.Link
