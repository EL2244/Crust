import NistP.Small.Aeneas.Join.Shows
/-! # The assembly obeys, where the call outside the crate is a run of the model -/
namespace NistP.Small.Aeneas.Join
open Classical _root_.Aeneas _root_.Aeneas.Std WP fastp NistP.SmallBase Expect Isa Isa.Core Isa.X86 Prep
variable {C : Curve} {E : Dump} {X : Format C.p} {env : Env} {p : Program} {As : List Abi} {c₀ : Call} {free more : Run → List ℕ} {deep : Run → ℕ} {all st : List ℕ} {run : Mach}

/-- The call of a run at the entry of g, which does not ask for the free words, keeps those of more, and takes deep bytes of stack. -/
def callOf (g : Call) (free more : Run → List ℕ) (deep : Run → ℕ) (r : Run) : Call :=
  { g with toRun := { r with consts := r.consts.filter (!(free r).contains ·.1), keeps := more r ++ r.keeps }, stack := deep r }
/-- The program ends in END n with n below 4. -/
def brief (l : List ℕ) : Bool := (decode (l.getLastD 0)).n < 4
/-- The words of all, but for PACE, are not asked for; PACE and the other words that are not asked for are kept; the stacks lie within that of g. -/
def Shaped (g : Call) (free more : Run → List ℕ) (deep : Run → ℕ) (all : List ℕ) (r : Run) : Prop :=
  (∀ c ∈ all, c = 119 ∨ c ∈ free r) ∧ (∀ c ∈ free r, c ∈ all ∧ c ≠ 119 ∨ c ∈ more r) ∧ 0 < deep r ∧ (brief r.prog → deep r ≤ g.stack ∧ (g.stack - deep r) % 16 = 0) ∧ deep r % 8 = 0
def piece (E : Dump) (st l : List ℕ) : Run := { prog := l, consts := E.constants.zipIdx.map (·.swap), memIn := st, memOut := st }
/-- The dump with the word PACE. -/
abbrev paced (E : Dump) (v : ℕ) : Dump := { E with constants := E.constants.set 119 v }

/-- What the theorems on the assembly give for the dump E and each word PACE.  The runs of a writer are the same steps with and without COLD, and by all conventions. -/
structure Assembly (env : Env) (p : Program) (As : List Abi) (call : Run → Call) (C : Curve) (E : Dump) (R : ℕ) (X : Format C.p) (st : List ℕ) : Prop where
  serves : ∀ A ∈ As, ∀ v, ∀ i ∈ E.numbers, i < E.count ∨ 100 ≤ i → v / 16 ∈ E.highs i → ∃ _ : Routines, Wholes C E.consts ∧ Serves env p A call C (paced E v) R X i
  ends : ∀ A ∈ As, ∀ v, v / 16 ∈ E.highs 99 → Ends env p A (call (wipeRun (paced E v)))
  writes : ∀ v < 16, v &&& 4 = 0 → ∀ i ∈ [0, 1, 3], ∃ move, placed E st move i ∧
    Stepped (fun l f => ∀ A ∈ As, ∀ w ∈ [v, v ||| 4], Performs env p A (call (piece (paced E w) st l)) 0 f) C R X E st move i
  nodup : st.Nodup

def fitting (E : Dump) (st : List ℕ) : Bool :=
  (List.range 19).all (fun i => let r := E.run i
    modest ({ r with entry := 0, stack := 0 }) && r.given.all (·.below r.nArg) && r.want.tail.all (seen r) && (!r.secret || r.keeps.isEmpty) && brief r.prog) &&
  E.form.size ≤ 72 && 119 < E.constants.length && st.all (· < memoryWords) &&
  [0, 1, 3].all fun i => (E.pieces i).all (fun x => x.1.length ≤ most && brief x.1) && ((E.pieces i).map (·.2.length)).sum ≤ 1 + 2 * (places (E.consts.shape i) false).length

theorem count_le : E.count ≤ 19 := by unfold Dump.count; split_ifs <;> decide
def pace (m : machine.Memory) : ℕ := (m.val[119]!).val
theorem pace_at (m : machine.Memory) : (nl m.val)[119]? = some (pace m) := by
  have : 119 < m.val.length := by rw [show m.val.length = 7704 from m.property]; decide
  simp [nl, pace, this]
theorem pace_eq {m m' : machine.Memory} (h : m'.val[119]? = m.val[119]?) : pace m' = pace m := by simp only [pace, List.getElem!_eq_getElem?_getD, h]

theorem consts_mem {free : List ℕ} {c v} : (c, v) ∈ (E.constants.zipIdx.map (·.swap)).filter (!free.contains ·.1) ↔ E.constants[c]? = some v ∧ c ∉ free := by
  simp only [List.mem_filter, List.mem_map, Prod.exists, Prod.swap, Prod.mk.injEq, List.mem_zipIdx_iff_getElem?, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
  exact and_congr_left' ⟨fun ⟨_, _, h, a, b⟩ => a ▸ b ▸ h, fun h => ⟨_, _, h, rfl, rfl⟩⟩

variable (fr : ∀ r : Run, (∃ v, r.consts = (paced E v).constants.zipIdx.map (·.swap)) → Shaped c₀ free more deep all r) (w : 119 ∈ all)
include fr

theorem fits_of {r r' : Run} {prog m t a b out u} (h : Asked E r prog m t a b out all u) (e : r' = { r with consts := (paced E (pace m)).constants.zipIdx.map (·.swap) }) :
    Fits (callOf c₀ free more deep r') prog m t a b out := by
  subst e
  refine ⟨h.program, fun e he => ?_, h.tables, h.in0, h.in1, h.out⟩
  obtain ⟨q, n⟩ := (consts_mem (E := paced E (pace m))).1 (show (e.1, e.2) ∈ _ from he)
  have lt := (List.getElem?_eq_some_iff.1 q).1
  rw [List.length_set] at lt
  by_cases c : 119 = e.1
  · rw [← c] at q lt ⊢; rw [pace_at, ← q, List.getElem?_set_self lt]
  · rw [← q, List.getElem?_set_ne c]; exact h.constants.1 _ lt fun a => ((fr _ ⟨_, rfl⟩).1 _ a).elim (fun a => c a.symm) n

theorem kept_of {r : Run} {m m' : machine.Memory} {v u} (h : Constant E m all u) (len : 119 < E.constants.length) (c : r.consts = (paced E v).constants.zipIdx.map (·.swap))
    (k : ∀ c ∈ (callOf c₀ free more deep r).keeps ++ (callOf c₀ free more deep r).consts.map (·.1), m'.val[c]? = m.val[c]?) : Constant E m' all u ∧ pace m' = pace m := by
  have one (j) (hj : j < E.constants.length) (f : j ∈ all → j = 119) : m'.val[j]? = m.val[j]? := by
    by_cases q : j ∈ free r
    · exact k _ (List.mem_append_left _ (List.mem_append_left _ (((fr r ⟨v, c⟩).2.1 j q).resolve_left fun z => z.2 (f z.1))))
    · exact k j (List.mem_append_right _ (List.mem_map.2 ⟨(j, (paced E v).constants[j]'(by simpa using hj)), by rw [callOf, c]; exact consts_mem.2 ⟨by simp, q⟩, rfl⟩))
  have p : pace m' = pace m := pace_eq (one _ len fun _ => rfl)
  exact ⟨⟨fun j hj f => by rw [← h.1 j hj f, nl, nl, List.getElem?_map, List.getElem?_map, one j hj fun q => absurd q f], (show pace m' / 16 = u from p ▸ h.2)⟩, p⟩

theorem within {A r prog m t a b out} (c : ∃ v, r.consts = (paced E v).constants.zipIdx.map (·.swap)) (z : brief r.prog) (h : Calls env p A c₀.entry c₀.stack run prog m t a b out) :
    Calls env p A (callOf c₀ free more deep r).entry (callOf c₀ free more deep r).stack run prog m t a b out := let ⟨_, _, a, b, _⟩ := fr r c; h.less a (b z).1 (b z).2

omit fr
include w in
theorem warm {m m' : machine.Memory} (wm : Warmed m m') (h : Constant E m all) : Constant E m' all ∧ (pace m' = pace m ∨ pace m' = pace m &&& 11) ∧ ∀ c, c ≠ 119 → (wl m'.val).getD c 0 = (wl m.val).getD c 0 := by
  rcases wm with rfl | w'
  · exact ⟨h, .inl rfl, fun _ _ => rfl⟩
  have lt : pace m < 16 := by have : pace m / 16 = 0 := h.2; omega
  have e : pace m' = pace m &&& 11 := by
    have := pace_at m'
    rw [w', List.getElem?_set_self (by simp [nl, show m.val.length = 7704 from m.property])] at this
    rw [← Option.some.inj this]; exact (by decide : ∀ v < 16, v &&& (2 ^ 64 - 1 - 4) = v &&& 11) _ lt
  have o (c) (hc : c ≠ 119) : (nl m'.val)[c]? = (nl m.val)[c]? := by rw [w', List.getElem?_set_ne hc.symm]
  refine ⟨⟨fun c hc n => (o c fun q => n (q ▸ w)).trans (h.1 c hc n), (show pace m' / 16 = 0 from Nat.div_eq_of_lt (e ▸ Nat.and_le_left.trans_lt lt))⟩, .inr e, fun c hc => ?_⟩
  have := o c hc
  simp only [nl, wl, List.getD_eq_getElem?_getD, List.getElem?_map] at this ⊢
  cases a : m'.val[c]? <;> cases b : m.val[c]? <;> simp only [a, b, Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq] at this ⊢
  rw [UScalar.eq_of_val_eq this]

theorem run_consts (i) : (E.run i).consts = E.constants.zipIdx.map (·.swap) ∧ (E.run i).want = .data 0 [0] :: (E.run i).want.tail := by
  unfold Dump.run Dump.plain; dsimp only; split <;> first | exact ⟨rfl, rfl⟩ | (by_cases h : E.has 3 <;> by_cases m : E.method = 0 <;> simp only [h, m, if_true, if_false, Bool.false_eq_true] <;> exact ⟨rfl, rfl⟩) | (split <;> first | exact ⟨rfl, rfl⟩ | (split <;> exact ⟨rfl, rfl⟩))

theorem args_length {r : Run} {m t a b} (h : r.tables ≤ t.length) : (argsOf r m t a b).length = r.nArg := by
  simp [argsOf, Small.words, wl_length, packed_length, Run.nArg, Run.in1At, Run.in0At, Run.tableAt, h, Nat.add_assoc]

theorem run_with (E : Dump) (k i) : Dump.run { E with constants := k } i = { E.run i with consts := k.zipIdx.map (·.swap) } := by
  have pl (l) : ∀ pos, Dump.places { E with constants := k } pos l = E.places pos l := by
    induction l with
    | nil => exact fun _ => rfl
    | cons a l ih => exact fun pos => by simp only [Dump.places, ih]; rfl
  have h : Dump.has { E with constants := k } = E.has := rfl
  have bt (j) : Dump.batch { E with constants := k } j = { E.batch j with consts := k.zipIdx.map (·.swap) } := by
    delta Dump.batch; dsimp only; split <;> simp only [Dump.make, pl] <;> rfl
  unfold Dump.run Dump.plain; rw [h]; dsimp only; split <;> first | (rw [bt]; rfl) | (simp only [Dump.lift, Dump.make, pl]; rfl) | (simp only [Dump.make, pl]; rfl) | (cases E.has 3 <;> by_cases m : E.method = 0 <;> simp only [m, if_true, if_false, Bool.false_eq_true, Dump.make, pl] <;> rfl) | (split <;> simp only [Dump.make, pl] <;> rfl) |
    (rw [show Dump.sums { E with constants := k } = E.sums from rfl]; split <;> (try split) <;> simp only [Dump.make, pl] <;> rfl) | (split <;> (try split) <;> simp only [Dump.make, pl] <;> rfl)

theorem fitting_with {k : List ℕ} (len : k.length = E.constants.length) : fitting { E with constants := k } st = fitting E st := by simp only [fitting, run_with, len]; rfl

/-- The words CPU and PACE lie in no number. -/
theorem consts_with {k} (h : ∀ c, c % 10 ≠ 9 → k[c]? = E.constants[c]?) : Dump.consts { E with constants := k } = E.consts := by
  have c (i) : Dump.constant { E with constants := k } i = E.constant i := congrArg (List.foldr _ _) (List.ext_getElem? fun j => by
    simp only [List.getElem?_take, List.getElem?_drop]; split
    · exact h _ (by unfold slot; omega)
    · rfl)
  simp only [Dump.consts, c]; rfl

theorem ok_with [Routines] {R k} (h : ∀ c, c % 10 ≠ 9 → k[c]? = E.constants[c]?) (ok : E.Ok C R) : Dump.Ok C { E with constants := k } R := by
  simpa only [Dump.Ok, Dump.Fine, consts_with h, run_with] using ok

theorem set_spare {l : List ℕ} {a x c} (h : a % 10 = 9) (hc : c % 10 ≠ 9) : (l.set a x)[c]? = l[c]? := List.getElem?_set_ne (by omega)

include fr w

/-- The runs of a writer: each state is continued to a whole history, of which Builds speaks. -/
theorem chain {i v} (len' : 119 < E.constants.length) (hi : i ≠ 2) {g : ℕ → List W → List W} (nd : st.Nodup) (lt : ∀ c ∈ st, c < memoryWords) (v0 : v < 16 ∧ v &&& 4 = 0)
    (acts : ∀ k (hk : k < (E.pieces i).length), ∀ w ∈ [v, v ||| 4], ∀ prog m t a b out, Acts run (callOf c₀ free more deep (piece (paced E w) st (E.pieces i)[k].1)) True (g k) prog m t a b out)
    (B : ∀ J : ℕ → List W → List W, Builds C X E i fun k => merged st (g k) (J k)) (room : ((E.pieces i).map (·.2.length)).sum ≤ 1 + 2 * (places (E.consts.shape i) false).length)
    {m₀} {P : C.Point} (k₀ : Constant E m₀ all) (p₀ : pace m₀ ∈ [v, v ||| 4]) (a : slotOf m₀ 17 < C.p) (b : slotOf m₀ 18 < C.p) (e : slotOf m₀ 20 = (4 * C.b : C.F).val) (hP : IsAff P (slotOf m₀ 17 : C.F) (slotOf m₀ 18))
    (f : 2 ≤ i → 0 < slotOf m₀ 19 ∧ slotOf m₀ 19 < C.p) : ∃ r, Spread C E.consts (if i = 3 then slotOf m₀ 19 else 1) i P r ∧ Chain C E X run all (E.pieces i) m₀ r := by
  let Link (z : ℕ → List W) (J : ℕ → List W → List W) (j : ℕ) := ∀ c ∈ cells, (z (j + 1)).getD (1 + c) 0 = (merged st (g j) (J j) (z j)).getD (1 + c) 0
  let Ag (x : List W) (m : machine.Memory) := ∀ c < memoryWords, c ≠ 119 → x.getD (1 + c) 0 = (wl m.val).getD c 0
  have ag {x m} (h : Ag x m) {l : List ℕ} (hl : ∀ c ∈ l, c < memoryWords ∧ c ≠ 119) : Small.words x.tail l = Small.words (wl m.val) l :=
    List.map_congr_left fun c hc => (tail_getD ..).trans (h c (hl c hc).1 (hl c hc).2)
  have start : Ag (0 :: wl m₀.val) m₀ := fun c _ _ => by rw [Nat.add_comm]; rfl
  have whole (k z J) (z0 : Ag (z 0) m₀) (h : ∀ j < k, Link z J j) : ∃ Z : ℕ → List W, (∀ j ≤ k, Z j = z j) ∧ Z (k + 1) = merged st (g k) (J k) (z k) ∧ (∀ j, Link Z J j) ∧
      ∃ r, Spread C E.consts (if i = 3 then slotOf m₀ 19 else 1) i P r ∧ ∀ j x, (wants E i)[j]? = some x → Shows X (merged st (g x.2) (J x.2) (Z x.2)).tail [x.1] [r.getD j []] := by
    let Z : ℕ → List W := Nat.rec (z 0) fun j y => if j < k then z (j + 1) else merged st (g j) (J j) y
    have s (j) : Z (j + 1) = if j < k then z (j + 1) else merged st (g j) (J j) (Z j) := rfl
    have low : ∀ j ≤ k, Z j = z j := fun | 0, _ => rfl | j + 1, hj => by rw [s, if_pos (by omega)]
    have link (j) : Link Z J j := fun c hc => by
      by_cases q : j < k
      · rw [low _ q, low _ q.le]; exact h j q c hc
      · rw [s, if_neg q]
    have := (B J _ _ Z a b (by rw [low 0 (by omega), ag z0 (by decide)]; rfl) (by rw [low 0 (by omega), ag z0 (by decide)]; rfl) (by rw [low 0 (by omega), ag z0 (by decide)]; exact e)).2 (fun j _ => link j) P hP
    rw [low 0 (by omega), ag z0 (by decide)] at this
    exact ⟨Z, low, by rw [s, if_neg (by omega), low k le_rfl], link, this f⟩
  obtain ⟨-, -, -, -, r, hr, -⟩ := whole 0 (fun _ => 0 :: wl m₀.val) (fun _ _ => []) start nofun
  refine ⟨r, hr, ?_⟩
  have len : 1 + 2 * (places (E.consts.shape i) false).length ≤ r.length := by
    obtain ⟨_, _, -, -, ⟨l, h, rfl⟩, rfl⟩ := hr
    have := h.length_eq
    rw [show (i == 2) = false by simpa using hi] at this ⊢
    simp only [Bool.false_eq_true, if_false, List.append_nil] at this ⊢
    simp [length_listed, this]; omega
  suffices ∀ d k, k + d = (E.pieces i).length → ∀ m z J, Constant E m all → pace m ∈ [v, v ||| 4] → Ag (z 0) m₀ → Ag (z k) m → (∀ j < k, Link z J j) →
      Chain C E X run all ((E.pieces i).drop k) m (r.drop (((E.pieces i).take k).map (·.2.length)).sum) from this _ 0 (Nat.zero_add _) m₀ (fun _ => 0 :: wl m₀.val) (fun _ _ => []) k₀ p₀ start start nofun
  intro d
  induction d with
  | zero => intro k hk m z J _ _ _ _ _; rw [List.drop_of_length_le (by omega)]; trivial
  | succ d ih =>
    intro k hk m z J cm pm z0 zk links
    have hk' : k < (E.pieces i).length := by omega
    rw [List.drop_eq_getElem_cons hk']
    intro prog t u u' out pre lo
    obtain ⟨control, rest, h⟩ := acts k hk' _ pm prog m t u u' out (fits_of fr (r := piece E st _) ⟨pre, cm, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, lo⟩ rfl)
    refine spec_mono h fun y ⟨_, _, _, res, keep⟩ => ?_
    have lm (m : machine.Memory) : (wl m.val).length = memoryWords := (wl_length _).trans m.property
    let x := control :: wl m.val ++ rest
    have ax' (c) (hc : c < memoryWords) : x.getD (1 + c) 0 = (wl m.val).getD c 0 := by rw [Nat.add_comm]; exact List.getD_append (wl m.val) _ _ _ (lm m ▸ hc)
    have ax : Ag x m := fun c hc _ => ax' c hc
    have fx : feed st x = argsOf (callOf c₀ free more deep (piece (paced E (pace m)) st (E.pieces i)[k].1)).toRun m t u u' ++ control :: wl m.val ++ packed out.val 0 ++ rest := by
      rw [feed, show Small.words x.tail st = Small.words (wl m.val) st from List.map_congr_left fun c hc => (tail_getD ..).trans (ax' c (lt c hc))]; simp [argsOf, callOf, piece, packed, cellsOf, x]
    obtain ⟨Z, low, next, link, r', hr', shows⟩ := whole k (Function.update z k x) (Function.update J k fun _ => wl y.2.1.val)
      (by by_cases q : k = 0
          · subst q; rw [Function.update_self]; exact fun c hc n => (ax c hc n).trans ((zk c hc n).symm.trans (z0 c hc n))
          · rwa [Function.update_of_ne (Ne.symm q)])
      (fun j hj c hc => by
        have c' : c < memoryWords ∧ c ≠ 119 := by simp only [cells, List.mem_append, List.mem_range'_1, slot, fieldAt, memoryWords] at *; omega
        rw [Function.update_of_ne hj.ne, Function.update_of_ne hj.ne, ← links j hj c hc]
        by_cases q : j + 1 = k
        · subst q; rw [Function.update_self]; exact (ax c c'.1 c'.2).trans (zk c c'.1 c'.2).symm
        · rw [Function.update_of_ne q])
    simp only [Function.update_self] at next
    have tail : (merged st (g k) (fun _ => wl y.2.1.val) x).tail = wl y.2.1.val := List.ext_getElem (by simp [merged, lm]) fun c h1 h2 => by
      simp only [merged, List.tail_cons, List.getElem_map, List.getElem_range]
      split
      · rename_i q
        have := res (st.idxOf c) (List.idxOf_lt_length_of_mem q)
        simp only [callOf, piece, List.getElem_idxOf, cellsOf, Nat.reduceAdd, Nat.reduceDiv, Nat.add_zero] at this fx
        rw [fx, ← this, List.getD_eq_getElem _ _ h2]
      · exact List.getD_eq_getElem _ _ h2
    obtain rfl := Spread.unique hi hr hr'
    obtain ⟨cy, py⟩ := kept_of fr cm len' (r := piece (paced E (pace m)) st _) rfl (keep trivial)
    have sum : (((E.pieces i).take (k + 1)).map (·.2.length)).sum = (((E.pieces i).take k).map (·.2.length)).sum + (E.pieces i)[k].2.length := by
      rw [List.take_succ_eq_append_getElem hk', List.map_append, List.sum_append]; rfl
    have le : (((E.pieces i).take (k + 1)).map (·.2.length)).sum ≤ ((E.pieces i).map (·.2.length)).sum := ((List.take_sublist ..).map _).sum_le_sum (by simp)
    refine ⟨cy, shows_all _ _ (by rw [List.length_drop]; omega) fun j hj => ?_, ?_⟩
    · have := shows _ _ (wants_at (E.pieces i) 0 k j hk' hj)
      simp only [Nat.zero_add, low k le_rfl, Function.update_self, tail] at this
      simpa using this
    · intro m' wm
      obtain ⟨cm', pm', same⟩ := warm w wm cy
      rw [List.drop_drop, ← sum]
      refine ih (k + 1) (by omega) _ Z _ cm' ((by decide : ∀ v < 16, v &&& 4 = 0 → ∀ a ∈ [v, v ||| 4], ∀ b ∈ [a, a &&& 11], b ∈ [v, v ||| 4]) v v0.1 v0.2 _ pm _ (by simpa [py] using pm')) ?_
        (fun c _ n => by rw [next, ← tail_getD, tail, same c n]) fun j _ => link j
      rw [low 0 (by omega)]
      by_cases q : k = 0
      · subst q; rw [Function.update_self]; exact fun c hc n => (ax c hc n).trans ((zk c hc n).symm.trans (z0 c hc n))
      · rwa [Function.update_of_ne (Ne.symm q)]

omit w in
theorem runs_of {R : ℕ} {i} (i17 : i < 19) (h : ∀ A ∈ As, ∀ v, v / 16 ∈ E.highs i → ∃ _ : Routines, Wholes C E.consts ∧ Serves env p A (callOf c₀ free more deep) C (paced E v) R X i) (ok : E.Fine C R) (fit : fitting E st)
    (ext : Extern env p As c₀.entry c₀.stack run) : Runs C E X run all i := fun u hu prog m t a b out ι ask G _ => by
  simp only [fitting, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at fit
  obtain ⟨⟨⟨⟨f1, -⟩, f5⟩, -⟩, -⟩ := fit
  have s8 (r v) (c : r.consts = (paced E v).constants.zipIdx.map (·.swap)) : deep r % 8 = 0 := (fr r ⟨v, c⟩).2.2.2.2
  obtain ⟨A, hA, ext⟩ := ext prog m t a b out
  obtain ⟨_, wh, f, pf, cf⟩ := h A hA (pace m) (ask.constants.2.symm ▸ hu)
  have ru := run_with E (E.constants.set 119 (pace m)) i
  rw [Dump.runOf, if_pos (by omega), ru] at pf
  obtain ⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩ := f1 i i17
  obtain ⟨control, rest, k⟩ := (within fr ⟨_, rfl⟩ (by exact g5) ext).performs (g := callOf c₀ free more deep _) (by
    have : (deep { E.run i with consts := (paced E (pace m)).constants.zipIdx.map (·.swap) } % 8 == 0) = (0 % 8 == 0) := by rw [s8 _ (pace m) rfl]
    unfold modest at g1 ⊢; exact this ▸ g1) pf (fits_of fr ask rfl)
  refine spec_mono k fun y ⟨y1, y2, y3, y4, y5⟩ => ?_
  have P := (cf _).promise (ok_with (fun _ => set_spare rfl) ⟨ok, wh⟩) i17 ι fun g hg => by
    rw [ru] at hg
    have := given_append (rest := control :: wl m.val ++ packed out.val (E.run i).out ++ rest) (args_length ask.tables ▸ g2 g hg) (G g hg)
    simpa only [List.append_assoc, List.cons_append] using this
  rw [consts_with fun _ => set_spare rfl, ru] at P
  simp only [List.append_assoc, List.cons_append, callOf] at y1 y3 y4
  refine ⟨y2, fun c hc => ?_, fun s => (kept_of fr ask.constants f5 rfl (y5 (.inl (Bool.eq_false_iff.2 s)))).1, fun mt => ?_, fun i3 u v e0 e1 lu lv bad => ?_⟩
  · cases s : (E.run i).secret
    · exact y5 (.inl s) c (List.mem_append_left _ (List.mem_append_right _ hc))
    · simp [s] at g4; simp [g4] at hc
  · obtain ⟨r, sh, sy⟩ := P.1 mt
    dsimp only at sh
    rw [(run_consts i).2] at sh ⊢
    exact ⟨r, shows_results (List.all_eq_true.2 g3) sh (says_head i17 mt sy) y1 (y2.trans ask.out) y3 y4, sy⟩
  · have := status_of (P.2 i3 u v e0 e1 lu lv bad)
    simp only [List.head?_cons, Option.some.injEq, List.cons.injEq, and_true] at this
    rw [y1]; exact this ▸ rfl

theorem Assembly.obeys {R : ℕ} (h : Assembly env p As (callOf c₀ free more deep) C E R X st) (ok : E.Fine C R) (fit : fitting E st)
    (ext : Extern env p As c₀.entry c₀.stack run) : Obeys C E X run all := by
  have fit' := fit
  simp only [fitting, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at fit
  obtain ⟨⟨⟨⟨f1, f2⟩, f5⟩, f3⟩, f4⟩ := fit
  have s8 (r v) (c : r.consts = (paced E v).constants.zipIdx.map (·.swap)) : deep r % 8 = 0 := (fr r ⟨v, c⟩).2.2.2.2
  refine ⟨fun i hi => runs_of fr (hi.trans_le count_le) (fun A hA v => h.serves A hA v i (List.mem_append_left _ (List.mem_range.2 (hi.trans_le count_le))) (.inl hi)) ok fit' ext, fun n hn u hu prog m t a b out ask => ?_, fun u hu prog m t a b out ask => ?_, fun i hi m P c a b e hP f => ?_⟩
  · obtain ⟨A, hA, ext⟩ := ext prog m t a b out
    obtain ⟨_, -, f, pf, cf⟩ := h.serves A hA (pace m) (100 + n) (List.mem_append_right _ (List.mem_range'_1.2 (by omega))) (.inr (by omega)) (by
      rw [show pace m / 16 = u from ask.constants.2]; simpa [Dump.highs, show 99 ≤ 100 + n ∧ 100 + n ≠ 1 ∧ 100 + n ≠ 2 ∧ 100 + n ≠ 15 ∧ 100 + n ≠ 16 ∧ 100 + n ≠ 99 by omega] using hu)
    rw [Dump.runOf, if_neg (by omega), Nat.add_sub_cancel_left] at pf
    obtain ⟨control, rest, k⟩ := (within fr ⟨_, rfl⟩ (by exact (by decide : brief [0])) ext).performs (g := callOf c₀ free more deep (digestRun (paced E (pace m)) n)) (by
      have := s8 (digestRun (paced E (pace m)) n) _ rfl
      simp only [digestRun] at this
      simp only [modest, callOf, digestRun, most, this, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨⟨⟨⟨⟨by simp, by simp⟩, decide_eq_true (by omega)⟩, by simp⟩, by simp⟩, rfl⟩, by decide⟩) pf (fits_of fr ask (by simp only [digestRun]))
    refine spec_mono k fun y ⟨_, _, _, y4, y5⟩ => ⟨?_, fun c hc => y5 (.inr (Nat.le_add_right ..)) c (List.mem_append_left _ (by simp only [callOf]; exact List.mem_append_right _ hc))⟩
    generalize hx : argsOf _ m t a b ++ _ :: wl m.val ++ _ ++ rest = x at y4
    have la : n ≤ a.val.length := ask.in0
    have := (cf x (fun _ => values ((bl a.val).take n)) (fun g hg => by
      rw [Dump.givenOf, if_neg (by omega), Nat.add_sub_cancel_left] at hg
      have := given_append (rest := control :: wl m.val ++ packed out.val 0 ++ rest) (by
        simp only [Dump.bytesGiven, List.mem_map, List.mem_range] at hg; obtain ⟨k, hk, rfl⟩ := hg; simpa [Given.below, packed_length] using hk) (bytes_given (X := X) (ι := fun _ => values ((bl a.val).take n)) la rfl g hg)
      simpa [← hx, argsOf, callOf, digestRun, Small.words, show packed b.val 0 = [] from rfl] using this)).1 [[0], [beNat ((bl a.val).take n)]] fun ι' s => by
        rw [treeOf, if_neg (by omega), Nat.add_sub_cancel_left]
        refine ⟨fine_real, congrArg₂ (· :: [·]) rfl (load_real (K := { E.consts with size := n }) (s 0 (by decide)) (by simp [bl, la]))⟩
    rw [Dump.wantOf, if_neg (by omega)] at this
    obtain ⟨_, _ | ⟨-, _ | ⟨q, _ | _⟩⟩, e⟩ := this
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at e
    have q : _ = [number (Small.words (f x) (List.range' 1 9))] := q
    rw [e.2, List.cons.injEq] at q
    rw [q.1, slotOf]
    refine congrArg number (List.ext_getElem (by simp [Small.words, number9]) fun j h1 _ => ?_)
    simpa [Small.words, callOf, digestRun, cellsOf] using y4 j (by simpa [Small.words, callOf, digestRun] using h1)
  · obtain ⟨A, hA, ext⟩ := ext prog m t a b out
    exact (within fr ⟨_, rfl⟩ (by exact (by decide : brief [256])) ext).ends (g := callOf c₀ free more deep (wipeRun (paced E (pace m)))) (by simpa [modest, callOf, wipeRun, most] using s8 (wipeRun (paced E (pace m))) _ rfl) (h.ends A hA _ (ask.constants.2.symm ▸ hu)) (fits_of fr ask rfl)
  · obtain ⟨v0, v1⟩ := (by decide : ∀ v < 16, (v &&& 11 < 16 ∧ v &&& 11 &&& 4 = 0) ∧ v ∈ [v &&& 11, v &&& 11 ||| 4]) (pace m) (by have : pace m / 16 = 0 := c.2; omega)
    obtain ⟨move, pl, s⟩ := h.writes _ v0.1 v0.2 i hi
    obtain ⟨g, pg, B⟩ := s.builds pl
    refine chain fr w f5 (by rintro rfl; simp at hi) h.nodup f3 v0 (fun k hk w hw prog m t a b out => ?_) (fun J => B _ fun k x => merged_at h.nodup f3 _ _ x) (f4 i hi).2 c v1 a b e hP
      fun q => f (by simp at hi; omega)
    obtain ⟨A, hA, ext⟩ := ext prog m t a b out
    have := (within fr ⟨_, rfl⟩ (by exact ((f4 i hi).1 _ (List.getElem_mem hk)).2) ext).performs (g := callOf c₀ free more deep (piece (paced E w) st (E.pieces i)[k].1)) (by
      have := s8 (piece (paced E w) st (E.pieces i)[k].1) _ rfl
      simp only [piece] at this
      simpa [modest, callOf, piece, this, ((f4 i hi).1 _ (List.getElem_mem hk)).1] using f3) (pg k hk A hA w hw)
    simpa [callOf, piece] using this

omit fr w

theorem constant_like {free k m u} (len : k.length = E.constants.length) (same : ∀ c ∉ free, k[c]? = E.constants[c]?) : Constant { E with constants := k } m free u ↔ Constant E m free u := by
  simp only [Constant, len]; exact and_congr_left' (forall₂_congr fun c _ => imp_congr_right fun f => by rw [same c f])

/-- The free words of the dump do not matter. -/
theorem _root_.NistP.Small.Aeneas.Runs.like {free i} (h : Runs C E X run free i) {k : List ℕ} (len : k.length = E.constants.length) (same : ∀ c ∉ free, k[c]? = E.constants[c]?)
    (K : Dump.consts { E with constants := k } = E.consts) : Runs C { E with constants := k } X run free i := fun u hu prog m t a b out ι ask G mt => by
  rw [run_with E k] at ask G ⊢
  rw [K] at mt ⊢
  exact spec_mono (h u hu prog m t a b out ι ⟨ask.1, (constant_like len same).1 ask.2, ask.3, ask.4, ask.5, ask.6⟩ G mt) fun y ⟨a, b, c, d⟩ => ⟨a, b, fun s => (constant_like len same).2 (c s), d⟩

theorem _root_.NistP.Small.Aeneas.Obeys.like {free} (h : Obeys C E X run free) {k : List ℕ} (len : k.length = E.constants.length) (same : ∀ c ∉ free, k[c]? = E.constants[c]?)
    (K : Dump.consts { E with constants := k } = E.consts) : Obeys C { E with constants := k } X run free := by
  have co {m u} := constant_like (m := m) (u := u) len same
  have ch : ∀ l m r, Chain C E X run free l m r → Chain C { E with constants := k } X run free l m r := by
    intro l; induction l with
    | nil => exact fun _ _ _ => trivial
    | cons x l ih => exact fun m r c prog t a b out p o => spec_mono (c prog t a b out p o) fun y ⟨a, b, c⟩ => ⟨co.2 a, b, fun m' w => ih _ _ (c m' w)⟩
  refine ⟨fun i hi => (h.runs i hi).like len same K, fun n hn u hu prog m t a b out ask => ?_, fun u hu prog m t a b out ask => ?_, fun i hi m P c a b e hP f => ?_⟩
  · exact h.digest n hn u hu prog m t a b out ⟨ask.1, co.1 ask.2, ask.3, ask.4, ask.5, ask.6⟩
  · exact h.wipe u hu prog m t a b out ⟨ask.1, co.1 ask.2, ask.3, ask.4, ask.5, ask.6⟩
  · obtain ⟨r, s, c⟩ := h.builds i hi m P (co.1 c) a b e hP f
    exact ⟨r, K ▸ s, ch _ _ _ c⟩

end NistP.Small.Aeneas.Join
