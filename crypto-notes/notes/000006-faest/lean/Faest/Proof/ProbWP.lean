import Faest.Proof.ProbBasic
/-! Running programs against the lazily sampled oracle; deterministic evaluation in a cache. -/
namespace Faest
open Prog
variable {m : Nat} {α β γ σ : Type} {S : Sig}

abbrev run (p : Prog (RO m) α) (c : Cache m) : Prog Sig.empty (α × Cache m) := p.simulate lazyRO c
/-- Expected value of `f` after running `p` from cache `c`. -/
def wp (p : Prog (RO m) α) (c : Cache m) (f : α × Cache m → Rat) : Rat := (run p c).expect f

theorem lazyRO_hit {q : Query} {c : Cache m} {a} (h : c.lookup q = some a) : lazyRO q c = .pure (a, c) := by
  simp [lazyRO, h]
theorem lazyRO_miss {q : Query} {c : Cache m} (h : c.lookup q = none) :
    lazyRO q c = (bits m).bind fun a => .pure (a, (q, a) :: c) := by simp [lazyRO, h]
theorem all_lazyRO {P : BitVec m × Cache m → Prop} {q : Query} {c : Cache m}
    (h1 : ∀ a, c.lookup q = some a → P (a, c)) (h2 : c.lookup q = none → ∀ a, P (a, (q, a) :: c)) :
    All P (lazyRO q c) := by
  cases e : c.lookup q with
  | some a => rw [lazyRO_hit e]; exact h1 a e
  | none => rw [lazyRO_miss e]; exact all_bind.2 (all_of_forall (h2 e) _)

theorem probROM_eq (p : Prog (RO m) Bool) : probROM p = wp p [] fun r => ind (r.1 = true) := by
  simp only [probROM, prob_eq, expect_bind, wp, run, expect_pure]
theorem run_ask (q : Query) (c : Cache m) : run (ask (S := RO m) q) c = lazyRO q c :=
  simulate_ask (S := RO m) lazyRO q c
@[simp] theorem wp_pure (a : α) (c : Cache m) (f) : wp (.pure a) c f = f (a, c) := rfl
theorem wp_bind (p : Prog (RO m) α) (g : α → Prog (RO m) β) (c) (f) :
    wp (p.bind g) c f = wp p c fun r => wp (g r.1) r.2 f := by
  simp only [wp, run, simulate_bind, expect_bind]
theorem wp_unif (n) (k : Fin (n + 1) → Prog (RO m) α) (c) (f) :
    wp (.unif n k) c f = avg fun i => wp (k i) c f := by
  simp only [wp, run, simulate_unif, expect_unif]
theorem wp_bits (n : Nat) (c : Cache m) (f) : wp (bits n) c f = avg fun a => f (a, c) := by
  simp only [wp, run, simulate_bits, expect_bind, expect_bits, expect_pure]
/-- `p` only flips coins, uniformly on `α`. -/
def WUnif [Enum α] (p : Prog (RO m) α) : Prop := ∀ c f, wp p c f = avg fun a => f (a, c)
theorem wUnif_bits (n : Nat) : WUnif (m := m) (bits n) :=
  wp_bits n
theorem WUnif.vec [Enum α] {p : Prog (RO m) α} (h : WUnif p) (k : Nat) : WUnif (vec p k) := by
  induction k with
  | zero => intro c f; simp [Prog.vec, avg_vec_zero]
  | succ k ih => intro c f; simp only [Prog.vec, wp_bind, wp_pure, h _]; rw [ih, avg_vec_succ]
theorem wp_ask_hit {q : Query} {c : Cache m} {a} (h : c.lookup q = some a) (f) :
    wp (ask (S := RO m) q) c f = f (a, c) := by
  rw [wp, run_ask, lazyRO_hit h]; rfl
theorem wp_ask_miss {q : Query} {c : Cache m} (h : c.lookup q = none) (f) :
    wp (ask (S := RO m) q) c f = avg fun a => f (a, (q, a) :: c) := by
  rw [wp, run_ask, lazyRO_miss h, expect_bind, expect_bits]; rfl
theorem wp_mono_on {P : α × Cache m → Prop} {p : Prog (RO m) α} {c} (hp : All P (run p c)) {f g}
    (h : ∀ r, P r → f r ≤ g r) : wp p c f ≤ wp p c g :=
  expect_mono_on hp h
theorem wp_mono (p : Prog (RO m) α) (c) {f g} (h : ∀ r, f r ≤ g r) : wp p c f ≤ wp p c g :=
  expect_mono _ h
theorem wp_congr_on {P : α × Cache m → Prop} {p : Prog (RO m) α} {c} (hp : All P (run p c)) {f g}
    (h : ∀ r, P r → f r = g r) : wp p c f = wp p c g :=
  expect_congr_on hp h
@[simp] theorem wp_const (p : Prog (RO m) α) (c) (x : Rat) : wp p c (fun _ => x) = x :=
  expect_const _ x
theorem wp_add (p : Prog (RO m) α) (c) (f g) : wp p c (fun r => f r + g r) = wp p c f + wp p c g :=
  expect_add _ f g
theorem wp_mul_left (p : Prog (RO m) α) (c) (x : Rat) (f) : wp p c (fun r => x * f r) = x * wp p c f :=
  expect_mul_left _ x f
theorem wp_le (p : Prog (RO m) α) (c) {f} {x : Rat} (h : ∀ r, f r ≤ x) : wp p c f ≤ x :=
  expect_le _ h
theorem wp_nonneg (p : Prog (RO m) α) (c) {f} (h : ∀ r, 0 ≤ f r) : 0 ≤ wp p c f :=
  expect_nonneg _ h
theorem wp_avg_comm [Enum β] (p : Prog (RO m) α) (c) (f : α × Cache m → β → Rat) :
    wp p c (fun r => avg (f r)) = avg fun b => wp p c fun r => f r b :=
  expect_avg_comm _ f
theorem wp_expect_comm (p : Prog (RO m) α) (c) (q : Prog Sig.empty β) (f : α × Cache m → β → Rat) :
    wp p c (fun r => q.expect (f r)) = q.expect fun b => wp p c fun r => f r b :=
  expect_comm _ q f
/-- A program without oracles, seen as a program with oracles. -/
def Prog.embed (p : Prog Sig.empty α) : Prog S α := p.lift fun (q : Empty) => nomatch q
theorem wp_embed (p : Prog Sig.empty α) (c : Cache m) (f) :
    wp p.embed c f = p.expect fun a => f (a, c) := by
  induction p with
  | pure a => rfl
  | unif n k ih => rw [expect_unif]; exact (wp_unif _ _ _ _).trans (avg_congr fun i => ih i)
  | query q => exact nomatch q
/-- A handler into the random oracle, composed with lazy sampling. -/
theorem wp_simulate (h : Handler S (RO m) σ) (p : Prog S α) (s : σ) (c) (f) :
    wp (p.simulate h s) c f =
      (p.simulate (comp h lazyRO) (s, c)).expect fun r => f ((r.1, r.2.1), r.2.2) := by
  simp only [wp, run, simulate_simulate, expect_bind, expect_pure]
theorem expect_comp (h : Handler S (RO m) σ) (q : S.Q) (s : σ) (c) (f) :
    (comp h lazyRO q (s, c)).expect f = wp (h q s) c fun r => f (r.1.1, (r.1.2, r.2)) := by
  simp only [wp, run, comp, expect_bind, expect_pure]
theorem all_comp (h : Handler S (RO m) σ) (q : S.Q) (s : σ) (c) (P) :
    All P (comp h lazyRO q (s, c)) ↔ All (fun r => P (r.1.1, (r.1.2, r.2))) (run (h q s) c) := by
  simp only [run, comp, all_bind, all_pure]
theorem all_run_bind {P : β × Cache m → Prop} {p : Prog (RO m) α} {g : α → Prog (RO m) β} {c} :
    All P (run (p.bind g) c) ↔ All (fun r => All P (run (g r.1) r.2)) (run p c) := by
  simp only [run, simulate_bind, all_bind]
theorem all_run_ask {P : BitVec m × Cache m → Prop} {q : Query} {c : Cache m}
    (h1 : ∀ a, c.lookup q = some a → P (a, c)) (h2 : c.lookup q = none → ∀ a, P (a, (q, a) :: c)) :
    All P (run (ask (S := RO m) q) c) := by
  rw [run_ask]; exact all_lazyRO h1 h2
/-- Cache invariants preserved by adding a fresh point hold after any run. -/
theorem all_run_inv {I : Cache m → Prop} (hI : ∀ c q a, I c → c.lookup q = none → I ((q, a) :: c))
    (p : Prog (RO m) α) {c} (hc : I c) : All (fun r => I r.2) (run p c) :=
  all_simulate (S := RO m) (fun q c hc => all_lazyRO (fun _ _ => hc) fun h a => hI c q a hc h) p hc

/-! ### Caches -/
/-- `c'` answers everything `c` answers, identically. -/
def Ext (c c' : Cache m) : Prop := ∀ q a, c.lookup q = some a → c'.lookup q = some a
theorem Ext.refl (c : Cache m) : Ext c c :=
  fun _ _ h => h
theorem Ext.trans {a b c : Cache m} (h : Ext a b) (h' : Ext b c) : Ext a c :=
  fun q x hx => h' q x (h q x hx)
theorem Ext.cons {c : Cache m} {q} (h : c.lookup q = none) (a) : Ext c ((q, a) :: c) := by
  intro q' b hb
  by_cases e : q' = q
  · subst e; rw [h] at hb; cases hb
  · rw [List.lookup_cons, beq_false_of_ne e]; exact hb
theorem lookup_cons_self (q : Query) (a : BitVec m) (c : Cache m) : ((q, a) :: c).lookup q = some a := by
  simp
theorem lookup_cons_ne {q q' : Query} (h : q' ≠ q) (a : BitVec m) (c : Cache m) :
    ((q, a) :: c).lookup q' = c.lookup q' := by
  rw [List.lookup_cons, beq_false_of_ne h]
theorem mem_of_lookup {c : Cache m} {q a} (h : c.lookup q = some a) : (q, a) ∈ c := by
  induction c with
  | nil => cases h
  | cons e c ih =>
    obtain ⟨q', b⟩ := e
    by_cases e : q = q'
    · subst e; rw [lookup_cons_self] at h; cases h; simp
    · rw [lookup_cons_ne e] at h; exact List.mem_cons_of_mem _ (ih h)
theorem lookup_eq_none_iff' {c : Cache m} {q} : c.lookup q = none ↔ ∀ a, (q, a) ∉ c := by
  induction c with
  | nil => simp
  | cons e c ih =>
    obtain ⟨q', b⟩ := e
    by_cases e : q = q'
    · subst e; rw [lookup_cons_self]; exact ⟨nofun, fun h => (h b (by simp)).elim⟩
    · rw [lookup_cons_ne e, ih]; simp [e]
/-- No point occurs twice. -/
def KeysNodup (c : Cache m) : Prop := (c.map (·.1)).Nodup
theorem KeysNodup.cons {c : Cache m} (h : KeysNodup c) {q} (hq : c.lookup q = none) (a) :
    KeysNodup ((q, a) :: c) := by
  refine List.nodup_cons.2 ⟨fun hm => ?_, h⟩
  obtain ⟨⟨q', b⟩, hb, rfl⟩ := List.mem_map.1 hm
  exact lookup_eq_none_iff'.1 hq b hb
theorem KeysNodup.lookup_of_mem {c : Cache m} (h : KeysNodup c) {q a} (hm : (q, a) ∈ c) :
    c.lookup q = some a := by
  induction c with
  | nil => cases hm
  | cons e c ih =>
    obtain ⟨q', b⟩ := e
    have ⟨h1, h2⟩ := List.nodup_cons.1 h
    rcases List.mem_cons.1 hm with e | hm'
    · cases e; exact lookup_cons_self _ _ _
    · have : q ≠ q' := by rintro rfl; exact h1 (List.mem_map.2 ⟨_, hm', rfl⟩)
      rw [lookup_cons_ne this]; exact ih h2 hm'
theorem KeysNodup.suffix {c c' : Cache m} (h : KeysNodup c) (hs : c' <:+ c) : KeysNodup c' ∧ Ext c' c :=
  ⟨List.Nodup.sublist (hs.sublist.map _) h, fun _ _ hq => h.lookup_of_mem (hs.subset (mem_of_lookup hq))⟩
theorem run_suffix (p : Prog (RO m) α) (c) : All (fun r => c <:+ r.2 ∧ Ext c r.2) (run p c) :=
  all_run_inv (I := fun c' => c <:+ c' ∧ Ext c c')
    (fun _ _ a h hq => ⟨h.1.trans (List.suffix_cons _ _), h.2.trans (Ext.cons hq a)⟩) p
    ⟨List.suffix_refl _, Ext.refl _⟩
theorem run_keysNodup (p : Prog (RO m) α) {c} (h : KeysNodup c) : All (fun r => KeysNodup r.2) (run p c) :=
  all_run_inv (fun _ _ a h hq => h.cons hq a) p h
/-- Number of entries with tag `t`. -/
def count (t : Tag) (c : Cache m) : Nat := c.countP fun e => e.1.tag = t
theorem run_count (t : Tag) {p : Prog (RO m) α} {n} (h : AtMost (fun q : Query => q.tag = t) p n) (c) :
    All (fun r => count t r.2 ≤ count t c + n) (run p c) := by
  induction p generalizing n c with
  | pure a => exact Nat.le_add_right _ _
  | unif k g ih => exact fun i => ih i (h i) c
  | query q g ih =>
    have h0 : All (fun r : BitVec m × Cache m => count t r.2 ≤ count t c + if q.tag = t then 1 else 0)
        (lazyRO q c) :=
      all_lazyRO (fun _ _ => Nat.le_add_right _ _) fun _ a => by simp [count, List.countP_cons]
    refine h0.bind fun r hr => ?_
    by_cases e : q.tag = t
    · simp only [AtMost, e, decide_true, ite_true] at h hr
      exact (ih r.1 (h.2 _) r.2).mono fun x hx => by omega
    · simp only [AtMost, e, decide_false, ite_false, Bool.false_eq_true] at h hr
      exact (ih r.1 (h _) r.2).mono fun x hx => by omega
/-- A program that never asks a query satisfying `P` leaves those points alone. -/
theorem run_lookup_of_atMost_zero {P : Query → Bool} {p : Prog (RO m) α} (h : AtMost P p 0) (c) :
    All (fun r => ∀ q, P q → r.2.lookup q = c.lookup q) (run p c) := by
  induction p generalizing c with
  | pure a => exact fun _ _ => rfl
  | unif k g ih => exact fun i => ih i (h i) c
  | query q g ih =>
    have e : ¬ P q = true := fun e => by simp [AtMost, e] at h
    simp only [AtMost, e, ite_false, Bool.false_eq_true] at h
    have h0 : All (fun r : BitVec m × Cache m => ∀ q', P q' → r.2.lookup q' = c.lookup q') (lazyRO q c) :=
      all_lazyRO (fun _ _ _ _ => rfl) fun _ a q' hq => lookup_cons_ne (by rintro rfl; exact e hq) _ _
    exact h0.bind fun r hr => (ih r.1 (h _) r.2).mono fun x hx q' hq => (hx q' hq).trans (hr q' hq)

theorem lazyRO_lookup (q : Query) (c : Cache m) :
    All (fun r => r.2.lookup q = some r.1 ∧ ∀ q', q' ≠ q → r.2.lookup q' = c.lookup q') (lazyRO q c) :=
  all_lazyRO (fun _ h => ⟨h, fun _ _ => rfl⟩) fun _ _ =>
    ⟨lookup_cons_self _ _ _, fun _ h => lookup_cons_ne h _ _⟩

/-! ### Deterministic evaluation -/
def evalIn (c : Cache m) : Prog (RO m) α → Option α
  | .pure a => some a
  | .unif _ _ => none
  | .query q k => (c.lookup q).bind fun a => evalIn c (k a)
/-- The points read by the evaluation. -/
def readIn (c : Cache m) : Prog (RO m) α → List Query
  | .pure _ => []
  | .unif _ _ => []
  | .query q k => q :: (match c.lookup q with | some a => readIn c (k a) | none => [])
def NoCoin : Prog S α → Prop
  | .pure _ => True
  | .unif _ _ => False
  | .query _ k => ∀ r, NoCoin (k r)
@[simp] theorem noCoin_pure (a : α) : NoCoin (.pure a : Prog S α) := trivial
theorem noCoin_ask (q : S.Q) : NoCoin (ask q) :=
  fun _ => trivial
theorem NoCoin.bind {p : Prog S α} {f : α → Prog S β} (h : NoCoin p) (hf : ∀ a, NoCoin (f a)) :
    NoCoin (p.bind f) := by
  induction p with
  | pure a => exact hf a
  | unif => exact h.elim
  | query q k ih => exact fun r => ih r (h r)
theorem noCoin_mapList {f : α → Prog S β} (h : ∀ a, NoCoin (f a)) (l : List α) : NoCoin (mapList f l) := by
  induction l with
  | nil => trivial
  | cons a l ih => exact (h a).bind fun _ => ih.bind fun _ => trivial
@[simp] theorem evalIn_pure (c : Cache m) (a : α) : evalIn c (.pure a) = some a := rfl
@[simp] theorem evalIn_ask (c : Cache m) (q : Query) : evalIn c (ask (S := RO m) q) = c.lookup q := by
  simp [ask, evalIn]
theorem evalIn_bind (c : Cache m) (p : Prog (RO m) α) (g : α → Prog (RO m) β) :
    evalIn c (p.bind g) = (evalIn c p).bind fun a => evalIn c (g a) := by
  induction p with
  | pure a => rfl
  | unif => rfl
  | query q k ih => simp only [query_bind, evalIn]; cases c.lookup q <;> simp [ih]
theorem evalIn_bind_eq_some {c : Cache m} {p : Prog (RO m) α} {g : α → Prog (RO m) β} {b} :
    evalIn c (p.bind g) = some b ↔ ∃ a, evalIn c p = some a ∧ evalIn c (g a) = some b := by
  rw [evalIn_bind, Option.bind_eq_some_iff]
theorem evalIn_mapList {c : Cache m} {f : α → Prog (RO m) β} {l : List α} {bs : List β} :
    evalIn c (mapList f l) = some bs ↔ l.map (fun a => evalIn c (f a)) = bs.map some := by
  induction l generalizing bs with
  | nil => cases bs <;> simp [mapList]
  | cons a l ih =>
    simp only [mapList, evalIn_bind_eq_some, evalIn_pure, ih, Option.some.injEq, List.map_cons]
    constructor
    · rintro ⟨b, hb, bs', h, rfl⟩; simp [hb, h]
    · intro h
      cases bs with
      | nil => simp at h
      | cons b bs' => simp only [List.map_cons, List.cons.injEq] at h; exact ⟨b, h.1, bs', h.2, rfl⟩
theorem evalIn_ext {c c' : Cache m} (h : Ext c c') {p : Prog (RO m) α} {a} (hp : evalIn c p = some a) :
    evalIn c' p = some a ∧ readIn c' p = readIn c p := by
  induction p with
  | pure b => exact ⟨hp, rfl⟩
  | unif => cases hp
  | query q k ih =>
    simp only [readIn, evalIn] at hp ⊢
    cases e : c.lookup q with
    | none => simp [e] at hp
    | some b => simp only [e, Option.bind_some] at hp; simp [h q b e, ih b hp]
theorem run_of_evalIn {c : Cache m} {p : Prog (RO m) α} {a} (h : evalIn c p = some a) :
    run p c = .pure (a, c) := by
  induction p with
  | pure b => cases h; rfl
  | unif => cases h
  | query q k ih =>
    simp only [evalIn] at h
    cases e : c.lookup q with
    | none => simp [e] at h
    | some b =>
      simp only [e, Option.bind_some] at h
      simp only [run, simulate_query, lazyRO_hit e, pure_bind']; exact ih b h
theorem wp_of_evalIn {c : Cache m} {p : Prog (RO m) α} {a} (h : evalIn c p = some a) (f) :
    wp p c f = f (a, c) := by
  rw [wp, run_of_evalIn h]; rfl
theorem run_evalIn {p : Prog (RO m) α} (h : NoCoin p) (c) :
    All (fun r => evalIn r.2 p = some r.1) (run p c) := by
  induction p generalizing c with
  | pure b => rfl
  | unif => exact h.elim
  | query q k ih =>
    refine (lazyRO_lookup q c).bind fun r hr => ?_
    refine ((ih r.1 (h _) r.2).and (run_suffix _ _)).mono fun x hx => ?_
    simp [evalIn, hx.2.2 q r.1 hr.1, hx.1]

end Faest
