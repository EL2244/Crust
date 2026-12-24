import Shamir.Protocol.OffsetsDefs
/-! What the change of streams does to a member's dealings, double sharings and zero shares. -/
namespace Faest.Shamir.Off
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open List (finRange range)
variable {n m ν : Nat}

theorem sum_congr {f g : Fin n → K} (h : ∀ i, f i = g i) : sum f = sum g := congrArg sum (funext h)
theorem sum_add (f g : Fin n → K) : sum (fun i => f i + g i) = sum f + sum g := total_add ..
theorem sum_zero {f : Fin n → K} (h : ∀ i, f i = 0) : sum f = 0 := total_eq_zero fun i _ => h i
theorem total_single {ι : Type} [DecidableEq ι] {l : List ι} (nd : l.Nodup) {a} (ha : a ∈ l) {f : ι → K} (h : ∀ i, i ≠ a → f i = 0) :
    total l f = f a := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    have nd' := List.nodup_cons.1 nd
    show f b + total l f = f a
    by_cases e : b = a
    · subst e
      rw [total_eq_zero fun i hi => h i fun e => nd'.1 (e ▸ hi)]; grind
    · rw [h b e, ih nd'.2 (by simpa [Ne.symm e] using ha)]; grind
theorem sum_single (a : Fin n) {f : Fin n → K} (h : ∀ i, i ≠ a → f i = 0) : sum f = f a :=
  total_single (List.nodup_finRange n) (List.mem_finRange a) h
theorem sum_split (a : Fin n) (f : Fin n → K) : sum f = f a + sum fun i => if i = a then 0 else f i := by
  rw [← sum_single a (f := fun i => if i = a then f a else 0) (fun i h => ite_eq_right h) |>.trans (ite_eq_left rfl) |>.symm.symm, ← sum_add]
  · exact sum_congr fun i => by split <;> grind
theorem map_sum (φ : K → K) (h : ∀ a b, φ (a + b) = φ a + φ b) (f : Fin n → K) : φ (sum f) = sum fun i => φ (f i) := map_total φ h _ f
theorem sum_total {ι : Type} (l : List ι) (f : Fin n → ι → K) : sum (fun i => total l (f i)) = total l fun a => sum (f · a) := total_comm ..
theorem times_add (b : Bool) (u v : K) : times b (u + v) = times b u + times b v := by cases b <;> simp [times] <;> grind
theorem times_zero (b : Bool) : times b 0 = 0 := by cases b <;> rfl
theorem times_comm (b c : Bool) (v : K) : times b (times c v) = times c (times b v) := by cases b <;> cases c <;> rfl
theorem proj_zero (F : Subfield) : F.proj 0 = 0 := by have := F.proj_add 0 0; grind
theorem proj_times (F : Subfield) (b : Bool) (v : K) : F.proj (times b v) = times b (F.proj v) := by
  cases b <;> simp [times]
theorem eval_add (c : Table n ν) (x y : Sharing n ν) : c.eval (fun i p => x i p + y i p) = c.eval x + c.eval y := by
  simp only [Table.eval, times_add, sum_add]
theorem eval_congr (c : Table n ν) {x y : Sharing n ν} (h : ∀ i p, c i p = true → x i p = y i p) : c.eval x = c.eval y :=
  sum_congr fun i => sum_congr fun p => by
    cases e : c i p
    · rfl
    · rw [h i p e]
theorem eval_times (c : Table n ν) (b : Bool) (x : Sharing n ν) : c.eval (fun i p => times b (x i p)) = times b (c.eval x) := by
  simp only [Table.eval, map_sum (times b) (times_add b), times_comm b]
theorem eval_total {ι : Type} (c : Table n ν) (l : List ι) (x : ι → Sharing n ν) :
    c.eval (fun i p => total l fun a => x a i p) = total l fun a => c.eval (x a) := by
  simp only [Table.eval, map_total (times _) (times_add _)]
  rw [sum_congr fun i => sum_total l _]; exact sum_total ..
theorem eval_sum (c : Table n ν) (x : Fin m → Sharing n ν) : c.eval (fun i p => sum fun l => x l i p) = sum fun l => c.eval (x l) :=
  eval_total c (finRange m) x
theorem value_add (x y : Sharing n ν) : value (fun i p => x i p + y i p) = value x + value y := by simp only [value, sum_add]
theorem valid_add (S : Scheme n) {x y : Sharing n S.ν} (hx : S.valid x = true) (hy : S.valid y = true) :
    S.valid (fun i p => x i p + y i p) = true := by
  simp only [Scheme.valid, List.all_eq_true, decide_eq_true_eq] at *
  intro c hc; rw [eval_add, hx c hc, hy c hc]; grind

/-- A valid sharing is the sum of a multiple of 1^Q and the sharing of 0 that its shares outside Q fix. -/
theorem refill {S : Scheme n} {Q : Members n} (L : S.LawsFor Q) {y : Sharing n S.ν} (hy : S.valid y = true) (i p) :
    (S.one Q).scale (value y) i p + S.filled Q y i p = y i p := by
  have := L.unique (fun i p => (y i p + (S.one Q).scale (value y) i p) + S.filled Q y i p)
    (valid_add S (valid_add S hy (L.one _).1) (L.fill y).1)
    (by rw [value_add, value_add, (L.one _).2, (L.fill y).2.1]; grind)
    (fun i h => funext fun p => by
      rw [(L.fill y).2.2 i h]; simp only [Table.scale, L.oneOutside i p h, times]; grind)
  have := congrFun (congrFun this i) p
  grind

theorem ofBool_mem (v : Bool) : Subfield.F2.proj (.ofBool v) = .ofBool v := by cases v <;> decide +kernel
theorem ofBool_xor (u v : Bool) : (GF.ofBool (u ^^ v) : K) = .ofBool u + .ofBool v := by cases u <;> cases v <;> decide +kernel

section
variable {G : Committee n} {A : Step G} {corrupt : Members n} {inputs : Party → Nat} (g : A.Good corrupt inputs)
include g

theorem lawsH : G.scheme.LawsFor A.H := g.laws.sets _ g.size
theorem o_out {t i} (h : A.H i = false) : A.o t i = 0 := by rw [g.o, h]; rfl
theorem o_mem {t e} (h : A.op.draws[t]? = some e) (i) : e.2.proj (A.o t i) = A.o t i := by
  have := g.o t i
  cases hi : A.H i
  · rw [o_out g hi, proj_zero]
  · simp [hi, h] at this; exact this.symm
theorem z_out {t i} (h : A.H i = false) : A.z t i = 0 := by rw [g.z, h]; rfl
theorem z_mem {t e} (h : A.op.products[t]? = some e) (m : e.masked = true) (i) : e.field.proj (A.z t i) = A.z t i := by
  have := g.z t i
  cases hi : A.H i
  · rw [z_out g hi, proj_zero]
  · simp [hi, h, m] at this; exact this.symm

theorem alpha_out {j} (h : A.H j = false) (b k i) : A.alpha b j k i = 0 := by
  unfold Step.alpha
  split
  · exact total_eq_zero fun a ha => by rw [g.invOut a j _ (List.mem_range.1 ha) h]; rfl
  · rfl

/-- The matrix maps the changes of the dealt elements to the offsets. -/
theorem mix_alpha (hs : G.seeded = false) {a} (lt : a < G.scheme.batch) (b i) :
    (G.scheme.mix a).eval (fun j k => A.alpha b j k i) = A.target b a i := by
  have : (fun (j : Fin n) (k : Fin G.ν) => A.alpha b j k i) =
      fun j k => total (range G.scheme.batch) fun a => (A.inv a).scale (A.target b a i) j k := by
    funext j k; simp [Step.alpha, hs, Table.scale]
  rw [this, eval_total, total_congr (g := fun a' => if a = a' then A.target b a' i else 0)
    fun a ha => g.inv a _ _ (List.mem_range.1 ha) lt,
    total_single List.nodup_range (List.mem_range.2 lt) fun a ne => ite_eq_right (Ne.symm ne), ite_eq_left rfl]

variable {s s' : Source G} (hi : s'.i = s.i)
  (hτ : ∀ id F t k p, G.Reads A.op id F t k p → s'.read id F t k p = s.read id F t k p + A.delta id t k p)
include hi hτ

omit g in
theorem zeroShare_shift {F t lane} {u : Fin n → K} (hu : ∀ a b, a ≠ b → A.delta (.pad a b) t lane 0 = A.spread u a b)
    (rd : ∀ a b, a < b → G.Reads A.op (.pad a b) F t lane 0) (h0 : sum u = 0) : s'.zeroShare F t lane = s.zeroShare F t lane + u s.i := by
  have key (j : Fin n) (ne : j ≠ s.i) : A.delta (if s.i < j then .pad s.i j else .pad j s.i) t lane 0 =
      if s.i = A.lead then u j else if j = A.lead then u s.i else 0 := by
    by_cases l : s.i < j
    · rw [ite_eq_left l, hu _ _ (Ne.symm ne), Step.spread, ite_eq_left l]
    · have l' : j < s.i := by omega
      rw [ite_eq_right l, hu _ _ ne, Step.spread, ite_eq_left l']
      by_cases e : s.i = A.lead
      · rw [ite_eq_right (e ▸ ne), ite_eq_left e, ite_eq_left e]
      · simp [e]
  have : s'.zeroShare F t lane = s.zeroShare F t lane +
      sum fun j => if j = s.i then 0 else if s.i = A.lead then u j else if j = A.lead then u s.i else 0 := by
    unfold Source.zeroShare
    rw [← sum_add, hi]
    refine sum_congr fun j => ?_
    by_cases e : j = s.i
    · simp only [e, ite_true]; grind
    · simp only [e, ite_false]
      rw [hτ _ _ _ _ _ (by split <;> exact rd _ _ (by omega)), key j e]
  rw [this]; congr 1
  by_cases e : s.i = A.lead
  · simp only [e, ite_true]
    have := sum_split A.lead u
    grind
  · simp only [e, ite_false]
    rw [sum_single A.lead fun j ne => by simp [ne]]
    simp [Ne.symm e]

theorem zero_shift {t p} (h : A.op.products[t]? = some p) (m : p.masked = true) : s'.zero p.field t = s.zero p.field t + A.z t s.i :=
  zeroShare_shift hi hτ (fun a b ne => by simp [Step.delta, ne]) (fun a b l => .zero a b h m l) (g.sum t)

theorem seeded_shift (hs : G.seeded = true) {t e} (h : A.op.draws[t]? = some e) (p) :
    s'.seededShare e.2 t p = s.seededShare e.2 t p + (G.scheme.one A.H).scale (sum (A.o t)) s.i p := by
  have mem : A.Hv ∈ G.quorums := by
    simp only [Committee.quorums, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq, g.Hv, g.size, and_true]
    exact ⟨A.Hv.toNat, A.Hv.isLt, by simp⟩
  have nd : G.quorums.Nodup := by
    refine List.Nodup.sublist List.filter_sublist ?_
    rw [List.Nodup, List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb ne e => ne ?_) List.nodup_range
    have := congrArg BitVec.toNat e
    simpa [Nat.mod_eq_of_lt (List.mem_range.1 ha), Nat.mod_eq_of_lt (List.mem_range.1 hb)] using this
  unfold Source.seededShare
  simp only [hi, fun Q => hτ _ _ _ _ _ (.group Q hs h), Table.scale, times_add, total_add]
  congr 1
  rw [total_single nd mem fun Q ne => by simp [Step.delta, ne, times_zero]]
  simp [Step.delta, hs, g.Hv]

theorem additive_seeded (hs : G.seeded = true) {t e} (h : A.op.draws[t]? = some e) (u u') :
    s'.additive u' e.2 t = s.additive u e.2 t + A.o t s.i := by
  unfold Source.additive
  simp only [hs, ite_true]
  rw [zeroShare_shift hi hτ (u := A.seededZero t) (fun a b ne => by simp [Step.delta, ne]) (fun a b l => .additive a b hs h l)
    (by have e : A.seededZero t = fun i => A.o t i + sum ((G.scheme.one A.H).scale (sum (A.o t)) i) := by
          funext i; simp only [Step.seededZero, hs, ite_true]
        have := ((lawsH g).one (sum (A.o t))).2
        unfold value at this
        rw [e, sum_add, this]; grind),
    sum_congr (seeded_shift g hi hτ hs h), sum_add]
  simp only [Step.seededZero, hs, ite_true]
  grind

omit g in
/-- The additive share of a dealt element. -/
theorem pad_shift {b} (hb : b < A.op.batches) (j : Fin n) (k : Fin G.ν) :
    (if j = s'.i then s'.secret b k + sum fun l => if l = j then 0 else s'.read (.pad j l) .big b k 0 else s'.read (.pad j s'.i) .big b k 0) =
    (if j = s.i then s.secret b k + sum fun l => if l = j then 0 else s.read (.pad j l) .big b k 0 else s.read (.pad j s.i) .big b k 0) +
      A.alpha b j k s.i := by
  have pad (j l : Fin n) (ne : j ≠ l) : s'.read (.pad j l) .big b k 0 = s.read (.pad j l) .big b k 0 + A.alpha b j k l := by
    have k1 : (k : Nat) ≠ G.ν := Nat.ne_of_lt k.2
    have k2 : (k : Nat) ≠ G.ν + 1 := by have := k.2; omega
    rw [hτ _ _ _ _ _ (.pad j l k hb ne)]; simp [Step.delta, ne, k1, k2]
  rw [hi]
  by_cases ej : j = s.i
  · subst ej
    simp only [ite_true, Source.secret, hi, hτ _ _ _ _ _ (.own _ k hb), Step.delta]
    have : (sum fun l => if l = s.i then 0 else s'.read (.pad s.i l) .big b k 0) =
        sum fun l => (if l = s.i then 0 else s.read (.pad s.i l) .big b k 0) + if l = s.i then 0 else A.alpha b s.i k l := sum_congr fun l => by
      by_cases el : l = s.i
      · simp only [el, ite_true]; grind
      · simp only [el, ite_false]; exact pad _ _ (Ne.symm el)
    rw [this, sum_add, sum_split s.i (A.alpha _ _ _)]
    grind
  · simp only [ej, ite_false]; exact pad _ _ ej

theorem deal_shift (L : G.scheme.LawsFor (G.scheme.court s.i)) {F : Subfield} {t k}
    (rd : ∀ j (p : Fin G.ν), G.scheme.court s.i j = false → G.Reads A.op (.share s.i j) F t k p) (v j p) :
    s'.deal F (v + A.beta t k s.i) t k j p = s.deal F v t k j p + (G.scheme.one A.H).scale (A.beta t k s.i) j p := by
  have y := (lawsH g).one (A.beta t k s.i)
  have r := refill L y.1 j p
  rw [y.2] at r
  unfold Source.deal Scheme.filled at *
  rw [hi, eval_congr (y := fun j p => s.read (.share s.i j) F t k p + (G.scheme.one A.H).scale (A.beta t k s.i) j p), eval_add, ← r]
  · simp only [Table.scale, times_add]; grind
  · intro l q hc
    have c : G.scheme.court s.i l = false := by
      cases e : G.scheme.court s.i l
      · rfl
      · rw [L.fillReads j p l q e] at hc; cases hc
    rw [hτ _ _ _ _ _ (rd l q c)]
    simp [Step.delta, c, Table.scale]

omit g in
/-- A member's share of a dealing of j. -/
theorem dealt_shift {F : Subfield} {j t k} (mem : F.proj (A.beta t k j) = A.beta t k j)
    (rd : ∀ p : Fin G.ν, G.scheme.court j s.i = false → G.Reads A.op (.share j s.i) F t k p) {a a' : Share G.ν}
    (h : G.scheme.court j s.i = true → ∀ p, a' p = a p + (G.scheme.one A.H).scale (A.beta t k j) s.i p) (p) :
    s'.dealt F j t k a' p = s.dealt F j t k a p + (G.scheme.one A.H).scale (A.beta t k j) s.i p := by
  unfold Source.dealt
  rw [hi]
  cases c : G.scheme.court j s.i
  · simp only [Bool.false_eq_true, ite_false]
    rw [hτ _ _ _ _ _ (rd p c)]
    simp [Step.delta, c, Table.scale]
  · simp only [ite_true]
    rw [h c, Subfield.proj_add]
    simp [Table.scale, proj_times, mem]

omit hi hτ in
/-- Each change lies in the field that is read. -/
theorem delta_mem {id F t k p} (h : G.Reads A.op id F t k p) : F.proj (A.delta id t k p) = A.delta id t k p := by
  have om {e} (h : A.op.draws[t]? = some e) : e.2.proj (sum (A.o t)) = sum (A.o t) := by
    rw [map_sum _ (Subfield.proj_add _)]; exact sum_congr (o_mem g h)
  have sp {F : Subfield} {u : Fin n → K} (m : ∀ i, F.proj (u i) = u i) (a b) : F.proj (A.spread u a b) = A.spread u a b := by
    unfold Step.spread
    split
    · split
      · exact m _
      · split
        · exact m _
        · exact proj_zero _
    · exact proj_zero _
  cases h with
  | own | share | pad => exact Subfield.proj_big _
  | input p e _ =>
    simp only [Step.delta]
    split
    · simp only [Table.scale, proj_times, Step.beta, e]
      split
      · rw [proj_times, ofBool_mem]
      · rw [proj_zero]
    · exact proj_zero _
  | group Q _ h =>
    simp only [Step.delta]
    split
    · exact om h
    · exact proj_zero _
  | additive i j hs h =>
    simp only [Step.delta, ite_true]
    split
    · refine sp (fun i => ?_) ..
      simp only [Step.seededZero, hs, ite_true, Subfield.proj_add, o_mem g h]
      rw [map_sum _ (Subfield.proj_add _)]
      exact congrArg _ (sum_congr fun p => by simp only [Table.scale, proj_times, om h])
    · exact proj_zero _
  | zero i j h m =>
    simp only [Step.delta, ite_true, Nat.succ_ne_self, ite_false]
    split
    · exact sp (z_mem g h m) ..
    · exact proj_zero _

end
end Faest.Shamir.Off
