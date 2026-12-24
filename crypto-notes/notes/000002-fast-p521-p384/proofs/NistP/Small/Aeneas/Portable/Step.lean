import NistP.Small.Aeneas.Portable.Rel
import NistP.Small.Aeneas.Portable.Times
import NistP.Small.Aeneas.Portable.Words
import NistP.Small.Aeneas.Inverse
/-! # Each symbolic step is sound -/
namespace NistP.Small.Aeneas.Port
open _root_.Aeneas _root_.Aeneas.Std WP fastp
open NistP.SmallBase NistP.SmallBase.Trace
variable {C : Curve} (X : Format C.p) (R : C.S) (ι : ℕ → List ℕ) (ρ : ℕ → ZMod C.p) (E : Env) (m0 : List U64) (L : Usize) (tables : Slice U64) (in0 in1 : Slice U8)
local notation "ev" => DT.eval (ideal C R) ι ρ

/-- The half of a table from word a on lists t: all entries, or if lone the first. -/
def Lists (a size : ℕ) (lone : Prop) (t : List ℕ) : Prop :=
  (t.length = size ∨ lone ∧ 0 < t.length ∧ 0 < size) ∧ ∀ e < t.length, X.rep 0 (words (wl (seg tables.val a (E.L * size))) ((List.range E.L).map (inFours E.L size e))) (t.getD e 0 : ℕ)

structure Fixed : Prop where
  limbs : E.L = L.val ∧ 0 < E.L ∧ E.L ≤ 9
  p : E.p = C.p
  n : E.n = C.n
  words : 0 < E.words ∧ E.words ≤ 9 ∧ C.n < 2 ^ (64 * E.words) ∧ C.n < 2 ^ 575 ∧ R = 2 ^ (64 * E.words) ∧ C.p < 2 ^ 576
  count : 0 < E.limbs ∧ E.limbs ≤ 9
  low : ∃ r ∈ E.kept, r.1 = 0 ∧ 80 ≤ r.2
  modp : (C.p, 0, E.limbs, E.passes) ∈ moduli ∧ Slots C.p 0 E.limbs (nl m0)
  modn : (C.n, 64 * E.words - 1, E.limbs, E.passes) ∈ moduli ∧ Slots C.n (64 * E.words - 1) E.limbs (nl (m0.drop 40))
  tabs : ∀ t ∈ E.tabs, t.1 + 2 * E.L * t.2.1 ≤ tables.length ∧ t.2.1 % 4 = 0 ∧ t.2.1 ≤ 16384 ∧
    Lists X E tables t.1 t.2.1 (t.2.2 = E.lone) (ι t.2.2) ∧ Lists X E tables (t.1 + E.L * t.2.1) t.2.1 (t.2.2 = E.lone) (ι (t.2.2 + 1))
  strings : ∀ x ∈ E.strings, let i := (if x.1 = 0 then in0 else in1).val
    x.2.1 + x.2.2.2 ≤ i.length ∧ ∀ j < x.2.2.2, ((ι x.2.2.1).map ([·])).getD j [] = [(i[x.2.1 + j]!).val]

variable {X R ι ρ E m0 L tables in0 in1} {G : Prop} {σ σ' : Sym} {s : St} {A : Atoms} {T : Type} {inst : words.Element T L}

/-- set ends on any number, and get on what it gives. -/
structure Total (inst : words.Element T L) (X : Format C.p) : Prop where
  set : ∀ w, inst.set w ⦃ z => Loose X (wl z.val) ⦄
  get : ∀ a, Loose X (wl a.val) → inst.get a ⦃ _ => True ⦄

theorem both {α} {x : Result α} {P Q : α → Prop} (h : x ⦃ P ⦄) (k : x ⦃ Q ⦄) : x ⦃ y => P y ∧ Q y ⦄ := by
  obtain ⟨y, e, p⟩ := spec_imp_exists h
  rw [e] at k ⊢; exact (spec_ok _).2 ⟨p, (spec_ok _).1 k⟩

theorem loaded_from {c : List U8} {h first} (item : ∀ j (hj : j < c.length), ((ι h).map ([·])).getD (first + j) [] = [c[j].val]) : ev (loadedFrom h first c.length) = [beNat (bl c)] := by
  have all : ((List.range c.length).map fun j => ((ι h).map ([·])).getD (first + j) []) = c.map ([·.val]) := List.ext_getElem (by simp) fun j h1 _ => by
    simp only [List.getElem_map, List.getElem_range]; exact item j (by simpa using h1)
  simp only [loadedFrom, call, DT.eval, DT.evals_list, List.map_map, Function.comp_def, List.map_cons, List.map_nil, ideal, gives, all, List.getD_cons_zero]
  have : (c.map ([·.val])).flatten = c.map (·.val) := by clear * -; induction c <;> simp_all
  rw [this, beNat, bl, List.foldl_map, List.foldl_map]; simp [Nat.mul_comm]

theorem Slots.congr {m a b} {s t : List ℕ} (e : ∀ c < 40, t[c]? = s[c]?) (h : Slots m a b s) : Slots m a b t := by
  have k (i) (hi : i ≤ 30) : (t.drop i).take 9 = (s.drop i).take 9 := seg_congr fun c _ _ => e c (by omega)
  unfold Slots at *
  rw [k 10 (by decide), k 20 (by decide), k 30 (by decide), show t.take 9 = s.take 9 from k 0 (by decide), List.getD_eq_getElem?_getD, e 9 (by decide), ← List.getD_eq_getElem?_getD]
  exact h

theorem number_digits : ∀ (l : List U64) (m : ℕ), nl l = (List.range l.length).map (fun i => m / 2 ^ (64 * i) % 2 ^ 64) → num l = m % 2 ^ (64 * l.length)
  | [], _, _ => by simp [num, wl, number, Nat.mod_one]
  | a :: l, m, h => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map] at h
    obtain ⟨h1, h2⟩ := List.cons.inj h
    have := number_digits l (m / 2 ^ 64) (h2.trans (List.map_congr_left fun i _ => by simp only [Function.comp_def, Nat.div_div_eq_div_mul, ← pow_add]; congr 3; omega))
    show a.val + 2 ^ 64 * num l = _
    rw [this, show a.val = _ from h1, List.length_cons, show 64 * (l.length + 1) = 64 + 64 * l.length by omega, pow_add, Nat.mod_mul]; simp

theorem Slots.num {m a b} {s : List U64} (l : 9 ≤ s.length) (h : Slots m a b (nl s)) (hm : m < 2 ^ 576) : num (s.take 9) = m := by
  have e : (s.take 9).length = 9 := by simp [l]
  rw [number_digits (s.take 9) m (by rw [e, ← h.1]; simp [nl, List.map_take]), e, Nat.mod_eq_of_lt hm]

theorem Rel.slots (h : Rel X R ι ρ E m0 G σ s) (F : Fixed X R ι E m0 L tables in0 in1) {b m x y} (hb : b ≤ 40) (k : Slots m x y (nl (m0.drop b))) : Slots m x y (nl (s.m.val.drop b)) := by
  obtain ⟨r, hr, r0, r1⟩ := F.low
  refine Slots.congr (s := nl (m0.drop b)) (fun c hc => ?_) k
  simp only [nl, List.getElem?_map, List.getElem?_drop, h.kept r hr (b + c) (by omega) (by omega)]

theorem ev_call (f l) : ev (call f l) = ((ideal C R).fn f (l.map ev)).getD 0 [] := by simp only [call, DT.eval, DT.evals_list]

theorem fn_digits (c lo top u) : (ideal C R).fn "digits" [[c], [lo], [top], [u]] = ((List.range c).map fun j => [digitAt c lo top u j]) ++ [[0], [1]] := rfl
theorem num_part (l : List U64) {k j} (h : k + j ≤ l.length) : num l / 2 ^ (k * 64) % 2 ^ (64 * j) = num ((l.drop k).take j) := by
  have a := num_lt (l.take k); have b := num_lt ((l.drop k).take j)
  rw [List.length_take, min_eq_left (by omega)] at a
  rw [List.length_take, List.length_drop, min_eq_left (by omega)] at b
  conv_lhs => rw [← List.take_append_drop k l, num_append, List.length_take, min_eq_left (by omega), mul_comm k, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt a, zero_add,
    ← List.take_append_drop j (l.drop k), num_append, List.length_take, List.length_drop, min_eq_left (by omega), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b]
theorem digit_part (l : List U64) {a lo top} (h : lo ≤ top) (b : a + 9 ≤ l.length) (c : a % 10 + top / 64 < 9) :
    digitAt 1 lo top (num (seg l a 9)) 0 = digitAt 1 lo top (num (seg l (a / 10 * 10) 9) / 2 ^ (a % 10 * 64) % 2 ^ (64 * (top / 64 + 1))) 0 := by
  have e : num (seg l (a / 10 * 10) 9) / 2 ^ (a % 10 * 64) % 2 ^ (64 * (top / 64 + 1)) = num (seg l a 9) % 2 ^ (64 * (top / 64 + 1)) := by
    have := num_part (seg l a 9) (k := 0) (j := top / 64 + 1) (by simp [seg]; omega)
    rw [num_part _ (by simp [seg]; omega), show num (seg l a 9) % _ = _ by simpa only [Nat.zero_mul, pow_zero, Nat.div_one] using this]
    refine congrArg _ (List.ext_getElem? fun i => ?_)
    simp only [List.getElem?_take, List.getElem?_drop, seg_get]
    split_ifs <;> first | rfl | omega | (congr 1; omega)
  have bit (i) (hi : i ≤ top) : (num (seg l a 9) % 2 ^ (64 * (top / 64 + 1))).testBit i = (num (seg l a 9)).testBit i := by rw [Nat.testBit_mod_two_pow]; simp; omega
  rw [e]; unfold digitAt
  rw [index_eq 1 _ 0 (num (seg l a 9) / 2 ^ lo) _ _ fun r _ => by simp [Nat.testBit_div_two_pow, add_comm],
    index_eq 1 _ 0 (num (seg l a 9) / 2 ^ lo) _ _ fun r _ => by rw [bit _ (by omega)]; simp [Nat.testBit_div_two_pow, add_comm], bit _ (by omega)]
theorem mem_lookup {β} {a : ℕ} {b : β} : ∀ {l : List (ℕ × β)}, l.lookup a = some b → (a, b) ∈ l
  | (c, _) :: _, h => by
    rw [List.lookup_cons] at h; split at h
    · cases h; simp_all
    · exact List.mem_cons_of_mem _ (mem_lookup h)

theorem putEl_needs {d c q} (e : σ.putEl E d c q = some σ') : σ'.needs = σ.needs := by unfold Sym.putEl at e; split at e <;> cases e; rfl
theorem putNm_needs {d x} (e : σ.putNm E d x = some σ') : σ'.needs = σ.needs := by unfold Sym.putNm at e; split at e <;> cases e; rfl

macro "opened" e:ident : tactic => `(tactic| simp only [Port.step, opt_eq, Option.bind_eq_bind, Option.bind_eq_some_iff, must_some, Option.pure_def, Option.some.injEq, Bool.and_eq_true,
  decide_eq_true_eq, beq_iff_eq, exists_const, Bool.or_eq_true] at $e:ident)

theorem peel {α β} {x : Option α} {f : α → Option β} {b} (e : x >>= f = some b) : ∃ a, x = some a ∧ f a = some b := Option.bind_eq_some_iff.1 e

theorem dbl_open {look back d} (e : step (m := Option) E look back σ (.dbl d) = some σ') : ∃ a b c k tt g ww ee q1 q2 q3 q4 s1 s2 s3,
    σ.elem E d = some a ∧ σ.elem E (d + E.L) = some b ∧ σ.elem E (d + 2 * E.L) = some c ∧ σ.elem E (d + 3 * E.L) = some k ∧
    times look E.long c.2 c.2 = some tt ∧ times look E.long a.2 ((k.2.sub a.2).sub c.2) = some g ∧ times look E.long (k.2.sub a.2) (k.2.sub a.2) = some ww ∧
    times look E.long ((k.2.sub a.2).sub c.2) ((k.2.sub a.2).sub c.2) = some ee ∧ times look E.long ee g = some q1 ∧ times look E.long tt (g.sub ww) = some q2 ∧
    times look E.long (g.sub ww) (g.sub ww) = some q3 ∧ times look E.long b.2 (g.sub ww) = some q4 ∧
    σ.putEl E d 1 q1 = some s1 ∧ s1.putEl E (d + E.L) 1 q4 = some s2 ∧ s2.putEl E (d + 2 * E.L) 1 q3 = some s3 ∧ s3.putEl E (d + 3 * E.L) 1 q2 = some σ' := by
  rw [Port.step] at e
  obtain ⟨_, a1, e1⟩ := peel e
  obtain ⟨_, a2, e2⟩ := peel e1
  obtain ⟨_, a3, e3⟩ := peel e2
  obtain ⟨_, a4, e4⟩ := peel e3
  obtain ⟨_, a5, e5⟩ := peel e4
  obtain ⟨_, a6, e6⟩ := peel e5
  obtain ⟨_, a7, e7⟩ := peel e6
  obtain ⟨_, a8, e8⟩ := peel e7
  obtain ⟨_, a9, e9⟩ := peel e8
  obtain ⟨_, a10, e10⟩ := peel e9
  obtain ⟨_, a11, e11⟩ := peel e10
  obtain ⟨_, a12, e12⟩ := peel e11
  simp only [opt_eq, Option.bind_eq_some_iff] at a1 a2 a3 a4 e12
  obtain ⟨_, ⟨_, ⟨_, p1, p2⟩, p3⟩, p4⟩ := e12
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, p1, p2, p3, p4⟩

theorem step_needs {look back o} (e : step (m := Option) E look back σ o = some σ') : σ.needs ⊆ σ'.needs := by
  cases o
  case dbl =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, a, b, c, d⟩ := dbl_open e
    rw [putEl_needs d, putEl_needs c, putEl_needs b, putEl_needs a]
  case scan =>
    opened e
    obtain ⟨_, -, _, -, -, _, -, _, -, _, a, b⟩ := e
    rw [putEl_needs b, putEl_needs a]
  case mov =>
    rw [Port.step] at e
    split at e <;> opened e
    · rw [putEl_needs e]
    · rw [← e.2]
  case set =>
    opened e
    obtain ⟨_, -, _, -, a⟩ := e
    rw [putEl_needs a]; split; exacts [List.Subset.refl _, List.subset_cons_self ..]
  all_goals
    opened e
    casesm* ∃ _, _, _ ∧ _
    first
      | (have := putEl_needs (σ' := σ') (by with_reducible assumption); rw [this])
      | (have := putNm_needs (σ' := σ') (by with_reducible assumption); rw [this]; first | done | exact List.subset_cons_self ..)
      | (subst σ'; exact List.Subset.refl _)

theorem wp_mono {o} {P Q : St → Prop} (h : wp inst tables in0 in1 s P o) (k : ∀ s, P s → Q s) : wp inst tables in0 in1 s Q o := by
  have t {s : St} {d z} (h : To s d z P) : To s d z Q := h.mono k
  cases o
  case check => exact ⟨h.1, fun x e => ⟨(h.2 x e).1, fun y f => spec_mono ((h.2 x e).2 y f) fun _ => k _⟩⟩
  case load => exact ⟨h.1, fun x e => spec_mono (h.2 x e) fun _ => t⟩
  case store => exact ⟨h.1, h.2.1, fun x e o f => spec_mono (h.2.2 x e o f) fun _ r => ⟨r.1, fun u g => k _ (r.2 u g)⟩⟩
  case wadd | reduce | mul | add | sub => exact ⟨h.1, fun x e => ⟨(h.2 x e).1, fun y f => spec_mono ((h.2 x e).2 y f) fun _ => t⟩⟩
  case wmul => exact ⟨h.1, fun x e => ⟨(h.2 x e).1, fun y f => ⟨((h.2 x e).2 y f).1, fun a b c d => spec_mono (((h.2 x e).2 y f).2 a b c d) fun _ => t⟩⟩⟩
  case invert => exact ⟨h.1, fun x e => ⟨(h.2 x e).1, fun y f a b c d => spec_mono ((h.2 x e).2 y f a b c d) fun _ => t⟩⟩
  case digits => exact ⟨h.1, fun x e a b c d f g i j => spec_mono (h.2 x e a b c d f g i j) fun _ => k _⟩
  case set => exact ⟨h.1, h.2.1, fun x e => spec_mono (h.2.2 x e) fun _ => t⟩
  case get | sqr => exact ⟨h.1, fun x e => spec_mono (h.2 x e) fun _ => t⟩
  case mov => exact ⟨h.1, fun x e => t (h.2 x e)⟩
  case scan => exact ⟨h.1, h.2.1, fun g a b c d e => spec_mono (h.2.2 g a b c d e) fun _ r => r.mono fun _ r => spec_mono r fun _ r => spec_mono r fun _ => t⟩
  case dbl => exact ⟨h.1, fun a e => let h := h.2 a e; ⟨h.1, fun a e => let h := h.2 a e; ⟨h.1, fun a e => let h := h.2 a e; ⟨h.1, fun a e => spec_mono (h.2 a e) fun _ => t⟩⟩⟩⟩

theorem le7 (ar : Arith inst X) {c l v} (h : c ≤ 7) (r : X.rep c l v) : X.rep 7 l v := ar.rises _ _ _ _ h r

theorem step_sound (ar : Arith inst X) (tot : Total inst X) (S : E.strong → G) (F : Fixed X R ι E m0 L tables in0 in1) (H : Agrees (ideal C R) ι ρ A) {o} (e : step E A.look A.back σ o = some σ')
    (N : G → Met R ι ρ σ'.needs) (h : Rel X R ι ρ E m0 G σ s) : wp inst tables in0 in1 s (Rel X R ι ρ E m0 G σ') o := by
  have len (z : Std.Array U64 L) : z.val.length = E.L := z.property.trans F.limbs.1.symm
  have l := F.limbs.1
  cases o
  case dbl d =>
    have sub a b u v (x : X.rep 7 (wl a.val) u) := ar.sub a b u v (ar.rises _ _ _ _ (by decide) x)
    obtain ⟨a, b, c, k, tt, g', ww, ee, q1, q2, q3, q4, s1, s2, s3, ha, hb, hc, hk, e1, e2, e3, e4, e5, e6, e7, e8, p1, p2, p3, p4⟩ := dbl_open e
    rw [l] at hb hc hk
    refine h.atEl l ha fun _ a' ca ra ea => h.atEl l hb fun _ b' cb rb eb => h.atEl l hc fun _ c' cc rc ec => h.atEl l hk fun _ k' ck rk ek => ?_
    have up {l v} (r : X.rep 1 l v) := le7 ar (by decide) r
    replace ra := le7 ar ca ra; replace rb := le7 ar cb rb; replace rc := le7 ar cc rc; replace rk := le7 ar ck rk
    refine spec_bind (sub _ _ _ _ rk ra) fun _ w => spec_bind (sub _ _ _ _ (up w) rc) fun _ e => spec_bind (ar.sqr _ _ rc) fun _ tt =>
      spec_bind (ar.mul _ _ _ _ ra (up e)) fun _ g => spec_bind (ar.sqr _ _ (up w)) fun _ ww => spec_bind (ar.sqr _ _ (up e)) fun _ ee =>
      spec_bind (sub _ _ _ _ (up g) (up ww)) fun _ f => spec_bind (ar.mul _ _ _ _ (up ee) (up g)) fun z1 r1 => spec_bind (ar.mul _ _ _ _ (up tt) (up f)) fun z4 r4 =>
      spec_bind (ar.sqr _ _ (up f)) fun z3 r3 => spec_bind (ar.mul _ _ _ _ rb (up f)) fun z2 r2 => (spec_ok _).2 ?_
    refine .append (.append (.append ((h.putEl p1 (len z1) r1 fun g => ?_).mono fun t1 h1 => ?_)))
    · simp only [times_eval H e5, times_eval H e4, times_eval H e2, Poly.eval_sub, ea g, ec g, ek g]
    rw [len]
    refine (h1.putEl p2 (len z2) r2 fun g => ?_).mono fun t2 h2 => ?_
    · simp only [times_eval H e8, times_eval H e3, times_eval H e2, Poly.eval_sub, ea g, eb g, ec g, ek g]
    rw [List.length_append, len, len, ← two_mul]
    refine (h2.putEl p3 (len z3) r3 fun g => ?_).mono fun t3 h3 => ?_
    · simp only [times_eval H e7, times_eval H e3, times_eval H e2, Poly.eval_sub, ea g, ec g, ek g]
    rw [List.length_append, List.length_append, len, len, len, show E.L + E.L + E.L = 3 * E.L by omega]
    exact h3.putEl p4 (len z4) r4 fun g => by simp only [times_eval H e6, times_eval H e1, times_eval H e3, times_eval H e2, Poly.eval_sub, ea g, ec g, ek g]
  case mov d a =>
    rw [Port.step] at e
    split at e <;> opened e
    · rename_i x hx
      exact ⟨l ▸ (isEl_iff.1 (elem_is hx).1).1.2, fun z ez => h.putAny e (len z) (by rw [ez, ← l]; exact h.el a x.1 x.2 hx)⟩
    · obtain ⟨⟨⟨a1, a2⟩, a3⟩, rfl⟩ := e
      exact ⟨l ▸ (isEl_iff.1 a1).1.2, fun z _ => h.dropEl a2 a3 (len z)⟩
  all_goals opened e
  case mul d a b =>
    obtain ⟨x, hx, y, hy, q, hq, e⟩ := e
    exact h.atEl l hx fun _ u cu ru eu => h.atEl l hy fun _ v cv rv ev' => spec_mono (ar.mul _ _ _ _ (le7 ar cu ru) (le7 ar cv rv)) fun z r =>
      h.putEl e (len z) r fun g => by rw [times_eval H hq, eu g, ev' g]
  case sqr d a =>
    obtain ⟨x, hx, q, hq, e⟩ := e
    exact h.atEl l hx fun _ u cu ru eu => spec_mono (ar.sqr _ _ (le7 ar cu ru)) fun z r => h.putEl e (len z) r fun g => by rw [times_eval H hq, eu g]
  case add d a b =>
    obtain ⟨x, hx, y, hy, e⟩ := e
    exact h.atEl l hx fun _ u cu ru eu => h.atEl l hy fun _ v cv rv ev' => spec_mono (ar.add _ _ _ _ _ _ (le_max_right ..) (le_max_right ..) (by omega)
      (ar.rises _ _ _ _ (le_max_left ..) ru) (ar.rises _ _ _ _ (le_max_left ..) rv)) fun z r => h.putEl e (len z) r (fun g => by rw [Poly.eval_add, eu g, ev' g]) (by omega)
  case sub d a b =>
    obtain ⟨x, hx, y, hy, e⟩ := e
    exact h.atEl l hx fun _ u cu ru eu => h.atEl l hy fun _ v cv rv ev' => spec_mono (ar.sub _ _ _ _ (ar.rises _ _ _ _ cu ru) (le7 ar cv rv)) fun z r =>
      h.putEl e (len z) r fun g => by rw [Poly.eval_sub, eu g, ev' g]
  case get d a =>
    obtain ⟨x, hx, w, q, hq, e⟩ := e
    by_cases c : x.1 ≤ 7
    · exact h.atEl l (x := x) (n := 7) (by simp [Sym.elem, hx, c]) fun _ u cu ru eu => spec_mono (ar.get _ _ (le7 ar cu ru)) fun z r =>
        h.putNm e (fun g => by rw [getOf_eval H hq, r, eu (by simpa using g)]) fun _ => r ▸ ZMod.val_lt u
    have k := (if_neg (by omega)).mp (h.el a x.1 x.2 hx)
    refine ⟨l ▸ (isEl_iff.1 (elem_is hx).1).1.2, fun y ey => ?_⟩
    rw [l, ← ey] at k
    by_cases g : G
    · exact spec_mono (ar.get _ _ (le7 ar (by decide) (k.2 g))) fun z r => h.putNm e (fun _ => by rw [getOf_eval H hq, r]) (by simp [c])
    · exact spec_mono (tot.get _ k.1) fun z _ => h.putNm e (by simp [g]) (by simp [c])
  case set d a =>
    obtain ⟨x, hx, q, hq, e⟩ := e
    refine ⟨by unfold Sym.putEl at e; split at e <;> simp_all [isEl], h.atNm hx fun y ey sy => ?_⟩
    have val (g : G) : ((num y.val : ℕ) : ZMod C.p) = q.eval ρ := by rw [castOf_eval H basic.toBasic hq, ev_call, List.map_cons, ey (.inr g)]; rfl
    by_cases sm : x.small
    · simp only [sm, if_true, true_or] at e
      exact spec_mono (ar.set _ (sy sm)) fun z r => h.putEl e (len z) r val
    simp only [sm, Bool.false_eq_true, if_false, false_or] at e
    have lt (g : G) : num y.val < C.p := by
      have k := N g _ (by rw [putEl_needs e]; exact List.mem_cons_self)
      simpa only [List.map_cons, ey (.inr g), List.map_nil, pre_set] using k
    split at e
    · exact spec_mono (ar.set _ (lt (S ‹_›))) fun z r => (h.need ..).putEl e (len z) r val
    by_cases g : G
    · exact spec_mono (both (tot.set y) (ar.set _ (lt g))) fun z r => (h.need ..).putAny e (len z) ((if_neg (by decide)).mpr ⟨r.1, fun _ => val g ▸ r.2⟩)
    · exact spec_mono (tot.set y) fun z r => (h.need ..).putAny e (len z) ((if_neg (by decide)).mpr ⟨r, fun k => absurd k g⟩)
  case wadd d a b =>
    obtain ⟨x, hx, y, hy, e⟩ := e
    exact h.atNm hx fun _ ex _ => h.atNm hy fun _ ey _ => spec_mono (add_spec ..) fun z r => h.putNm e
      (fun g => by rw [ev_call, List.map_cons, List.map_cons, ex (.inr (by simpa using g)), ey (.inr (by simpa using g)), r]; rfl) nofun
  case load d a b n =>
    obtain ⟨t, et, e3, e⟩ := e
    have k := List.find?_some et
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at k
    obtain ⟨⟨rfl, k1⟩, k2⟩ := k
    obtain ⟨f1, f2⟩ := F.strings t (List.mem_of_find?_eq_some et)
    refine ⟨k2.trans f1, fun x ex => ?_⟩
    have lx : x.val.length = n := by rw [ex, seg, List.length_take, List.length_drop]; omega
    refine spec_mono (from_bytes_spec x (lx.trans_le e3)) fun z r => h.putNm e (fun _ => ?_) nofun
    rw [r, ← lx]
    refine loaded_from fun j hj => ?_
    rw [f2 _ (by omega), show t.2.1 + (b - t.2.1 + j) = b + j by omega]
    have : x.val[j]? = _ := ex ▸ seg_get _ b n j
    rw [if_pos (by omega), List.getElem?_eq_getElem hj] at this
    rw [List.getElem!_eq_getElem?_getD, ← this]; rfl
  case check a b =>
    obtain ⟨x, hx, y, hy, rfl⟩ := e
    refine h.atNm hx fun _ ex _ => h.atNm hy fun _ ey _ => spec_mono (check_spec ..) fun z r => ⟨h.el, h.nm, h.dg, h.len, h.out, ?_, fun g => ?_, fun p hp bad => ?_, h.kept⟩
    · rw [r]; split; exacts [h.mask, .inl rfl]
    · rw [ev_call, r]; simp only [List.map_cons, h.ok g, ex (.inr g), ey (.inr g)]; rfl
    · show z.val = 0
      rw [r]
      split at hp
      · rename_i k
        rcases List.mem_cons.1 hp with rfl | hp
        · exact if_neg (bad _ _ (ex (.inl k.1)) (ey (.inl k.2)))
        · rw [h.passed p hp bad, ite_self]
      · rw [h.passed p hp bad, ite_self]
  case reduce d a b =>
    obtain ⟨x, hx, y, hy, e⟩ := e
    refine h.atNm hx fun u ex su => h.atNm hy fun v ey _ => spec_mono (reduce_spec ..) fun z r => (h.need ..).putNm e (fun g => ?_) fun k => by have := su k; rw [r]; split <;> omega
    have g : G := by simpa using g
    have k := N g _ (by rw [putNm_needs e]; exact List.mem_cons_self)
    simp only [List.map_cons, ex (.inr g), ey (.inr g), List.map_nil, pre_reduce] at k
    rw [ev_call, List.map_cons, List.map_cons, ex (.inr g), ey (.inr g), r]
    show [num u.val % num v.val] = _
    split
    · rw [Nat.mod_eq_of_lt ‹_›]
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  case wmul d a b n =>
    obtain ⟨x, hx, y, hy, ⟨rfl, rfl⟩, e⟩ := e
    obtain ⟨w0, w9, w1, w2, w3, -⟩ := F.words
    refine h.atNm hx fun u ex _ => h.atNm hy fun v ey _ => ⟨by decide, fun t et k ek => ?_⟩
    have lt : t.val.length = 7664 := by rw [et, List.length_drop, mem_length]
    refine spec_mono (mul_spec u v t k (by simp [Slice.length, lt]) (by omega) (by omega)) fun z r => (h.need ..).putNm e (fun g => ?_) nofun
    have g : G := by simpa using g
    have q := N g _ (by rw [putNm_needs e]; exact List.mem_cons_self)
    have sl := et ▸ h.slots F le_rfl F.modn.2
    simp only [List.map_cons, ex (.inr g), ey (.inr g), List.map_nil, DT.eval, pre_mul, F.n] at q
    obtain ⟨r1, r2⟩ := r C.n (Slots.num (by omega) sl (by omega)) (ek ▸ w1) w2 (by have := sl.2.1; simpa [nl, lt] using this) q.2.1 q.2.2
    rw [ev_call, List.map_cons, List.map_cons, List.map_cons, ex (.inr g), ey (.inr g)]
    show [((num u.val : C.S) * num v.val / R).val] = _
    have r0 : R ≠ 0 := w3 ▸ pow_ne_zero _ two_S
    rw [← Nat.cast_mul, ← (ZMod.natCast_eq_natCast_iff ..).2 r2, w3, ek, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_right₀ _ (w3 ▸ r0), ZMod.val_cast_of_lt r1]
  case invert d a b count passes pub =>
    obtain ⟨x, hx, ⟨⟨hb, rfl⟩, rfl⟩, e⟩ := e
    refine h.atNm hx fun u ex su => ⟨by omega, fun t et c ec k ek => ?_⟩
    have lt : 40 ≤ t.val.length := by rw [et, List.length_drop, mem_length]; omega
    refine spec_mono (inverse_spec u t c k pub lt (ec ▸ F.count.1) (ec ▸ F.count.2)) fun z r => (h.need ..).putNm e (fun g => ?_) fun k => ?_
    · have g : G := by simpa using g
      have q := N g _ (by rw [putNm_needs e]; exact List.mem_cons_self)
      simp only [List.map_cons, ex (.inr g), List.map_nil, DT.eval, pre_inverse] at q
      rw [ev_call, List.map_cons, List.map_cons, ex (.inr g)]
      rcases hb with rfl | rfl
      · simp only [F.p, if_true] at q ⊢
        rw [r _ _ (ec ▸ ek ▸ F.modp.1) (ec ▸ et ▸ h.slots F (by decide) F.modp.2) q.2]
        show [if C.p = C.n then _ else _] = _
        rw [if_neg C.n_lt_p.ne', pow_zero, one_mul]
      · simp only [F.n, show ¬ 40 = 0 by decide, if_false] at q ⊢
        rw [r _ _ (ec ▸ ek ▸ F.modn.1) (ec ▸ et ▸ h.slots F le_rfl F.modn.2) q.2]
        show [if C.n = C.n then _ else _] = _
        obtain ⟨j, hj⟩ : ∃ j, 64 * E.words = j + 1 := ⟨64 * E.words - 1, by have := F.words.1; omega⟩
        rw [if_pos rfl, F.words.2.2.2.2.1, hj, pow_succ, mul_div_cancel_right₀ _ two_S, div_eq_mul_inv]; rfl
    · simp only [Bool.and_eq_true, beq_iff_eq] at k
      obtain ⟨rfl, k⟩ := k
      rw [r _ _ (ec ▸ ek ▸ F.modp.1) (ec ▸ et ▸ h.slots F (by decide) F.modp.2) (su k)]; exact ZMod.val_lt _
  case store d a n =>
    obtain ⟨x, hx, ⟨b1, b2⟩, rfl⟩ := e
    refine ⟨h.len ▸ b1, h.atNm hx fun u ex _ o eo => ?_⟩
    have ls : s.out.val.length = E.out := h.len
    have lo : o.length = n := by simp [Slice.length, eo, seg]; omega
    refine spec_mono (store_spec o u s.ok (lo ▸ b2) h.mask) fun z ⟨r1, r2⟩ => ⟨r1.trans lo, fun w ew => ?_⟩
    have lz : z.val.length = n := r1.trans lo
    have b : d + z.val.length ≤ s.out.val.length := by omega
    refine ⟨h.el, h.nm, h.dg, by show w.val.length = _; rw [ew, put_length b, ls], fun j t hj => ?_, h.mask, h.ok, h.passed, h.kept⟩
    simp only [sets_get] at hj
    simp only [List.getElem!_eq_getElem?_getD, ew, put_get b, lz, List.mem_filter, List.contains_iff_mem] at r2 ⊢
    split at hj
    · cases hj
      rw [if_pos ‹_›, r2 _ (by omega), lo]
      refine ⟨fun g => ?_, fun p hp bad => if_pos (h.passed p hp.2 bad), by omega⟩
      simp only [DT.eval, DT.evals_list, List.map_cons, h.ok g, ex (.inr g), List.map_nil]
      show List.getD (List.map _ (List.range n)) _ _ = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]; rfl
    · rw [if_neg ‹_›]
      have := h.out j t hj
      simp only [List.getElem!_eq_getElem?_getD] at this
      exact ⟨this.1, fun p hp => this.2.1 p hp.1, this.2.2⟩
  case digits d a n lo top =>
    obtain ⟨x, hx, ⟨⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩, b7⟩, tu, b8, rfl⟩ := e
    have ia := isNm_iff.1 (num_is hx).1
    refine ⟨by show a + 9 ≤ 7704; omega, fun u eu d ed n en lo el top et => ?_⟩
    subst ed en el et
    have ex := (h.nm _ x hx).1
    refine spec_mono (digits_spec _ _ _ _ _ _ b1 b2 b3 b4 b5) fun m ⟨r1, r2, r3⟩ => ⟨fun a c q ea => ?_, fun a y ea => ?_, fun j t hj ea g => ?_, h.len, h.out, h.mask, h.ok, h.passed, fun r hr c a1 a2 => ?_⟩
    · have := isEl_iff.1 (elem_is ea).1
      rw [seg_congr fun c _ _ => r3 c (by omega)]; exact h.el a c q ea
    · have := isNm_iff.1 (num_is ea).1
      rw [seg_congr fun c _ _ => r3 c (by omega)]; exact h.nm a y ea
    · simp only [Isa.Sym.Trie.get_erase, sets_get] at ea
      split_ifs at ea
      · cases ea
        replace g : x.sure ∨ G := g.elim .inr fun z => b7.imp_right fun c => by
          simp [nought, call, DT.list] at z; unfold Port.part at b8; split_ifs at b8 <;> cases b8 <;> simp_all [call]
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show d.val ≤ j by omega)
        rw [r1 k (by omega), Nat.add_sub_cancel_left]
        have part : ∃ v, ev tu = [v] ∧ digitAt n.val lo.val top.val (num u.val) k = digitAt n.val lo.val top.val v k := by
          unfold Port.part at b8
          split_ifs at b8 with c1 c2 c3 <;> cases b8
          · obtain rfl : k = 0 := by omega
            rw [ev_call, c1.1, eu]
            exact ⟨_, by simp only [List.map_cons, ex g, DT.eval, List.map_nil]; rfl, digit_part _ b3 (by rw [mem_length]; omega) c2⟩
          · rw [ex g, eu, show a / 10 * 10 = a by omega]; exact ⟨_, rfl, rfl⟩
        obtain ⟨v, ev', ed⟩ := part
        simp only [DT.eval, DT.evals_list, List.map_cons, ev', List.map_nil]
        rw [ed, fn_digits, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega), List.getElem?_map, List.getElem?_range (by omega)]; rfl
      · rw [r2 j (by omega)]; exact h.dg j t hj ea g
    · have := List.all_eq_true.1 b6 r hr
      simp only [Bool.or_eq_true, decide_eq_true_eq] at this
      rw [r3 c (by omega), h.kept r hr c a1 a2]
  case scan d a i off size =>
    obtain ⟨y, hy, k, ⟨⟨sz, k'⟩, ht, hk⟩, ⟨hi, lone⟩, q1, e1, q2, e2, s1, p1, p2⟩ := e
    obtain ⟨rfl, rfl⟩ : size = sz ∧ k = k' := by split at hk <;> simp_all
    obtain ⟨b1, b2, b3, ⟨l0, t0⟩, l1, t1⟩ := F.tabs (off, size, k) (mem_lookup ht)
    refine ⟨hi, l ▸ b1, fun g t u eg et eu => ?_⟩
    rw [← l] at et eu
    simp only [Slice.length] at b1
    have two : 2 * E.L * size = E.L * size + E.L * size := by ring
    have lg : g.val < 2 ^ 15 := eg ▸ Nat.mod_lt _ (by decide)
    have scan (v : Slice U64) (c : List ℕ) (lv : v.length = L.val * size) (lc : c.length = size ∨ k = E.lone ∧ 0 < c.length ∧ 0 < size)
        (hc : ∀ e < c.length, X.rep 0 (words (wl v.val) ((List.range E.L).map (inFours E.L size e))) (c.getD e 0 : ℕ)) :
        words.scan L v g ⦃ z => X.rep 0 (wl z.val) (c.getD (g.val / 2) 0 : ℕ) ⦄ := spec_mono (scan_spec L v g size (l ▸ F.limbs.2) lv b2 b3 lg) fun z r => by
      have : c.length = size ∨ g.val = 0 ∧ 0 < c.length ∧ 0 < size := lc.imp_right fun ⟨a, b⟩ => ⟨by
        obtain rfl : y = nought := by simpa [a] using lone
        exact eg.trans (List.singleton_inj.1 (h.dg i _ hi hy (.inr rfl))).symm, b⟩
      rw [r]; split
      · exact l ▸ hc _ (by omega)
      · rw [List.getD_eq_default _ _ (by omega), Nat.cast_zero]; exact ar.zero
    refine spec_mono (scan t _ (by simp [Slice.length, et, seg, ← l]; omega) l0 (et ▸ t0)) fun x rx => (h.putEl p1 (len x) rx fun g' => ?_).mono fun s' h' =>
      spec_mono (scan u _ (by simp [Slice.length, eu, seg, ← l]; omega) l1 (eu ▸ t1)) fun z rz => ?_
    · rw [castOf_eval H basic.toBasic e1, ev_call, List.map_cons, List.map_cons, h.dg i y hi hy (.inl g'), ← eg]; rfl
    obtain ⟨mask, em, ef⟩ := flip_eq inst.EntryInst z g
    rw [ef]
    refine spec_mono (ar.negate z mask _ (by rw [em]; split <;> simp) rz) fun w rw' => h'.putEl p2 (len w) rw' fun g' => ?_
    rw [castOf_eval H basic.toBasic e2, ev_call, List.map_cons, List.map_cons, h.dg i y hi hy (.inl g'), ← eg, em]
    show _ = ((((if g.val % 2 = 1 then -1 else 1) * ((ι (k + 1)).getD (g.val / 2) 0 : C.F)).val : ℕ) : ZMod C.p)
    rw [ZMod.natCast_zmod_val]
    split <;> simp [ones]

theorem steps_needs {look back} : ∀ {l σ}, steps (m := Option) E look back l σ = some σ' → σ.needs ⊆ σ'.needs
  | [], _, e => by cases e; exact List.Subset.refl _
  | _ :: _, _, e => let ⟨_, a, b⟩ := peel e; List.Subset.trans (step_needs a) (steps_needs b)

theorem steps_sound (ar : Arith inst X) (tot : Total inst X) (S : E.strong → G) (F : Fixed X R ι E m0 L tables in0 in1) (H : Agrees (ideal C R) ι ρ A) (N : G → Met R ι ρ σ'.needs) :
    ∀ {l σ s}, steps E A.look A.back l σ = some σ' → Rel X R ι ρ E m0 G σ s → wps inst tables in0 in1 (Rel X R ι ρ E m0 G σ') l s
  | [], _, _, e, h => by cases e; exact h
  | _ :: _, _, _, e, h => let ⟨_, a, b⟩ := peel e
    wp_mono (step_sound ar tot S F H a (fun g x hx => N g x (steps_needs b hx)) h) fun _ k => steps_sound ar tot S F H N b k

end NistP.Small.Aeneas.Port
