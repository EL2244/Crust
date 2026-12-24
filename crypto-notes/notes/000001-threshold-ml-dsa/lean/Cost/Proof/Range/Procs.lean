import Cost.Proof.Range.Tools
import Cost.Proof.Nilas.Tools
/-! # Range keys on the machine: processes, quorums, plans and needs -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Range
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open Cost.Nilas (size_fn size_nat dig_size vec_size code_pair code_some code_of_sized sized_of_code)
variable {α β : Type} {F : Form} {V : View F} {E : Library} {v : Val} {c c' c'' : Code} {a b m m' m'' n N W : ℕ}

/-! ## Numbers, tests and lists -/
theorem ev_num (x k : ℕ) (h : x < 2 ^ k) : Ev E v x (sized (k + 1)) (.num x) (k + 1) :=
  ⟨_, _, rfl, ⟨rfl, size_nat h⟩, size_nat h⟩
theorem sized_num' {x k : ℕ} (h : x < 2 ^ k) : Sized (.num x) (k + 1) := ⟨size_nat h⟩
theorem up_num (h : n ≤ N) : Up E v n N (.num n) (N.size + 1) := ⟨⟨_, _, rfl, ⟨rfl, h⟩, Nat.succ_le_succ (Nat.size_le_size h)⟩⟩
theorem up_as (k : ℕ) (h : k ≤ N) (e : n = k := by rfl) : Up E v n N (.num k) (N.size + 1) := e ▸ up_num (e ▸ h)
/-- A value at a place of v. -/
theorem rd {x : α} {r : Rep α} {w : Val} (c : Code) (k : ℕ) (h : r x w) (e : run E c v = pure (w, k) := by rfl) : Ev E v x r c k := ⟨_, _, e, h, le_rfl⟩
/-- A test by equal codes. -/
theorem ev_same [Data α] [Data β] {x : α} {y : β} {p : Prop} (h : Ev E v x (sized a) c m) (h' : Ev E v y (sized b) c' m') (e : code x = code y ↔ p) :
    Ev E v p (sized 2) (ap .eq c c') (m + m' + 1 + (a + b) + 1) := h.op .eq h' fun u u' p p' => by
  refine ⟨⟨?_, by simp only [Op.run]; split_ifs <;> decide⟩, Nat.add_le_add p.2 p'.2⟩
  simp only [Op.run, p.1, p'.1, code, e]
theorem ev_and {p p' : Prop} (h : Ev E v p (sized a) c m) (h' : Ev E v p' (sized b) c' m') :
    Ev E v (p ∧ p') (sized 2) (.ite c c' (.num 0)) (m + m' + 2) := (inferInstance : Ev E v (p ∧ p') _ _ _).le (by omega)
theorem ev_not {p : Prop} (h : Ev E v p (sized a) c m) : Ev E v (¬ p) (sized 2) (.ite c (.num 0) (.num 1)) (m + 3) :=
  (inferInstance : Ev E v (¬ p) _ _ _).le (by simp)
theorem ev_get [Data α] {r : Rep β} {f : α → β} {x : α} (h : Ev E v f (table r) c m) (h' : Ev E v x (sized b) c' m') :
    Ev E v (f x) r (ap .get c c') (m + m' + 2 * b + 2) := (Short.ev_at h h').le (by omega)
theorem ev_left {x : α} {r : Rep α} (h : Ev E v x r c m) (u : Val) : Ev E (pair v u) x r (.comp c .fst) (m + 2) := Short.ev_up h
theorem ev_le {x y : ℕ} (h : Ev E v x (sized a) c m) (h' : Ev E v y (sized b) c' m') :
    Ev E v (x ≤ y) (sized 2) (.ite (ap .sub c c') (.num 0) (.num 1)) (m + m' + a + b + 5) :=
  (((h.nat .sub (z := x - y) (d := a) (k := a + b) h' fun p p' => ⟨rfl, (Nat.size_le_size (Nat.sub_le x y)).trans_lt p, by simp [Op.run, Val.nat]; omega⟩).branch
    (p := ¬ x ≤ y) (fun _ u => by rw [(sized_num.1 u).1]; simp; omega) ev_false fun hp => ev_true (not_not.1 hp)) :
      Ev E v (x ≤ y) (sized 2) _ _).le (by simp; omega)
abbrev nth (c c' : Code) : Code := .comp .fst (.comp (.loop past) (.pair c' c))
/-- The value of a function at a place, read from its code. -/
theorem ev_nth [Data α] {f : Fin n → α} {i : Fin n} (hn : n ≤ N) (h : Ev E v f asCode c m) (h' : Ev E v i (sized b) c' m') :
    Ev E v (f i) asCode (nth c c') (m + m' + (N + 1) * (b + 6) + 5) := by
  have l : Ev E v (List.ofFn f) (many asCode N) c m := h.as fun _ u => by
    subst u; exact (many_code (r := asCode) (l := List.ofFn f) fun _ _ => rfl).le (by simpa using hn)
  have j : Ev E v i.val (sized b) c' m' := h'.as fun _ => id
  have d : Ev E v ((List.ofFn f).drop i.val) (many asCode N) _ _ := inferInstance
  refine (d.comp (c' := .fst) (m' := 1) (e' := f i) (r' := asCode) fun u g => ?_).le (by omega)
  rw [List.drop_eq_getElem_cons (by simp)] at g
  obtain ⟨x, t, rfl, p, -⟩ := g.split
  exact ⟨x, _, rfl, by simpa using p, le_rfl⟩
abbrev loaded (n : ℕ) (c : Code) : Code := .comp .snd (upToBy (.num n) (.pair c (.num 0)) (loadRound .id))
/-- The code of a function, as a table of codes. -/
theorem ev_load [Data α] {f : Fin n → α} (hn : n ≤ N) (h : Ev E v f asCode c m) :
    Ev E v f (table asCode) (loaded n c) (N * (4 * N.size + 41) + m + N.size + 14) :=
  ((h.as fun _ u => u ▸ listed_code (r := asCode) (fun _ => rfl) f).load (hn := up_num hn) fun z => ev_id z.ok).le (by
    rw [show 1 + 2 * N.size + 23 + 2 * N.size + 17 = 4 * N.size + 41 by omega]; omega)
abbrev stored (n : ℕ) (c : Code) : Code := .comp (upToBy .snd (.num 0) storeRound) (.pair c (.num n))
theorem ev_store [Data α] {f : Fin n → α} (hn : n ≤ N) (h : Ev E v f (table asCode) c m) :
    Ev E v f asCode (stored n c) (N * (7 * N.size + 47) + m + N.size + 14) :=
  ((h.unload (hn := up_num hn)).as fun _ ⟨g, e, p⟩ => e.trans ((congrArg (fun g => spine (List.ofFn g)) (funext p)).trans (code_listed f).symm)).le (by
    rw [show 5 * N.size + 30 + 2 * N.size + 17 = 7 * N.size + 47 by omega]; omega)

/-! ## Sizes -/
variable [h : Roomy F]
include h
theorem ranges : 1 ≤ F.N ∧ F.N ≤ 128 ∧ F.U ≤ 2 ^ 512 ∧ F.Λ ≤ 8192 ∧ F.ks ≤ 8192 ∧ F.ny < 8192 ∧ F.n ≤ 4640 ∧ F.G.f ≤ 42 ∧ F.G.D ≤ 43 := by
  obtain ⟨-, a, b, c, -, d, e, f, -⟩ := h.out
  have := (small (F := F)).2.2.2.2
  exact ⟨a, b, c, d, e, f, this.1, this.2, Nat.succ_le_succ this.2⟩
theorem size_party (i : Fin F.N) : (code i).size ≤ 8 := size_nat (k := 7) (i.isLt.trans_le ranges.2.1)
theorem size_lot (i : Fin F.Λ) : (code i).size ≤ 14 := size_nat (k := 13) (i.isLt.trans_le ranges.2.2.2.1)
theorem size_session (κ : Fin F.U) : (code κ).size ≤ 513 := size_nat (k := 512) (κ.isLt.trans_le ranges.2.2.1)
theorem size_place (i : Fin F.G.D) : (code i).size ≤ 7 := size_nat (k := 6) (i.isLt.trans_le (ranges.2.2.2.2.2.2.2.2.trans (by decide)))
theorem size_label (e : Fin F.U × Fin F.N × Fin F.Λ) : (code e).size ≤ 540 := by
  have := size_session e.1; have := size_party e.2.1; have := size_lot e.2.2
  change (code e.1).size + ((code e.2.1).size + (code e.2.2).size + 1) + 1 ≤ _; omega
theorem size_digests (f : Fin F.Λ → Dig) : (code f).size ≤ 2 ^ 23 :=
  (size_fn fun i => dig_size (f i)).trans (by have := (ranges (F := F)).2.2.2.1; change F.Λ * 515 + 1 ≤ _; omega)
theorem size_deal (d : Deal V.G) : (code d).size ≤ 2 ^ 30 - 2 ^ 17 := by
  obtain ⟨-, n, -, l, -, y, -⟩ := ranges (F := F)
  have a : (code d.counted).size ≤ F.N * (2 + 1) + 1 := size_fn fun i => Small.out _
  have b : (code d.cm).size ≤ F.N * (8192 * 515 + 1 + 1) + 1 :=
    size_fn fun i => (size_fn fun j => dig_size (d.cm i j)).trans (by change F.Λ * 515 + 1 ≤ _; omega)
  have c : (code d.key).size ≤ F.N * (14 + 1) + 1 := size_fn fun i => size_lot _
  have e : (code (listed d)).size ≤ F.N * (8192 * 15 + 1 + 1) + 1 :=
    size_fn fun i => (size_fn fun j => size_lot (listed d i j)).trans (by change (F.ny + 1) * 15 + 1 ≤ _; omega)
  change (code d.counted).size + ((code d.cm).size + ((code d.key).size + (code (listed d)).size + 1) + 1) + 1 ≤ _; omega
theorem plan_small (π : Plan V.G) : π.r + 1 ≤ 128 :=
  (by simpa using Fintype.card_le_of_embedding π.P : π.r + 1 ≤ F.N).trans ranges.2.1
theorem size_plan (π : Plan V.G) : (code π).size ≤ 2 ^ 30 := by
  have a := size_deal π.deal; have r := plan_small π; have d := (ranges (F := F)).2.2.2.2.2.2.2.2
  have b : (code π.r).size ≤ 8 := size_nat (k := 7) (by omega)
  have c : (code (π.P : _ → _)).size ≤ (π.r + 1) * (8 + 1) + 1 := size_fn fun i => size_party _
  have e : (code (π.K : _ → _)).size ≤ F.G.D * (8 + 1) + 1 := size_fn fun i => size_party _
  have f := vec_size π.sum
  change (code π.deal).size + ((code π.r).size + ((code (π.P : _ → _)).size + ((code (π.K : _ → _)).size + (code π.sum).size + 1) + 1) + 1) + 1 ≤ _; omega
instance (priority := 1100) : Sized (.num F.N) 9 := sized_num' (ranges.2.1.trans_lt (by decide))
instance (priority := 1100) : Sized (.num F.Λ) 15 := sized_num' (ranges.2.2.2.1.trans_lt (by decide))
instance (priority := 1100) : Sized (.num F.ks) 15 := sized_num' (ranges.2.2.2.2.1.trans_lt (by decide))
instance (priority := 1100) : Sized (.num F.ny) 15 := sized_num' (ranges.2.2.2.2.2.1.trans (by decide))
instance (priority := 1100) : Sized (.num (F.ny + 1)) 15 := sized_num' (by have := (ranges (F := F)).2.2.2.2.2.1; omega)
instance (priority := 1100) : Sized (.num F.n) 14 := sized_num' (ranges.2.2.2.2.2.2.1.trans_lt (by decide))
instance (priority := 1100) : Sized (.num F.G.f) 7 := sized_num' (ranges.2.2.2.2.2.2.2.1.trans_lt (by decide))
instance (priority := 1100) : Sized (.num F.G.D) 7 := sized_num' (ranges.2.2.2.2.2.2.2.2.trans_lt (by decide))
omit h

/-! ## Tidy deals are told apart by their codes -/
instance : Faithful (Finset (Fin n)) := ⟨fun s t e => Finset.ext fun i => by
  simpa using congrFun (code_inj (α := Fin n → Bool) e) i⟩
theorem deal_inj {G : Setting} {d d' : Deal G} (t : Tidy d) (t' : Tidy d') (e : code d = code d') : d = d' := by
  have h := code_inj (α := Finset (Party G) × (Party G → Lot G → Dig) × (Party G → Lot G) × (Party G → Fin (G.ny + 1) → Lot G)) e
  simp only [Prod.mk.injEq] at h
  obtain ⟨_, _, _, k⟩ := d; obtain ⟨_, _, _, k'⟩ := d'
  obtain ⟨rfl, rfl, rfl, h⟩ := h
  refine congrArg _ (funext fun i => funext fun n => ?_)
  rcases le_total G.ny n with l | l
  · exact (t i n l).trans ((congrFun (congrFun h i) (Fin.last _)).trans (t' i n l).symm)
  · exact congrFun (congrFun h i) ⟨n, Nat.lt_succ_of_le l⟩
theorem plan_inj {G : Setting} {π π' : Plan G} (t : Tidy π.deal) (t' : Tidy π'.deal) (e : code π = code π') : π = π' := by
  obtain ⟨d, r, P, K, s⟩ := π; obtain ⟨d', r', P', K', s'⟩ := π'
  obtain ⟨e₁, e⟩ := pair.inj e; obtain ⟨e₂, e⟩ := pair.inj e; obtain ⟨e₃, e⟩ := pair.inj e; obtain ⟨e₄, e₅⟩ := pair.inj e
  obtain rfl := deal_inj t t' e₁
  obtain rfl : r = r' := num.inj e₂
  obtain rfl : P = P' := DFunLike.coe_injective (code_inj (α := Fin (r + 1) → Party G) e₃)
  obtain rfl : K = K' := DFunLike.coe_injective (code_inj (α := Fin G.D → Party G) e₄)
  obtain rfl : s = s' := code_inj e₅
  rfl
theorem some_same {G : Setting} {o : Option (Deal G)} {d : Deal G} (t : ∀ x ∈ o, Tidy x) (t' : Tidy d) : code o = code (some d) ↔ o = some d :=
  ⟨fun e => by cases o; exacts [Val.noConfusion e, congrArg _ (deal_inj (t _ rfl) t' (pair.inj e).2)], congrArg _⟩
theorem some_same' {G : Setting} {o : Option (Plan G)} {π : Plan G} (t : ∀ x ∈ o, Tidy x.deal) (t' : Tidy π.deal) : code o = code (some π) ↔ o = some π :=
  ⟨fun e => by cases o; exacts [Val.noConfusion e, congrArg _ (plan_inj (t _ rfl) t' (pair.inj e).2)], congrArg _⟩
theorem size_some [Data α] {o : Option α} (h : ∀ x : α, (code x).size ≤ b) : (code o).size ≤ b + 3 := by
  cases o; exacts [Nat.le_add_left 1 (b + 2), size_tag le_rfl (h _)]
/-- An option as a code is an option of a code. -/
theorem maybe_code [Data α] {o : Option α} {P : α → Prop} (h : ∀ x ∈ o, P x) : maybe (fun x w => w = code x ∧ P x) o (code o) := by
  cases o; exacts [rfl, ⟨rfl, rfl, h _ rfl⟩]
theorem ev_none [Data α] {o : Option α} (h : Ev E v o asCode c m) : Ev E v (o = none) (sized 2) (.ite c (.num 0) (.num 1)) (m + 3) :=
  (h.branch (p := ¬ o = none) (fun u e => by subst e; cases o <;> simp [code]) (fun hp => ev_false hp) fun hp => ev_true (not_not.1 hp)).le (by simp)

/-! ## Processes -/
section
variable {G : Setting} {p : Process G}
theorem ev_got (h : Ev E v p (process W) c m) : Ev E v p.got (table asCode) (.comp .fst c) (m + 2) := h.comp fun _ u => ⟨_, _, rfl, u.1, le_rfl⟩
theorem ev_deal (h : Ev E v p (process W) c m) : Ev E v p.deal (fun o w => w = code o ∧ ∀ d ∈ o, Tidy d) (.comp (.comp .fst .snd) c) (m + 4) :=
  h.comp fun _ u => ⟨_, _, rfl, u.2.1, le_rfl⟩
theorem ev_plan (h : Ev E v p (process W) c m) :
    Ev E v p.plan (fun o w => w = code o ∧ ∀ π ∈ o, Tidy π.deal) (.comp (.comp .fst (.comp .snd .snd)) c) (m + 6) := h.comp fun _ u => ⟨_, _, rfl, u.2.2.1, le_rfl⟩
theorem ev_key (h : Ev E v p (process W) c m) : Ev E v p.t asCode (.comp (.comp .fst (.comp .snd (.comp .snd .snd))) c) (m + 8) :=
  h.comp fun _ u => ⟨_, _, rfl, u.2.2.2.1, le_rfl⟩
theorem ev_req (h : Ev E v p (process W) c m) : Ev E v p.req (fun f w => table asCode f w ∧ ∀ v, ∀ r ∈ f v, Brief W v r)
    (.comp (.comp .fst (.comp .snd (.comp .snd (.comp .snd .snd)))) c) (m + 10) := h.comp fun _ u => ⟨_, _, rfl, u.2.2.2.2.1, le_rfl⟩
theorem ev_known (h : Ev E v p (process W) c m) : Ev E v p.known (fun f w => table (maybe charged) f w ∧ ∀ v, f v ≠ none → v < 2 ^ 13)
    (.comp (.comp .snd (.comp .snd (.comp .snd (.comp .snd .snd)))) c) (m + 10) := h.comp fun _ u => ⟨_, _, rfl, u.2.2.2.2.2, le_rfl⟩
/-- On (a new value, a process): the process with field `k` replaced, for `k` from 0 to 5. -/
def setField : ℕ → Code
  | 0 => .pair .fst (.comp .snd .snd) | 5 => .pair (.comp .fst .snd) (.comp (setLast 4) (.pair .fst (.comp .snd .snd)))
  | k + 1 => .pair (.comp .fst .snd) (.comp (setField k) (.pair .fst (.comp .snd .snd)))
where setLast : ℕ → Code | 0 => .fst | k + 1 => .pair (.comp .fst .snd) (.comp (setLast k) (.pair .fst (.comp .snd .snd)))
instance {k : ℕ} [Fact (k ≤ 5)] : Sized (setField k) 70 := ⟨by
  have : k ≤ 5 := Fact.out
  interval_cases k <;> decide⟩
instance : Fact (0 ≤ 5) := ⟨by decide⟩
instance : Fact (1 ≤ 5) := ⟨by decide⟩
instance : Fact (2 ≤ 5) := ⟨by decide⟩
instance : Fact (3 ≤ 5) := ⟨by decide⟩
instance : Fact (4 ≤ 5) := ⟨by decide⟩
instance : Fact (5 ≤ 5) := ⟨by decide⟩
theorem set_got {x} (h : Ev E v x (table asCode) c m) (h' : Ev E v p (process W) c' m') :
    Ev E v { p with got := x } (process W) (.comp (setField 0) (.pair c c')) (m + m' + 70) :=
  ((h.two h').comp (m' := 60) fun _ ⟨_, _, e, a, b⟩ => e ▸ ⟨_, _, rfl, ⟨a, b.2⟩, by decide⟩).le (by omega)
theorem set_deal {x} (h : Ev E v x (fun o w => w = code o ∧ ∀ d ∈ o, Tidy d) c m) (h' : Ev E v p (process W) c' m') :
    Ev E v { p with deal := x } (process W) (.comp (setField 1) (.pair c c')) (m + m' + 70) :=
  ((h.two h').comp (m' := 60) fun _ ⟨_, _, e, a, b⟩ => e ▸ ⟨_, _, rfl, ⟨b.1, a, b.2.2⟩, by decide⟩).le (by omega)
theorem set_plan {x} (h : Ev E v x (fun o w => w = code o ∧ ∀ π ∈ o, Tidy π.deal) c m) (h' : Ev E v p (process W) c' m') :
    Ev E v { p with plan := x } (process W) (.comp (setField 2) (.pair c c')) (m + m' + 70) :=
  ((h.two h').comp (m' := 60) fun _ ⟨_, _, e, a, b⟩ => e ▸ ⟨_, _, rfl, ⟨b.1, b.2.1, a, b.2.2.2⟩, by decide⟩).le (by omega)
theorem set_key {x} (h : Ev E v x asCode c m) (h' : Ev E v p (process W) c' m') :
    Ev E v { p with t := x } (process W) (.comp (setField 3) (.pair c c')) (m + m' + 70) :=
  ((h.two h').comp (m' := 60) fun _ ⟨_, _, e, a, b⟩ => e ▸ ⟨_, _, rfl, ⟨b.1, b.2.1, b.2.2.1, a, b.2.2.2.2⟩, by decide⟩).le (by omega)
theorem set_req {x} (h : Ev E v x (fun f w => table asCode f w ∧ ∀ v, ∀ r ∈ f v, Brief W v r) c m) (h' : Ev E v p (process W) c' m') :
    Ev E v { p with req := x } (process W) (.comp (setField 4) (.pair c c')) (m + m' + 70) :=
  ((h.two h').comp (m' := 60) fun _ ⟨_, _, e, a, b⟩ => e ▸ ⟨_, _, rfl, ⟨b.1, b.2.1, b.2.2.1, b.2.2.2.1, a, b.2.2.2.2.2⟩, by decide⟩).le (by omega)
theorem set_known {x} (h : Ev E v x (fun f w => table (maybe charged) f w ∧ ∀ v, f v ≠ none → v < 2 ^ 13) c m) (h' : Ev E v p (process W) c' m') :
    Ev E v { p with known := x } (process W) (.comp (setField 5) (.pair c c')) (m + m' + 70) :=
  ((h.two h').comp (m' := 60) fun _ ⟨_, _, e, a, b⟩ => e ▸ ⟨_, _, rfl, ⟨b.1, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2.1, a⟩, by decide⟩).le (by omega)
/-- A write to a table. -/
theorem ev_update [Data α] [Faithful α] [DecidableEq α] {r : Rep β} {f : α → β} {x : α} {y : β} (h : Ev E v f (table r) c m) (h' : Ev E v x (sized b) c' m')
    (h'' : Ev E v y r c'' m'') : Ev E v (update f x y) (table r) (ap .put c (.pair c' c'')) (m + m' + m'' + 2 * b + 3) :=
  (h.op .put (h'.two h'') fun t _ ht ⟨u, u', e, hu, hu'⟩ => by
    subst e
    refine ⟨fun z => ?_, Nat.mul_le_mul_left 2 hu.2⟩
    change r _ ((t.put u.path u').get _)
    rw [hu.1, get_put]
    by_cases e : z = x
    · rw [e, update_self, if_pos rfl]; exact hu'
    · rw [update_of_ne e, if_neg fun k => e (code_inj k)]; exact ht z).le (by omega)
end
section
variable {p : Process V.G} {s : State V.G} {κ : Fin F.U} {l : Fin F.N}
/-- The process of `l` in session `κ`, from the state and the code of the pair. -/
theorem ev_proc (h : Ev E v s (full V W) c m) (h' : Ev E v (κ, l) (sized b) c' m') :
    Ev E v (s.proc κ l) (process W) (ap .get (.comp (.comp .fst .snd) c) c') (m + m' + 2 * b + 6) :=
  (ev_get (f := fun e : Fin F.U × Fin F.N => s.proc e.1 e.2) (h.comp fun _ u => ⟨_, 3, rfl, u.2.1, le_rfl⟩) h').le (by omega)
theorem ev_dealt (h : Ev E v s (full V W) c m) (h' : Ev E v (κ, l) (sized b) c' m') :
    Ev E v (s.dealt κ l) (sized 2) (ap .get (.comp .fst c) c') (m + m' + 2 * b + 4) :=
  (sized_of_code (ev_get (f := fun e : Fin F.U × Fin F.N => s.dealt e.1 e.2) (h.comp fun _ u => ⟨_, 1, rfl, u.1, le_rfl⟩) h') (Small.out _)).le (by omega)
theorem update_pair (f : Fin F.U → Fin F.N → α) (y : α) :
    (fun e : Fin F.U × Fin F.N => update f κ (update (f κ) l y) e.1 e.2) = update (fun e : Fin F.U × Fin F.N => f e.1 e.2) (κ, l) y := by
  funext ⟨i, j⟩
  by_cases a : i = κ <;> by_cases b : j = l <;> simp [update, a, b]
/-- On (the state, the code of (κ, l), the process). -/
abbrev putCode : Code := .pair (.comp .fst .fst) (.pair (ap .put (.comp (.comp .fst .snd) .fst) .snd) (.comp (.comp .snd .snd) .fst))
theorem ev_put (h : Ev E v s (full V W) c m) (h' : Ev E v (κ, l) (sized b) c' m') (h'' : Ev E v p (process W) c'' m'') :
    Ev E v (s.put κ l p) (full V W) (.comp putCode (.pair c (.pair c' c''))) (m + m' + m'' + 2 * b + 30) :=
  ((h.two (h'.two h'')).comp (m' := 2 * b + 22) fun _ ⟨t, _, e, x, k, z, e', y, y'⟩ => by
    subst e e'
    have u := ev_update (E := E) (v := pair t (pair k z)) (f := fun e : Fin F.U × Fin F.N => s.proc e.1 e.2) (c := .comp (.comp .fst .snd) .fst)
      ⟨_, 5, rfl, x.2.1, le_rfl⟩ (c' := .comp .fst .snd) ⟨_, 3, rfl, y, le_rfl⟩ (c'' := .comp .snd .snd) ⟨_, 3, rfl, y', le_rfl⟩
    obtain ⟨w, j, r, u, -⟩ := u.out
    obtain rfl : w = t.snd.fst.put k.path z := congrArg Prod.fst (Prog.ret.inj r).symm
    refine ⟨pair t.fst (pair (t.snd.fst.put k.path z) t.snd.snd), 3 + (5 + 1 + 1 + 2 * k.size + 1 + 5 + 1) + 1, rfl, ⟨x.1, ?_, x.2.2⟩, by have := y.2; omega⟩
    rw [← update_pair] at u; exact u).le (by omega)
theorem ev_bad' {x : Fin F.N} (h : Ev E v s (full V W) c m) (h' : Ev E v x (sized b) c' m') :
    Ev E v (x ∈ V.C) (sized 2) (ap .get (.comp (.comp .fst (.comp .fst (.comp .snd .snd))) c) c') (m + m' + 2 * b + 10) :=
  (evMem (h := h.comp (r' := asSet) (e' := V.C) fun _ u => ⟨_, 7, rfl, u.2.2.2.1, le_rfl⟩) (h' := h')).le (by omega)
end

/-! ## The corrupt set and quorums -/
include h
theorem corrupt_made (C : Finset (Fin F.N)) : Made 5000 fun c => ∀ E v, Ev E v C asSet c 5000 := by
  have n := (ranges (F := F)).2.1
  have s := settled_spec (C.map Fin.valEmbedding) 127
  rw [wd_eq] at s
  refine ⟨settledCode (C.map Fin.valEmbedding) 127, fun E v => ⟨_, _, run_quote E v _, fun i => (s.1 i.val).trans (congrArg code (propext ?_)),
    s.2.trans (by norm_num [size_log])⟩, (size_quote _).trans_le (s.2.trans (by norm_num [size_log]))⟩
  have := i.isLt
  simp [Fin.val_inj]; omega
theorem ev_corrupt {C : Finset (Fin F.N)} {l : Fin F.N} (h' : Ev E v l (sized b) c m) : Ev E v (l ∈ C) (sized 2) (ap .get (corrupt_made C).code c) (m + 2 * b + 5002) :=
  (evMem (h := (corrupt_made C).spec E v) (h' := h')).le (by omega)
abbrev quorumCode (F : Form) (d c : Code) : Code := .ite (ap .sub (.num (F.N - F.G.f)) (upToBy (.num F.N) (.num 0) (ap .add .snd (.comp
  (.ite d (.num 1) c) .fst)))) (.num 0) (.num 1)
instance (priority := 1100) : Sized (.num (F.N - F.G.f)) 9 := sized_num' (by have := (ranges (F := F)).2.1; omega)
/-- A quorum for a test that `c` decides on (the context, the code of a party), where `d` tells the corrupt parties. -/
theorem ev_quorum {p : Party V.G → Prop} {d : Code} (h₀ : ∀ j : Fin F.N, Ev E (pair v (code j)) (j ∈ V.C) (sized 2) d 100)
    (h' : ∀ j : Fin F.N, Ev E (pair v (code j)) (p j) (sized 2) c m) : Ev E v (Quorum p) (sized 2) (quorumCode F d c) (128 * m + 2 ^ 20) := by
  have n := (ranges (F := F)).2.1
  have cnt := evCount (E := E) (v := v) (g := fun j => j ∈ V.C ∨ p j) (d := fun _ => ⟨inferInstance⟩) (hn := up_num n) (h := fun ⟨i, _, ok⟩ => by
    obtain ⟨rfl, -⟩ := ok
    exact ((h₀ i).branch (fun _ => test_zero) (fun e => (ev_true (.inl e)).le (show _ ≤ m + 2 by omega)) fun e => ((h' i).as fun _ u => by
      rwa [show (i ∈ V.C ∨ p i) = p i by simp [e]]).le (Nat.le_add_right _ 2) : Ev E _ (i ∈ V.C ∨ p i) (sized 2) _ _))
  have cnt' := cnt.as (r' := sized 9) (e' := #{j | j ∈ V.C ∨ p j}) fun _ u => ⟨u.1, u.1 ▸ size_nat (k := 8) (u.2.trans_lt (by decide))⟩
  have k := ev_num (E := E) (v := v) (F.N - F.G.f) 8 (by omega)
  refine ((ev_le k cnt').test ?_).le (by norm_num [wd_eq, size_log]; omega)
  have e : #{j | j ∈ V.C ∨ p j} = #{j | j ∉ V.C ∧ p j} + #V.C := by
    rw [← card_union_of_disjoint (disjoint_left.2 fun j a b => (mem_filter.1 a).2.1 b)]
    exact congrArg _ (Finset.ext fun j => by by_cases u : j ∈ V.C <;> simp [u])
  rw [e]; rfl
variable (F) in
/-- On (the code of (κ, l), the code of the deal, the state). -/
theorem holdsDeal_made : Made 5500 fun c => ∀ {V : View F} E W (s : State V.G) w κ l d, full V W s w → Tidy d →
    Ev E (pair (code (κ, l)) (pair (code d) w)) (s.HoldsDeal κ l d) (sized 2) c (2 ^ 39) := by
  apply Exists.intro
  refine ⟨fun {V} E W s w κ l d hs t => ?_, ?_⟩
  · have one {v c c' m m'} (j : Party V.G) (a : Ev E v (s.proc κ j) (process W) c m) (b : Ev E v d asCode c' m') :=
      ev_same (p := (s.proc κ j).deal = some d) ((ev_deal a).as (r' := sized (2 ^ 30)) fun _ u => ⟨u.1, u.1 ▸ (size_some size_deal).trans (by decide)⟩)
        (sized_of_code (b := 2 ^ 30) (code_some b) ((size_some size_deal).trans (by decide))) (some_same (hs.2.1 (κ, j)).2.1.2 t)
    have k (j : Party V.G) : (code (κ, j)).size ≤ 523 := by have := size_session κ; have := size_party j; change (code κ).size + (code j).size + 1 ≤ _; omega
    let u := pair (code (κ, l)) (pair (code d) w)
    exact (ev_and (one (v := u) l (ev_proc (rd (.comp .snd .snd) 3 hs) (rd (r := sized 523) .fst 1 ⟨rfl, k l⟩)) (rd (.comp .fst .snd) 3 rfl))
      (ev_quorum (fun j => (ev_bad' (rd (.comp (.comp .snd .snd) .fst) 5 hs) (ev_snd (r := sized 8) ⟨rfl, size_party j⟩)).le (by decide)) fun j => one (v := pair u (code j)) j (ev_proc (rd (.comp (.comp .snd .snd) .fst) 5 hs)
        (rd (r := sized 523) (.pair (.comp .fst (.comp .fst .fst)) .snd) 7 ⟨rfl, k j⟩)) (rd (.comp (.comp .fst .snd) .fst) 5 rfl))).le (by norm_num)
  · exact Sized.out.trans (by decide +kernel)
variable (F) in
/-- On (the code of (κ, l), the code of the plan, the state). -/
theorem holdsPlan_made : Made 5500 fun c => ∀ {V : View F} E W (s : State V.G) w κ l π, full V W s w → Tidy π.deal →
    Ev E (pair (code (κ, l)) (pair (code π) w)) (s.HoldsPlan κ l π) (sized 2) c (2 ^ 39) := by
  apply Exists.intro
  refine ⟨fun {V} E W s w κ l π hs t => ?_, ?_⟩
  · have one {v c c' m m'} (j : Party V.G) (a : Ev E v (s.proc κ j) (process W) c m) (b : Ev E v π asCode c' m') :=
      ev_same (p := (s.proc κ j).plan = some π) ((ev_plan a).as (r' := sized (2 ^ 30 + 3)) fun _ u => ⟨u.1, u.1 ▸ size_some size_plan⟩)
        (sized_of_code (b := 2 ^ 30 + 3) (code_some b) (size_some size_plan)) (some_same' (hs.2.1 (κ, j)).2.2.1.2 t)
    have k (j : Party V.G) : (code (κ, j)).size ≤ 523 := by have := size_session κ; have := size_party j; change (code κ).size + (code j).size + 1 ≤ _; omega
    let u := pair (code (κ, l)) (pair (code π) w)
    exact (ev_and (one (v := u) l (ev_proc (rd (.comp .snd .snd) 3 hs) (rd (r := sized 523) .fst 1 ⟨rfl, k l⟩)) (rd (.comp .fst .snd) 3 rfl))
      (ev_quorum (fun j => (ev_bad' (rd (.comp (.comp .snd .snd) .fst) 5 hs) (ev_snd (r := sized 8) ⟨rfl, size_party j⟩)).le (by decide)) fun j => one (v := pair u (code j)) j (ev_proc (rd (.comp (.comp .snd .snd) .fst) 5 hs)
        (rd (r := sized 523) (.pair (.comp .fst (.comp .fst .fst)) .snd) 7 ⟨rfl, k j⟩)) (rd (.comp (.comp .fst .snd) .fst) 5 rfl))).le (by norm_num)
  · exact Sized.out.trans (by decide +kernel)
theorem size_pair (κ : Fin F.U) (j : Fin F.N) : (code (κ, j)).size ≤ 523 := by
  have := size_session κ; have := size_party j; change (code κ).size + (code j).size + 1 ≤ _; omega

/-! ## Plans -/
variable (F) in
/-- On the code of the plan. -/
theorem size_made : Made 100 fun c => ∀ {V : View F} E (π : Plan V.G), Ev E (code π) π.size (sized 14) c 1000 := by
  obtain ⟨-, -, -, -, -, y, n, -, d⟩ := ranges (F := F)
  apply Exists.intro
  refine ⟨fun {V} E π => ?_, ?_⟩
  · have r : Ev E (code π) π.r (sized 8) (.comp .fst .snd) 3 := rd _ _ ⟨rfl, size_nat (k := 7) (show π.r < _ by have := plan_small π; omega)⟩
    have a := ev_num (E := E) (v := code π) F.ny 13 y; have b : Ev E (code π) V.G.D (sized 7) (.num F.G.D) 7 := ev_num F.G.D 6 (by omega)
    have c := ev_num (E := E) (v := code π) F.n 13 (by omega)
    have x : Ev E (code π) ((π.r + 1) * F.ny / V.G.D) (sized _) _ _ := inferInstance
    have z : Ev E (code π) (min F.n ((π.r + 1) * F.ny / V.G.D)) (sized _) _ _ := inferInstance
    exact (z.as fun _ u => ⟨u.1, u.1 ▸ size_nat (k := 13) ((min_le_left ..).trans_lt (by change F.n < _; omega))⟩).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem place_sized {x : Fin F.N × Fin F.Λ} (h : Ev E v x asCode c m) : Ev E v x (sized 23) c m := sized_of_code h (by
  have := size_party x.1; have := size_lot x.2; change (code x.1).size + (code x.2).size + 1 ≤ _; omega)
variable (F) in
theorem placeKey_made : Made 80 fun c => ∀ {V : View F} E (π : Plan V.G) (i : Fin V.G.D), Ev E (pair (code π) (code ((none : Option ℕ), i))) (π.place none i) (sized 23) c 5000 := by
  obtain ⟨-, N, -, -, -, y, n, -, d⟩ := ranges (F := F)
  apply Exists.intro
  refine ⟨fun {V} E π i => ?_, ?_⟩
  · let u := pair (code π) (code ((none : Option ℕ), i))
    have j := ev_nth (E := E) (v := u) (f := π.K) (i := i) d (rd (.comp .fst (.comp .snd (.comp .snd (.comp .snd .fst)))) 9 rfl)
      (rd (r := sized 7) (.comp .snd .snd) 3 ⟨rfl, size_place i⟩)
    have k := ev_nth (f := π.deal.key) N (rd (.comp .fst (.comp .snd (.comp .snd (.comp .fst .fst)))) 9 rfl) (sized_of_code j (size_party _))
    exact (place_sized (code_pair j k)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
variable (F) in
theorem placeAt_made : Made 200 fun c => ∀ {V : View F} E (π : Plan V.G) (x : ℕ) u z, Tidy π.deal → sized 22 x z → Ev E (pair (pair (code π) u) z)
    (π.P (.ofNat _ x), π.deal.kept (π.P (.ofNat _ x)) (x / (π.r + 1))) (sized 23) c 390000 := by
  obtain ⟨-, N, -, -, -, y, n, -, d⟩ := ranges (F := F)
  apply Exists.intro
  refine ⟨fun {V} E π x u z t hz => ?_, ?_⟩
  · let v := pair (pair (code π) u) z
    have rs := plan_small π
    have hx : Ev E v x (sized 22) .snd 1 := ev_snd hz
    have r : Ev E v π.r (sized 8) _ _ := rd (.comp .fst (.comp .snd (.comp .fst .fst))) 7 ⟨rfl, size_nat (k := 7) (show π.r < _ by omega)⟩
    have md : Ev E v (x % (π.r + 1)) (sized _) _ _ := inferInstance
    have j := ev_nth (f := π.P) (i := .ofNat _ x) rs (rd (.comp .fst (.comp .snd (.comp .snd (.comp .fst .fst)))) 9 rfl) (md.fin rfl)
    have ny := ev_num (E := E) (v := v) F.ny 13 y
    have dv : Ev E v (min (x / (π.r + 1)) F.ny) (sized _) _ _ := inferInstance
    let k : Fin (F.ny + 1) := ⟨min (x / (π.r + 1)) F.ny, Nat.lt_succ_of_le (min_le_right ..)⟩
    have row := ev_nth (f := listed π.deal) N (rd (.comp .snd (.comp .snd (.comp .snd (.comp .fst (.comp .fst .fst))))) 11 rfl) (sized_of_code j (size_party _))
    have lot := ev_nth (f := listed π.deal _) (i := k) (N := 8192) y row (dv.fin rfl)
    have e : listed π.deal (π.P (.ofNat _ x)) k = π.deal.kept (π.P (.ofNat _ x)) (x / (π.r + 1)) := by
      change π.deal.kept _ (min _ F.ny) = _
      rcases le_total (x / (π.r + 1)) F.ny with l | l
      · rw [min_eq_left l]
      · rw [min_eq_right l]; exact (t _ _ l).symm
    rw [e] at lot
    exact (place_sized (code_pair j lot)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
variable (F) in
theorem placeNonce_made : Made 240 fun c => ∀ {V : View F} E (π : Plan V.G) (v : ℕ) (i : Fin V.G.D), Tidy π.deal → v < 2 ^ 13 →
    Ev E (pair (code π) (code (some v, i))) (π.place (some v) i) (sized 23) c 400000 := by
  obtain ⟨-, N, -, -, -, y, n, -, d⟩ := ranges (F := F)
  apply Exists.intro
  refine ⟨fun {V} E π v i t hv => ?_, ?_⟩
  · let u := pair (code π) (code (some v, i))
    have hv : Ev E u v (sized 14) _ _ := rd (.comp .snd (.comp .fst .snd)) 5 ⟨rfl, size_nat hv⟩
    have b : Ev E u V.G.D (sized 7) (.num F.G.D) 7 := ev_num F.G.D 6 (by omega)
    have hj : Ev E u i.val (sized 7) _ _ := rd (.comp .snd .snd) 3 ⟨rfl, size_place i⟩
    have x : Ev E u (v * V.G.D + i.val) (sized _) _ _ := inferInstance
    exact (x.keep fun z hz => (placeAt_made F).spec E π _ _ z t (sized_le (by decide +kernel) hz)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
variable (F) in
/-- On (the code of the plan, the code of (w, i)). -/
theorem place_made : Made 330 fun c => ∀ {V : View F} E (π : Plan V.G) (w : Option ℕ) (i : Fin V.G.D), Tidy π.deal → (∀ v ∈ w, v < 2 ^ 13) →
    Ev E (pair (code π) (code (w, i))) (π.place w i) (sized 23) c (2 ^ 19) :=
  ⟨.ite (.comp .fst .snd) (placeNonce_made F).code (placeKey_made F).code, fun {V} E π w i t hw =>
    (Ev.branch (p := w ≠ none) (t := w) (rt := asCode) (rd _ 3 rfl) (fun _ e => by subst e; cases w <;> simp [code])
      (fun hp => by obtain ⟨v, rfl⟩ := Option.ne_none_iff_exists'.1 hp; exact (placeNonce_made F).spec E π v i t (hw v rfl))
      fun hp => by obtain rfl : w = none := not_not.1 hp; exact (placeKey_made F).spec E π i).le (by decide), Sized.out.trans (by decide +kernel)⟩
variable (F) in
/-- On (the code of the plan, the code of a dealer and a lot). -/
theorem digestAt_made : Made 60 fun c => ∀ {V : View F} E (π : Plan V.G) (e : Party V.G × Lot V.G), Ev E (pair (code π) (code e)) (π.deal.cm e.1 e.2) (sized 514) c (2 ^ 18) := by
  obtain ⟨-, N, -, l, -⟩ := ranges (F := F)
  apply Exists.intro
  refine ⟨fun {V} E π e => ?_, ?_⟩
  · have row := ev_nth (E := E) (v := pair (code π) (code e)) (f := π.deal.cm) (i := e.1) N (c := .comp .fst (.comp .snd (.comp .fst .fst))) ⟨_, 7, rfl, rfl, le_rfl⟩
      (c' := .comp .fst .snd) ⟨_, 3, rfl, ⟨rfl, size_party _⟩, le_rfl⟩
    exact (sized_of_code (ev_nth (f := π.deal.cm e.1) (i := e.2) l row (c' := .comp .snd .snd) ⟨_, 3, rfl, ⟨rfl, size_lot _⟩, le_rfl⟩) (dig_size _)).le (by decide)
  · exact Sized.out.trans (by decide +kernel)

/-! ## Needs -/
omit h in
theorem ex_need {y : Fees} {x : Asked F} (h : Ev lib v () (fun _ w => w = asked x ∧ w.size ≤ b) c m) (hs : Sure W x) :
    Ex lib 0 (needPort F W y) v (call (R := RangeKeys.Below F.G) x) (fun r w => w = code r ∧ Good x r) (.comp .ask c) (m + b + (needPort F W y).fee x + 1) := by
  obtain ⟨w, j, e, ⟨rfl, u⟩, l⟩ := h.out
  have one : Ex lib 0 (needPort F W y) (asked x) (call (R := RangeKeys.Below F.G) x) (fun r w => w = code r ∧ Good x r) .ask (b + (needPort F W y).fee x) :=
    ⟨Sim.ask (J := needPort F W y) (x := x) ⟨rfl, hs⟩ fun r u hu => Sim.ret ⟨hu, by change (asked x).size + (0 + _) ≤ _; omega⟩⟩
  exact (one.after e).mono (fun _ _ => id) (by omega)
omit h in
theorem ex_step {G : Setting} {y : Fees} {x : Need G} (h : Ev lib v () (fun _ w => w = needed x ∧ w.size ≤ b) c m) (hs : Ready W x) :
    Ex lib 0 (stepPort G W y) v (call x) (fun r w => w = code r ∧ Met x r) (.comp .ask c) (m + b + (stepPort G W y).fee x + 1) := by
  obtain ⟨w, j, e, ⟨rfl, u⟩, l⟩ := h.out
  have one : Ex lib 0 (stepPort G W y) (needed x) (call x) (fun r w => w = code r ∧ Met x r) .ask (b + (stepPort G W y).fee x) :=
    ⟨Sim.ask (J := stepPort G W y) (x := x) ⟨rfl, hs⟩ fun r u hu => Sim.ret ⟨hu, by change (needed x).size + (0 + _) ≤ _; omega⟩⟩
  exact (one.after e).mono (fun _ _ => id) (by omega)
end Cost.Range
