import Proof.Left.Sound
import Proof.Left.Runs
/-! # From the checker to `Leaves` -/
namespace PQ.Left
open NistP.Edge

def Among (l : List Part) (j i : Nat) : Prop := ∃ a ∈ l, a.j = j ∧ a.lo ≤ i ∧ a.hi.all (i < ·) = true

/-- The value and the object with which the checker starts describe argument `j` of the call. -/
structure Starts (o : Open) (args : List Val) (j : Nat) (p : Param) (x : V × Obj) : Prop where
  fixed : x.2.fixed = 0
  after : ∀ i, x.2.after.testBit i = true → Among o.after j i
  value : match p with
    | .buffer n _ _ w u _ => (x.1 = .ptr (.arg j) (some 0) ∧ n ≠ 0 ∨ x.1 = .text j ∧ args[j + 1]? = some (.int n)) ∧ x.2.free = true ∧
      (x.2.out = true → w ++ u ≠ []) ∧ ∀ i, ¬x.2.Differs i → Among o.before j i
    | .pointers .. => False
    | _ => x.1 = .low ∨ ∃ i, j = i + 1 ∧ x.1 = .length i

def Begins (o : Open) (args : List Val) (g : List Param) (a : List (V × Obj)) : Prop :=
  a.length = g.length ∧ ∀ (j : Nat) p x, g[j]? = some p → a[j]? = some x → Starts o args j p x

theorem loaded_le {P : Program} {m : Mem} (h : P.Loaded m) : P.data.length ≤ m.size := by
  refine Nat.le_of_not_lt fun lt => ?_
  have := h m.size _ (List.getElem?_eq_getElem lt)
  simp at this

theorem ok_lt {m : Mem} {p n al} (h : m.ok p n al = true) : p.blk < m.size := by
  obtain ⟨_, e, -⟩ := (Option.any_eq_true ..).1 h
  exact (Array.getElem?_eq_some_iff.1 e).1

variable {P : Program} {m m' : Mem} {args : List Val} {o : Open} {g : Sig} {a : List (V × Obj)}

theorem arg_lt (b : Begins o args g.params a) (fits : g.Fits m args) {j : Nat} {p} (e : args[j]? = some (.ptr p)) : p.blk < m.size := by
  have lt : j < g.params.length := fits.1 ▸ (List.getElem?_eq_some_iff.1 e).1
  obtain ⟨-, A, h1, -⟩ := Top.fits_get fits
  obtain ⟨_, u1, u2, u3⟩ := h1 j _ (List.getElem?_eq_getElem lt)
  cases e.symm.trans u1
  have s := (b.2 j _ _ (List.getElem?_eq_getElem lt) (List.getElem?_eq_getElem (b.1 ▸ lt))).value
  generalize g.params[j] = q at u2 s
  cases q with
  | buffer => exact ok_lt (u3 _ (Option.some.inj u2 ▸ List.mem_singleton_self _)).1
  | pointers => exact s.elim
  | _ => cases u2

def ctxOf (b : Begins o args g.params a) (ld : P.Loaded m) (fits : g.Fits m args) : Ctx where
  size := m.size
  blk j := match (g.params.zip args)[j]? with | some (.buffer (_ + 1) .., .ptr p) => p.blk | _ => m.size
  data := P.data.length
  const := m.cell
  wide := m.extent
  after := Among o.after
  given j := args.getD j .unset
  le := loaded_le ld
  old j c le := by
    cases e : args[j]? with
    | none => simp [e, Val.outlive, Val.before]
    | some x =>
      cases x <;> simp [e, Val.outlive, Val.before]
      have := arg_lt b fits e; omega

variable {b : Begins o args g.params a} {ld : P.Loaded m} {fit : g.Fits m args}

theorem real_ptr {j} (h : (ctxOf b ld fit).Real (.arg j)) : ∃ n al i w u pub p x, (g.params.zip args)[j]? = some (.buffer n al i w u pub, .ptr p) ∧ n ≠ 0 ∧
    (ctxOf b ld fit).blk j = p.blk ∧ a[j]? = some x ∧ Starts o args j (.buffer n al i w u pub) x := by
  simp only [Ctx.Real, ctxOf] at h ⊢
  split at h
  · rename_i e
    have k := (List.getElem?_zip_eq_some.1 e).1
    have lt := b.1 ▸ (List.getElem?_eq_some_iff.1 k).1
    exact ⟨_, _, _, _, _, _, _, _, e, nofun, rfl, List.getElem?_eq_getElem lt, b.2 j _ _ k (List.getElem?_eq_getElem lt)⟩
  · exact absurd h (Nat.lt_irrefl _)

theorem start_holds (ld' : P.Loaded m') (sz : m.size = m'.size) (fits : g.Fits m' args) (first : g.First args) :
    Holds (ctxOf b ld fit) ⟨[], a.map (·.2), [], []⟩ (view m') := by
  have data : ∀ k, k < P.data.length → m'[k]? = m[k]? ∧ m'.opened k = false := fun k lt => by
    have e := ld' k _ (List.getElem?_eq_getElem lt)
    exact ⟨e.trans (ld k _ (List.getElem?_eq_getElem lt)).symm, by simp [Mem.opened, e]⟩
  refine ⟨sz.symm, fun k lt => ⟨funext fun _ => by simp only [view, ctxOf, Mem.cell, (data k lt).1], by simp only [view, ctxOf, Mem.extent, (data k lt).1]⟩,
    fun r x e real out free => ?_, fun r r' x e out real real' ne => .inl ?_, nofun, nofun, fun j x i e h => ?_⟩
  · cases r with
    | glob => cases e; cases out
    | loc => cases e
    | arg j =>
      obtain ⟨_, _, _, _, _, _, _, y, -, -, -, e2, s⟩ := real_ptr real
      obtain rfl : y.2 = x := by simpa [S.obj, e2] using e
      cases s.value.2.1.symm.trans free
  · cases r with
    | glob => cases e; cases out
    | loc => cases e
    | arg j =>
      obtain ⟨n, al, i, w, u, pub, p, y, e1, pos, e2, e3, s⟩ := real_ptr real
      obtain rfl : y.2 = x := by simpa [S.obj, e3] using e
      obtain ⟨-, A, h1, h2⟩ := Top.fits_get fits
      obtain ⟨f1, f2⟩ := List.getElem?_zip_eq_some.1 e1
      obtain ⟨_, u1, u2, u3⟩ := h1 j _ f1
      cases f2.symm.trans u1
      have u2 : A j = [⟨p, n, al, !(w ++ u).isEmpty⟩] := (Option.some.inj u2).symm
      rw [u2] at u3
      have wr : (!(w ++ u).isEmpty) = true := by simpa using s.value.2.2.1 out
      show (ctxOf b ld fit).blk j ≠ _
      rw [e2]
      cases r' with
      | glob k => exact Mem.ne_of_opened ((Mem.room_iff ..).1 ((u3 _ (List.mem_singleton_self _)).2 wr)).2 (data k real').2
      | loc k => have : _ < m.size := real; rw [e2] at this; show _ ≠ m.size + k; omega
      | arg k =>
        obtain ⟨n', _, _, _, _, _, q, _, g1, pos', g2, -, -⟩ := real_ptr real'
        obtain ⟨g3, g4⟩ := List.getElem?_zip_eq_some.1 g1
        obtain ⟨_, v1, v2, -⟩ := h1 k _ g3
        cases g4.symm.trans v1
        have := h2 j k (List.getElem?_eq_some_iff.1 f2).1 (List.getElem?_eq_some_iff.1 g4).1 (fun z => ne (z ▸ rfl)) _ (u2 ▸ List.mem_singleton_self _) _
          (Option.some.inj v2 ▸ List.mem_singleton_self _) wr
        have o1 := first _ _ _ _ _ _ _ (List.mem_of_getElem? e1) pos
        have o2 := first _ _ _ _ _ _ _ (List.mem_of_getElem? g1) pos'
        show _ ≠ (ctxOf b ld fit).blk k
        rw [g2]
        simp only [Ptr.apart, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at this
        omega
  · simp only [List.getElem?_map, Option.map_eq_some_iff] at e
    obtain ⟨y, e, rfl⟩ := e
    have lt : j < g.params.length := b.1 ▸ (List.getElem?_eq_some_iff.1 e).1
    have s := b.2 j _ _ (List.getElem?_eq_getElem lt) e
    exact s.after i (h.resolve_right (by simp [s.fixed]))

theorem start_vals (first : g.First args) : Vals (ctxOf b ld fit) (a.map (·.1)) args := by
  refine ⟨by simp [b.1, fit.1], fun j x y e1 e2 => ?_⟩
  simp only [List.getElem?_map, Option.map_eq_some_iff] at e1
  obtain ⟨z, e1, rfl⟩ := e1
  have lt : j < g.params.length := b.1 ▸ (List.getElem?_eq_some_iff.1 e1).1
  have s := (b.2 j _ _ (List.getElem?_eq_getElem lt) e1).value
  obtain ⟨-, A, h1, -⟩ := Top.fits_get fit
  obtain ⟨_, u1, u2, -⟩ := h1 j _ (List.getElem?_eq_getElem lt)
  cases e2.symm.trans u1
  have zip : (g.params.zip args)[j]? = some (g.params[j], y) := List.getElem?_zip_eq_some.2 ⟨List.getElem?_eq_getElem lt, e2⟩
  have given : y = (ctxOf b ld fit).given j := by simp [ctxOf, e2]
  generalize g.params[j] = q at s u2 zip
  cases q with
  | buffer n =>
    obtain ⟨p, rfl, -⟩ := Top.areas_buffer u2
    have real : n ≠ 0 → (ctxOf b ld fit).Real (.arg j) ∧ p.blk = (ctxOf b ld fit).blk j ∧ p.off = 0 := fun pos => by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos
      exact ⟨by simp only [Ctx.Real, ctxOf, zip]; exact arg_lt b fit e2, by simp only [ctxOf, zip], first _ _ _ _ _ _ _ (List.mem_of_getElem? zip) pos⟩
    rcases s.1 with s | s <;> rw [s.1]
    · exact ⟨(real s.2).1, p, rfl, (real s.2).2.1, fun _ z => Option.some.inj z ▸ (real s.2).2.2⟩
    · refine ⟨given, ?_⟩
      by_cases z : n = 0
      · exact .inl (by simp [ctxOf, s.2, z])
      · exact .inr ⟨(real z).1, p, rfl, (real z).2⟩
  | pointers => exact s.elim
  | _ =>
    rcases s with s | ⟨i, rfl, s⟩ <;> rw [s]
    · trivial
    · exact given

theorem start_equal (ld' : P.Loaded m') (same : ∀ x ∈ o.before, x.Same g m m' args) :
    Equal (ctxOf b ld fit) ⟨[], a.map (·.2), [], []⟩ (view m) (view m') := by
  refine ⟨fun r x i e real d => ?_, nofun⟩
  cases r with
  | glob k => simp only [view, Ctx.at, Mem.cell, (ld' k _ (List.getElem?_eq_getElem real)).trans (ld k _ (List.getElem?_eq_getElem real)).symm]
  | loc => cases e
  | arg j =>
    obtain ⟨_, _, _, _, _, _, p, y, e1, pos, e2, e3, s⟩ := real_ptr real
    obtain rfl : y.2 = x := by simpa [S.obj, e3] using e
    obtain ⟨c, hc, rfl, z⟩ := s.value.2.2.2 i d
    simp only [view, Ctx.at, e2]
    exact same c hc _ _ _ _ _ _ p e1 pos i z.1 z.2

theorem leaves {R : String → Meaning → Prop} {X Λ f} {μ : Meaning} {E : Env} {fs} (ok : ∀ f μ, R f μ → Obeys X f μ ∧ Shows Λ f μ ∧ Local X f μ)
    (one : ∀ f μ μ' m m' args, R f μ → R f μ' → μ.sig.Fits m args true → μ'.sig.Fits m' args true → μ = μ')
    (steady : ∀ X Λ, (∀ f μ, R f μ → Obeys X f μ ∧ Shows Λ f μ) → Steady P X Λ f μ) (data : E.data = P.data.length) (lists : Lists R E.rows)
    (absent : ∀ f a l, E.rows f a = some l → l ≠ [] → P.funcs.lookup f = none) (found : Found P fs) 
    (b : ∀ m args ins, μ.sig.Fits m args → μ.sig.inCells m args = ins.map cells → μ.pre ins → Begins o args μ.sig.params a)
    (h : check E fs f a = true) : Leaves P X Λ f μ o := by
  classical
  intro args m ins e n l r m' ins' e' n' l' r' ad ad' first sz seen before after run run'
  have b := b m args ins ad.2.1 ad.2.2.2.1 ad.2.2.2.2
  let Due f a m := ∃ μ, R f μ ∧ μ.sig.Fits m a true ∧ (∃ ins, Fills (μ.sig.inCells m a) ins) ∧ ∀ ins, Fills (μ.sig.inCells m a) ins → μ.pre ins
  let Y : Outside := fun f a m => if Due f a m then X f a m else none
  let K : Leak := fun f a m => (Λ f a m).filter fun | .turn _ => false | _ => true
  have sub : ∀ f a m y, Y f a m = some y → X f a m = some y := fun _ _ _ _ z => (Option.ite_none_right_eq_some.1 z).2
  have obeys : ∀ f μ, R f μ → Obeys Y f μ := fun f μ r m a p q t => by
    simpa only [Y, ite_eq_left (show Due f a m from ⟨μ, r, p, q, t⟩)] using (ok f μ r).1 m a p q t
  obtain ⟨shown, st⟩ := steady Y K fun f μ r => ⟨obeys f μ r, fun m a s p q t => by
    simp only [K, (ok f μ r).2.1 m a s p q t]
    refine List.filter_eq_self.2 fun x hx => ?_
    simp only [spelled, Sig.touched, List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_map] at hx
    rcases hx with ⟨_, -, rfl | ⟨_, -, rfl⟩⟩ | ⟨_, -, rfl⟩ <;> rfl⟩
  obtain ⟨v, k, t, ev, tr, -⟩ := st m args ins ad.1 ad.2.1 ad.2.2.1 ad.2.2.2.1 ad.2.2.2.2
  obtain ⟨v', k', t', ev', tr', -⟩ := st m' args ins' ad'.1 ad'.2.1 ad'.2.2.1 ad'.2.2.2.1 ad'.2.2.2.2
  obtain ⟨ρ, q⟩ := ev.run
  obtain ⟨ρ', q'⟩ := ev'.run
  obtain ⟨_, a1⟩ := q.mono (Λ' := Λ) sub
  obtain ⟨_, a2⟩ := q'.mono (Λ' := Λ) sub
  obtain ⟨-, -, rfl, -, rfl⟩ := run.det a1
  obtain ⟨-, -, rfl, -, rfl⟩ := run'.det a2
  let Z : Scene := ⟨E, P, Y, K, R, ctxOf b ad.1 ad.2.1, Nat.le_of_eq data,
    ⟨fun f μ r => ⟨obeys f μ r, (ok f μ r).2.2.imp fun _ h m a v n p z => ⟨(h m a v n p (sub _ _ _ _ z)).1, fun m' v' n' p' z' =>
      (h m a v n p (sub _ _ _ _ z)).2 m' v' n' p' (sub _ _ _ _ z')⟩⟩, one, fun _ _ _ _ z => (Option.ite_none_right_eq_some.1 z).1⟩,
    lists, absent, fun f a m => by
      simp only [turns, K, List.filter_filter, List.filter_eq_nil_iff]
      intro x _; cases x <;> simp⟩
  obtain ⟨outs, c⟩ := Option.isSome_iff_exists.1 h
  have vals := start_vals (b := b) (ld := ad.1) (fit := ad.2.1) first
  obtain ⟨-, x, -, -, -, st⟩ := sound (Z := Z) q found (.call c vals vals) q'
    ⟨start_holds (b := b) (ld := ad.1) (fit := ad.2.1) ad.1 rfl ad.2.1 first, start_holds (b := b) (ld := ad.1) (fit := ad.2.1) ad'.1 sz ad'.2.1 first, ⟨rfl, nofun⟩, ⟨rfl, nofun⟩⟩ ⟨[], [], by rw [tr, tr', sz, seen]⟩
  rcases st.mem.eq (start_equal (b := b) (ld := ad.1) (fit := ad.2.1) ad'.1 before) ⟨nofun, fun _ _ _ _ => rfl⟩ with ⟨j, y, i, e1, real, z, ne⟩ | z
  · obtain ⟨c, hc, rfl, w⟩ := st.mem.one.after j y i e1 (.inr z)
    obtain ⟨_, _, _, _, _, _, p, _, e1, pos, e2, -⟩ := real_ptr (b := b) (ld := ad.1) (fit := ad.2.1) real
    exact absurd (e2 ▸ after c hc _ _ _ _ _ _ p e1 pos i w.1 w.2) ne
  · exact z.2.2.2

/-! ## The start for a signature -/

theorem partMask_among {j n i} : ∀ {l : List Part}, (partMask j n l).testBit i = true → Among l j i
  | [], h => by simp [partMask] at h
  | a :: l, h => by
    have tail : (partMask j n l).testBit i = true → Among (a :: l) j i := fun h =>
      let ⟨c, hc, z⟩ := partMask_among h; ⟨c, List.mem_cons_of_mem _ hc, z⟩
    rw [partMask, List.foldr_cons] at h
    cases e : Nat.beq a.j j <;> simp only [e, Bool.cond_true, Bool.cond_false, Nat.testBit_or, Bool.or_eq_true] at h
    · exact tail h
    refine h.elim (fun h => ?_) tail
    rw [testBit_span] at h
    simp only [decide_eq_true_eq] at h
    refine ⟨a, List.mem_cons_self .., Nat.eq_of_beq_eq_true e, h.1, ?_⟩
    cases z : a.hi <;> simp [z] at h ⊢; omega

theorem object_starts {j n out i} (d : ¬(object o j n out).Differs i) : Among o.before j i := by
  simp only [object, Obj.Differs, testBit_without, testBit_ones, not_or, not_and, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.not_eq_false] at d
  by_cases c : i < n
  · exact partMask_among (d.1 c)
  · obtain ⟨x, hx, z⟩ := List.any_eq_true.1 (show toEnd j n o.before = true from Bool.of_not_eq_false fun z => d.2 z (by omega))
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Option.isNone_iff_eq_none] at z
    exact ⟨x, hx, z.1.1, by omega, by simp [z.2]⟩

/-- No lists of pointers, no empty buffers, and each string is followed by a word. -/
def regular : List Param → Bool
  | [] => true
  | .buffer 0 1 [(0, 0)] [] [] false :: .word true :: l => regular l
  | .buffer n .. :: l => n != 0 && regular l
  | .pointers .. :: _ => false
  | _ :: l => regular l

theorem begins_from : ∀ (l0 : List Param) (l : List Param) (k : Nat), regular l0 = true → l.length = l0.length →
    (∀ (j : Nat) q, l0[j]? = some q → ∃ p, l[j]? = some p ∧ if isFree q then ∃ n, p = .input n ∧ args[k + j + 1]? = some (.int n) else p = q) →
    (start o l0 k).length = l.length ∧ ∀ (j : Nat) p x, l[j]? = some p → (start o l0 k)[j]? = some x → Starts o args (k + j) p x := fun l0 l k r len h => by
  fun_induction start o l0 k generalizing l with
  | case1 => cases l <;> simp at len ⊢
  | case2 l0 k ih =>
    match l, len with
    | p :: q :: l, len =>
      obtain ⟨i1, i2⟩ := ih l r (by simpa using len) fun j x e => by simpa only [Nat.add_assoc, Nat.add_comm 2 j, List.getElem?_cons_succ] using h (j + 2) x e
      obtain ⟨_, e, n, rfl, hn⟩ := h 0 _ rfl; cases e
      obtain ⟨_, e, rfl⟩ := h 1 _ rfl; cases e
      refine ⟨by simp [i1], fun | 0, _, _, u, v => ?_ | 1, _, _, u, v => ?_ | j + 2, _, _, u, v => by simpa only [Nat.add_assoc, Nat.add_comm 2 j] using i2 j _ _ u v⟩ <;>
        cases u <;> cases v
      · exact ⟨rfl, fun _ => partMask_among, .inr ⟨rfl, hn⟩, rfl, nofun, fun _ => object_starts⟩
      · exact ⟨rfl, fun _ z => by simp [noObject] at z, .inr ⟨_, rfl, rfl⟩⟩
  | case3 n al i w u pub l0 k no ih =>
    match l, len with
    | p :: l, len =>
      rw [regular.eq_3 _ _ _ _ _ _ _ no, Bool.and_eq_true, bne_iff_ne] at r
      obtain ⟨i1, i2⟩ := ih l r.2 (by simpa using len) fun j x e => by simpa only [Nat.add_assoc, Nat.add_comm 1 j, List.getElem?_cons_succ] using h (j + 1) x e
      obtain ⟨_, e, z⟩ := h 0 _ rfl; cases e
      rw [ite_eq_right fun f => r.1 (by cases Top.free_eq f; rfl)] at z; subst z
      refine ⟨by simp [i1], fun | 0, _, _, u, v => ?_ | j + 1, _, _, u, v => by simpa only [Nat.add_assoc, Nat.add_comm 1 j] using i2 j _ _ u v⟩
      cases u; cases v
      exact ⟨rfl, fun _ => partMask_among, .inl ⟨rfl, r.1⟩, rfl, by simp [object], fun _ => object_starts⟩
  | case4 q l0 k no no' ih =>
    match l, len with
    | p :: l, len =>
      obtain ⟨_, e, z⟩ := h 0 _ rfl; cases e
      cases q with
      | buffer => exact (no' _ _ _ _ _ _ rfl).elim
      | pointers => cases r
      | _ =>
        obtain ⟨i1, i2⟩ := ih l r (by simpa using len) fun j x e => by simpa only [Nat.add_assoc, Nat.add_comm 1 j, List.getElem?_cons_succ] using h (j + 1) x e
        cases z
        refine ⟨by simp [i1], fun | 0, _, _, u, v => ?_ | j + 1, _, _, u, v => by simpa only [Nat.add_assoc, Nat.add_comm 1 j] using i2 j _ _ u v⟩
        cases u; cases v
        exact ⟨rfl, fun _ z => by simp [noObject] at z, .inl rfl⟩

theorem begins {g0 : Sig} (like : Like g0 g) (r : regular g0.params = true)
    (lengths : ∀ (j : Nat) n, g0.params[j]? = some .free → g.params[j]? = some (.input n) → args[j + 1]? = some (.int n)) :
    Begins o args g.params (start o g0.params 0) := by
  simpa only [Begins, Nat.zero_add] using begins_from g0.params g.params 0 r like.2.1 fun j q e => by
    obtain ⟨p, e', k⟩ := Top.like_get like e
    refine ⟨p, e', ?_⟩
    split at k <;> simp only [*, ite_true, ite_false, Bool.false_eq_true]
    obtain ⟨n, rfl⟩ := k
    exact ⟨n, rfl, by simpa using lengths j n (Top.free_eq ‹_› ▸ e) e'⟩

end PQ.Left
