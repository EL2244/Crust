import Nunatak.Whole.Kmac.Proof.Uses
import Nunatak.Engine.Keygen.Proof.Wire.Plan
/-! # The keys that the solvers of key generation meet

Under the shared secrets, a run has one handle. Under the pair keys, an honest party calls no record before it forms its name of
the run, and from then on calls records at that name alone, so a run has two handles at most. -/
noncomputable section
namespace Nunatak.Whole.Kmac
open Classical Function Common Nunatak.Protocol Nunatak.Engine Nunatak.Engine.Keygen
open Nunatak.Engine.Keygen.Hybrids
variable {G : FieldQ} {κ : Keygen.Kem} {Yb H α : Type} [Fintype Yb] [Nonempty Yb] (F : Str32 → Name → Yb × KRec G) (c : Party)
  (expandA : Rho → Mat)

/-- A game whose outer calls are a handle and a name. -/
abbrev HProg (G : FieldQ) (κ : Keygen.Kem) (Yb H : Type) := GProg G κ (H × Name) fun _ => Yb × KRec G
theorem only_lookup {N : Type} {U : Set H} (T : N → Option (Yb × KRec G)) (x : N) :
    Only handle U (lookupRec T x : HProg G κ Yb H _) := by
  unfold lookupRec; split
  exacts [.pure _, (Only.sample _).bind fun _ => .pure _]
omit [Fintype Yb] [Nonempty Yb] in
theorem only_oracle {U : Set H} (x : Keygen.Call G κ) : Only handle U (oracle x : HProg G κ Yb H _) := .call _ nofun
omit [Fintype Yb] [Nonempty Yb] in
theorem only_outer (h : H) (x : Name) : Only handle {h} (outerCall (h, x) : HProg G κ Yb H _) :=
  .call _ fun _ e => (Option.some.inj e).symm

/-! ## Under the shared secrets -/
theorem answer_shared (k r i x T) : Only handle {k} (Keygen.answer F c (modeS (κ := κ) k) r i x T) := by
  cases x
  case oracle x => exact (only_oracle x).map _
  case decaps j ct => simp only [Keygen.answer]; split <;> exact (Only.pure _).map _
  case derive p ss s =>
    simp only [Keygen.answer]; split
    exacts [((only_outer _ _).map _).map _, .pure _]
  case seed p k' s =>
    simp only [Keygen.answer]; split
    exacts [(Only.pure _).map _, .pure _]
  all_goals exact .pure _
/-- The handles are numbers of runs, and at most `n` runs start. -/
def Runs₁ (n m : ℕ) (rs : List (Keygen.Run G κ Yb)) (s : Set ℕ) : Prop := rs.length + m ≤ n ∧ ∀ k ∈ s, k < rs.length
omit [Fintype Yb] [Nonempty Yb] in
theorem Runs₁.few {n m rs s} (h : Runs₁ (G := G) (κ := κ) (Yb := Yb) n m rs s) : Few n s :=
  ⟨Finset.range n, by simp, fun k hk => by have := h.1; have := h.2 k hk; simp; omega⟩
omit [Fintype Yb] [Nonempty Yb] in
theorem Runs₁.set {n m k} {rs : List (Keygen.Run G κ Yb)} {s t r} (h : Runs₁ n m rs s) (e : rs[k]? = some r) (r') (l : t ⊆ s ∪ {k}) :
    Runs₁ n (m - 0) (rs.set k r') t :=
  ⟨by simpa using h.1, fun j hj => by
    rw [List.length_set]; exact (l hj).elim (h.2 j) fun e' => e' ▸ (List.getElem?_eq_some_iff.1 e).1⟩
omit [Fintype Yb] [Nonempty Yb] in
theorem Runs₁.same {n m} {rs : List (Keygen.Run G κ Yb)} {s t} (h : Runs₁ n m rs s) (l : t ⊆ s ∪ ∅) : Runs₁ n (m - 0) rs t :=
  ⟨h.1, fun j hj => h.2 j (by simpa using l hj)⟩
theorem host_shared {n : ℕ} (x rs s m) (hm : (isStart x).toNat ≤ m) (h : Runs₁ n m rs s) :
    Uses handle (Keygen.host F c expandA (modeS (κ := κ)) x rs) s fun r => Runs₁ n (m - (isStart x).toNat) r.2 := by
  rcases x with x | roles | ⟨k, i, bad, honest⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩
  · exact Uses.map _ ((only_oracle x s).mono fun _ _ l => h.same l)
  · intro _ _ _
    have : 1 ≤ m := hm
    exact ⟨by have := h.1; simp [isStart]; omega, fun k hk => by have := h.2 k hk; simp; omega⟩
  · simp only [Keygen.host]
    split
    · exact h
    rename_i r e
    split
    · exact h
    exact ((Only.map (.serve (answer_shared F c k r i) _ _) _) s).bind fun _ _ l => h.set e _ l
  · exact h
  · simp only [Keygen.host]
    split
    · exact h
    rename_i r e
    split_ifs
    exacts [h, h.set e _ Set.subset_union_left, h]
  · exact h

/-! ## Under the pair keys -/
theorem vals_pair (k key s x T) : Only handle {(k, s)} (valsRec F (modeP (κ := κ) k).vals key s x T) := (only_outer _ _).map _
theorem late_pair (k r i K s x T) : Only handle {(k, s)} (lateAns F c (modeP (κ := κ) k) r i K s x T) := by
  unfold lateAns
  cases x
  case oracle x => simp only [renCall, serve_call]; exact (only_oracle x).map _
  case seed p k' s' =>
    simp only [renCall, serve_call, Keygen.answer]; split
    exacts [(vals_pair F k _ _ _ _).map _, .pure _]
  all_goals exact .pure _
theorem derive_pair (k r i p ss s T U) : Only handle U (Keygen.answer F c (modeP (κ := κ) k) r i (.derive p ss s) T) := by
  simp only [Keygen.answer]; split
  exacts [((only_lookup _ _).map _).map _, .pure _]
/-- The party has formed its name of the run, or has stopped. -/
def Begun (st : PState G κ) : Prop := st.stopped ∨ 3 ≤ st.stage
/-- The party keeps no share before it forms its name of the run, which is then `x`. -/
def Holding (st : PState G κ) (x : Str64) : Prop := (st.stage ≤ 2 → st.kept = none) ∧ (3 ≤ st.stage → st.sid = x)
/-- What a step at the state `st` gives in run `k`, with the handles `s` before and `t` after it. -/
def Stepped (k : ℕ) (st : PState G κ) (s : Set (ℕ × Str64)) (x : Str64) (o : Option (Outbox G κ × PState G κ))
    (t : Set (ℕ × Str64)) : Prop :=
  t ⊆ s ∪ {(k, x)} ∧ (st.stage ≤ 1 → t ⊆ s) ∧ (3 ≤ st.stage → x = st.sid) ∧
    ∀ a, o = some a → (st.stage ≤ 1 → a.2.kept = st.kept) ∧ (2 ≤ st.stage → a.2.sid = x)
theorem step_pair (k r i) (st : PState G κ) (ext ib T s) :
    Uses handle ((st.step ext expandA ib).run.serve (Keygen.answer F c (modeP k) r i) T) s fun o t => ∃ x, Stepped k st s x o.1 t := by
  obtain h | h | h | h : st.stage = 0 ∨ st.stage = 1 ∨ st.stage = 2 ∨ 3 ≤ st.stage := by omega
  · rw [step_zero _ _ _ _ _ _ _ _ _ _ h]
    exact ⟨st.sid, Set.subset_union_left, fun _ => le_rfl, fun _ => rfl, by rintro _ ⟨⟩; exact ⟨fun _ => rfl, fun _ => rfl⟩⟩
  · rw [step_one _ _ _ _ _ _ _ _ _ _ h]
    refine ⟨st.sid, Set.subset_union_left, fun _ => le_rfl, fun _ => rfl, fun a e => ?_⟩
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  · have g (j : Party) := gives_shared (ans := Keygen.answer F c (modeP k) r i) st (heardCts st ib) j
      (dec := fun ct => if third i j = c then r.key else κ.decaps (κ.keygen (r.coins i j)).2 ct) (en := en c (modeP k) r i j)
      (fun ct T _ _ => by simp only [Keygen.answer]; split <;> rfl) fun _ _ => rfl
    have e : st.step ext expandA ib = st.round₂ ib := by unfold PState.step; rw [h]; rfl
    rw [e, serve_round₂ st ib rfl rfl (g _) (g _)]
    generalize (if Takes₂ st ib then _ else none : Option (Str32 × Str32)) = o
    rcases o with _ | ss
    · exact ⟨0, Set.subset_union_left, fun _ => le_rfl, by omega, nofun⟩
    refine ((only_oracle (U := ∅) _).map _ s).bind fun a t l₁ => (derive_pair F c k r i _ _ _ _ ∅ t).bind fun b t' l₂ =>
      (derive_pair F c k r i _ _ _ _ ∅ t').bind fun d t'' l₃ => ?_
    rw [tail_late₀]
    refine Uses.map _ ((Only.serve (late_pair F c k r i _ _) _ _ t'').mono fun y u l₄ => ⟨a.1, ?_, by omega, by omega, fun z e => ?_⟩)
    · rw [Set.union_empty] at l₁ l₂ l₃
      exact l₄.trans (Set.union_subset_union_left _ (l₃.trans (l₂.trans l₁)))
    · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
      exact ⟨by omega, fun _ => rfl⟩
  · rw [step_late₀ _ _ _ _ _ _ _ _ _ _ h]
    refine Uses.map _ ((Only.serve (late_pair F c k r i _ _) _ _ s).mono fun y u l => ⟨st.sid, l, by omega, fun _ => rfl, fun z e => ?_⟩)
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨by omega, fun _ => rfl⟩
/-- The state of a party moves from `st` to `st'` in run `k`, with the handles `s` before and `t` after, and its name is `x`. -/
def Moves (k : ℕ) (st st' : PState G κ) (s t : Set (ℕ × Str64)) (x : Str64) : Prop :=
  t ⊆ s ∪ {(k, x)} ∧ Holding st' x ∧ (t ⊆ s ∨ Begun st') ∧ (Begun st → Begun st' ∧ 3 ≤ st.stage ∧ x = st.sid)
omit [Fintype Yb] [Nonempty Yb] in
theorem Stepped.moves {k s t x y} {r r' : Keygen.Run G κ Yb} {i : Party} {o} (h : Stepped k (r.party i) s x o t)
    (fr : ∀ a, o = some a → Sound.Frame (r.party i) a.2) (e : r'.party = r.party) (live : ¬ (r.party i).stopped)
    (hy : Holding (r.party i) y) (n : ℕ) :
    Moves k (r.party i) ((r'.after i n o).party i) s t x ∧ ∀ j ≠ i, (r'.after i n o).party j = r.party j := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have b : Begun (r.party i) → 3 ≤ (r.party i).stage := fun b => b.resolve_left live
  rcases o with _ | a <;> simp only [Keygen.Run.after, e, update_self]
  · exact ⟨⟨h1, ⟨hy.1, fun l => (h3 l).symm⟩, .inr (.inl rfl), fun l => ⟨.inl rfl, b l, h3 (b l)⟩⟩, fun j hj => update_of_ne hj ..⟩
  · have f := (fr a rfl).2.1
    obtain ⟨k1, k2⟩ := h4 a rfl
    refine ⟨⟨h1, ⟨fun l => (k1 (by omega)).trans (hy.1 (by omega)), fun l => k2 (by omega)⟩, ?_, fun l => ⟨.inr ?_, b l, h3 (b l)⟩⟩,
      fun j hj => update_of_ne hj ..⟩
    · by_cases l : (r.party i).stage ≤ 1
      exacts [.inl (h2 l), .inr (.inr (by omega))]
    · have := b l; omega
/-- Each handle is a run with the name of one of its honest parties, and at most `n` runs start. -/
def Runs₂ (n m : ℕ) (rs : List (Keygen.Run G κ Yb)) (s : Set (ℕ × Str64)) : Prop := rs.length + m ≤ n ∧ ∃ g : ℕ → Party → Str64,
  (∀ h ∈ s, ∃ r i, rs[h.1]? = some r ∧ i ≠ c ∧ Begun (r.party i) ∧ h.2 = g h.1 i) ∧ ∀ k r i, rs[k]? = some r → Holding (r.party i) (g k i)
section Runs
variable {c} {n m : ℕ} {rs : List (Keygen.Run G κ Yb)} {s t : Set (ℕ × Str64)}
omit [Fintype Yb] [Nonempty Yb]
theorem Runs₂.few (h : Runs₂ c n m rs s) : Few (2 * n) s := by
  obtain ⟨l, g, h, -⟩ := h
  refine ⟨(Finset.range n ×ˢ Finset.univ.erase c).image fun p => (p.1, g p.1 p.2), Finset.card_image_le.trans (by simp [mul_comm]),
    fun y hy => ?_⟩
  obtain ⟨r, i, e, hi, -, e'⟩ := h y hy
  have := (List.getElem?_eq_some_iff.1 e).1
  exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨(y.1, i), by simp [hi]; omega, Prod.ext rfl e'.symm⟩)
theorem Runs₂.same (h : Runs₂ c n m rs s) (l : t ⊆ s ∪ ∅) : Runs₂ c n (m - 0) rs t :=
  let ⟨a, g, b, d⟩ := h; ⟨a, g, fun y hy => b y (by simpa using l hy), d⟩
theorem Runs₂.holding (h : Runs₂ c n m rs s) {k : ℕ} {r : Keygen.Run G κ Yb} (e : rs[k]? = some r) (i) : ∃ y, Holding (r.party i) y :=
  let ⟨_, g, _, d⟩ := h; ⟨g k i, d k r i e⟩
theorem Runs₂.set (h : Runs₂ c n m rs s) {k r r' i x} (e : rs[k]? = some r) (hi : i ≠ c)
    (mv : Moves k (r.party i) (r'.party i) s t x ∧ ∀ j ≠ i, r'.party j = r.party j) : Runs₂ c n (m - 0) (rs.set k r') t := by
  obtain ⟨a, g, b, d⟩ := h
  obtain ⟨⟨m1, m2, m3, m4⟩, o⟩ := mv
  have lt := (List.getElem?_eq_some_iff.1 e).1
  have at_k : (rs.set k r')[k]? = some r' := List.getElem?_set_self lt
  refine ⟨by simpa using a, update g k (update (g k) i x), fun y hy => ?_, fun k' r₀ j e₀ => ?_⟩
  · by_cases old : y ∈ s
    · obtain ⟨r₀, j, e₀, hj, bg, e'⟩ := b y old
      by_cases hk : y.1 = k
      swap; · exact ⟨r₀, j, by rwa [List.getElem?_set_ne (Ne.symm hk)], hj, bg, by rwa [update_of_ne hk]⟩
      rw [hk] at e₀ e' ⊢
      obtain rfl : r₀ = r := Option.some.inj (e₀.symm.trans e)
      rw [update_self]
      by_cases hj' : j = i
      · subst hj'
        obtain ⟨b', l, e₁⟩ := m4 bg
        exact ⟨r', j, at_k, hj, b', by rw [update_self, e₁, e', (d k r₀ j e).2 l]⟩
      · exact ⟨r', j, at_k, hj, by rwa [o j hj'], by rwa [update_of_ne hj']⟩
    · obtain rfl : y = (k, x) := (m1 hy).resolve_left old
      exact ⟨r', i, at_k, hi, m3.resolve_left fun l => old (l hy), by simp⟩
  · by_cases hk : k' = k
    swap; · rw [update_of_ne hk]; exact d k' r₀ j (by rwa [List.getElem?_set_ne (Ne.symm hk)] at e₀)
    subst hk
    obtain rfl : r₀ = r' := Option.some.inj (e₀.symm.trans at_k)
    rw [update_self]
    by_cases hj' : j = i
    · subst hj'; rwa [update_self]
    · rw [update_of_ne hj', o j hj']; exact d _ _ _ e
theorem Runs₂.start (h : Runs₂ c n m rs s) (hm : 1 ≤ m) {r : Keygen.Run G κ Yb} (e : ∀ i, (r.party i).stage = 0 ∧ (r.party i).kept = none) :
    Runs₂ c n (m - 1) (rs ++ [r]) s := by
  obtain ⟨a, g, b, d⟩ := h
  refine ⟨by simp; omega, g, fun y hy => ?_, fun k r₀ i e₀ => ?_⟩
  · obtain ⟨r₀, j, e₀, z⟩ := b y hy
    exact ⟨r₀, j, by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e₀).1], z⟩
  · by_cases l : k < rs.length
    · exact d k r₀ i (by rwa [List.getElem?_append_left l] at e₀)
    · rw [List.getElem?_append_right (by omega)] at e₀
      obtain rfl : r = r₀ := by simpa using List.mem_of_getElem? e₀ |> List.mem_singleton.1 |>.symm
      exact ⟨fun _ => (e i).2, fun l => by have := (e i).1; omega⟩
end Runs
theorem runStep_pair (k r i ib s) : Uses handle (runStep F c expandA (modeP (κ := κ) k) r i (fun _ => none) ib) s fun o t =>
    o.2.party = r.party ∧ (∀ a, o.1 = some a → Sound.Frame (r.party i) a.2 ∧ Keygen.Wire.Sendable a) ∧
      ∃ x, Stepped k (r.party i) s x o.1 t :=
  Uses.map _ (((step_pair F c expandA k r i _ _ ib _ s).leaves (Keygen.Wire.leaves_ev _ _ _)).mono fun o t z =>
    ⟨rfl, fun a e => ⟨Sound.post_step _ _ _ _ _ a (by rw [Sound.Ok, ← e]; exact z.2),
      Keygen.Wire.post_sendable _ _ _ _ _ a (by rw [Sound.Ok, ← e]; exact z.2)⟩, z.1⟩)
theorem host_pair {n : ℕ} (x rs s m) (hm : (isStart x).toNat ≤ m) (h : Runs₂ c n m rs s) :
    Uses handle (Keygen.host F c expandA (modeP (κ := κ)) x rs) s fun r => Runs₂ c n (m - (isStart x).toNat) r.2 := by
  rcases x with x | roles | ⟨k, i, bad, honest⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩
  · exact Uses.map _ ((only_oracle x s).mono fun _ _ l => h.same l)
  · exact fun _ _ _ => h.start hm fun _ => ⟨rfl, rfl⟩
  · simp only [Keygen.host]
    split
    · exact h
    rename_i r e
    split
    · exact h
    rename_i live
    obtain ⟨y, hy⟩ := h.holding e i
    exact (runStep_pair F c expandA k r i _ s).bind fun o t ⟨z1, z2, x, z3⟩ => h.set e (fun a => live (.inl a))
      (z3.moves (fun a e => (z2 a e).1) z1 (fun a => live (.inr (.inl a))) hy _)
  · exact h
  · simp only [Keygen.host]
    split
    · exact h
    rename_i r e
    split_ifs with live
    · exact h
    swap; · exact h
    obtain ⟨y, hy⟩ := h.holding e i
    have l : 3 ≤ (r.party i).stage := by
      by_contra l
      exact live (.inr (.inr (by rw [hy.1 (by omega)]; rfl)))
    exact (vals_pair F k _ _ _ _ s).bind fun v t z => h.set (r' := { r with tables := v.2 }) e (fun a => live (.inl a))
      ⟨⟨z, ⟨hy.1, fun _ => rfl⟩, .inr (.inr l), fun _ => ⟨.inr l, l, rfl⟩⟩, fun _ _ => rfl⟩
  · exact h

/-! ## The solvers -/
variable {A : Keygen.Adversary G κ Yb} {n : ℕ} (hA : A.Calls isStart n)
omit [Fintype Yb] [Nonempty Yb] in
theorem spans_solver {p : HProg G κ Yb H Prop} (h : Spans handle n p ∅)
    {v : (x : Keygen.Call G κ ⊕ H × Name) → Prog ((Empty ⊕ H × Name) ⊕ Keygen.Call G κ)
      (Two (Two (fun _ => Unit) fun _ => Yb × KRec G) Keygen.Call.Reply) (Two Keygen.Call.Reply (fun _ => Yb × KRec G) x)}
    (v₁ : ∀ x, v (.inl x) = call (R := Two (Two (fun _ => Unit) fun _ => Yb × KRec G) Keygen.Call.Reply) (.inr x))
    (v₂ : ∀ y, v (.inr y) = call (R := Two (Two (fun _ => Unit) fun _ => Yb × KRec G) Keygen.Call.Reply) (.inl (.inr y))) :
    Spans handle n (aside Keygen.Call.law (p.via v)) ∅ := by
  refine Spans.aside _ (h.via (fun x => ?_) le_rfl)
  rcases x with x | y
  · rw [v₁]; exact .call _ nofun
  · rw [v₂]; exact .call _ fun _ e => e
include hA
theorem spans_shared : Spans handle n (toPrfShared F c expandA A) ∅ :=
  spans_solver (Spans.map (((Uses.serve (host_shared F c expandA (n := n)) hA (u := []) ⟨by simp, fun _ h => h.elim⟩)).mono
    fun _ _ ⟨_, h⟩ => h.few) _) (fun _ => rfl) fun _ => rfl
theorem spans_pair : Spans handle (2 * n) (toPrfPair F c expandA A) ∅ :=
  spans_solver (Spans.map (((Uses.serve (host_pair F c expandA (n := n)) hA (u := []) ⟨by simp, fun _ _ => 0, fun _ h => h.elim, by simp⟩)).mono
    fun _ _ ⟨_, h⟩ => h.few) _) (fun _ => rfl) fun _ => rfl
end Nunatak.Whole.Kmac
