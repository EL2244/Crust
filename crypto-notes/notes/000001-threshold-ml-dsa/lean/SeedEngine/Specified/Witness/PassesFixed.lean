import SeedEngine.Specified.Witness.PassesRounds
import SeedEngine.Specified.Witness.PassesTools
import SeedEngine.Proof.HonestIdeal
/-! # The specified parties under a fixed hash -/
noncomputable section
namespace SeedEngine.Specified.Witness
open Common Finset Function Classical Setting
open SeedEngine.Proof.Honest hiding asks
open Keyed.Proof
open scoped ENNReal
variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {X : G.Profile} {I : Intake G} {Q σ : Type} {R : Q → Type}

/-! ## Calls of the chain -/

/-- The calls of the chain. -/
def isChain : G.Hash → Bool
  | .chain .. => true
  | _ => false

/-- The same among all calls of the hash. -/
def rawChain : Y.Raw → Bool
  | .inr (.chain ..) => true
  | _ => false

omit [G.Chosen] in
theorem grow_chain (g : G.Dg) (j : G.H) (f : ℕ → (ℕ → G.K.Λ) → G.K.Λ × G.K.Λ) :
    ∀ n, (grow (call (R := Hash.Ans G)) g j (fun i z => pure (f i z)) n).Calls isChain 0
  | 0 => trivial
  | n + 1 => .bind (a := 0) (b := 0) (grow_chain g j f n) fun _ => ⟨le_rfl, fun _ => trivial⟩

omit [G.Chosen] in
theorem trees_chain (P : G.Program) (g : G.Dg) (m : G.Msg) : ∀ l, (trees (call (R := Hash.Ans G)) P g m l).Calls isChain 0
  | [] => trivial
  | i :: l => .bind (a := 0) (b := 0) (grow_chain _ _ (fun n _ => m.part i n) _) fun _ =>
      .bind (a := 0) (b := 0) (trees_chain P g m l) fun _ => trivial

omit [G.Chosen] in
theorem advance_chain (P : G.Program) (j : G.H) (v : G.View) (sent : G.Msg) (e : G.Str) :
    (advance (call (R := Hash.Ans G)) X P j v sent e).Calls isChain 1 := by
  unfold advance
  dsimp only
  split
  · trivial
  refine .ite trivial (.bind (a := 1) (b := 0) (.call_one _) fun a => ?_)
  have t {β : Type} (f : (G.H → ℕ → G.K.Λ) → β) (g m l) : (trees (call (R := Hash.Ans G)) P g m l >>= fun z => pure (f z)).Calls isChain 0 :=
    .bind (a := 0) (b := 0) (trees_chain ..) fun _ => trivial
  exact .ite (.bind (a := 0) (b := 0) (.map (.call _)) fun _ => .ite (t ..) trivial)
    (.ite (.bind (a := 0) (b := 0) (.map (.call _)) fun _ => .ite (t ..) trivial) (.ite (t ..) trivial))

omit [G.Chosen] in
theorem send_chain (L : G.Live) (t : G.Table) (j : G.H) (y : G.Entry) : (L.send X t j y).Calls isChain 0 := by
  unfold Live.send
  dsimp only
  exact .ite (.ite (.bind (a := 0) (b := 0) (.map (grow_chain _ _ (fun i z => (L.message t j y z).part j i) _)) fun _ => trivial) trivial)
    trivial

theorem engine_chain (c : G.Call) (s : G.Real) (hc : ∀ i n e y, c ≠ .reply i n e y) : (engine X c s).Calls isChain 1 := by
  cases c with
  | hash z => exact .map (.call_one _)
  | draw i => exact .ite (.map (.sample _ _)) trivial
  | start i x priv =>
    simp only [engine]
    split
    exacts [trivial, .ite (.bind (b := 0) (.call_one _) fun _ => trivial) trivial]
  | join i k y entry =>
    simp only [engine]
    split
    exacts [.ite (.bind_le (b := 0) (send_chain ..) (fun _ => trivial) zero_le_one) trivial, trivial]
  | reply i k e entry => exact absurd rfl (hc _ _ _ _)
  | aside i k p y => simp only [engine]; split <;> trivial
  | verdict i k y =>
    simp only [engine]
    split
    exacts [.ite trivial trivial, trivial]
  | _ => trivial

/-- The same among the calls of the query form. -/
abbrev askChain : G.Ask → Bool := Sum.elim isChain fun _ => false

theorem asks_chain (c : G.Call) (s : G.Real) : (asks X c s).Calls askChain 1 := by
  have only {β : Type} {p : Prog G.Hash (Hash.Ans G) β} {n} (h : p.Calls isChain n) : (hashOnly p).Calls askChain n :=
    (Prog.Calls.via (k := 1) (fun z => by rw [one_mul]; exact .call (o := askChain) (.inl z)) h).mono (one_mul _).le
  have read (j P p) : (reading (G := G) j P p).Calls askChain 0 := reading_zero fun _ _ _ => rfl
  cases c with
  | start i x priv =>
    refine .bind (b := 0) (only (engine_chain _ _ fun _ _ _ _ e => by cases e)) fun o => ?_
    split
    exacts [.bind (b := 0) (read ..) fun _ => trivial, trivial]
  | join i n y entry =>
    simp only [asks]
    split
    exacts [.bind (a := 0) (read ..) fun _ => only (engine_chain _ _ fun _ _ _ _ e => by cases e), trivial]
  | reply i n e entry =>
    simp only [asks]
    split
    · refine .ite (.bind (b := 0) (only (advance_chain ..)) fun a => ?_) trivial
      cases a
      exacts [trivial, .bind (b := 0) (read ..) fun _ => .bind (b := 0) (only (send_chain ..)) fun _ => trivial]
    · trivial
  | verdict i n y =>
    simp only [asks]
    split
    exacts [.bind (a := 0) (read ..) fun _ => only (engine_chain _ _ fun _ _ _ _ e => by cases e), trivial]
  | peek i n late =>
    simp only [asks]
    split
    exacts [.bind (a := 0) (read ..) fun _ => only (engine_chain _ _ fun _ _ _ _ e => by cases e), trivial]
  | _ => exact only (engine_chain _ _ fun _ _ _ _ e => by cases e)

/-! ## Private replies -/

/-- The state after a private reply. -/
def afterAside (i : G.H) (n : ℕ) (s : G.Real) (y : (p : G.Place) × (G.kind (G.sort p)).V) : G.Real :=
  match s.runs i n with
  | .live L => { s with runs := put s.runs i n (
      if L.req.prog.target y.1 = some i ∧ L.got y.1 = none then .live { L with got := update L.got y.1 (some y.2) } else .stopped) }
  | _ => s

/-- The state after a list of them. -/
abbrev afterAsides (i : G.H) (n : ℕ) (l : List ((p : G.Place) × (G.kind (G.sort p)).V)) (s : G.Real) : G.Real := l.foldl (afterAside i n) s

theorem engine_aside (i : G.H) (n : ℕ) (s : G.Real) (y : (p : G.Place) × (G.kind (G.sort p)).V) :
    engine X (.aside i n y.1 y.2) s = pure ((), afterAside i n s y) := by
  cases h : s.runs i n <;> simp only [engine, afterAside, h]

theorem fold_engine (i : G.H) (n : ℕ) (l : List ((p : G.Place) × (G.kind (G.sort p)).V)) (s : G.Real) :
    l.foldlM (fun s y => Prod.snd <$> engine X (.aside i n y.1 y.2) s) s = pure (afterAsides i n l s) := by
  induction l generalizing s with
  | nil => rfl
  | cons y l ih => rw [List.foldlM_cons, engine_aside]; exact ih _

theorem fold_asks (i : G.H) (n : ℕ) (l : List ((p : G.Place) × (G.kind (G.sort p)).V)) (s : G.Real) :
    l.foldlM (fun s y => Prod.snd <$> asks X (.aside i n y.1 y.2) s) s = pure (afterAsides i n l s) := by
  induction l generalizing s with
  | nil => rfl
  | cons y l ih =>
    rw [List.foldlM_cons, show asks X (.aside i n y.1 y.2) s = hashOnly (engine X (.aside i n y.1 y.2) s) from rfl, engine_aside]
    exact ih _

omit [G.Chosen] in
theorem after_dressed (i : G.H) (n : ℕ) (l : List ((p : G.Place) × (G.kind (G.sort p)).V)) (s : G.Real) (h k) :
    afterAsides i n l (dressed s h k) = dressed (afterAsides i n l s) h k := by
  induction l generalizing s with
  | nil => rfl
  | cons y l ih =>
    refine Eq.trans (congrArg (afterAsides i n l) ?_) (ih (afterAside i n s y))
    cases e : s.runs i n <;> simp only [afterAside, show (dressed s h k).runs i n = _ from e, e]
    rfl

theorem after_keeps {i : G.H} {n : ℕ} (l : List ((p : G.Place) × (G.kind (G.sort p)).V)) {s : G.Real} {P : G.Program}
    (hs : Inv X s) (hP : ∀ L, Going (s.runs i n) L → L.req.prog = P) :
    Inv X (afterAsides i n l s) ∧ (afterAsides i n l s).known = s.known ∧ ∀ L, Going ((afterAsides i n l s).runs i n) L → L.req.prog = P := by
  induction l generalizing s with
  | nil => exact ⟨hs, rfl, hP⟩
  | cons y l ih =>
    have a := inv_engine hs (.aside i n y.1 y.2)
    rw [engine_aside] at a
    have b : (afterAside i n s y).known = s.known ∧ ∀ L, Going ((afterAside i n s y).runs i n) L → L.req.prog = P := by
      unfold afterAside
      split
      · rename_i L e
        refine ⟨rfl, fun L' h => ?_⟩
        simp only [put_self] at h
        split_ifs at h
        · rw [going_live h]; exact hP L (.inr e)
        · exact absurd h (not_going_stopped _)
      · exact ⟨rfl, hP⟩
    exact b.1 ▸ ih a b.2

theorem taking_plain {c : G.Call} {s : G.Real} (h : ¬ ∃ i n e y L, c = .reply i n e y ∧ s.runs i n = .live L) :
    taking X I c s = asks X c s ∧ ∀ t k, taken X I c (dressed s t k) = engine X c (dressed s t k) := by
  cases c with
  | reply i n e y =>
    cases k : s.runs i n with
    | live L => exact absurd ⟨i, n, e, y, L, rfl, k⟩ h
    | _ => exact ⟨by simp only [taking, k], fun t k' => by simp only [taken, show (dressed s t k').runs i n = _ from k]⟩
  | _ => exact ⟨rfl, fun _ _ => rfl⟩

theorem taking_live {s : G.Real} {i n L} (h : s.runs i n = .live L) (e y) : ∃ e' l,
    taking X I (.reply i n e y) s = asks X (.reply i n e' y) (afterAsides i n l s) ∧
      ∀ t k, taken X I (.reply i n e y) (dressed s t k) = engine X (.reply i n e' y) (dressed (afterAsides i n l s) t k) := by
  refine ⟨_, _, by simp only [taking, h, fold_asks, pure_bind]; rfl, fun t k => ?_⟩
  simp only [taken, show (dressed s t k).runs i n = _ from h, fold_engine, pure_bind, after_dressed]

theorem going_live' {s : G.Real} {i n L} (h : s.runs i n = .live L) : ∀ L', Going (s.runs i n) L' → L'.req.prog = L.req.prog :=
  fun _ k => by rw [h] at k; rw [going_live k]

theorem taking_chain (c : G.Call) (s : G.Real) : (taking X I c s).Calls askChain 1 := by
  by_cases h : ∃ i n e y L, c = .reply i n e y ∧ s.runs i n = .live L
  · obtain ⟨i, n, e, y, L, rfl, h⟩ := h
    obtain ⟨_, _, k, -⟩ := taking_live (X := X) (I := I) h e y
    exact k ▸ asks_chain ..
  · exact (taking_plain h).1 ▸ asks_chain ..

theorem taking_keeps (c : G.Call) {s : G.Real} (hs : Inv X s ∧ s.known.isSome) :
    Common.Leaves (fun r => Inv X r.2 ∧ r.2.known.isSome) (taking X I c s) ∧ (taking X I c s).Calls (Sum.elim (fun _ => false) fun y =>
      y.1 ∈ G.corrupt ∨ ¬ Has y.1 y.2.2.key ∨ ¬ ∃ x r, X.parse x = some r ∧ r.prog = y.2.1) 0 := by
  have one (c : G.Call) {s : G.Real} (hs : Inv X s ∧ s.known.isSome) :
      Common.Leaves (fun r => Inv X r.2 ∧ r.2.known.isSome) (asks X c s) :=
    Ends.and (inv_asks hs.1 c) (Ends.mono (stepped_asks c s) fun _ ⟨_, e⟩ => e.known hs.2)
  by_cases h : ∃ i n e y L, c = .reply i n e y ∧ s.runs i n = .live L
  · obtain ⟨i, n, e, y, L, rfl, h⟩ := h
    obtain ⟨e', l, k, -⟩ := taking_live (X := X) (I := I) h e y
    obtain ⟨a, b, -⟩ := after_keeps l hs.1 (going_live' h)
    rw [k]
    exact ⟨one (.reply i n e' y) ⟨a, b.symm ▸ hs.2⟩, asks_own a (.reply i n e' y)⟩
  · rw [(taking_plain h).1]
    exact ⟨one c hs, asks_own hs.1 c⟩

theorem taking_taken {P : G.Program} (hP : P.Shape X) (t : G.Program → G.Answers) {c : G.Call} (hc : ¬ IsFix c) {s : G.Real}
    (hs : Inv X s ∧ s.known.isSome) (hp : ∀ P', c.program X s = some P' → P' = P) :
    (fun r => (r.1, dressed r.2 (t P).table (some fun _ => (t P).table))) <$> (taking X I c s).via (give t) =
      taken X I c (dressed s (t P).table (some fun _ => (t P).table)) := by
  have one {c : G.Call} (hc : ¬ IsFix c) {s : G.Real} (hs : s.known.isSome) (hp : ∀ P', c.program X s = some P' → P' = P) :=
    core (X := X) hc t (t P).table (some fun _ => (t P).table) hs.symm fun i P' hm => by
      obtain rfl := hp P' (program_of_moves hm)
      exact ⟨hP, fun u _ => (congrArg (entries · u) (mix_self _)).trans (congrFun (entries_table _) u)⟩
  by_cases h : ∃ i n e y L, c = .reply i n e y ∧ s.runs i n = .live L
  · obtain ⟨i, n, e, y, L, rfl, h⟩ := h
    obtain ⟨_, l, k, k'⟩ := taking_live (X := X) (I := I) h e y
    obtain ⟨-, b, d⟩ := after_keeps l hs.1 (going_live' h)
    rw [k, k']
    refine one (fun ⟨_, e⟩ => nomatch e) (b ▸ hs.2) fun P' k => ?_
    rw [← hp L.req.prog (by simp only [Call.program, h])]
    simp only [Call.program] at k
    split at k
    · exact (Option.some.inj k).symm.trans (d _ (.inl ‹_›))
    · exact (Option.some.inj k).symm.trans (d _ (.inr ‹_›))
    · cases k
  · rw [(taking_plain h).1, (taking_plain h).2]
    exact one hc hs.2 hp

/-! ## A fixed hash -/
variable (g : (z : Y.Raw) → Y.Ans z)

/-- The pages that a function holds. -/
def book : Y.Book := fun y => g (.inr (.page y.1 y.2))

/-- The answers to the calls of the engine. -/
def typed : (z : G.Hash) → Hash.Ans G z
  | .name x => g (.inl x)
  | .chain r d e => ((g (.inr (.chain r d e))).1, 0, (g (.inr (.chain r d e))).2)
  | .coin rid false o => (0, Y.join fun k n => book g (g (.inr (.first rid o)) k, Y.first.number k n))
  | .coin rid true o => (0, g (.inr (.second rid o)))
  | .link d j i h b => g (.inr (.link d j i h b))

omit [G.Chosen] in
theorem every_pure : ∀ (n : ℕ) {β : Fin n → Type} (v : (i : Fin n) → β i),
    Keyed.every n (fun i => (pure (v i) : Prog Q R (β i))) = pure v
  | 0, _, _ => congrArg pure (funext fun i => i.elim0)
  | n + 1, _, v => by
    simp only [Keyed.every, pure_bind, every_pure n]
    exact congrArg pure (Fin.cons_self_tail v)

omit [G.Chosen] in
theorem via_every {Q' : Type} {R' : Q' → Type} (k : (c : Q') → Prog Q R (R' c)) : ∀ (n : ℕ) {β : Fin n → Type}
    (f : (i : Fin n) → Prog Q' R' (β i)), (Keyed.every n f).via k = Keyed.every n fun i => (f i).via k
  | 0, _, _ => rfl
  | n + 1, _, f => by simp only [Keyed.every, via_bind, via_pure, via_every k n]

omit [G.Chosen] in
theorem pages_pure (r : Reach Y.No) (κ : Fin r.keys → G.Dg) : (Y.pages r κ).via (fun z => (pure (g z) : Prog Q R _)) =
    pure fun k n => book g (κ k, r.number k n) := by
  simp only [Hashing.pages, via_every, via_each, Hashing.ask, via_call, each_pure, every_pure]
  rfl

omit [G.Chosen] in
theorem expand_pure (z : G.Hash) : (Y.expand z).via (fun z => (pure (g z) : Prog Q R _)) = pure (typed g z) := by
  rcases z with _ | _ | ⟨_, _ | _, _⟩ | _
  case coin.false => simp only [Hashing.expand, via_bind, Hashing.ask, via_call, pure_bind, via_map, pages_pure, map_pure, typed]
  all_goals rfl

omit [G.Chosen] in
theorem lengthen_pure (l : S.short.Label) (a : S.short.Ans l) :
    (S.lengthen l a).via (fun z => (pure (g z) : Prog Q R _)) = pure (S.lengthened (book g) l a) := by
  cases l <;> exact (via_map ..).trans (congrArg (_ <$> ·) (pages_pure g ..))

omit [G.Chosen] in
theorem fixed_of {Z α : Type} {V : Z → Type} {g : (z : Z) → V z} {p : Prog Z V α} {a : α} (h : p.via (fun z => pure (g z)) = (pure a : Prog Z V α)) :
    fixed g p = .pure a := by
  have e (p : Prog Z V α) : fixed g (p.via fun z => pure (g z)) = fixed g p := by
    induction p with
    | ret a => rfl
    | draw l k ih => exact congrArg l.bind (funext ih)
    | ask z k ih => exact ih _
  rw [← e, h]; rfl

variable (val : S.short.Streams)

/-- The values that a program reads, where `val` holds the answers of the keyed function. -/
def values (P : G.Program) : G.Answers := fun u => S.read P u (S.lengthened (book g) (.inl u) (val (.inl u)))

/-- The answers to the calls of the query form. -/
def answers : (c : G.Ask) → Ask.Ans G c
  | .inl z => typed g z
  | .inr y => values g val y.2.1 y.2.2

omit [G.Chosen] in
theorem fixed_give {α : Type} (p : G.Asking α) : fixed (answers g val) p = fixed (typed g) (p.via (give (values g val))) := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask c k ih => cases c <;> exact ih _

section Still
variable {g} {h : (c : Q) → σ → PMF (R c × σ)} {hash : (z : Y.Raw) → Prog Q R (Y.Ans z)} {u : σ}
  (still : ∀ z, lawWith h (hash z) u = .pure (g z, u))
include still

omit [G.Chosen] in
theorem code_still {α : Type} (p : Y.Code α) : lawWith h (p.via hash) u = (fixed g p).map (·, u) :=
  still_via h (o := fun _ => false) (fun z _ => still z) (.none p 0)

omit [G.Chosen] in
theorem lengthen_still (l : S.short.Label) (a : S.short.Ans l) :
    lawWith h ((S.lengthen l a).via hash) u = .pure (S.lengthened (book g) l a, u) := by
  rw [code_still still, fixed_of (lengthen_pure g l a), PMF.pure_map]

theorem step_still {under : G.H → (l : S.short.Label) → Prog Q R (S.short.Ans l)}
    (hu : ∀ j ∉ G.corrupt, ∀ w, Has j w.key → lawWith h (under j (.inl w)) u = .pure (val (.inl w), u)) (c : G.Call) {x : G.Real}
    (hx : Inv X x ∧ x.known.isSome) :
    lawWith h (step X I S hash under c x) u = (fixed (answers g val) (taking X I c x)).map (·, u) := by
  refine still_via h (fun y hy => ?_) (taking_keeps c hx).2
  rcases y with z | ⟨j, P, w⟩
  · exact (code_still still _).trans (by rw [fixed_of (expand_pure g z), PMF.pure_map]; rfl)
  · simp only [Sum.elim_inr, decide_eq_false_iff_not, not_or, not_not] at hy
    have : lawWith h (stream S hash under j (.inl w)) u = .pure (S.lengthened (book g) (.inl w) (val (.inl w)), u) := by
      rw [stream, lawWith_seq, hu j hy.1 w hy.2.1, PMF.pure_bind, lengthen_still still]
    exact (lawWith_map ..).trans ((congrArg _ this).trans (PMF.pure_map ..))

omit [G.Chosen] in
theorem salted_still (i : G.H) (z : Y.Beside) (x : G.Real) :
    lawWith h (salted hash i z x) u = (fixed g (salted call i z x)).map (·, u) := by
  rw [← code_still still]
  simp only [salted, via_ite, via_bind, via_sample, via_call, via_pure]
end Still

variable (X I) in
/-- The honest parties under these functions. Party `i` hashes `z i` beside its fresh bytes. -/
def parties' (z : G.H → Y.Beside) : (c : G.Call) → G.Real → PMF (Call.Ans G c × G.Real)
  | .fix _, x => .pure ((), x)
  | .draw i, x => fixed g (salted call i (z i) x)
  | c, x => fixed (answers g val) (taking X I c x)

theorem salted_draw (i : G.H) (z : Y.Beside) (x : G.Real) (t k) (hk : k.isSome = x.known.isSome) :
    ∀ r ∈ (fixed g (salted call i z x)).support, r ∈ (fixed (typed g) (engine X (.draw i) x)).support ∧
      (r.1, dressed r.2 t k) ∈ (fixed (typed g) (engine X (.draw i) (dressed x t k))).support := by
  intro r hr
  simp only [salted, engine, show (dressed x t k).known.isSome = _ from hk] at hr ⊢
  split_ifs at hr ⊢
  · obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    exact ⟨(PMF.mem_support_bind_iff _ _ _).2 ⟨_, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff _ _).2 rfl⟩,
      (PMF.mem_support_bind_iff _ _ _).2 ⟨_, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff _ _).2 rfl⟩⟩
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    exact ⟨(PMF.mem_support_pure_iff _ _).2 rfl, (PMF.mem_support_pure_iff _ _).2 rfl⟩

/-- A host that holds these parties in its state acts as the parties on tables. -/
theorem acts_of {P : G.Program} (hP : P.Shape X) (z : G.H → Y.Beside) {H : (c : G.Call) → σ → PMF (Call.Ans G c × σ)} (e : G.Real → σ)
    (proj : σ → G.Real) (pe : ∀ x, proj (e x) = x)
    (hH : ∀ c x, Inv X x ∧ x.known.isSome → H c (e x) = (parties' X I g val z c x).map fun r => (r.1, e r.2)) :
    Acts X I H (fun s => dressed (proj s) (values g val P).table (some fun _ => (values g val P).table))
      (fun s => ∃ x, (Inv X x ∧ x.known.isSome) ∧ s = e x) P (typed g) := by
  have plain {c : G.Call} (hc : ¬ IsFix c) (hd : ∀ i, c ≠ .draw i) (x) :
      parties' X I g val z c x = fixed (answers g val) (taking X I c x) := by
    cases c <;> first | rfl | exact absurd ⟨_, rfl⟩ hc | exact absurd rfl (hd _)
  constructor
  · rintro c _ ⟨x, hx, rfl⟩ r hr
    rw [hH c x hx, PMF.mem_support_map_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    refine ⟨y.2, ?_, rfl⟩
    by_cases hc : IsFix c
    · obtain ⟨_, rfl⟩ := hc
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
      exact hx
    by_cases hd : ∃ i, c = .draw i
    · obtain ⟨i, rfl⟩ := hd
      exact fixed_leaves _ (Ends.and (inv_engine hx.1 _) (Ends.mono (stepped_engine _ x) fun _ ⟨_, e⟩ => e.known hx.2)) y
        (salted_draw (X := X) g i _ x x.hid x.known rfl y hy).1
    · rw [plain hc fun i k => hd ⟨i, k⟩] at hy
      exact fixed_leaves _ (taking_keeps c hx).1 y hy
  · rintro c _ ⟨x, hx, rfl⟩ hc hp r hr
    rw [hH c x hx, PMF.mem_support_map_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    simp only [pe] at hp ⊢
    by_cases hd : ∃ i, c = .draw i
    · obtain ⟨i, rfl⟩ := hd
      exact (salted_draw (X := X) g i _ x _ (some _) hx.2.symm y hy).2
    · rw [plain hc fun i k => hd ⟨i, k⟩, fixed_give] at hy
      rw [← taking_taken hP (values g val) hc hx (fun P' k => hp P' (by cases c <;> exact k)), fixed_map, PMF.mem_support_map_iff]
      exact ⟨y, hy, rfl⟩

end SeedEngine.Specified.Witness
