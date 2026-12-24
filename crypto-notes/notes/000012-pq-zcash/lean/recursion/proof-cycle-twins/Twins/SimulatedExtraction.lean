import Twins.SeparateBadCoins
import Twins.BudgetRows
/-! Extraction beside simulated proofs (the branch, its call unlisted): the extraction half. -/
open Classical
namespace LazyTwins
/-- What a game with a simulator marks, as functions of the full log so far: hidden cells, new steps that
the simulator calls for its own proofs, the step-1 messages of its attempts; and tables that use the branch. -/
structure Marks (T : Ty) where
  (hid own : Log T.C T.V → T.C → Prop) (req : Log T.C T.V → T.M → Prop) (brn : T.Id → T.W → Prop)
/-- the log without hidden cells -/
noncomputable def Marks.pub {T} (m : Marks T) (F : Log T.C T.V) : Log T.C T.V := F.filter fun p => ¬ m.hid F p.1
/-- u shares step 1 with an attempt of the simulator -/
def Marks.Stop {T} (m : Marks T) (F : Log T.C T.V) (u : Node T) : Prop := ∃ y ∈ u.ms.getLast?, m.req F y
namespace Sys
variable {T : Ty} (S : Sys T) (m : Marks T)
/-- the events Clash and LatePair on the full log, and trap; the event BadCoin on the public log, at folds and at calls that are not the simulator's own proof steps -/
def EvSim (F : L T) (c : T.C) (v : T.V) : Prop :=
  S.Clash F c v ∨ ((S.IsFold c ∨ ¬ m.own F c) ∧ S.BadCoin (m.pub F) c v) ∨ S.LatePair F c v ∨ S.trap c v
/-- No hidden-leaf event up to the moment F. -/
structure Shape (D0 F : L T) : Prop where
  setup : ∀ p ∈ D0, ¬ m.hid F p.1
  tree : ∀ G, G <:+ F → ∀ c, m.hid G c → ∃ d i, S.cls c = .node d i
  stay : ∀ G, G <:+ F → ∀ p ∈ G, m.hid F p.1 → m.hid G p.1
  shut : ∀ z ∈ F, ∀ d n, S.cls z.1 = .step (.inl d) n → ¬ m.own (older F z.1) z.1 →
    ∀ p ∈ older F z.1, m.hid (older F z.1) p.1 → m.hid F p.1
  mine : ∀ z ∈ F, ∀ d n, S.cls z.1 = .step (.inl d) n → m.own (older F z.1) z.1 →
    ∃ t ∈ chn (S.find F) (.inl d) (fun _ _ _ => ()) (n + 1) (S.dg z.2), ∃ r ∈ t.getLast?, m.req F r.1
/-- u unfolds, read from the public log, down to objects that share step 1 with an attempt -/
inductive UnfSim (F : L T) : Node T → Prop
  | stop {u} : m.Stop F u → UnfSim F u
  | mk {u W z} : S.Fine (m.pub F) u W z → ¬ m.brn u.id W → (∀ c ∈ (S.frame u.id W).kids, UnfSim F c) → UnfSim F u
/-- an edge of that unfolding -/
def ChildSim (F : L T) (u c : Node T) : Prop := ¬ m.Stop F u ∧ S.Child (m.pub F) u c
/-- The branch event: a table read from the public log uses the branch -/
def Uses (F : L T) : Prop := ∃ u a W, S.Settled (m.pub F) u ∧ Relation.ReflTransGen (S.ChildSim m F) u a ∧
  ¬ m.Stop F a ∧ S.tab (m.pub F) a = some W ∧ m.brn a.id W
/-- the end, at every moment F of a run with final log E (what TV accepts is settled: Won) -/
def AlwaysSim (D0 E : L T) : Prop := ∀ F, D0 <:+ F → F <:+ E → ∀ u, S.Settled (m.pub F) u → S.UnfSim m F u ∧
  ∀ a, Relation.ReflTransGen (S.ChildSim m F) u a → ¬ m.Stop F a →
    (∀ c, S.ChildSim m F a c → S.time (m.pub F) c < S.time (m.pub F) a) ∧
    ∀ F', F <:+ F' → F' <:+ E → S.tab (m.pub F') a = S.tab (m.pub F) a

variable {S m} {F G D0 E : L T} {κ : T.C → Prop}
theorem get_filter (c) : get (F.filter fun p => ¬ κ p.1) c = if κ c then none else get F c := by
  induction F with
  | nil => simp [get]
  | cons p F ih =>
    by_cases a : κ p.1 <;> by_cases b : p.1 = c
    · subst b; simp [List.filter_cons, a] at ih ⊢; exact ih
    · simpa [List.filter_cons, a, get, b] using ih
    · subst b; simp [List.filter_cons, a, get]
    · simpa [List.filter_cons, a, get, b] using ih
theorem older_filter {z} (h : ¬ κ z) : older (F.filter fun p => ¬ κ p.1) z = (older F z).filter fun p => ¬ κ p.1 := by
  induction F with
  | nil => rfl
  | cons p F ih =>
    by_cases b : p.1 = z
    · subst b; simp [List.filter_cons, h, older]
    · by_cases a : κ p.1 <;> simpa [List.filter_cons, a, older, b] using ih
/-- f and f' differ at most on leaves and nodes -/
def Near (f f' : Look T) : Prop := ∀ x : Name T, (∀ d i, x.1 ≠ .node d i) → f x = f' x
theorem find_filter (h : ∀ c, κ c → ∃ d i, S.cls c = .node d i) :
    Near (S.find (F.filter fun p => ¬ κ p.1)) (S.find F) := by
  intro x hx
  induction F with
  | nil => rfl
  | cons p F ih =>
    by_cases a : κ p.1
    · obtain ⟨d, i, e⟩ := h _ a
      have : (S.cls p.1, S.dg p.2) ≠ x := fun q => hx d i (by rw [← q, e])
      simpa [List.filter_cons, a, find, this] using ih
    · simp only [List.filter_cons, a, not_false_eq_true, decide_true, ite_true, find, ih]
section
variable {f f' : Look T} (N : Near f f')
include N
theorem Near.chn {A} : Sys.chn (A := A) f = Sys.chn f' := by
  funext d s n
  induction n with
  | zero => rfl
  | succ n ih => funext g; simp only [Sys.chn, N (.step d n, g) (by simp), ih]
theorem Near.pm : Sys.pm f = Sys.pm f' := by
  funext d n p; cases n with
  | zero => rfl
  | succ n => simp only [Sys.pm, N (.step d n, p) (by simp)]
theorem Near.pad : S.padName f = S.padName f' := by funext y g; simp only [padName, N (.fc, g) (by simp)]
theorem Near.arm : S.Arm f = S.Arm f' := by
  have : cap f = cap f' := by funext d r; simp only [cap, N (.root d, r) (by simp)]
  funext e x
  cases e <;> simp only [Arm, this, N.pm, N.pad]
theorem Near.sideF : S.sideF f = S.sideF f' := by
  have a : S.sideH f = S.sideH f' := by
    funext n p y; simp only [sideH, fun g => N (.hdr, g) (by simp)]
  have b : S.kidRd f = S.kidRd f' := by funext k; simp only [kidRd, N.chn, a]
  funext d n p y
  simp only [Sys.sideF, b, N.pm, N.pad, fun g => N (.fp, g) (by simp)]
end
theorem fold_badCoin (N : Near (S.find F) (S.find G)) {c v} (i : S.IsFold c) (e : S.BadCoin F c v) : S.BadCoin G c v := by
  obtain ⟨x, a, b⟩ := e
  obtain ⟨d, n, i⟩ := i
  rw [cls_parse a] at i
  refine ⟨x, a, ?_⟩
  cases x <;> cases i
  simpa only [Bad, N.chn, N.sideF] using b
theorem find_shrink {γ} {P Q : γ → Bool} {l : List γ} {x} (h : l.find? P = some x) (i : ∀ y, Q y → P y) (q : Q x) :
    l.find? Q = some x := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    by_cases e : P a
    · rw [List.find?_cons_of_pos e] at h; cases h; exact List.find?_cons_of_pos q
    · rw [List.find?_cons_of_neg e] at h; rw [List.find?_cons_of_neg fun y => e (i a y)]; exact ih h
/-- leaving out leaves and nodes makes no event -/
theorem free_filter (hκ : ∀ c, κ c → ∃ d i, S.cls c = .node d i) (h : Free S.EvApart F) :
    Free S.EvApart (F.filter fun p => ¬ κ p.1) := by
  induction F with
  | nil => trivial
  | cons p F ih =>
    by_cases a : κ p.1
    · simpa [List.filter_cons, a] using ih h.tail
    have N := find_filter (F := F) hκ
    rw [List.filter_cons_of_pos (by simpa using a)]
    refine ⟨by rw [get_filter, if_neg a]; exact h.1, fun e => h.2.1 ?_, ih h.tail⟩
    rcases e with (⟨q, b, c⟩ | ⟨q, b, x, c, d⟩ | e) | ⟨i, e⟩ | ⟨q, b, t, c, d⟩ | e
    · exact .inl (.inl ⟨q, List.mem_of_mem_filter b, c⟩)
    · exact .inl (.inr (.inl ⟨q, List.mem_of_mem_filter b, x, c, N.arm ▸ d⟩))
    · exact .inl (.inr (.inr e))
    · exact .inr (.inl ⟨i, fold_badCoin N i e⟩)
    · refine .inr (.inr (.inl ⟨q, List.mem_of_mem_filter b, t, ?_, d⟩))
      unfold late at c ⊢
      split at c
      · rw [older_filter (by simpa using (List.mem_filter.1 b).2)] at c
        refine find_shrink c (fun y => ?_) ?_
        · simp only [get_filter, decide_eq_true_eq]; intro e; simp [e]
        · cases n : get (older F q.1) p.1 with
          | none => simp
          | some y => have := h.tail.get_mono (older_suffix F q.1) _ _ n; rw [h.1] at this; cases this
      · cases c
    · exact .inr (.inr (.inr e))
theorem freeSimApart (s : ∀ G, G <:+ F → ∀ c, m.hid G c → ∃ d i, S.cls c = .node d i) (h : Free (S.EvSim m) F) :
    Free S.EvApart F := by
  induction F with
  | nil => trivial
  | cons p F ih =>
    refine ⟨h.1, fun e => h.2.1 (e.imp_right (.imp_left fun ⟨i, e⟩ => ⟨.inl i, ?_⟩)),
      ih (fun G g => s G (g.trans (List.suffix_cons _ _))) h.tail⟩
    exact fold_badCoin (fun x hx => (find_filter (s F (List.suffix_cons _ _)) x hx).symm) i e
theorem Shape.free (s : S.Shape m D0 F) (h : Free (S.EvSim m) F) : Free S.EvApart (m.pub F) :=
  free_filter (s.tree F List.suffix_rfl) (freeSimApart s.tree h)
theorem Shape.keys {ev} (s : S.Shape m D0 F) (k : S.Keys D0) (h : Free ev F) (le : D0 <:+ F) : S.Keys (m.pub F) :=
  ⟨k.inj, fun d => run_mono (fun c v e => by
      rw [Marks.pub, get_filter, if_neg (s.setup _ (get_mem e))]; exact h.get_mono le c v e) (k.key d),
    fun p x => List.mem_filter.2 ⟨le.subset (k.cst x), by simpa using s.setup p (k.cst x)⟩⟩
theorem Ch.unit {A d} {side : ℕ → T.G → T.M → A} {t g} (c : S.Ch G d side t g) (le : G ⊆ F) :
    S.Ch F d (fun _ _ _ => ()) (t.map fun r => (r.1, (), r.2.2)) g := by
  induction c with
  | nil => exact .nil
  | cons _ a ih => obtain ⟨c, a, b⟩ := a; exact .cons ih ⟨c, le a, by rwa [List.length_map]⟩
/-- a step that is not the simulator's sees the public log of its call at every later moment -/
theorem Shape.older (s : S.Shape m D0 F) {z d n} (a : z ∈ F) (c : S.cls z.1 = .step (.inl d) n)
    (o : ¬ m.own (older F z.1) z.1) : older (m.pub F) z.1 = m.pub (older F z.1) := by
  rw [Marks.pub, older_filter fun e => by obtain ⟨_, _, e⟩ := s.tree F List.suffix_rfl _ e; rw [c] at e; cases e]
  exact List.filter_congr fun p x => by
    rw [show m.hid F p.1 ↔ m.hid (LazyTwins.older F z.1) p.1 from ⟨s.stay _ (older_suffix _ _) p x, s.shut z a d n c o p x⟩]
theorem Ch.notOwn (s : S.Shape m D0 F) (h : Free S.Clash F) {A d} {side : ℕ → T.G → T.M → A} {t p y v c}
    (x : S.Ch (m.pub F) (.inl d) side t p) (a : (c, v) ∈ m.pub F) (b : S.parse c = some (.step (.inl d) t.length p y))
    (n : ∀ r ∈ ((y, side t.length p y, v) :: t).getLast?, ¬ m.req F r.1) : ¬ m.own (older F c) c := fun o => by
  obtain ⟨t', e, r, r1, r2⟩ := s.mine (c, v) (List.mem_of_mem_filter a) d _ (cls_parse b) o
  have := ((x.cons ⟨c, a, b⟩).unit fun _ => List.mem_of_mem_filter).chn h
  rw [List.length_map, List.length_cons, e] at this
  cases this
  rw [Option.mem_def, List.getLast?_map, Option.map_eq_some_iff] at r1
  obtain ⟨r, r1, rfl⟩ := r1
  exact n r r1 r2
theorem Ch.noPSim (s : S.Shape m D0 F) (h : Free (S.EvSim m) F) {d t g}
    (c : S.Ch (m.pub F) (.inl d) (S.sideP (S.find (m.pub F)) d) t g) (n : ∀ r ∈ t.getLast?, ¬ m.req F r.1) :
    NoBad (S.bad d) t := by
  have h1 := apartClash (s.free h)
  induction c with
  | nil => trivial
  | @cons t _ _ _ c a ih =>
    obtain ⟨z, a, b⟩ := a
    have o := c.notOwn s (h.mono fun _ _ _ => .inl) a b n
    refine ⟨fun x => h.at (List.mem_of_mem_filter a) (.inr (.inl ⟨.inr o, _, b, ?_⟩)), ih fun r e => n r ?_⟩
    · rw [← s.older (z := (z, _)) (List.mem_of_mem_filter a) (cls_parse b) o, ← (agree_at h1 a b).bad fun _ => .inr]
      exact ⟨_, c.chn h1, x⟩
    · cases t with
      | nil => cases e
      | cons => simpa using e

theorem Settled.stepSim (H : S.Sound) (s : S.Shape m D0 F) (k : S.Keys (m.pub F)) (h : Free (S.EvSim m) F) {u}
    (x : S.Settled (m.pub F) u) (n : ¬ m.Stop F u) : ∃ W z, S.Fine (m.pub F) u W z ∧
      ∀ c ∈ (S.frame u.id W).kids, S.Settled (m.pub F) c ∧ S.time (m.pub F) c < S.time (m.pub F) u := by
  obtain ⟨o, a, b⟩ := x
  obtain ⟨R, ⟨v, r, g⟩, v0, t, j⟩ := seen_closed _ b
  obtain ⟨W, z, f, -, out, e, c⟩ := stepApart H k (s.free h) a r g v0 t fun t c e => c.noPSim s h fun r x y =>
    n ⟨r.1, by rw [← e, List.getLast?_map, x]; rfl, y⟩
  exact ⟨W, z, f, fun x y => ⟨⟨out x, (c x y).1, j _ (e ▸ List.mem_map.2 ⟨x, y, rfl⟩)⟩, (c x y).2⟩⟩

theorem tab_fixedSim (s : S.Shape m D0 F) (s' : S.Shape m D0 G) (k : S.Keys (m.pub F)) (h : Free (S.EvSim m) G)
    (le : F <:+ G) {u o} (a : run (get (m.pub F)) (S.ver S.reg u) = some o) (n : ¬ m.Stop F u) :
    S.tab (m.pub G) u = S.tab (m.pub F) u := by
  have hF := h.suffix le
  have f1 := apartClash (s.free hF)
  have g1 := apartClash (s'.free h)
  have sub : m.pub F ⊆ m.pub G := fun p x => List.mem_filter.2 ⟨le.subset (List.mem_of_mem_filter x), by
    simpa using fun e => (by simpa using (List.mem_filter.1 x).2 : ¬ m.hid F p.1)
      (s'.stay F le p (List.mem_of_mem_filter x) e)⟩
  obtain ⟨x, y, -, a2, -, -, a5, -⟩ := ver_parts k a
  obtain ⟨t, c, -, e2⟩ := chain_ch k (fun _ _ _ => ()) a5
  simp only [tab, a, run_mono (fun c v e => g1.get (sub (get_mem e))) a, Option.bind_some]
  generalize o.1 = g at c
  cases c with
  | nil => rw [← e2] at a2; cases a2
  | @cons t p y v c b =>
    obtain ⟨z, b, b'⟩ := b
    have l : t.length = S.len u.id := by rw [← e2] at a2; simpa using a2
    have zF := List.mem_of_mem_filter b
    have o := c.notOwn s (hF.mono fun _ _ _ => .inl) b b' fun r x y =>
      n ⟨r.1, by rw [← e2, List.getLast?_map, x]; rfl, y⟩
    have A := agree_at f1 b b'
    have A' := agree_at g1 (sub b) b'
    rw [s'.older (z := (z, v)) (le.subset zF) (cls_parse b') (h.older_eq le zF ▸ o), h.older_eq le zF,
      ← s.older (z := (z, v)) zF (cls_parse b') o] at A'
    have e := find_mem f1 b b'
    have e' := find_mem g1 (sub b) b'
    simp only [Ent.cls] at e e'
    simp only [← l, chn, e, e']
    rw [A.sideP _ _ _ _ fun _ => .inr, A.chn (A.sideP _) fun j e => .inr (.inl ⟨j, e, rfl⟩),
      A'.sideP _ _ _ _ fun _ => .inr, A'.chn (A'.sideP _) fun j e => .inr (.inl ⟨j, e, rfl⟩)]

/-- off the events, the hidden-leaf event and the branch event -/
theorem alwaysSim (H : S.Sound) (K : S.Keys D0) (h : Free (S.EvSim m) E)
    (g : ∀ F, D0 <:+ F → F <:+ E → S.Shape m D0 F ∧ ¬ S.Uses m F) : S.AlwaysSim m D0 E := by
  rintro F a b u x
  obtain ⟨s, nu⟩ := g F a b
  have f := h.suffix b
  have k := s.keys K f a
  have ch : ∀ {a c}, S.Settled (m.pub F) a → S.ChildSim m F a c →
      S.Settled (m.pub F) c ∧ S.time (m.pub F) c < S.time (m.pub F) a := fun y ⟨n, W', i, j⟩ => by
    obtain ⟨W, z, e, c⟩ := y.stepSim H s k f n
    cases e.tab.symm.trans i; exact c _ j
  have re : ∀ {a}, Relation.ReflTransGen (S.ChildSim m F) u a → S.Settled (m.pub F) a := fun r => by
    induction r with
    | refl => exact x
    | tail _ y ih => exact (ch ih y).1
  refine ⟨?_, fun c r n => ⟨fun _ y => (ch (re r) y).2, fun G i j => ?_⟩⟩
  · suffices ∀ n a, S.time (m.pub F) a = n → Relation.ReflTransGen (S.ChildSim m F) u a → S.UnfSim m F a from
      this _ u rfl .refl
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rintro c rfl r
      by_cases q : m.Stop F c
      · exact .stop q
      obtain ⟨W, z, e, j⟩ := (re r).stepSim H s k f q
      exact .mk e (fun y => nu ⟨u, c, W, x, r, q, e.tab, y⟩) fun y i =>
        ih _ (j y i).2 y rfl (r.tail ⟨q, W, e.tab, i⟩)
  · obtain ⟨o, y, -⟩ := re r
    exact tab_fixedSim s (g G (a.trans i) j).1 k (h.suffix j) i y.1 n
end Sys
end LazyTwins
