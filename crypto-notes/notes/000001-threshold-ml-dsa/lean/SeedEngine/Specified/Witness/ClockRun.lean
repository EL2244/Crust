import SeedEngine.Specified.Witness.RealTools
import SeedEngine.Specified.Proof.ClockTools
import SeedEngine.Specified.Proof.StringsTools
import SeedEngine.Keyed.Proof.LocalParts
import SeedEngine.Keyed.Proof.PartsBase
/-! # The engine as specified: a run that asks for time

A party draws a salt and starts. The environment asks what time shows of the stream of a MAC, once before the start and once after it. -/
noncomputable section
namespace SeedEngine.Specified.Witness
open Finset Function Classical Common Setting Streaming
open Keyed (answering)
open scoped ENNReal
set_option linter.unusedSectionVars false

variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} (X : G.Profile) (I : Intake G) (C : Finset G.Sets) (F : S.short.Fn)
  (z : Y.Beside) (name : G.Dg → G.Name) (k : S.short.Named) (i v : G.H) (priv : G.Priv) (u₀ : G.Use)

variable (S) in
/-- The answer for time before the start, the answer to the start, and the answer for time after it. -/
abbrev Clocks := Option S.Shown × Option (G.Dg × (G.H → G.Mac)) × Option S.Shown

/-- Party `i` draws a salt and starts on the request with this salt. The first call for time names any label `u₀`, and the second names the MAC from `i` to `v`
under the name of the batch. -/
def clockRun : S.Holder (Clocks S) := do
  let _ ← call (R := Act.Ans) (.fix k)
  let s : Option G.Dg ← call (R := Act.Ans) (.draw i z)
  let c₀ : Option S.Shown ← call (R := Act.Ans) (.clock i 1 u₀)
  let o : Option (G.Dg × (G.H → G.Mac)) ← call (R := Act.Ans) (.run (.start i (name (s.getD (Classical.arbitrary _))) priv))
  let c : Option S.Shown ← call (R := Act.Ans) (.clock i 1 (.join ((o.map Prod.fst).getD (Classical.arbitrary _)) i v))
  pure (c₀, o, c)

theorem clockRun_keeps (E : Clocks S → Prop) : Keeps (E <$> clockRun z name k i v priv u₀) ⟨0, 1, 1, 0, 1⟩ 0 3 := by
  refine ⟨⟨?_, ?_, ?_, ?_, fun _ s _ o _ => ?_⟩, ?_, ?_⟩
  on_goal 5 =>
    refine (card_le_card (t := {name (s.getD (Classical.arbitrary _))}) ?_).trans (card_singleton _).le
    cases o <;> simp [Act.taken, Call.taken]
  all_goals
    refine ⟨?_, fun _ => ⟨?_, fun _ => ⟨?_, fun _ => ⟨?_, fun _ => ⟨?_, fun _ => trivial⟩⟩⟩⟩⟩ <;>
      simp [Act.mark, Act.hashes, Act.reads, Call.reads]

section Fixed
variable {Q : Type} {R : Q → Type}

omit [G.Chosen] in
theorem clock_reading {h : (c : G.Ask) → Prog Q R (Ask.Ans G c)} {j P} {w : G.Answers} (hk : ∀ u, h (.inr (j, P, u)) = pure (w u))
    (o : G.Use → Prop) : ∃ a : G.Answers, (reading j P o).via h = pure a.table ∧ ∀ u, Has j u.key → o u → a u = w u := by
  have all (l : List G.Use) : ∃ a : G.Answers, (collect j P l).via h = pure a ∧ ∀ u ∈ l, a u = w u := by
    induction l with
    | nil => exact ⟨_, rfl, nofun⟩
    | cons u l ih =>
      obtain ⟨a, e, ha⟩ := ih
      refine ⟨update a u (w u), by simp only [collect, via_bind, via_call, hk, pure_bind, via_map, e, map_pure], fun x hx => ?_⟩
      by_cases c : x = u
      · rw [c, update_self]
      · rw [update_of_ne c, ha x ((List.mem_cons.1 hx).resolve_left c)]
  obtain ⟨a, e, ha⟩ := all (univ.filter fun u => Has j u.key ∧ o u).toList
  exact ⟨a, by rw [reading, via_map, e, map_pure], fun u h₁ h₂ => ha u (by simp [h₁, h₂])⟩

omit [G.Chosen] in
theorem clock_lengthen (f : (z : Y.Raw) → Y.Ans z) (l : S.short.Label) (a : S.short.Ans l) :
    (S.lengthen l a).via (fun z => (pure (f z) : Prog Q R _)) = pure (S.lengthened (fun y => f (.inr (.page y.1 y.2))) l a) := by
  have pages (e : Reach Y.No) (κ : Fin e.keys → G.Dg) : (Y.pages e κ).via (fun z => (pure (f z) : Prog Q R _)) =
      pure fun k p => f (.inr (.page (κ k) (e.number k p))) := by
    have one (a : G.Dg) (n : Y.No) : (Y.ask (.page a n)).via (fun z => (pure (f z) : Prog Q R _)) = pure (f (.inr (.page a n))) := rfl
    simp only [Hashing.pages, Keyed.Proof.via_every, via_each, one, each_pure, Keyed.Proof.every_pure]
  rcases l with u | y <;> exact (via_map ..).trans (congrArg _ (pages ..))

/-- A start that fits sends the MACs that the party reads, and the run is at its first stage. -/
theorem clock_start {h : (c : G.Ask) → Prog Q R (Ask.Ans G c)} {i v : G.H} {x y priv} {s : G.Real} {w : G.Answers}
    (hy : X.parse x = some y) (fit : y.Fits i (s.salt i) priv (fun g k o => (s.memory i g k o).bind (·.address)) (s.stood i))
    (hv : v ∈ y.prog.targets ∧ v ≠ i) (hk : ∀ u, h (.inr (i, y.prog, u)) = pure (w u)) :
    Common.Leaves (fun r => ∃ a, r.1 = some a ∧ a.2 v = w (.join a.1 i v) ∧ realStage r.2 i (s.count i) = some ⟨y.prog, a.1, a.1⟩)
      ((asks X (.start i x priv) s).via h) := by
  simp only [asks, via_bind]
  refine Keyed.Proof.Ends.bind (P := fun o => ∃ a, o.1 = some a ∧ realStage o.2 i (s.count i) = some ⟨y.prog, a.1, a.1⟩)
    (Keyed.Proof.Ends.via (Keyed.Proof.Ends.via ?_ _) _) ?_
  · simp only [engine, hy, if_pos fit]
    exact Keyed.Proof.Ends.seq _ fun rid => ⟨_, rfl, by simp [realStage, put, View.now]⟩
  rintro ⟨_, s'⟩ ⟨⟨rid, m⟩, rfl, st⟩
  obtain ⟨a, e, ha⟩ := clock_reading hk fun u => ∃ v, u = .join rid i v
  simp only [hy, via_bind, e]
  exact ⟨_, rfl, (if_pos hv).trans (ha (.join rid i v) (Keyed.Proof.has_pair hv.2) ⟨v, rfl⟩), st⟩
end Fixed

/-- What is sure in the real world: nothing shows before the start, and after it time shows the stream from which the MAC was read. -/
def ClockReal (r : Clocks S) : Prop := r.1 = none ∧ ∃ a P t, r.2.1 = some a ∧ a.2 v = S.read P (.join a.1 i v) t ∧
  r.2.2 = some (S.shown P (.join a.1 i v) t)

theorem clockRun_real (hi : i ∉ G.corrupt) (hv : v ≠ i)
    (fits : ∀ a, ∃ y, X.parse (name a) = some y ∧ v ∈ y.prog.targets ∧ ∀ address t, y.Fits i (some a) priv address t)
    (T : Finset G.KeyName) {E : Clocks S → Prop} (hE : ∀ r, ClockReal i v r → E r) :
    keyed X I C F T (E <$> clockRun z name k i v priv u₀) True = 1 := by
  rw [keyed, ← mean_ind_true, mean_bind]
  refine (mean_congr _ fun κ _ => ?_).trans (mean_const _ _)
  rw [mean_bind]
  refine (mean_congr _ fun r₀ _ => ?_).trans (mean_const _ _)
  rw [mean_ind_true]
  generalize (fun l => if S.short.keyOf l ∈ T then r₀ l else F (κ (S.short.keyOf l)) l) = r
  have (c : Y.Raw) : Nonempty (Y.Ans c) := by cases c <;> infer_instance
  refine real_sure Y.law fun f => ?_
  let w (u : G.Use) : S.long.Raw u := S.lengthened (fun y => f (.inr (.page y.1 y.2))) (.inl u)
    (if S.short.keyOf (.inl u) ∈ hiddenKeys C then r (.inl u) else k.at F (.inl u))
  have str (u : G.Use) : ((stream S (fun z => call (R := Two Y.Ans S.short.Ans) (.inl z)) (fun _ l =>
      if S.short.keyOf l ∈ hiddenKeys C then call (R := Two Y.Ans S.short.Ans) (.inr l) else pure (k.at F l)) i (.inl u)).via
        (answering r)).via (fun z => (pure (f z) : Prog Empty (fun _ => Unit) _)) = pure (w u) := by
    simp only [stream, w]
    split_ifs <;> simp only [via_bind, via_call, via_via, answering, pure_bind] <;> exact clock_lengthen ..
  simp only [realFixed, exposed, clockRun, serve_seq, serve_call, serve_pure, opened, salted, via_bind, via_call, via_pure,
    answering, map_bind, map_pure, pure_bind, bind_map_left, hi, Option.isSome_some, not_false_eq_true, and_self, if_true,
    via_sample, bind_assoc]
  intro b
  obtain ⟨y, hy, ht, fit⟩ := fits (f (.inr (.salt b z)))
  simp only [Prog.bind_ret_left, Option.getD_some, Option.getD_none, Proof.clocked_via, str]
  refine Keyed.Proof.Ends.bind (P := (· = none)) (by exact rfl) fun c₀ e₀ => ?_
  rw [step, via_via, via_via]
  refine Keyed.Proof.Ends.bind (clock_start X hy (by simpa only [update_self] using fit _ _) ⟨ht, hv⟩ (w := fun u => S.read y.prog u (w u)) fun u => ?_) ?_
  · exact (via_via ..).symm.trans ((congrArg _ (via_map ..)).trans ((via_map ..).trans (congrArg (S.read y.prog u <$> ·) (str u))))
  rintro ⟨_, s⟩ ⟨a, rfl, e₁, e₂⟩
  have e₃ : realStage s i 1 = some ⟨y.prog, a.1, a.1⟩ := by simpa [Real.first] using e₂
  have due : Stage.Due ⟨y.prog, a.1, a.1⟩ i (.join a.1 i v) := ⟨Keyed.Proof.has_pair hv, rfl⟩
  simp only [e₃, Option.map_some, Option.getD_some, clocked, if_pos due]
  exact hE _ ⟨e₀, a, y.prog, _, rfl, e₁, rfl⟩

section Ideal
variable {X I C F} {M : G.Program → G.Matching} {τ : Y.Book} {g : S.long.Streams} (f : (z : G.Hash) → Hash.Ans G z)
  (s : (G.Desk × G.Sim) × Option S.short.Named) (T : Tab (Hashing.Other.Ans (Y := Y))) (φ : G.Func)

variable (X M) in
/-- The two sides of the functionality. -/
def clockSides : (c : G.Both) → G.Func → Prog G.Hash (Hash.Ans G) (Both.Ans G c × G.Func)
  | .inl c => user X c
  | .inr c => adversary M c

variable (X I C F M τ g) in
/-- A step of the ideal world under a fixed hash. -/
def clockStep (c : S.Act) := (((simulator X I C F M τ g c s).serve (keeps fun z : Y.Other => unif z.Ans) T).serve (clockSides X M) φ).via
  fun z => (pure (f z) : Prog Empty (fun _ => Unit) _)

theorem clockStep_fix : Common.Leaves (fun r => r.1.1.2.1.2.runs = s.1.2.runs ∧ r.2.known.isSome ∧ r.2.count = φ.count ∧ r.2.records = φ.records)
    (clockStep X I C F M τ g f s T φ (.fix k)) := ⟨rfl, rfl, rfl, rfl⟩

theorem clockStep_draw (hi : i ∉ G.corrupt) (hk : φ.known.isSome) : Common.Leaves (fun r => r.1.1.2.1.2 = s.1.2 ∧
    (∃ a, r.1.1.1 = some a ∧ r.2.salt i = some a) ∧ r.2.count i = φ.count i + 1 ∧ r.2.records = φ.records)
    (clockStep X I C F M τ g f s T φ (.draw i z)) := by
  simp only [clockStep, simulator, inward, intake, desk, front, serve_map, serve_call, via_map, via_call, keeps, clockSides, user, hi, hk,
    not_false_eq_true, and_self, if_true, Functor.map_map, via_sample]
  exact fun a => ⟨rfl, ⟨a, rfl, update_self ..⟩, update_self .., rfl⟩

theorem clockStep_clock (n u) : clockStep X I C F M τ g f s T φ (.clock i n u) = (fun a => (((a, s), T), φ)) <$>
    clocked S (simStage s.1.2 i n) i u (pure (s.2.elim (Classical.arbitrary _) fun k => given C F τ g k (.inl u))) := by
  obtain ⟨a, e⟩ := Proof.clocked_pure (S := S) (simStage s.1.2 i n) i u (s.2.elim (Classical.arbitrary _) fun k => given C F τ g k (.inl u))
  simp only [clockStep, simulator, e]
  rfl

theorem clockStep_start {x y} (hy : X.parse x = some y) (fit : ∀ address t, y.Fits i (φ.salt i) priv address t) (hr : ∀ n, φ.records n = none) :
    Common.Leaves (fun r => ∃ a, r.1.1.1 = some a ∧ simStage r.1.1.2.1.2 i (φ.count i) = some ⟨y.prog, a.1, a.1⟩)
      (clockStep X I C F M τ g f s T φ (.run (.start i x priv))) := by
  simp only [clockStep, simulator, inward, intake, desk, front, serve_map, serve_seq, serve_call, via_map, via_bind, via_call, keeps,
    clockSides, user, hy, fit, hr, if_true, Functor.map_map, bind_map_left, map_bind, pure_bind, via_pure, Option.getD_none, and_self,
    Setting.simulator, acts]
  exact fun u => ⟨_, rfl, by simp [simStage, put, View.now]⟩

variable (X I C F M τ g) in
/-- A whole run of the ideal world under a fixed hash. -/
def clockAll (A : S.Holder Prop) : Prog Empty (fun _ => Unit) Prop := realFixed f ((fun r => r.1.1.1) <$>
  ((A.serve (simulator X I C F M τ g) s).serve (keeps fun z : Y.Other => unif z.Ans) T).serve (clockSides X M) φ)

variable {f s T φ} in
theorem clockAll_call {c : S.Act} {A : c.Ans → S.Holder Prop} {P} (h : Common.Leaves P (clockStep X I C F M τ g f s T φ c))
    (hA : ∀ r, P r → Common.Leaves id (clockAll X I C F M τ g f r.1.1.2 r.1.2 r.2 (A r.1.1.1))) :
    Common.Leaves id (clockAll X I C F M τ g f s T φ (call (R := Act.Ans) c >>= A)) := by
  simp only [clockAll, realFixed, serve_seq, serve_call, map_bind, via_bind] at hA ⊢
  exact Keyed.Proof.Ends.bind h hA

theorem clockAll_first (A : S.Holder Prop) : realFixed f (Prod.fst <$> (simulated X I C F M τ g A).serve (clockSides X M) φ) =
    clockAll X I C F M τ g f ((⟨0, fun _ _ => none⟩, ⟨none, fun _ _ => .unused, fun _ => none, fun _ _ _ => none, fun _ _ => none,
      fun _ _ _ => (0, none)⟩), none) (fun _ => none) φ A := by
  simp only [simulated, aside, clockAll, serve_map, Functor.map_map]

theorem clock_func (p : Prog G.Both (Both.Ans G) Prop) : (func X M).law p = (unif (G.Dg → G.Stream)).bind fun t =>
    G.oracle.law (Prod.fst <$> p.serve (clockSides X M)
      ⟨t, none, fun _ _ => none, 0, fun _ => none, fun _ _ => .idle, fun _ _ => none, fun _ _ => none, fun _ => none,
        fun _ => none, fun _ _ => False, fun _ _ _ => none⟩) := by
  simp only [Env.law_serve]
  simp only [Env.law, Env.served, func, PMF.bind_bind, PMF.bind_map]
  rfl

variable {f s T φ} in
theorem clockAll_run (hi : i ∉ G.corrupt) (hv : v ≠ i)
    (fits : ∀ a, ∃ y, X.parse (name a) = some y ∧ v ∈ y.prog.targets ∧ ∀ address t, y.Fits i (some a) priv address t)
    {E : Clocks S → Prop} (hE : ∀ r : Clocks S, r.1 = none → r.2.1.isSome → r.2.2.isSome → E r)
    (h₁ : s.1.2.runs i 1 = .unused) (h₂ : φ.count i = 0) (h₃ : ∀ n, φ.records n = none) :
    Common.Leaves id (clockAll X I C F M τ g f s T φ (E <$> clockRun z name k i v priv u₀)) := by
  simp only [clockRun, map_bind, map_pure]
  refine clockAll_call (clockStep_fix k f ..) fun r₁ ⟨a₁, b₁, c₁, d₁⟩ => ?_
  refine clockAll_call (clockStep_draw z i f _ _ _ hi b₁) fun r₂ ⟨a₂, ⟨a, e₂, b₂⟩, c₂, d₂⟩ => ?_
  obtain ⟨y, hy, ht, fit⟩ := fits a
  have n₀ : simStage r₂.1.1.2.1.2 i 1 = none := by simp only [simStage, a₂, a₁, h₁]
  refine clockAll_call (P := (· = (((none, r₂.1.1.2), r₂.1.2), r₂.2))) (by rw [clockStep_clock, n₀]; rfl) ?_
  rintro _ rfl
  rw [e₂]
  refine clockAll_call (clockStep_start i priv f _ _ _ hy (b₂ ▸ fit) fun n => by rw [d₂, d₁, h₃]) fun r₃ ⟨o, e₃, a₃⟩ => ?_
  rw [c₂, c₁, h₂] at a₃
  have due : Stage.Due ⟨y.prog, o.1, o.1⟩ i (.join o.1 i v) := ⟨Keyed.Proof.has_pair hv, rfl⟩
  rw [e₃]
  refine clockAll_call (P := fun r => r.1.1.1.isSome) ?_ fun r h => hE _ rfl rfl h
  rw [clockStep_clock, show simStage r₃.1.1.2.1.2 i 1 = _ from a₃]
  simp only [Option.map_some, Option.getD_some, clocked, if_pos due]
  rfl

theorem clockAll_sure {A : S.Holder Prop} (h : ∀ τ g f (φ : G.Func), φ.count = 0 → (∀ n, φ.records n = none) → Common.Leaves id
    (clockAll X I C F M τ g f ((⟨0, fun _ _ => none⟩, ⟨none, fun _ _ => .unused, fun _ => none, fun _ _ _ => none, fun _ _ => none,
      fun _ _ _ => (0, none)⟩), none) (fun _ => none) φ A)) : ideal X I C F M A True = 1 := by
  rw [ideal, ← mean_ind_true, mean_bind]
  refine (mean_congr _ fun τ _ => ?_).trans (mean_const _ _)
  rw [mean_bind]
  refine (mean_congr _ fun g _ => ?_).trans (mean_const _ _)
  rw [clock_func, mean_bind]
  refine (mean_congr _ fun t _ => ?_).trans (mean_const _ _)
  rw [mean_ind_true]
  have (c : G.Hash) : Nonempty (Hash.Ans G c) := by cases c <;> infer_instance
  refine real_sure (Hash.law G) fun f => ?_
  rw [clockAll_first]
  exact h _ _ _ _ rfl fun _ => rfl
end Ideal

/-- What is sure in the ideal world: nothing shows before the start, and something shows after it. -/
theorem clockRun_ideal (M : G.Program → G.Matching) (hi : i ∉ G.corrupt) (hv : v ≠ i)
    (fits : ∀ a, ∃ y, X.parse (name a) = some y ∧ v ∈ y.prog.targets ∧ ∀ address t, y.Fits i (some a) priv address t)
    {E : Clocks S → Prop} (hE : ∀ r : Clocks S, r.1 = none → r.2.1.isSome → r.2.2.isSome → E r) :
    ideal X I C F M (E <$> clockRun z name k i v priv u₀) True = 1 := by
  exact clockAll_sure fun τ g f φ a b => clockAll_run z name k i v priv u₀ hi hv fits hE rfl (congrFun a i) b

/-- In the ideal world a MAC toward an honest target is uniform, and time shows a stream apart from it. So time matches `e` of the MAC with a chance
of at most `ε`, if `e` takes each value with at most this chance. -/
theorem clockRun_rare (M : G.Program → G.Matching) (hv : v ≠ i) (hon : v ∉ G.corrupt)
    (fits : ∀ a, ∃ y, X.parse (name a) = some y ∧ v ∈ y.prog.targets) {e : G.Mac → S.Shown} {ε : ℝ≥0∞}
    (he : ∀ b, mean (unif G.Mac) (fun a => ind (b = e a)) ≤ ε) :
    ideal X I C F M ((fun r => ∃ a, r.2.1 = some a ∧ r.2.2 = some (e (a.2 v))) <$> clockRun z name k i v priv u₀) True ≤ ε := by
  rw [ideal, ← mean_ind_true, mean_bind]
  refine mean_le _ fun τ _ => ?_
  rw [mean_bind]
  refine mean_le _ fun g _ => ?_
  rw [Env.mean_law]
  refine mean_le _ fun u _ => ?_
  rw [simulated, aside, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_map, mean_lawWith_serve]
  simp only [clockRun, map_bind, map_pure, mean_lawWith_call_seq, mean_lawWith_pure]
  refine mean_le _ fun _ _ => mean_le _ fun s _ => mean_le _ fun w _ => ?_
  obtain ⟨y, hy, ht⟩ := fits (s.1.getD (Classical.arbitrary _))
  generalize name (s.1.getD (Classical.arbitrary _)) = x at hy
  obtain ⟨c₀, ⟨⟨d, m⟩, o⟩, T, φ⟩ := w
  simp only [under, simulator, inward, intake, desk, front, serve_map, serve_call, via_map, via_bind, via_call, mean_map,
    mean_lawWith_map, keeps, mean_lawWith_call_seq]
  refine mean_le _ fun r _ => ?_
  rcases r with ⟨_ | ⟨rid, n⟩, ψ⟩
  · exact (mean_pure ..).trans_le ((mean_le _ fun _ _ => (ind_neg fun ⟨_, h, _⟩ => nomatch h).le).trans zero_le)
  obtain ⟨b, hb⟩ := Proof.clocked_pure (S := S)
    (simStage { m with runs := put m.runs i n (.joining ⟨y, ⟨rid, []⟩, 0, fun _ => none⟩) } i 1) i (.join rid i v)
    (o.elim (Classical.arbitrary _) fun k => given C F τ g k (.inl (.join rid i v)))
  simp only [acts, Setting.simulator, hy, via_bind, via_sample, via_pure, map_bind, map_pure, mean_lawWith_sample_seq,
    mean_lawWith_pure]
  refine le_trans (mean_mono _ (g' := fun a => ind (b = some (e (a v)))) fun a _ => ?_) ?_
  · refine (congrArg (fun p => mean (lawWith _ p _) _) (hb _ _)).trans_le ((mean_pure ..).trans_le (ind_mono fun ⟨_, h, h'⟩ => ?_))
    obtain rfl := Option.some.inj h
    simpa only [ht, hv, hon, ne_eq, not_false_eq_true, and_self, if_true, if_false] using h'
  · rw [Proof.Strings.mean_unif_at (A := fun _ : G.H => G.Mac) v fun a => ind (b = some (e a))]
    cases b with
    | none => exact (mean_le _ fun a _ => (ind_neg nofun).le).trans zero_le
    | some b => simpa only [Option.some.injEq] using he b

end SeedEngine.Specified.Witness
