import SeedEngine.Specified.Witness.JoinSetting
import SeedEngine.Specified.Witness.JoinVariants
/-! # Controls on set-up and engine: sets with hidden seeds, and salts before an admission -/
noncomputable section
namespace SeedEngine.Specified.Witness.Joining
open Finset Classical Common Streaming
open Function hiding eval
open SeedEngine.Setting (Has hiddenKeys asks front collect)
open Setup.Setting (Serves Gate Look Draw idealWith hiddenSets honestPairs)
open Setup.Proof Setup.Proof.Stored
open Setup.Proof.Feed (ByName readM value bothNamed mix beside Reader mem_leaves unif_tables mem_members hidden_iff)
open Setup.Witness.Serving (Direct direct)
open Proof.Join
open Keyed (answering)
open Keyed.Proof (Ends.bind Ends.seq Ends.via Ends.map Ends.map')
open GyreHelped.Links (Key)
open scoped ENNReal

section General
variable {E : Setting} [E.Chosen] {Y : Hashing E} {S : Streaming Y} {P : Setup.Setting} (T : Serves E S.short P) (X : E.Profile) (I : Intake E)
  {B Q σ : Type} {RB : B → Type} {R : Q → Type} (opens : B → Option (P.Id × P.H × P.Terms)) (Z : P.Simulator B RB)

omit [E.Chosen] in
theorem answering_eq (w : (y : E.H × S.short.Label) → S.short.Ans y.2) : answering w = route call fun j l => pure (w (j, l)) :=
  funext fun c => by rcases c with _ | _ <;> rfl

/-! ## A stream that is foretold -/

/-- Party `i` reads a stream. The event is that its plain part is `c`. -/
def foretell (i : E.H) (a : E.KeyName) (x : S.Other) (c : S.Plain (.inr x)) : Joint S P B RB Prop :=
  .ask (.inr (.stream i a x)) fun v : Option (S.long.Out x) => .ret (∃ w ∈ v, w.2 = c)

variable {i : E.H} {a : E.KeyName} {x : S.Other} {c : S.Plain (.inr x)} {t : Gate E P} {m : P.Id}

theorem gate_stream (e : t.runs i = some m) (has : Has i a) :
    gate (RB := RB) T (.inr (.stream i a x)) t = .ask (.inr (.stream i m a x)) fun r => .ret (some r, t) := by
  simp only [gate, e]
  exact if_pos has

theorem value_apart {b : Sym2 E.H} (h : i ∉ b) {F u} {s : P.Func} {τ n v} (ke : s.kept m = some (⟨T.same i, τ, n⟩, v)) :
    value T F (seen u s) i m (.inr (.inr (.inl b), x)) = Classical.arbitrary _ := by
  simp only [value, Setting.Keying.keyOf, seen, ke, Option.bind_some, Setup.Setting.peer, dif_neg h, notMem_erase, if_false, Option.map_none,
    Option.getD_none]

/-- **No test of the key.** The code lets a party read under a key that it does not have. -/
def unowned : Code S P B RB
  | .inr (.stream i a x), t => (t.runs i).elim (pure (none, t)) fun m => .ask (.inr (.stream i m a x)) fun r => .ret (some r, t)
  | c, t => gate T c t

variable {V : Code S P B RB} (e : V (.inr (.stream i a x)) t = .ask (.inr (.stream i m a x)) fun r => .ret (some r, t))
include e in
omit [E.Chosen] in
theorem foretell_run {h} (y : σ) : mean (lawWith (under h V) (foretell i a x c) (t, y)) (fun r => ind r.1) =
    mean (h (.inr (.stream i m a x)) y) fun r => ind ((r.1 : S.long.Out x).2 = c) := by
  simp only [foretell, lawWith, under, e, mean_bind, mean_map, mean_pure, Option.mem_def, Option.some.injEq, exists_eq_left']

include e in
theorem foretell_left (rd : Reader E S.short P) (u : Draws P) (y : Below Y Z) :
    mean (lawWith (under (midL X I opens Z rd u) V) (foretell i a x c) (t, y)) (fun r => ind r.1) =
      ind ((rd y.2.2.2 i m (.inr (a, x))).2 = c) := by
  rw [foretell_run e, midL_down, mean_map]
  refine (mean_congr _ fun r hr => ?_).trans (mean_const ..)
  have := beside_leaves (Z := fun r : S.long.Out x × E.Real => r.1.2 = (rd y.2.2.2 i m (.inr (a, x))).2) ?_ _ r hr
  · exact congrArg (fun v => ind (v = c)) this
  · rw [code, via_map, answering_eq, stream_via]
    exact Ends.map' (P := fun v : S.long.Out x => v.2 = (rd y.2.2.2 i m (.inr (a, x))).2)
      (Ends.via (c := S.lengthen (.inr (a, x)) (rd y.2.2.2 i m (.inr (a, x)))) (Ends.map _ fun _ => rfl) _) fun _ => id

include e in
theorem foretell_ideal {C : Finset E.Sets} (hid : a ∈ hiddenKeys C) (F F₀ M τ g u s y) :
    mean (lawWith (under (midH T F opens Z (hostI X I C F₀ M τ g) u) V) (foretell i a x c) (t, s, y)) (fun r => ind r.1) =
      ind ((g (.inr (a, x))).2 = c) := by
  rw [foretell_run e, midH_act T _ _ _ _ u (a := .read a x) id rfl, mean_map]
  exact (mean_map ..).trans ((mean_pure ..).trans (congrArg (fun v : S.long.Out x => ind (v.2 = c)) (if_pos hid)))

/-! ## A salt before the admission -/

/-- **No test at a salt.** The code lets a party draw a salt before it has admitted its run. -/
def early : Code S P B RB
  | .inr (.draw i z), t => .ask (.inr (.draw i (z (t.name.getD (Classical.arbitrary _))))) fun a => .ret (a, t)
  | c, t => gate T c t

omit [E.Chosen] in
theorem reading_via {k : (c : E.Ask) → Prog Q R (Setting.Ask.Ans E c)} {j p} {w : E.Answers} (hk : ∀ u, k (.inr (j, p, u)) = pure (w u))
    (o : E.Use → Prop) : ∃ a : E.Answers, (Setting.reading j p o).via k = pure a.table ∧ ∀ u, Has j u.key → o u → a u = w u := by
  have all (l : List E.Use) : ∃ a : E.Answers, (collect j p l).via k = pure a ∧ ∀ u ∈ l, a u = w u := by
    induction l with
    | nil => exact ⟨_, rfl, nofun⟩
    | cons u l ih =>
      obtain ⟨a, e, ha⟩ := ih
      refine ⟨update a u (w u), by simp only [collect, via_bind, via_call, hk, pure_bind, via_map, e, map_pure], fun v hv => ?_⟩
      by_cases c : v = u
      · rw [c, update_self]
      · rw [update_of_ne c, ha v ((List.mem_cons.1 hv).resolve_left c)]
  obtain ⟨a, e, ha⟩ := all (univ.filter fun u => Has j u.key ∧ o u).toList
  exact ⟨a, by rw [Setting.reading, via_map, e, map_pure], fun u h₁ h₂ => ha u (by simp [h₁, h₂])⟩

variable {X} {v : E.H} {priv : E.Priv}
/-- A start that fits sends the MACs that the party reads. -/
theorem start_reads {k : (c : E.Ask) → Prog Q R (Setting.Ask.Ans E c)} {x y} {s : E.Real} {w : E.Answers}
    (hy : X.parse x = some y) (fit : y.Fits i (s.salt i) priv (fun g k o => (s.memory i g k o).bind (·.address)) (s.stood i))
    (hv : v ∈ y.prog.targets ∧ v ≠ i) (hk : ∀ u, k (.inr (i, y.prog, u)) = pure (w u)) :
    Common.Leaves (fun r => ∃ a ∈ r.1, a.2 v = w (.join a.1 i v)) ((asks X (.start i x priv) s).via k) := by
  simp only [asks, via_bind]
  refine Ends.bind (P := fun o => o.1.isSome) (Ends.via (Ends.via ?_ _) _) ?_
  · simp only [Setting.engine, hy, if_pos fit]
    exact Ends.seq _ fun _ => rfl
  rintro ⟨_ | ⟨rid, m⟩, s'⟩ ⟨⟩
  obtain ⟨a, e, ha⟩ := reading_via hk fun u => ∃ v, u = .join rid i v
  simp only [hy, via_bind, e]
  exact ⟨_, rfl, (if_pos hv).trans (ha (.join rid i v) (Keyed.Proof.has_pair hv.2) ⟨v, rfl⟩)⟩

/-- In the ideal world a MAC toward an honest target is uniform. -/
theorem start_rare {M} (h : (c : E.Both) → σ → PMF (Setting.Both.Ans E c × σ)) {x y}
    (hy : X.parse x = some y) (hv : v ∈ y.prog.targets ∧ v ≠ i) (hon : v ∉ E.corrupt) (c : E.Dg → E.Mac) (s t) :
    mean (lawWith h (front X M (.start i x priv) s) t) (fun r => ind (∃ a ∈ r.1.1, a.2 v = c a.1)) ≤ (Fintype.card E.Mac : ℝ≥0∞)⁻¹ := by
  rw [front, mean_lawWith_call_seq]
  refine mean_le _ fun r _ => ?_
  rcases r with ⟨_ | ⟨rid, n⟩, t⟩
  · exact (mean_pure ..).trans_le ((ind_neg fun ⟨_, e, _⟩ => nomatch e).trans_le zero_le)
  · show mean (lawWith h ((fun o => (some (rid, o.1), o.2)) <$> Setting.acts (Setting.simulator X M (.started i n x rid) s)) t) _ ≤ _
    rw [mean_lawWith_map]
    simp only [Setting.acts, Setting.simulator, hy, via_bind, via_sample, via_pure, mean_lawWith_sample_seq, mean_lawWith_pure,
      Option.mem_def, Option.some.injEq, exists_eq_left', if_pos hv, if_neg hon]
    rw [unif_tables (V := fun _ : E.H => E.Mac)]
    exact (point_le (V := fun _ : E.H => E.Mac) v id (PMF.map_id _) _).le

/-- Party `i` draws a salt and starts on the input `name` of this salt. The event is that its MAC toward `v` is `c` of the name. -/
def startEarly (i v : E.H) (z : Y.Beside) (name : Option E.Dg → E.Name) (priv : E.Priv) (c : E.Dg → E.Mac) : Joint S P B RB Prop :=
  .ask (.inr (.draw i fun _ => z)) fun a : Option E.Dg => .ask (.inr (.run (.start i (name a) priv)))
    fun r : Option (E.Dg × (E.H → E.Mac)) => .ret (∃ b ∈ r, b.2 v = c b.1)

variable {z : Y.Beside} {name : Option E.Dg → E.Name} {c : E.Dg → E.Mac}
theorem early_run {h} (y : σ) : mean (lawWith (under h (early (RB := RB) T)) (startEarly i v z name priv c) (t, y)) (fun r => ind r.1) =
    mean (h (.inr (.draw i z)) y) fun a => mean (h (.inr (.run (.start i (name a.1) priv) t.runs)) a.2) fun r =>
      ind (∃ b ∈ (r.1 : Option (E.Dg × (E.H → E.Mac))), b.2 v = c b.1) := by
  have e (x) : early (RB := RB) T (.inr (.run (.start i x priv))) t = .ask (.inr (.run (.start i x priv) t.runs)) fun r => .ret (r, t) := rfl
  have e' : early (RB := RB) T (.inr (.draw i fun _ => z)) t = .ask (.inr (.draw i z)) fun r => .ret (r, t) := rfl
  simp only [startEarly, lawWith, under, e, e', mean_bind, mean_map, mean_pure]

theorem early_left {p : E.Program} {w : E.Answers} (e : t.runs i = none) (hi : i ∉ E.corrupt) (hv : v ∈ p.targets ∧ v ≠ i)
    (fit : ∀ d, ∃ y, X.parse (name (some d)) = some y ∧ y.prog = p ∧ ∀ f s, y.Fits i (some d) priv f s)
    (plain : ∀ u (hash : (z : Y.Raw) → Y.Code (Y.Ans z)),
      S.read p u <$> (S.lengthen (.inl u) (Classical.arbitrary _)).via hash = pure (w u))
    (rd : Reader E S.short P) (u : Draws P) (y : Below Y Z) (known : y.1.known.isSome) :
    mean (lawWith (under (midL X I opens Z rd u) (early T)) (startEarly i v z name priv fun n => w (.join n i v)) (t, y))
      (fun r => ind r.1) = 1 := by
  rw [early_run]
  refine (mean_congr _ fun a ha => (mean_congr _ fun r hr => ind_pos ?_).trans (mean_const _ 1)).trans (mean_const _ 1)
  rw [midL_down, PMF.mem_support_map_iff] at ha hr
  obtain ⟨a, ha, rfl⟩ := ha
  obtain ⟨r, hr, rfl⟩ := hr
  obtain ⟨d, e₁, e₂⟩ : ∃ d, a.1.1 = some d ∧ a.1.2.salt i = some d := by
    refine mem_leaves (P := fun r : Option E.Dg × E.Real => ∃ d, r.1 = some d ∧ r.2.salt i = some d) ?_ a ha
    rw [code, salted, if_pos ⟨hi, known⟩]
    exact fun _ d => ⟨d, rfl, update_self ..⟩
  refine beside_leaves (Z := fun r : Option (E.Dg × (E.H → E.Mac)) × E.Real => ∃ b ∈ r.1, b.2 v = w (.join b.1 i v)) ?_ _ r hr
  obtain ⟨q, hq, rfl, f⟩ := fit d
  rw [code_run X I (by rintro (⟨_, ⟨⟩⟩ | ⟨_, ⟨⟩⟩)), answering_eq, step_via]
  refine start_reads (by rw [e₁]; exact hq) (by rw [e₂]; exact f ..) hv fun u => Eq.trans ?_ (plain u call)
  simp only [stream, readL, whose, e, Option.elim, pure_bind]
  rfl

theorem early_ideal {C : Finset E.Sets} (hv : ∀ a, ∃ y, X.parse (name a) = some y ∧ v ∈ y.prog.targets ∧ v ≠ i) (hon : v ∉ E.corrupt)
    (F F₀ M τ g u s y) :
    mean (lawWith (under (midH T F opens Z (hostI X I C F₀ M τ g) u) (early T)) (startEarly i v z name priv c) (t, s, y))
      (fun r => ind r.1) ≤ (Fintype.card E.Mac : ℝ≥0∞)⁻¹ := by
  rw [early_run]
  refine mean_le _ fun ⟨a, s, y⟩ _ => ?_
  obtain ⟨q, hq, hv⟩ := hv a
  rw [midH_act T _ _ _ _ u (a := .run (.start i (name a) priv)) id rfl, mean_map, hostI, under, mean_map]
  simp only [simulator, inward, intake, Setting.desk, mean_lawWith_map, lawWith_via, serve_map, serve_call]
  exact start_rare _ hq hv hon _ _ _

/-- Party `v` and then party `i` are asked for a salt. The event is that the first request is refused and the second gives a salt. -/
def bothDraw (i v : E.H) (z : Y.Beside) : Joint S P B RB Prop :=
  .ask (.inr (.draw v fun _ => z)) fun a : Option E.Dg => .ask (.inr (.draw i fun _ => z)) fun b : Option E.Dg => .ret (a = none ∧ b.isSome)

theorem both_left (e : t.runs i = some m) (e' : t.runs v = none) (hi : i ∉ E.corrupt) (rd : Reader E S.short P) (u : Draws P) (y : Below Y Z)
    (known : y.1.known.isSome) :
    mean (lawWith (under (midL X I opens Z rd u) (gate T)) (bothDraw i v z) (t, y)) (fun r => ind r.1) = 1 := by
  have a : gate (RB := RB) T (.inr (.draw v fun _ => z)) t = .ret (none, t) := if_neg (by simp [e'])
  have b : gate (RB := RB) T (.inr (.draw i fun _ => z)) t = .ask (.inr (.draw i z)) fun r => .ret (r, t) := if_pos (by simp [e])
  simp only [bothDraw, lawWith, under, a, b, mean_bind, mean_map, mean_pure, midL_down, true_and]
  refine (mean_congr _ fun r hr => ind_pos ?_).trans (mean_const _ 1)
  refine mem_leaves (P := fun r : Option E.Dg × E.Real => r.1.isSome) ?_ r hr
  rw [code, salted, if_pos ⟨hi, known⟩]
  exact fun _ _ => rfl
end General

/-! ## On four holders -/

/-- Parties take strings as they come. -/
def I : Intake G := ⟨fun _ _ _ _ => [], fun _ _ _ _ e => e⟩
/-- Environments that call the ideal step themselves. -/
abbrev Player := Joint S P (Direct P) fun _ => Unit
/-- The simulator that hands these calls on. -/
abbrev hands := Setup.Witness.Serving.passes P
/-- The state of the ideal step after the messages. -/
abbrev told : P.Func := (enter 0 0 fun _ _ y => Classical.choice (P.out' y)).foldl (fun s c => Promise.next (direct c) s) (empty P)
theorem kept_told : told.kept (1 : Fin 4) = some (⟨(1 : Fin 4), (), 0⟩, 0, fun _ _ y => Classical.choice (P.out' y)) := entered ..
/-- The honest holders join the name zero, and holder 1 stores and admits its run. The adversary names zero for each key. -/
def afterAdmission {α : Type} (k : Player α) : Player α :=
  admitting (enter 0 0 fun _ _ y => Classical.choice (P.out' y)) (1 : Fin 4) (1 : Fin 4) k

theorem fails_of {V fit} {C : Finset G.Sets} (hC : G.plus ∈ C) (f : fit G C) (F : P.Dg → S.short.Fn) {k : Player Prop}
    (hk : Counted k ⟨0, 1, 1, 0, 1⟩ 0 1)
    (real : mean ((idealWith Sum.getLeft? hands).law (aboveOf T X I F (gatedWith (V T) (afterAdmission k)))) ind = 1)
    (ideal : ∀ F₀ : S.short.Fn, mean (Specified.ideal X I C F₀ M (beneathOf T F Sum.getLeft? hands (gatedWith (V T) (afterAdmission k))))
      ind ≤ ((2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹)
    (terms : |termsOf T X I F Sum.getLeft? hands C (gatedWith (V T) (afterAdmission k))| ≤ 0) : ¬ OnStepWith V fit := fun h => by
  have a := (abs_le.1 (h G Y S P T X M C z (premises hC) f I F _ _ Sum.getLeft? hands (afterAdmission k) _ 0 1 (counted_admitting hk))).2
  have b (F₀ : S.short.Fn) : (Specified.ideal X I C F₀ M (beneathOf T F Sum.getLeft? hands (gatedWith (V T) (afterAdmission k))) True).toReal ≤
      (2 ^ 256)⁻¹ := by
    have := ENNReal.toReal_mono (by simp) (ideal F₀)
    rwa [mean_ind_true, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat] at this
  have c := (sub_le_sub_left (b _) _).trans a
  rw [Env.Pr, ← mean_ind_true, real, ENNReal.toReal_one] at c
  have d := price_lt
  have e : (1 : ℝ) / 2 ^ 120 + 1 / 2 ^ 128 + (2 ^ 256)⁻¹ < 1 := by norm_num
  linarith

/-- A function whose answers under labels of other steps show the key. -/
def showsKey : P.Dg → S.short.Fn := fun _ κ l =>
  match l with
  | .inl _ => Classical.arbitrary _
  | .inr _ => (Fin.elim0, κ)
/-- A set without the corrupt holder. -/
def apart : G.Sets := ⟨{2}, rfl⟩
theorem has_apart {j : Fin 4} (h : j ≠ 2) : Has (G := G) j (.inl apart) := notMem_singleton.2 h
theorem once_self : (once (E := G) (P := P) (1 : Fin 4) (1 : Fin 4) 0).runs (1 : Fin 4) = some (1 : Fin 4) := by simp [Feed.admitted]

/-- Holder 1 reads a stream of the seed of this set. The event is that the stream is zero. -/
def readsZero : Player Prop := foretell (1 : Fin 4) (.inl apart) () (0 : Key)

theorem zero_left (rd : Reader G S.short P) (u : Draws P) :
    mean (lawWith (midL X I Sum.getLeft? hands rd u) (gatedWith (gate T) (afterAdmission readsZero)) (start Y hands ()).2)
      (fun r => ind r.1) = ind ((rd told (1 : Fin 4) (1 : Fin 4) (.inr (.inl apart, ()))).2 = (0 : Key)) :=
  (admitting_left X I ind (fun _ _ => rfl) (fun _ _ _ => rfl) rd u kept_told trivial _).trans
    (foretell_left X I _ _ (gate_stream T once_self (has_apart (by decide))) ..)

/-- **Control: each set with a hidden seed must hold all corrupt holders.** The claim fails without this premise. The adversary of the set-up
names the seed of a set that lacks the corrupt holder, so it foretells a stream that is uniform in the ideal world. -/
theorem needs_within : ¬ OnStepWith (fun T => gate T) fun _ _ => True := by
  have hid : (.inl apart : G.KeyName) ∈ hiddenKeys {G.plus, apart} := by simp [hiddenKeys]
  have set : (.inl apart : G.KeyName) ∈ hiddenSets {G.plus, apart} := mem_sdiff.2 ⟨hid, by simp [honestPairs]⟩
  refine fails_of (C := {G.plus, apart}) (mem_insert_self ..) trivial showsKey (k := readsZero)
    ⟨⟨⟨Nat.zero_le _, fun _ => trivial⟩, ⟨Nat.zero_le _, fun _ => trivial⟩, ⟨Nat.zero_le _, fun _ => trivial⟩,
      ⟨Nat.zero_le _, fun _ => trivial⟩, fun _ => Nat.zero_le _⟩, ⟨Nat.zero_le _, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩ ?_ (fun F₀ => ?_) ?_
  · rw [mean_aboveOf]
    refine (mean_pure ..).trans ((mean_congr _ fun u _ => (zero_left _ u).trans (ind_pos ?_)).trans (mean_const _ 1))
    have a : T.same (1 : Fin 4) ∈ P.members () (T.set (.inl apart)) := (mem_members T trivial _ _).2 (has_apart (by decide))
    have b : ¬ Setup.Setting.Hidden () (T.set (.inl apart)) := fun c =>
      (hidden_iff T trivial _).1 c (0 : Fin 4) (has_apart (by decide)) (mem_singleton_self _)
    simp only [value, Setting.Keying.keyOf, seen, kept_told, Option.map_some, Option.elim]
    exact congrArg (fun o : Option Key => o.getD 0) ((if_pos a).trans (congrArg some (if_neg b)))
  · refine (ideal_le T X I _ _ _ _ ind _ F₀ M (fun g => ind ((g (.inr (.inl apart, ()))).2 = (0 : Key))) fun τ g u s _ y => ?_).trans_eq ?_
    · exact admitting_ideal (T := T) _ ind _ (fun _ _ => rfl) (fun _ _ _ => rfl) u kept_told trivial _
        (fun s y => (foretell_ideal T X I _ _ (gate_stream T once_self (has_apart (by decide))) hid ..).le) y
    · rw [← card_key]
      exact streams_point (K := S.long) (.inr (.inl apart, ())) Prod.snd (read_even _ _ (Equiv.prodPUnit Key).symm) (0 : Key)
  · refine (terms_le T X I _ _ _ _ _ (lo := (Fintype.card Key : ℝ≥0∞)⁻¹) (hi := (Fintype.card Key : ℝ≥0∞)⁻¹) (by simp) fun D hD => ?_).trans_eq
      (sub_self _)
    have run (w : ByName S.short P) : mean (Y.oracle.law ((revealedOf T X I showsKey Sum.getLeft? hands {G.plus, apart}
        (gatedWith (gate T) (afterAdmission readsZero))).via (answering w))) ind =
        ind ((w ((told.name (1 : Fin 4)).getD (Classical.arbitrary _), .inr (.inl apart, ()))).2 = (0 : Key)) := by
      rw [mean_revealedOf]
      refine (mean_pure ..).trans ((mean_congr _ fun u _ => (zero_left _ u).trans ?_).trans (mean_const ..))
      exact congrArg (fun v : S.short.Out () => ind (v.2 = (0 : Key))) (if_pos set)
    rw [Set.Icc_self, Set.mem_singleton_iff]
    refine (mean_congr _ fun a _ => run _).trans ?_
    rcases hD with rfl | rfl
    · refine (mean_congr _ fun a _ => ?_).trans (key_point (K := S.short) (.inl apart) (0 : Key))
      exact congrArg (fun v : S.short.Out () => ind (v.2 = (0 : Key))) (if_neg (notMem_empty _))
    · refine (mean_congr _ fun a _ => ?_).trans (named_point (K := S.short)
        ((told.name (1 : Fin 4)).getD (Classical.arbitrary _), .inr (.inl apart, ())) Prod.snd
        (read_even _ _ (Equiv.prodPUnit Key).symm) (0 : Key))
      exact congrArg (fun v : S.short.Out () => ind (v.2 = (0 : Key))) (if_pos set)

/-- The key of holders 2 and 3. -/
def others : G.KeyName := .inr (.inl s((2 : Fin 4), (3 : Fin 4)))
/-- The value that a party reads where its run holds no answer. -/
def filler : Key := (@Classical.arbitrary _ (S.short.some (.inr (others, ())))).2
/-- Holder 1 reads under this key. The event is that it gets this value. -/
def readsOthers : Player Prop := foretell (1 : Fin 4) others () filler

theorem unowned_once : unowned (RB := fun _ : Direct P => Unit) T (.inr (.stream (1 : Fin 4) others ())) (once (1 : Fin 4) (1 : Fin 4) 0) =
    .ask (.inr (.stream (1 : Fin 4) (1 : Fin 4) others ())) fun r => .ret (some r, once (1 : Fin 4) (1 : Fin 4) 0) := by
  simp only [unowned, once_self, Option.elim]

theorem others_left (rd : Reader G S.short P) (u : Draws P)
    (e : rd told (1 : Fin 4) (1 : Fin 4) (.inr (others, ())) = value T showsKey (seen u told) (1 : Fin 4) (1 : Fin 4) (.inr (others, ()))) :
    mean (lawWith (midL X I Sum.getLeft? hands rd u) (gatedWith (unowned T) (afterAdmission readsOthers)) (start Y hands ()).2)
      (fun r => ind r.1) = 1 := by
  refine (admitting_left X I ind (V := unowned T) (fun _ _ => rfl) (fun _ _ _ => rfl) rd u kept_told trivial _).trans
    ((foretell_left X I _ _ unowned_once ..).trans (ind_pos ((congrArg Prod.snd e).trans ?_)))
  exact congrArg Prod.snd (value_apart T (by decide) kept_told)

/-- **Control: a party must read only under keys that it has.** The claim fails for the code with no such test. A party finds no answer
under the key of two other holders, and the stream is uniform in the ideal world. -/
theorem needs_own_key : ¬ OnStepWith (fun T => unowned T) Within := by
  have hid : others ∈ hiddenKeys {G.plus} := Keyed.Witness.mem_hidden_pair.2
    ⟨fun j h => by rcases Sym2.mem_iff.1 h with rfl | rfl <;> decide, by rw [Sym2.mk_isDiag_iff]; decide⟩
  have set : others ∉ hiddenSets {G.plus} := fun h => (mem_sdiff.1 h).2 (Feed.pair_hidden.2 hid)
  refine fails_of (C := {G.plus}) (mem_singleton_self _) (fun U hU => mem_singleton.1 hU ▸ Subset.rfl) showsKey (k := readsOthers)
    ⟨⟨⟨Nat.zero_le _, fun _ => trivial⟩, ⟨Nat.zero_le _, fun _ => trivial⟩, ⟨Nat.zero_le _, fun _ => trivial⟩,
      ⟨Nat.zero_le _, fun _ => trivial⟩, fun _ => Nat.zero_le _⟩, ⟨Nat.zero_le _, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩ ?_ (fun F₀ => ?_) ?_
  · rw [mean_aboveOf]
    exact (mean_pure ..).trans ((mean_congr _ fun u _ => others_left _ u rfl).trans (mean_const _ 1))
  · refine (ideal_le T X I _ _ _ _ ind _ F₀ M (fun g => ind ((g (.inr (others, ()))).2 = filler)) fun τ g u s _ y => ?_).trans_eq ?_
    · exact admitting_ideal (T := T) _ ind _ (V := unowned T) (fun _ _ => rfl) (fun _ _ _ => rfl) u kept_told trivial _
        (fun s y => (foretell_ideal T X I _ _ unowned_once hid ..).le) y
    · rw [← card_key]
      exact streams_point (K := S.long) (.inr (others, ())) Prod.snd (read_even _ _ (Equiv.prodPUnit Key).symm) filler
  · refine (terms_le T X I _ _ _ _ _ (lo := 1) (hi := 1) (by simp) fun D _ => ?_).trans_eq (sub_self _)
    rw [Set.Icc_self, Set.mem_singleton_iff]
    refine (mean_congr _ fun a _ => ?_).trans (mean_const _ 1)
    rw [mean_revealedOf]
    exact (mean_pure ..).trans ((mean_congr _ fun u _ => others_left _ u (if_neg set)).trans (mean_const _ 1))

/-- The values that a party with no run reads. -/
def unread : G.Answers := fun u => (@Classical.arbitrary _ (S.short.some (.inl u))).2
/-- Holder 2 draws a salt and starts a batch. The event is that its MAC toward holder 3 is such a value. -/
def startsAlone : Player Prop :=
  startEarly (2 : Fin 4) (3 : Fin 4) () (fun a _ => a.getD 0) () fun n => unread (.join n (2 : Fin 4) (3 : Fin 4))

theorem alone_left (rd : Reader G S.short P) (u : Draws P) :
    mean (lawWith (midL X I Sum.getLeft? hands rd u) (gatedWith (early T) (afterAdmission startsAlone)) (start Y hands ()).2)
      (fun r => ind r.1) = 1 :=
  (admitting_left X I ind (V := early T) (fun _ _ => rfl) (fun _ _ _ => rfl) rd u kept_told trivial _).trans
    (early_left T I _ _ (p := program) (by simp [Feed.admitted]) (by decide) ⟨mem_univ _, by decide⟩
      (fun _ => ⟨_, rfl, rfl, fun _ _ => ⟨mem_univ _, rfl, trivial, fun _ l => l.elim, fun _ c => c.elim, fun _ c => c.elim⟩⟩)
      (fun _ _ => rfl) rd u _ rfl)

/-- **Control: a party must admit its run before it draws a salt.** The claim fails for the code with no such test. A party with no run sends
a MAC that the environment foretells, and this MAC is uniform in the ideal world. -/
theorem needs_admission : ¬ OnStepWith (fun T => early T) Within := by
  refine fails_of (C := {G.plus}) (mem_singleton_self _) (fun U hU => mem_singleton.1 hU ▸ Subset.rfl) showsKey (k := startsAlone)
    ⟨⟨⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩, ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
      ⟨le_rfl, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩, ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩, fun _ r => ?_⟩,
      ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩, Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩ ?_ (fun F₀ => ?_) ?_
  · cases r
    exacts [Nat.zero_le _, le_rfl]
  · rw [mean_aboveOf]
    exact (mean_pure ..).trans ((mean_congr _ fun u _ => alone_left _ u).trans (mean_const _ 1))
  · refine (ideal_le T X I _ _ _ _ ind _ F₀ M (fun _ => (Fintype.card G.Mac : ℝ≥0∞)⁻¹) fun τ g u s _ y => ?_).trans_eq
      ((mean_const ..).trans (by rw [close.2.1.mac]))
    exact admitting_ideal (T := T) _ ind _ (V := early T) (fun _ _ => rfl) (fun _ _ _ => rfl) u kept_told trivial _
      (fun s y => early_ideal T I _ _ (fun _ => ⟨_, rfl, mem_univ _, by decide⟩) (by decide) ..) y
  · refine (terms_le T X I _ _ _ _ _ (lo := 1) (hi := 1) (by simp) fun D _ => ?_).trans_eq (sub_self _)
    rw [Set.Icc_self, Set.mem_singleton_iff]
    refine (mean_congr _ fun a _ => ?_).trans (mean_const _ 1)
    rw [mean_revealedOf]
    exact (mean_pure ..).trans ((mean_congr _ fun u _ => alone_left _ u).trans (mean_const _ 1))

/-- **The game can be played.** The premises of the claim hold for an environment that asks holder 2 and then holder 1 for a salt, after holder 1 has
admitted its run. Under the true code and each function, the first request is surely refused and the second surely gives a salt. -/
theorem draws_after (F : P.Dg → S.short.Fn) :
    let A := afterAdmission (bothDraw (1 : Fin 4) (2 : Fin 4) ())
    Premises S X M {G.plus} z ∧ Within G {G.plus} ∧ Counted A ⟨0, 0, 2, 0, 0⟩ 0 0 ∧ (idealWith Sum.getLeft? hands).Pr (above T X I F A) = 1 := by
  refine ⟨premises (mem_singleton_self _), fun U hU => mem_singleton.1 hU ▸ Subset.rfl, counted_admitting
    ⟨⟨⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
      ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, fun _ _ => le_rfl⟩,
      ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, ?_⟩
  rw [Env.Pr, ← mean_ind_true]
  refine (congrArg ENNReal.toReal ((mean_aboveOf T X I F _ _ ind (gatedWith (gate T) _)).trans ?_)).trans ENNReal.toReal_one
  refine (mean_pure ..).trans ((mean_congr _ fun u _ => ?_).trans (mean_const _ 1))
  exact (admitting_left X I ind (fun _ _ => rfl) (fun _ _ _ => rfl) _ u kept_told trivial _).trans
    (both_left T I _ _ once_self (by simp [Feed.admitted]) (by decide) _ u _ rfl)

end SeedEngine.Specified.Witness.Joining
