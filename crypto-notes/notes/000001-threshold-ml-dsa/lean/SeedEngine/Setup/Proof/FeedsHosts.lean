import SeedEngine.Setup.Proof.FeedsTables
import SeedEngine.Setup.Proof.FeedsEngine
import SeedEngine.Setup.Proof.Through
/-! Both worlds on fixed tables, call by call. -/
noncomputable section
namespace SeedEngine.Setup.Proof.Feed
open Finset Classical Common _root_.SeedEngine.Setup.Setting Stored
open Function hiding eval
open SeedEngine.Setting (KCall Has hiddenKeys asks opened route)
open SeedEngine.Keyed (answering)
open SeedEngine.Keyed.Proof (IsFix)
open scoped ENNReal

variable {E : SeedEngine.Setting} [E.Chosen] {K : E.Keying} {P : Setting} (T : Serves E K P) (X : E.Profile) (F : P.Dg → K.Fn) (F₀ : K.Fn)
  {B α : Type} {RB : B → Type} (opens : B → Option (P.Id × P.H × P.Terms)) (S : P.Simulator B RB) (C : Finset E.Sets)

variable (E) in
/-- The table of the random oracle of the engine. -/
abbrev Hashes := Tab (SeedEngine.Setting.Hash.Ans E)
variable (E) in
/-- Its law. -/
abbrev hashLaw := SeedEngine.Setting.Hash.law E
variable (E) in
/-- The state below the gate in the first world. -/
abbrev Below := E.Real × Hashes E × S.σ × P.Func

/-- The gate in both worlds. -/
def gate₀ := gate T (B := B) (RB := RB) (R := Two (Two RB Look.Ans) Down.Ans) (fun c => .ask (.inl c) .ret) fun c => .ask (.inr c) .ret
/-- The engine on named keys and the streams `g`. -/
def keyedOn (g : K.Streams) := under (fun x t => lawWith (ro (hashLaw E)) (answering g x) t) (opened X C F₀)
/-- Below the gate, the ideal step beside this engine. -/
def midR (u : Draws P) (g : K.Streams) := under (fun x t => lawWith (keyedOn X F₀ C g) (answering u x) t) (onNames T F opens S C)
/-- The state of the second world. -/
def emb (N : K.Named) (o : Option K.Named) (x : Below E S) : ((S.σ × P.Func) × K.Named) × (E.Real × Option K.Named) × Hashes E :=
  ((x.2.2, N), (x.1, o), x.2.1)

/-- The stream that a party reads from its run, given the answers to looks. -/
def value (val : (c : P.Look) → c.Ans) (i : E.H) (m : P.Id) (l : K.Label) : K.Ans l :=
  match K.keyOf l with
  | .inl U => (val (.result m)).elim (Classical.arbitrary _) fun a => F a.name (T.key ((a.keys (T.set (.inl U))).getD 0)) l
  | .inr (.inr U) => if h : U ∈ E.family then (val (.result m)).elim (Classical.arbitrary _) fun a =>
      F a.name (T.key ((a.keys (T.set (.inr ⟨U, h⟩))).getD 0)) l else Classical.arbitrary _
  | .inr (.inl a) => ((val (.read m (T.same (peer i a)) (T.label l))).map (T.answer l)).getD (Classical.arbitrary _)

theorem still_map {Q σ β γ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {s} {p : Prog Q R β} {a} (e : Still h s p a)
    (f : β → γ) : Still h s (f <$> p) (f a) := by unfold Still; rw [lawWith_map, e, PMF.pure_map]
theorem fromRun_still {Q σ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {s} {look : (c : P.Look) → Prog Q R c.Ans} {val}
    (e : ∀ c, Still h s (look c) (val c)) (i m l) : Still h s (fromRun T F look i m l) (value T F val i m l) := by
  unfold fromRun value
  generalize K.keyOf l = a
  rcases a with U | a | U
  · exact still_map (e _) _
  · exact still_map (e _) _
  · dsimp only; split_ifs; exacts [still_map (e _) _, Still.pure _]

variable (E K P) in
/-- What a party reads from its run, by the state of the ideal step. -/
abbrev Reader := P.Func → E.H → P.Id → K.Streams
/-- The reads of the engine on stored keys. -/
def readL (rd : E.H → P.Id → K.Streams) (runs : E.H → Option P.Id) (y : E.H × E.Program × E.Use) : SeedEngine.Setting.Use.Ans E y.2.2 :=
  K.read y.2.1 y.2.2 ((runs y.1).elim (Classical.arbitrary _) fun m => rd y.1 m (.inl y.2.2))
/-- The stream on named keys. -/
def given (g : K.Streams) (N : K.Named) (l : K.Label) : K.Ans l := if K.keyOf l ∈ hiddenKeys C then g l else N.at F₀ l
/-- The reads of the engine on named keys. -/
def readR (g : K.Streams) (N : K.Named) (y : E.H × E.Program × E.Use) : SeedEngine.Setting.Use.Ans E y.2.2 :=
  K.read y.2.1 y.2.2 (given F₀ C g N (.inl y.2.2))

/-- Below the gate, the engine on what parties read from their runs. -/
def midL (rd : Reader E K P) (u : Draws P) : (c : (B ⊕ P.Look) ⊕ Down K P) → Below E S →
    PMF (Two (Two RB Look.Ans) Down.Ans c × Below E S)
  | .inl c, x => (low opens S u c x.2.2).map fun r => (r.1, x.1, x.2.1, r.2)
  | .inr (.fix _), x => .pure ((), { x.1 with known := some fun _ => x.1.hid }, x.2)
  | .inr (.run (.fix _) _), x => .pure ((), x)
  | .inr (.run c runs), x =>
    (lawWith (beside (hashLaw E) (readL (rd x.2.2.2) runs)) (asks X c x.1) x.2.1).map fun r => (r.1.1, r.1.2, r.2, x.2.2)
  | .inr (.stream i m a y), x => .pure (rd x.2.2.2 i m (.inr (a, y)), x)

variable (rd : Reader E K P) (u : Draws P) (g : K.Streams) (N : K.Named) (o : Option K.Named) (x : Below E S)

theorem midL_low (c) : midL X opens S rd u (.inl c) x = (low opens S u c x.2.2).map fun r => (r.1, x.1, x.2.1, r.2) := rfl
theorem midL_fix (n) : midL X opens S rd u (.inr (.fix n)) x = .pure ((), { x.1 with known := some fun _ => x.1.hid }, x.2) := rfl
theorem midL_void (k runs) : midL X opens S rd u (.inr (.run (.fix k) runs)) x = .pure ((), x) := rfl
theorem midL_stream (i m a y) : midL X opens S rd u (.inr (.stream i m a y)) x = .pure (rd x.2.2.2 i m (.inr (a, y)), x) := rfl
theorem midL_run {c : E.Call} (hc : ¬ IsFix c) (runs) : midL X opens S rd u (.inr (.run c runs)) x =
    (lawWith (beside (hashLaw E) (readL (rd x.2.2.2) runs)) (asks X c x.1) x.2.1).map fun r => (r.1.1, r.1.2, r.2, x.2.2) := by
  cases c <;> first | rfl | exact absurd ⟨_, rfl⟩ hc

theorem lookL (c : P.Look) (H : Hashes E) (st : S.σ × P.Func) :
    Still (under (low opens S u) (keeps (hashLaw E))) (H, st) (.ask (.inl (.inr c)) .ret) (seen u st.2 c) :=
  Still.ask ((under_keeps_inl ..).trans (by rw [low_look, PMF.pure_map]; rfl)) id
/-- The engine on stored keys. -/
theorem onRuns_eq : under (under (low opens S u) (keeps (hashLaw E))) (onRuns T X F) =
    midL X opens S (fun s => value T F (seen u s)) u := by
  funext c x
  rcases c with c | n | ⟨c, runs⟩ | ⟨i, m, a, y⟩
  · have := under_keeps_inl (hashLaw E) (low opens S u) c x.2.1 x.2.2
    simp only [midL, under, onRuns, lawWith, PMF.map_bind, PMF.pure_map] at this ⊢
    rw [this, PMF.bind_map]; rfl
  · exact PMF.pure_map _ _
  · by_cases hc : IsFix c
    · obtain ⟨_, rfl⟩ := hc; exact PMF.pure_map _ _
    have e : onRuns T X F (B := B) (RB := RB) (.inr (.run c runs)) x.1 = (asks X c x.1).via fun
        | .inl z => .ask (.inr z) .ret
        | .inr (j, p, w) => K.read p w <$> (runs j).elim (pure (Classical.arbitrary _)) fun m =>
            fromRun T F (fun c => .ask (.inl (.inr c)) .ret) j m (.inl w) := by
      cases c <;> first | rfl | exact absurd ⟨_, rfl⟩ hc
    rw [midL_run _ _ _ _ _ _ hc, under, e]
    refine (congrArg (PMF.map _) (via_beside (ν := hashLaw E) (a := readL (value T F (seen u x.2.2.2)) runs) (·, x.2.2)
      (fun z H => (lawWith_one ..).trans (under_keeps_inr ..)) (fun y H => still_map ?_ _) _ x.2.1)).trans (PMF.map_comp ..)
    cases runs y.1
    exacts [Still.pure _, fromRun_still T F (lookL opens S u · H x.2.2) ..]
  · exact (congrArg (PMF.map _) (still_map (fromRun_still T F (lookL opens S u · x.2.1 x.2.2) i m _) _)).trans (PMF.pure_map _ _)

theorem midR_low (c) : midR T X F F₀ opens S C u g (.inl c) (emb S N o x) =
    (low opens S u c x.2.2).map fun r => (r.1, emb S N o (x.1, x.2.1, r.2)) := by
  simp only [midR, under, onNames, lawWith_map]
  rw [lawWith_via_still (g := u) fun z => Still.ask (h := fun x t => lawWith (keyedOn X F₀ C g) (answering u x) t) rfl id]
  simp only [Stored.low, PMF.map_comp]; rfl
/-- What is named at an admission. -/
def named (n : P.Dg) (s : P.Func) : K.Named := Setting.naming T F n ((s.named n).getD (Classical.arbitrary _)) (u (.inl n))
theorem midR_fix (n) : midR T X F F₀ opens S C u g (.inr (.fix n)) (emb S N o x) = .pure ((),
    emb S (named T F u n x.2.2.2) (some (o.getD (named T F u n x.2.2.2))) ({ x.1 with known := some fun _ => x.1.hid }, x.2)) := by
  have a (k t) : keyedOn X F₀ C g (.fix k) t = .pure ((), ({ t.1.1 with known := some fun _ => t.1.1.hid }, some (t.1.2.getD k)), t.2) :=
    PMF.pure_map _ _
  simp only [midR, under, onNames, lawWith, a, PMF.pure_bind, PMF.pure_map, answering, lawWith_pure, lawWith_call]
  rfl
theorem midR_pass (c runs) : midR T X F F₀ opens S C u g (.inr (.run c runs)) (emb S N o x) =
    (keyedOn X F₀ C g (.run c) ((x.1, o), x.2.1)).map fun r => (r.1, (x.2.2, N), r.2) := by
  simp only [midR, under, onNames, lawWith, answering, lawWith_call, PMF.map_bind, PMF.pure_map]; rfl
theorem midR_void (k runs) : midR T X F F₀ opens S C u g (.inr (.run (.fix k) runs)) (emb S N o x) = .pure ((), emb S N o x) := by
  rw [midR_pass]
  exact (congrArg (PMF.map _) (PMF.pure_map _ _)).trans (PMF.pure_map _ _)
theorem midR_run {c : E.Call} (hc : ¬ IsFix c) (runs) : midR T X F F₀ opens S C u g (.inr (.run c runs)) (emb S N o x) =
    (lawWith (beside (hashLaw E) (readR F₀ C g (o.getD (Classical.arbitrary _)))) (asks X c x.1) x.2.1).map
      fun r => (r.1.1, emb S N o (r.1.2, r.2, x.2.2)) := by
  have e : opened X C F₀ (.run c) (x.1, o) = (fun a => (a.1, a.2, o)) <$> (asks X c x.1).via (route C F₀ (o.getD (Classical.arbitrary _))) := by
    cases c <;> first | rfl | exact absurd ⟨_, rfl⟩ hc
  rw [midR_pass, keyedOn, under, e, lawWith_map]
  have := via_beside (h := fun x t => lawWith (ro (hashLaw E)) (answering g x) t) (ν := hashLaw E)
    (a := readR F₀ C g (o.getD (Classical.arbitrary _))) id (k := route C F₀ (o.getD (Classical.arbitrary _)))
    (fun z H => (lawWith_call ..).trans ((lawWith_call ..).trans (PMF.map_id _).symm)) (fun y H => still_map (by
      unfold given
      split_ifs with c d d
      · exact lawWith_call ..
      · exact absurd c d
      · exact absurd d c
      · exact Still.pure _) _) (asks X c x.1) x.2.1
  dsimp only [id] at this ⊢
  simp only [this, PMF.map_comp]; rfl
theorem midR_stream (i m a y) : midR T X F F₀ opens S C u g (.inr (.stream i m a y)) (emb S N o x) =
    .pure (given (Classical.arbitrary _) C g N (.inr (a, y)), emb S N o x) := by
  by_cases c : a ∈ hiddenKeys C
  · have k (t) : keyedOn X F₀ C g (.read a y) t = .pure (some (g (.inr (a, y))), t) := by
      simp only [keyedOn, under, opened, if_pos c, lawWith_map, lawWith_call, answering, lawWith_pure, PMF.pure_map]
    rw [given, if_pos (show K.keyOf (.inr (a, y)) ∈ _ from c)]
    simp only [midR, under, onNames, if_pos c, lawWith, answering, lawWith_call, k, PMF.pure_bind, PMF.pure_map]; rfl
  · rw [given, if_neg (show K.keyOf (.inr (a, y)) ∉ _ from c)]
    simp only [midR, under, onNames, if_neg c]; exact PMF.pure_map _ _

/-! ## The gate -/

/-- The gate with one more shown name. -/
def showing (t : Gate E P) (n : P.Dg) : Gate E P := { t with shown := fun m => t.shown m ∨ m = n }
/-- The answer of the gate to a look, given the answers below. -/
def looked (val : (c : P.Look) → c.Ans) (t : Gate E P) : (c : P.Look) → c.Ans × Gate E P
  | .result m => (val (.result m)).elim (none, t) fun a =>
      if t.name = some a.name then (some { a with keys := fun U => if U ∈ Set.range T.set then none else a.keys U }, t)
      else (some a, showing t a.name)
  | .read m l y => if y ∈ Set.range T.label then (val (.result m)).elim (none, t) fun a =>
      if t.name = some a.name then (none, t) else (val (.read m l y), showing t a.name) else (val (.read m l y), t)
/-- The test at an admission. -/
def Admits (t : Gate E P) (i : E.H) (a : P.Result) : Prop :=
  a.party = T.same i ∧ T.fits a.terms ∧ (t.name = some a.name ∨ t.name = none ∧ ¬ t.shown a.name)
/-- The gate after an admission. -/
def admitted (t : Gate E P) (i : E.H) (m : P.Id) (n : P.Dg) : Gate E P := { t with name := some n, runs := update t.runs i (some m) }

section Gate
variable {σ : Type} {h : (c : (B ⊕ P.Look) ⊕ Down K P) → σ → PMF (Two (Two RB Look.Ans) Down.Ans c × σ)} (t : Gate E P) {s : σ}
  {val : (c : P.Look) → c.Ans}

theorem pass (c) : (lawWith h ((·, t) <$> .ask c .ret) s).map (fun r => (r.1.1, r.1.2, r.2)) = (h c s).map fun r => (r.1, t, r.2) := by
  rw [lawWith_map, lawWith_one, PMF.map_comp]; rfl
theorem gate_message (c : B) : under h (gate₀ T) (.inl (.inl c)) (t, s) = (h (.inl (.inl c)) s).map fun r => (r.1, t, r.2) := pass t _
theorem gate_look (e : ∀ c, h (.inl (.inr c)) s = .pure (val c, s)) (c : P.Look) :
    under h (gate₀ T) (.inl (.inr c)) (t, s) = .pure ((looked T val t c).1, (looked T val t c).2, s) := by
  have st (c : P.Look) : Still h s (.ask (.inl (.inr c)) .ret) (val c) := Still.ask (e c) id
  rcases c with m | ⟨m, l, y⟩ <;> simp only [under, gate₀, gate, looked]
  · refine (congrArg (PMF.map _) (still_map (st (.result m)) _)).trans ((PMF.pure_map _ _).trans ?_)
    cases val (.result m) <;> rfl
  · split_ifs
    · rw [(st _).seq]
      cases val (.result m) with
      | none => exact PMF.pure_map _ _
      | some a =>
        dsimp only [Option.elim]
        split_ifs
        · exact PMF.pure_map _ _
        · rw [still_map (st _) _, PMF.pure_map]; rfl
    · rw [still_map (st _) _, PMF.pure_map]
theorem gate_admit (e : ∀ c, h (.inl (.inr c)) s = .pure (val c, s)) (i m) :
    under h (gate₀ T) (.inr (.admit i m)) (t, s) = (val (.result m)).elim (.pure ((), t, s)) fun a =>
      if Admits T t i a then (h (.inr (.fix a.name)) s).map fun r => (r.1, admitted t i m a.name, r.2) else .pure ((), t, s) := by
  simp only [under, gate₀, gate]
  refine (congrArg (PMF.map _) ((Still.ask (e (.result m)) id).seq _)).trans ?_
  cases val (.result m) with
  | none => exact PMF.pure_map _ _
  | some a =>
    dsimp only [Option.elim, id]
    by_cases c : Admits T t i a
    · rw [if_pos c, if_pos (show _ ∧ _ from c)]; exact pass _ _
    · rw [if_neg c, if_neg (show ¬ (_ ∧ _) from c)]; exact PMF.pure_map _ _
theorem gate_run (c : E.Call) (hc : ∀ i, c = .draw i → (t.runs i).isSome) :
    under h (gate₀ T) (.inr (.run c)) (t, s) = (h (.inr (.run c t.runs)) s).map fun r => (r.1, t, r.2) := by
  cases c
  case draw i => simp only [under, gate₀, gate, if_pos (hc i rfl)]; exact pass t _
  all_goals exact pass t _
theorem gate_shut (i) (hc : ¬ (t.runs i).isSome) : under h (gate₀ T) (.inr (.run (.draw i))) (t, s) = .pure (none, t, s) := by
  simp only [under, gate₀, gate, if_neg hc]; exact PMF.pure_map _ _
theorem gate_stream (i a y) : under h (gate₀ T) (.inr (.stream i a y)) (t, s) = (t.runs i).elim (.pure (none, t, s)) fun m =>
    if Has i a then (h (.inr (.stream i m a y)) s).map fun r => (some r.1, t, r.2) else .pure (none, t, s) := by
  simp only [under, gate₀, gate]
  cases t.runs i with
  | none => exact PMF.pure_map _ _
  | some m =>
    dsimp only [Option.elim]
    split_ifs
    · rw [lawWith_map, lawWith_one, PMF.map_comp]; rfl
    · exact PMF.pure_map _ _
end Gate

end SeedEngine.Setup.Proof.Feed
