import SeedEngine.Specified.Statement.Whole
import SeedEngine.Specified.Proof.ClockTools
import SeedEngine.Setup.Proof.Named
import SeedEngine.Setup.Proof.SetCalls
/-! The honest parties as one program that calls the hash and asks for answers under labels, and the shape of the code between the levels. -/
noncomputable section
namespace SeedEngine.Specified.Proof.Join
open Finset Function Classical Common Streaming
open SeedEngine.Setting (Has asks)
open Setup.Setting (Serves Gate Look)
open Setup.Proof.Feed (Adm adm_asks adm_reads)
open Keyed.Proof (IsFix Inv Named Ends.bind Ends.seq Ends.map Ends.map' Ends.pure Ends.via Ends.mono calls_via_one)
open Common.Prog (Calls)

variable {E : Setting} [E.Chosen] {Y : Hashing E} {S : Streaming Y} {P : Setup.Setting} {Q : Type} {R : Q → Type}

variable (S) in
/-- Calls of the hash, and requests of a holder for the answer under a label. -/
abbrev Query := Y.Raw ⊕ E.H × S.short.Label
variable (S) in
/-- The answers. -/
abbrev Query.Ans : Query S → Type := Two Y.Ans fun y => S.short.Ans y.2
variable (S) in
/-- Programs that make these calls. -/
abbrev Coded := Prog (Query S) (Query.Ans S)
variable (S) in
/-- One call of the hash. -/
def hashing (z : Y.Raw) : Coded S (Y.Ans z) := call (R := Query.Ans S) (.inl z)
variable (S) in
/-- One request. -/
def asking (j : E.H) (l : S.short.Label) : Coded S (S.short.Ans l) := call (R := Query.Ans S) (.inr (j, l))
/-- Answers both kinds of calls by given programs. -/
def route (hash : (z : Y.Raw) → Prog Q R (Y.Ans z)) (under : E.H → (l : S.short.Label) → Prog Q R (S.short.Ans l)) :
    (c : Query S) → Prog Q R (Query.Ans S c)
  | .inl z => hash z
  | .inr y => under y.1 y.2

variable (X : E.Profile) (I : Intake E)

/-- The honest parties in this form. -/
def code : (c : Down S P) → E.Real → Coded S (c.Ans × E.Real)
  | .fix _, s => pure ((), { s with known := some fun _ => s.hid })
  | .run (.fix _) _, s => pure ((), s)
  | .run (.draw _) _, s => pure (none, s)
  | .run c _, s => step X I S (hashing S) (asking S) c s
  | .draw i z, s => salted (hashing S) i z s
  | .stream i _ a x, s => (·, s) <$> stream S (hashing S) (asking S) i (.inr (a, x))
  | .hash z, s => (·, s) <$> hashing S z
  | .clock i n u _, s => (·, s) <$> clocked S (realStage s i n) i u (stream S (hashing S) (asking S) i (.inl u))

/-- The run from which each holder reads in a call. -/
def whose : Down S P → E.H → Option P.Id
  | .run _ runs | .clock _ _ _ runs => runs
  | .stream _ m _ _ => fun _ => some m
  | _ => fun _ => none

/-- The call names streams or draws a salt, which does nothing here. -/
def Void (c : E.Call) : Prop := IsFix c ∨ ∃ i, c = .draw i

theorem code_run {c : E.Call} (hc : ¬ Void c) (r : E.H → Option P.Id) (s) :
    code X I (.run c r) s = step X I S (hashing S) (asking S) c s := by
  cases c <;> first | rfl | exact absurd (.inl ⟨_, rfl⟩) hc | exact absurd (.inr ⟨_, rfl⟩) hc
theorem code_void {c : E.Call} (hc : Void c) (r : E.H → Option P.Id) (s) : ∃ a, code X I (S := S) (.run c r) s = pure (a, s) := by
  rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨_, rfl⟩

section Via
variable (hash : (z : Y.Raw) → Prog Q R (Y.Ans z)) (under : E.H → (l : S.short.Label) → Prog Q R (S.short.Ans l))

omit [E.Chosen] in
theorem hashing_via {β : Type} (p : Y.Code β) : (p.via (hashing S)).via (route hash under) = p.via hash := by
  rw [via_via]; exact congrArg (fun k => p.via k) (funext fun z => via_call (route hash under) (.inl z))
omit [E.Chosen] in
theorem stream_via (j l) : (stream S (hashing S) (asking S) j l).via (route hash under) = stream S hash under j l := by
  simp only [stream, via_bind, hashing_via, asking, via_call, route]
theorem step_via (c s) : (step X I S (hashing S) (asking S) c s).via (route hash under) = step X I S hash under c s := by
  rw [step, step, via_via]
  refine congrArg (fun k => (taking X I c s).via k) (funext fun x => ?_)
  rcases x with z | ⟨j, p, u⟩
  · exact hashing_via ..
  · exact (via_map ..).trans (congrArg _ (stream_via ..))
omit [E.Chosen] in
theorem salted_via (i z s) : (salted (hashing S) i z s).via (route hash under) = salted hash i z s := by
  unfold salted
  split_ifs
  · simp only [via_bind, via_sample, hashing, via_call, route, via_pure]
  · rfl

theorem parties_eq (stored : E.H → P.Id → (l : S.short.Label) → Prog Q R (S.short.Ans l)) (c : Down S P) (s) :
    parties X I hash stored c s =
      (code X I c s).via (route hash fun j l => (whose c j).elim (pure (Classical.arbitrary _)) (stored j · l)) := by
  rcases c with n | ⟨c, r⟩ | ⟨i, z⟩ | ⟨i, m, a, x⟩ | z | ⟨i, n, u, r⟩
  · rfl
  · cases c <;> first | rfl | exact (step_via ..).symm
  · exact (salted_via ..).symm
  · exact ((via_map ..).trans (congrArg _ (stream_via ..))).symm
  · simp only [parties, code, via_map, hashing, via_call, route]
  · exact ((via_map ..).trans (congrArg _ ((clocked_via ..).trans (congrArg _ (stream_via ..))))).symm
end Via

/-! ## Strings that hold private replies -/

theorem asks_aside (i n p y) (s : E.Real) : ∃ s', asks X (.aside i n p y) s = pure ((), s') := by
  simp only [asks, Setting.engine]
  split <;> exact ⟨_, rfl⟩

/-- A step that takes a string is a step in query form on a state that private replies have changed. -/
theorem taking_ind {J : E.Real → Prop} (keep : ∀ i n p y s, J s → Common.Leaves (fun r => J r.2) (asks X (.aside i n p y) s))
    {M : (c : E.Call) → E.Asking (c.Ans × E.Real) → Prop} {c : E.Call} {s} (hs : J s) (same : M c (asks X c s))
    (reply : ∀ i n e e' entry s', c = .reply i n e entry → J s' → M (.reply i n e entry) (asks X (.reply i n e' entry) s')) :
    M c (taking X I c s) := by
  have fold (i n) (l : List ((p : E.Place) × (E.kind (E.sort p)).V)) (s) (hs : J s) :
      ∃ s', J s' ∧ l.foldlM (fun s y => Prod.snd <$> asks X (.aside i n y.1 y.2) s) s = pure s' := by
    induction l generalizing s with
    | nil => exact ⟨s, hs, rfl⟩
    | cons y l ih =>
      obtain ⟨s', e⟩ := asks_aside X i n y.1 y.2 s
      have k := keep i n y.1 y.2 s hs
      rw [e] at k
      obtain ⟨s'', a, b⟩ := ih s' k
      exact ⟨s'', a, by rw [List.foldlM_cons, e]; exact b⟩
  cases c
  case reply i n e entry =>
    simp only [taking]
    split
    · next L _ =>
      obtain ⟨s', a, b⟩ := fold i n (I.split L.req.prog i (L.view.len + 1) e) s hs
      rw [b]
      exact reply i n e _ entry s' rfl a
    · exact same
  all_goals exact same

/-- An invariant of steps in query form is one of steps that take strings. -/
theorem taking_keeps {J : E.Real → Prop} {c : E.Call} (hc : ¬ Void c)
    (keep : ∀ c, ¬ Void c → ∀ s, J s → Common.Leaves (fun r => J r.2) (asks X c s)) {s} (hs : J s) :
    Common.Leaves (fun r => J r.2) (taking X I c s) :=
  taking_ind X I (M := fun _ p => Common.Leaves (fun r => J r.2) p) (fun _ _ _ _ => keep _ (by rintro (⟨_, ⟨⟩⟩ | ⟨_, ⟨⟩⟩))) hs (keep c hc s hs)
    fun i n _ e y s _ => keep (.reply i n e y) (by rintro (⟨_, ⟨⟩⟩ | ⟨_, ⟨⟩⟩)) s

/-- The state after a salt. -/
def withSalt (s : E.Real) (i : E.H) (a : E.Dg) : E.Real :=
  { s with count := update s.count i (s.count i + 1), salt := update s.salt i (some a), stood := update s.stood i s.store }

/-- An invariant of all calls. -/
theorem code_keeps {J : E.Real → Prop} {c : Down S P} {s} (hs : J s) (fix : J { s with known := some fun _ => s.hid })
    (run : ∀ c, ¬ Void c → ∀ s, J s → Common.Leaves (fun r => J r.2) (asks X c s))
    (draw : ∀ i z a, c = .draw i z → i ∉ E.corrupt → s.known.isSome → J (withSalt s i a)) :
    Common.Leaves (fun r => J r.2) (code X I c s) := by
  rcases c with n | ⟨c, r⟩ | ⟨i, z⟩ | ⟨i, m, a, x⟩ | z | ⟨i, n, u, r⟩
  · exact fix
  · by_cases hc : Void c
    · obtain ⟨a, e⟩ := code_void X I (S := S) hc r s
      rw [e]; exact hs
    · rw [code_run X I hc]; exact Ends.via (taking_keeps X I hc run hs) _
  · simp only [code, salted]
    split_ifs with h
    · exact Ends.seq _ fun _ => Ends.seq _ fun a => draw i z a rfl h.1 h.2
    · exact hs
  all_goals exact Ends.map _ fun _ => hs

/-! ## Requests -/

omit [E.Chosen] in
theorem hashing_zero {o : E.H × S.short.Label → Bool} {β : Type} (p : Y.Code β) :
    (p.via (hashing S)).Calls (Sum.elim (fun _ => false) o) 0 :=
  Calls.via (o := fun _ => false) (k := 0) (m := 0) (fun _ => .call_zero rfl _) (.none p 0)
omit [E.Chosen] in
theorem stream_asks (o : E.H × S.short.Label → Bool) (j l) :
    (stream S (hashing S) (asking S) j l).Calls (Sum.elim (fun _ => false) o) (o (j, l)).toNat :=
  Calls.bind (b := 0) (Calls.call _) fun _ => hashing_zero _
/-- A step makes one request for each read of its query form. -/
theorem step_asks {o : E.H × S.short.Label → Bool} {o' : E.H × E.Program × E.Use → Bool} (h : ∀ j p u, o (j, .inl u) → o' (j, p, u)) {c s n}
    (hn : (taking X I c s).Calls (Sum.elim (fun _ => false) o') n) :
    (step X I S (hashing S) (asking S) c s).Calls (Sum.elim (fun _ => false) o) n := by
  refine calls_via_one ?_ hn
  rintro (z | ⟨j, p, u⟩)
  · exact hashing_zero _
  · exact ((stream_asks o j _).mono (by simpa using Setup.Proof.Gated.le (h j p u))).map
/-- The requests of a call: those of a step in query form, or the one request of a read or of a call for time. -/
theorem code_asks {o : E.H × S.short.Label → Bool} {o' : E.H × E.Program × E.Use → Bool} (h : ∀ j p u, o (j, .inl u) → o' (j, p, u))
    {c : Down S P} {s n} (run : ∀ c' r, c = .run c' r → ¬ Void c' → (taking X I c' s).Calls (Sum.elim (fun _ => false) o') n)
    (read : ∀ i m a x, c = .stream i m a x → (o (i, .inr (a, x))).toNat ≤ n)
    (clock : ∀ i k u r t, c = .clock i k u r → realStage s i k = some t → t.Due i u → (o (i, .inl u)).toNat ≤ n) :
    (code X I c s).Calls (Sum.elim (fun _ => false) o) n := by
  rcases c with _ | ⟨c, r⟩ | ⟨i, z⟩ | ⟨i, m, a, x⟩ | z | ⟨i, k, u, r⟩
  · trivial
  · by_cases hc : Void c
    · obtain ⟨a, e⟩ := code_void X I (S := S) hc r s
      rw [e]; trivial
    · rw [code_run X I hc]; exact step_asks X I h (run c r rfl hc)
  · simp only [code, salted]
    split_ifs
    · exact fun _ => ⟨n.zero_le, fun _ => trivial⟩
    · trivial
  · exact ((stream_asks o i _).mono (read i m a x rfl)).map
  · exact ⟨n.zero_le, fun _ => trivial⟩
  · exact (clocked_calls' fun t a b => (stream_asks o i _).mono (clock i k u r t rfl a b)).map

variable {D : E.H → Prop}
theorem adm_code {c : Down S P} {s} (hs : Adm D s) (hc : ∀ i z, c = .draw i z → D i) : Common.Leaves (fun r => Adm D r.2) (code X I c s) :=
  code_keeps X I hs ⟨hs.salt, hs.runs, hs.joined⟩ (fun c v s h => adm_asks h c fun i e => absurd (.inr ⟨i, e⟩) v) fun i z a e _ _ =>
    ⟨fun j k => by
      by_cases d : j = i
      · exact d ▸ hc i z e
      · exact hs.salt j (by simpa [withSalt, d] using k), hs.runs, hs.joined⟩
/-- Only a party that has drawn a salt asks in a step, and only under keys that it has. -/
theorem adm_asked {c : Down S P} {s} (hs : Adm D s) (hc : ∀ i m a x, c = .stream i m a x → D i ∧ Has i a) :
    (code X I c s).Calls (Sum.elim (fun _ => false) fun y => ¬ (D y.1 ∧ Has y.1 (S.short.keyOf y.2))) 0 :=
  code_asks X I (o' := fun y => ¬ (D y.1 ∧ Has y.1 y.2.2.key)) (fun _ _ _ => id)
    (fun c _ _ _ => taking_ind X I (J := Adm D) (M := fun _ p => p.Calls _ 0) (fun _ _ _ _ _ h => adm_asks h _ nofun) hs (adm_reads hs c)
      fun _ _ _ _ _ _ _ h => adm_reads h _)
    (fun i m a x e => by simp [Setting.Keying.keyOf, hc i m a x e]) fun i k u _ t _ a b => by
      obtain ⟨L, e, -⟩ := realStage_some a
      simp [Setting.Keying.keyOf, hs.runs i k L e, b.1]

/-! ## The code between the levels -/
variable (T : Serves E S.short P) {B : Type} {RB : B → Type}

/-- What the code hands on for a call of the engine, and how it passes the answer back. -/
inductive Passes (t : Gate E P) : (c : Top S P) → (d : Down S P) → (d.Ans → c.Ans) → Prop
  | run (c) : Passes t (.run c) (.run c t.runs) id
  | draw (i z) : (t.runs i).isSome → Passes t (.draw i z) (.draw i (z (t.name.getD (Classical.arbitrary _)))) id
  | stream (i a x m) : t.runs i = some m → Has i a → Passes t (.stream i a x) (.stream i m a x) some
  | hash (z) : Passes t (.hash z) (.hash z) id
  | clock (i n u) : Passes t (.clock i n u) (.clock i n u t.runs) id

theorem gate_top {c : Top S P} (hc : ∀ i m, c ≠ .admit i m) (t : Gate E P) : (∃ a, gate (RB := RB) T (.inr c) t = pure (a, t)) ∨
    ∃ d f, Passes t c d f ∧ gate (RB := RB) T (.inr c) t = .ask (.inr d) fun r => .ret (f r, t) := by
  rcases c with c | ⟨i, z⟩ | ⟨i, m⟩ | ⟨i, a, x⟩ | z | ⟨i, n, u⟩
  · exact .inr ⟨_, _, .run c, rfl⟩
  · by_cases h : (t.runs i).isSome
    · exact .inr ⟨_, _, .draw i z h, if_pos h⟩
    · exact .inl ⟨none, if_neg h⟩
  · exact absurd rfl (hc i m)
  · simp only [gate]
    split
    · next m e =>
      by_cases h : Has i a
      · exact .inr ⟨_, _, .stream i a x m e h, if_pos h⟩
      · exact .inl ⟨none, if_neg h⟩
    · exact .inl ⟨none, rfl⟩
  · exact .inr ⟨_, _, .hash z, rfl⟩
  · exact .inr ⟨_, _, .clock i n u, rfl⟩

omit [E.Chosen] in
theorem Passes.not_fix {t : Gate E P} {c : Top S P} {d f} (h : Passes t c d f) (n) : d ≠ .fix n := by cases h <;> nofun
omit [E.Chosen] in
theorem Passes.draws {t : Gate E P} {c : Top S P} {d f} (h : Passes t c d f) (i z) (e : d = .draw i z) : (t.runs i).isSome := by
  cases h <;> cases e; assumption
omit [E.Chosen] in
theorem Passes.streams {t : Gate E P} {c : Top S P} {d f} (h : Passes t c d f) (i m a x) (e : d = .stream i m a x) :
    t.runs i = some m ∧ Has i a := by
  cases h <;> cases e; exact ⟨‹_›, ‹_›⟩

end SeedEngine.Specified.Proof.Join
