import ExactSeeds.SlotSpecified.Proof.Plan
import ExactSeeds.SlotBatch.Proof.Joined.WholeStore
/-! The parties under one key, on the calls of an environment of the engine as specified. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Proof.Keyed
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call hiddenKeys)
open SeedEngine.Specified (Hashing Streaming Intake salted stream clocked realStage opened)
open SeedEngine.Keyed (fetch)
open Joined.Proof (onEngine)
open Joined.Proof.Keys (truePoints)
open Joined.Proof.Whole (kidOf)
open Joined.Proof.Whole.Glass (Names Runs names_fix asking_other hostOn_other)
open Joined.Proof.Whole.Store (host_quiet act_quiet)
open Joined.Proof.WholeCounts (calls_gathers)

section Tools
variable {Q Q' σ τ α : Type} {R : Q → Type} {R' : Q' → Type}
theorem serve_quiet (abs : σ → τ) {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → τ → Prog Q' R' (R x × τ)} {o : Q → Bool}
    (e : ∀ x s, o x = false → h' x (abs s) = (fun r => (r.1, abs r.2)) <$> h x s) {p : Prog Q R α} (hp : p.Calls o 0) (s : σ) :
    p.serve h' (abs s) = (fun r => (r.1, abs r.2)) <$> p.serve h s := by
  induction p using Prog.induction_do generalizing s with
  | hp a => rfl
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind]; exact congrArg _ (funext fun b => ih b (hp b) s)
  | hc x k ih =>
    have q : o x = false := by have := hp.1; cases ox : o x <;> simp_all
    simp only [serve_seq, serve_call, e x s q, bind_map_left, _root_.map_bind]
    exact congrArg _ (funext fun r => ih r.1 (by have := hp.2 r.1; rw [q] at this; exact this) r.2)
theorem serve_fetch {Z : Type} {V : Z → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (ν : (z : Z) → PMF (V z)) (z T) (s : σ) :
    (fetch ν z T).serve h s = (·, s) <$> fetch ν z T := by
  unfold fetch; split <;> rfl
theorem via_fetch {Z : Type} {V : Z → Type} (k : (x : Q) → Prog Q' R' (R x)) (ν : (z : Z) → PMF (V z)) (z T) :
    (fetch ν z T).via k = fetch ν z T := by
  unfold fetch; split <;> rfl

variable {E : SeedEngine.Setting} [E.Chosen] {Y : Hashing E} (K : Streaming Y) (k : (x : Q) → Prog Q' R' (R x))
  (hash : (z : Y.Raw) → Prog Q R (Y.Ans z)) (under : E.H → (l : K.short.Label) → Prog Q R (K.short.Ans l))
theorem stream_via (j l) : (stream K hash under j l).via k = stream K (fun z => (hash z).via k) (fun j l => (under j l).via k) j l := by
  simp only [stream, via_bind, via_via]
theorem step_via (X : E.Profile) (I : Intake E) (c s) : (SeedEngine.Specified.step X I K hash under c s).via k =
    SeedEngine.Specified.step X I K (fun z => (hash z).via k) (fun j l => (under j l).via k) c s := by
  unfold SeedEngine.Specified.step
  rw [via_via]
  refine congrArg (Prog.via · _) (funext ?_)
  rintro (z | ⟨j, P, u⟩)
  · exact via_via ..
  · exact (via_map ..).trans (congrArg _ (stream_via K k hash under j _))
omit [E.Chosen] in
theorem salted_via (i z) (s : E.Real) : (salted hash i z s).via k = salted (fun z => (hash z).via k) i z s := by
  unfold salted
  split
  · simp only [via_bind, via_sample, via_pure]
  · rfl
omit [E.Chosen] in
theorem clocked_via (o i u) (p : Prog Q R (K.long.Raw u)) : (clocked K o i u p).via k = clocked K o i u (p.via k) := by
  unfold clocked
  split
  · split
    exacts [via_map .., rfl]
  · rfl
end Tools

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} {H : Bytes → Out} {C : Finset G.H} {kid : S.Kid}

/-- The call that names streams to the engine. -/
def naming : Needs kid → Bool
  | .inl (.inl (.fix _)) => true
  | _ => false
theorem asking_unnamed {key} {y : kid.J.Ask} (n : ¬ Names (J := kid.J) (.inr y)) (st) :
    (asking H C kid key (.inr y) st).Calls naming 0 := by
  rw [asking_other n]
  by_cases r : Runs (J := kid.J) (.inr y)
  · exact act_quiet (lift := fun c => call (R := Needs.Ans kid) (.inl c)) (read := gathers kid)
      (fun _ => Prog.Calls.call_zero rfl _) (by cases y <;> first | exact r.elim | rfl) fun i _ u =>
      (calls_gathers kid _ st i u).mono (le_of_eq (card_eq_zero.2 (filter_eq_empty_iff.2 fun l _ q => nomatch q.2)))
  · rw [hostOn_other r]
    refine Prog.Calls.via (o := onEngine fun c => naming (kid := kid) (.inl (.inl c))) (k := 1) (m := 0) (fun c => ?_)
      (host_quiet (fun z => rfl) (fun t u v e => absurd (e ▸ trivial) n) (fun y e i hi c hc => ?_) st)
    · rcases c with c | z
      exacts [(Prog.Calls.call _).mono (Nat.one_mul _).ge, Prog.Calls.call_zero rfl _]
    · cases c <;> first | rfl | cases hc

variable {Q : Type} {R : Q → Type}
  (k : (c : (Z.Y (mat kid)).Raw ⊕ Z.Label (mat kid)) → Prog Q R (Two (Z.Y _).Ans (Z.Short _) c))
/-- The answers of the function, by calls under hidden keys and from the named answers o. -/
def byKey (o : Option (Z.low (mat kid)).short.Named) (_ : kid.J.E.H) (l : Z.Label (mat kid)) : Prog Q R (Z.Short _ l) :=
  if (Z.low _).short.keyOf l ∈ hiddenKeys {kid.J.E.plus} then k (.inr l)
  else pure ((o.getD (Classical.arbitrary _)).at (Classical.arbitrary _) l)
/-- The honest parties of the engine, with their calls sent through k. -/
def parted (c : (Z.low (mat kid)).Act) (s : kid.J.E.Real × Option (Z.low (mat kid)).short.Named) :=
  (opened kid.J.X (filling (Z.fill _)) {kid.J.E.plus} (Classical.arbitrary _) c s).via k
theorem byKey_eq (o) : (fun (_ : kid.J.E.H) (l : Z.Label (mat kid)) => Prog.via k
    (if (Z.low _).short.keyOf l ∈ hiddenKeys {kid.J.E.plus} then call (R := Two (Z.Y _).Ans (Z.Short _)) (.inr l)
      else pure ((Option.getD o (Classical.arbitrary _)).at (Classical.arbitrary _) l))) = byKey k o := by
  funext j l
  unfold byKey
  split
  exacts [via_call .., rfl]
theorem parted_run {c : kid.J.E.Call} (h₁ : ∀ t, c ≠ .fix t) (h₂ : ∀ j, c ≠ .draw j) (s o) : parted k (.run c) (s, o) =
    (fun r => (r.1, r.2, o)) <$> SeedEngine.Specified.step kid.J.X (filling (Z.fill _)) (Z.low _) (fun z => k (.inl z)) (byKey k o) c s := by
  have : opened kid.J.X (filling (Z.fill _)) {kid.J.E.plus} (Classical.arbitrary _) (.run c) (s, o) = (fun r => (r.1, r.2, o)) <$>
      SeedEngine.Specified.step kid.J.X (filling (Z.fill _)) (Z.low _) (fun z => call (R := Two (Z.Y _).Ans (Z.Short _)) (.inl z))
        (fun _ l => if (Z.low _).short.keyOf l ∈ hiddenKeys {kid.J.E.plus} then call (R := Two (Z.Y _).Ans (Z.Short _)) (.inr l)
          else pure ((Option.getD o (Classical.arbitrary _)).at (Classical.arbitrary _) l)) c s := by
    cases c <;> first | rfl | exact absurd rfl (h₁ _) | exact absurd rfl (h₂ _)
  rw [parted, this, via_map, step_via, byKey_eq]
  simp only [via_call]
theorem parted_stream (j l) (o) : (stream (Z.low (mat kid)) (fun z => call (R := Two (Z.Y _).Ans (Z.Short _)) (.inl z))
      (fun _ l => if (Z.low _).short.keyOf l ∈ hiddenKeys {kid.J.E.plus} then call (R := Two (Z.Y _).Ans (Z.Short _)) (.inr l)
        else pure ((Option.getD o (Classical.arbitrary _)).at (Classical.arbitrary _) l)) j l).via k =
    stream (Z.low _) (fun z => k (.inl z)) (byKey k o) j l := by
  rw [stream_via, byKey_eq]
  simp only [via_call]

theorem acts_supplies (told salt) (o) (c : Needs kid) (w : kid.J.E.Real × ((z : G.Hash) → Option z.Ans)) (q : naming c = false) :
    (fun r => (r.1.1, r.1.2, r.2)) <$> (toActs kid told salt c w.2).serve (parted k) (w.1, o) =
      (fun r => (r.1, r.2.2, r.2.1, o)) <$> supplies Z kid (fun z => k (.inl z)) (byKey k o) salt c w := by
  obtain ⟨s, T⟩ := w
  have run (c : kid.J.E.Call) (h₁ : ∀ t, c ≠ .fix t) (h₂ : ∀ j, c ≠ .draw j) :
      (fun r => (r.1.1, r.1.2, r.2)) <$> ((·, T) <$> call (R := Streaming.Act.Ans (S := Z.low (mat kid))) (.run c)).serve (parted k) (s, o) =
      (fun r => (r.1, r.2.2, r.2.1, o)) <$> (fun y => (y.1, y.2, T)) <$>
        SeedEngine.Specified.step kid.J.X (filling (Z.fill _)) (Z.low _) (fun z => k (.inl z)) (byKey k o) c s := by
    simp only [serve_map, serve_call, parted_run k h₁ h₂, Functor.map_map]
  rcases c with (c | z) | ⟨i, u⟩
  · cases c
    case fix => cases q
    case draw j =>
      cases salt with
      | none => rfl
      | some z =>
        simp only [toActs, supplies, Option.elim_some, serve_map, serve_call, parted, opened, via_map, salted_via, via_call,
          Functor.map_map]
    all_goals exact run _ nofun nofun
  · simp only [toActs, supplies, serve_fetch, Functor.map_map]
  · have := parted_stream k (kid.J.holder i) (Z.spot _ u) o
    simp only [toActs, supplies, serve_map, serve_call, parted, opened, via_map, Functor.map_map, ← this]
    rfl

/-- The named answers after a call. -/
def noted (told : Told Z (mat kid)) (st : kid.J.State) (o : Option (Z.low (mat kid)).short.Named) :
    Under Z (mat kid) → Option (Z.low (mat kid)).short.Named
  | .ask (.fix ..) => if st.known = none then some (o.getD fun _ => .inr told) else o
  | _ => o
theorem asking_parted (key told salt) (y : kid.J.Ask) (w : Lodger kid) (o) :
    ((asking H C kid key (.inr y) w.1).serve (toActs kid told salt) w.2.2).serve (parted k) (w.2.1, o) =
      (fun r => ((r.1, r.2.2), r.2.1, noted told w.1 o (.ask y))) <$>
        (asking H C kid key (.inr y) w.1).serve (supplies Z kid (fun z => k (.inl z)) (byKey k o) salt) w.2 := by
  by_cases n : Names (J := kid.J) (.inr y)
  · obtain ⟨a, b, c, e⟩ := names_fix n
    cases e
    rw [show asking H C kid key (.inr (.fix a b c)) w.1 = _ from hostOn_other (key := key) (read := gathers kid)
      (c := .inr (.fix (fun _ => Classical.arbitrary _) (Classical.arbitrary _) 0)) id w.1]
    simp only [Setup.host, noted]
    split <;> rfl
  · have e : noted told w.1 o (.ask y) = o := by cases y <;> first | rfl | exact absurd trivial n
    rw [serve_serve_pair, e]
    refine (congrArg _ (serve_quiet (fun v : kid.J.E.Real × ((z : G.Hash) → Option z.Ans) => (v.2, v.1, o))
      (fun c v q => acts_supplies k told salt o c v q) (asking_unnamed n w.1) w.2)).trans ?_
    rw [Functor.map_map]
end ExactSeeds.SlotBatch.Joined.Specified.Proof.Keyed
