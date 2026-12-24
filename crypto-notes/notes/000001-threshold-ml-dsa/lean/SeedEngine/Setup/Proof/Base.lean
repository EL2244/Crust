import SeedEngine.Setup.Statement.Honest
import Common.Tools.OracleTable
import Common.Tools.StatDist
import Common.Hops.Proof.Eval
/-! The steps of honest parties as functions of a table of answers, and runs over a random function. -/
noncomputable section
namespace SeedEngine.Setup.Proof
open Finset Classical Common Common.Hop Setting
open Function hiding eval
open GyreHelped.Links (eachOf Nil)
open scoped ENNReal

/-! ## Code with no draw over a random function -/
section Tables
variable {Z α ι : Type} {V : Z → Type}

/-- The function `g` agrees with the table. -/
def Fits (g : (z : Z) → V z) (T : Tab V) : Prop := ∀ z v, T z = some v → g z = v
/-- The second table holds all entries of the first. -/
def Grows (T T' : Tab V) : Prop := ∀ z v, T z = some v → T' z = some v

theorem Grows.refl (T : Tab V) : Grows T T := fun _ _ h => h
theorem Grows.trans {T T' T'' : Tab V} (a : Grows T T') (b : Grows T' T'') : Grows T T'' := fun z v h => b z v (a z v h)
theorem exists_fits [∀ z, Nonempty (V z)] (T : Tab V) : ∃ g, Fits g T :=
  ⟨fun z => (T z).getD (Classical.arbitrary _), fun z v h => by simp [h]⟩
theorem ro_grows (ν : (z : Z) → PMF (V z)) {z T r} (hr : r ∈ (ro ν z T).support) : Grows T r.2 := fun y v h => by
  obtain ⟨e, k⟩ := mem_ro ν hr
  rw [e]
  by_cases c : y = z
  · subst c; rw [update_self, k v h]
  · rwa [update_of_ne c]
theorem run_grows (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (T : Tab V) : ∀ r ∈ (lawWith (ro ν) p T).support, Grows T r.2 :=
  lawWith_inv (Inv := Grows T) (fun _ _ i _ hr => i.trans (ro_grows ν hr)) p (Grows.refl T)

/-- A run of code with no draw gives the value on any function that fits the last table, and adds the points that it asks. -/
theorem run_eval (ν : (z : Z) → PMF (V z)) {p : Prog Z V α} (hp : NoDraw p) {T : Tab V} {r}
    (hr : r ∈ (lawWith (ro ν) p T).support) {g} (hg : Fits g r.2) :
    r.1 = eval g p ∧ ∀ z, r.2 z ≠ none ↔ T z ≠ none ∨ z ∈ asked g p := by
  induction p generalizing T with
  | ret a => obtain rfl := mem_lawWith_pure.1 hr; simp [asked]
  | draw => exact hp.elim
  | ask x k ih =>
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    have e := (mem_ro ν hy).1
    have gx : g x = y.1 := hg _ _ (run_grows ν _ _ r hb x y.1 (by rw [e, update_self]))
    obtain ⟨a, b⟩ := ih y.1 (hp _) hb
    refine ⟨by rw [eval_ask, gx, a], fun z => ?_⟩
    rw [b, asked, gx, e, List.mem_append, List.mem_singleton]
    by_cases c : z = x
    · subst c; simp
    · simp [c]

variable [Fintype ι] (g : (z : Z) → V z)
@[simp] theorem eval_eachOf (f : ι → Prog Z V α) : eval g (eachOf f) = fun i => eval g (f i) := by
  funext i; simp [eachOf]
theorem mem_asked_each {n : ℕ} (f : Fin n → Prog Z V α) (z : Z) : z ∈ asked g (each n f) ↔ ∃ i, z ∈ asked g (f i) := by
  induction n with
  | zero => simp [each]
  | succ n ih => simp [each, ih, Fin.exists_fin_succ, or_comm]
theorem mem_asked_eachOf (f : ι → Prog Z V α) (z : Z) : z ∈ asked g (eachOf f) ↔ ∃ i, z ∈ asked g (f i) := by
  rw [eachOf, asked_map, mem_asked_each]
  exact ⟨fun ⟨_, h⟩ => ⟨_, h⟩, fun ⟨i, h⟩ => ⟨Fintype.equivFin ι i, by simpa using h⟩⟩
theorem noDraw_eachOf {f : ι → Prog Z V α} (h : ∀ i, NoDraw (f i)) : NoDraw (eachOf f) :=
  noDraw_map _ (noDraw_each fun _ => h _)
theorem mem_asked_via {Z' : Type} {V' : Z' → Type} (k : (z : Z') → Prog Z V (V' z)) (p : Prog Z' V' α) (z : Z) :
    z ∈ asked g (p.via k) ↔ ∃ y ∈ asked (fun y => eval g (k y)) p, z ∈ asked g (k y) := by
  induction p with
  | ret a => simp [Prog.via, asked]
  | draw l f ih => exact ih _
  | ask x f ih =>
    rw [show (Prog.ask x f).via k = k x >>= fun a => (f a).via k from rfl, asked_bind, List.mem_append, ih]
    simp only [asked, List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]
end Tables

/-! ## The steps as functions -/
variable {G : Setting} {L O α : Type}

variable (G) in
/-- An answer for each link and plain input. -/
abbrev Fn (L : Type) := (y : L × G.Plain) → y.2.Ans

/-- The other party that derives the key of a set. -/
def partner (τ : G.Terms) (U : G.S) (i : G.H) : G.H := if i = G.maker τ U then G.next τ U else G.maker τ U

section Live
variable (g : Fn G L) (r : G.Live L)
/-- The answer for a use in the set-up. -/
def get (l : G.H) (w : G.Own (G.S → G.K)) : G.K := g (r.input l (.inl w))
/-- The run with the keys that it derives. -/
def derived : G.Live L :=
  { r with keys := fun U => if Derives r.named.1 U r.party then get g r (partner r.named.1 U r.party) (.key U) else 0 }
/-- The padded keys. -/
def padded : G.H → G.S → G.K := fun v U =>
  if r.party = G.maker r.named.1 U ∧ Gets r.named.1 U v then r.keys U + get g r v (.send U r.party v) else 0
/-- The run with the keys that it gets. -/
def taken (got : G.S → G.K) : G.Live L :=
  ⟨r.party, r.named, r.links, fun U => if Gets r.named.1 U r.party then
    got U - get g r (G.maker r.named.1 U) (.send U (G.maker r.named.1 U) r.party) else r.keys U⟩
/-- The MACs that it sends. -/
def tags : G.H → G.K := fun l => if l ∈ r.peers then get g r l (.echo r.party l (r.both l)) else 0
/-- All MACs hold. -/
def Passes (macs : G.H → G.K) : Prop := ∀ l ∈ r.peers, macs l = get g r l (.echo l r.party (r.both l))
end Live

/-- The input of a name. -/
def naming (τ : G.Terms) (salts : G.H → G.Dg) : G.Named := (τ, fun j => if j ∈ G.holders τ then some (salts j) else none)

/-- The answer of a refusal. -/
def refusal : (c : G.Call L) → c.Ans
  | .inl (.finish ..) => False
  | .inl (.start ..) | .inl (.name ..) | .inl (.deal ..) | .inl (.echo ..) | .inr (.result _) | .inr (.read ..) => none

/-- The call finds the run in a state in which it acts. -/
def Acts (s : G.State L) : G.Call L → Prop
  | .inl (.start m i τ) => s m = .unused ∧ i ∉ G.corrupt ∧ i ∈ G.holders τ
  | .inl (.name m salts) => ∃ i τ, s m = .salted i τ (salts i)
  | .inl (.deal m _) => ∃ i x, s m = .named i x
  | .inl (.echo m _) => ∃ r, s m = .dealt r
  | .inl (.finish m _) => ∃ r, s m = .echoed r
  | .inr (.result m) => ∃ r, s m = .stored r
  | .inr (.read m l _) => ∃ r, s m = .stored r ∧ l ∈ r.peers

/-- A move on the answers `g`: the call, its answer, the new state and the inputs that are asked. -/
inductive Move (g : Fn G L) (s : G.State L) : (c : G.Call L) → c.Ans → G.State L → Set (L × G.Plain) → Prop
  | idle (c) : ¬ Acts s c → Move g s c (refusal c) s ∅
  | start (m i τ a) : s m = .unused → i ∉ G.corrupt → i ∈ G.holders τ →
      Move g s (.inl (.start m i τ)) (some a) (update s m (.salted i τ a)) ∅
  | name (m salts i τ) : s m = .salted i τ (salts i) →
      Move g s (.inl (.name m salts)) (some ⟨i, τ, G.hashName (naming τ salts)⟩) (update s m (.named i (naming τ salts))) ∅
  | deal (m links i x r) : s m = .named i x → r = derived g ⟨i, x, links, 0⟩ →
      Move g s (.inl (.deal m links)) (some (padded g r)) (update s m (.dealt r))
        {y | ∃ U, (Derives x.1 U i ∧ y = r.input (partner x.1 U i) (.inl (.key U))) ∨
          ∃ v, i = G.maker x.1 U ∧ Gets x.1 U v ∧ y = r.input v (.inl (.send U i v))}
  | echo (m got u r) : s m = .dealt u → r = taken g u got →
      Move g s (.inl (.echo m got)) (some (tags g r)) (update s m (.echoed r))
        {y | (∃ U, Gets r.named.1 U r.party ∧ y = r.input (G.maker r.named.1 U) (.inl (.send U (G.maker r.named.1 U) r.party))) ∨
          ∃ l ∈ r.peers, y = r.input l (.inl (.echo r.party l (r.both l)))}
  | finish (m macs r) : s m = .echoed r →
      Move g s (.inl (.finish m macs)) (Passes g r macs) (update s m (if Passes g r macs then .stored r else .failed r))
        {y | ∃ l ∈ r.peers, y = r.input l (.inl (.echo l r.party (r.both l)))}
  | result (m r) : s m = .stored r → Move g s (.inr (.result m)) (some r.result) s ∅
  | read (m l y r) : s m = .stored r → l ∈ r.peers →
      Move g s (.inr (.read m l y)) (some (g (r.input l (.inr y)))) s {r.input l (.inr y)}

theorem honest_idle {s : G.State L} {c : G.Call L} (h : ¬ Acts s c) : honest c s = pure (refusal c, s) := by
  rcases c with (⟨m, i, τ⟩ | ⟨m, salts⟩ | ⟨m, _⟩ | ⟨m, _⟩ | ⟨m, _⟩) | (m | ⟨m, l, y⟩) <;>
    simp only [honest, steps, looks, refusal, Acts] at h ⊢ <;> split <;> rename_i e
  all_goals first
    | rfl
    | exact if_neg fun k => h ⟨e, k⟩
    | exact congrArg pure (if_neg fun k => h ⟨_, _, k ▸ e⟩)
    | exact (h ⟨_, _, e⟩).elim
    | exact (h ⟨_, e⟩).elim
    | (rw [if_neg fun k => h ⟨_, e, k⟩]; rfl)

theorem honest_start {s : G.State L} {m i τ} (h : s m = .unused) (a : i ∉ G.corrupt) (b : i ∈ G.holders τ) :
    honest (.inl (.start m i τ)) s = (fun a => (some a, update s m (.salted i τ a))) <$> sample (unif G.Dg) := by
  simp only [honest, steps, h]; exact if_pos ⟨a, b⟩

theorem noDraw_ask (r : G.Live L) (l w) : NoDraw (r.ask l w) := fun _ => trivial
@[simp] theorem eval_ask' (g : Fn G L) (r : G.Live L) (l w) : eval g (r.ask l w) = get g r l w := rfl
@[simp] theorem asked_ask' (g : Fn G L) (r : G.Live L) (l w) : asked g (r.ask l w) = [r.input l (.inl w)] := rfl
theorem noDraw_ite {Z : Type} {V : Z → Type} {c : Prop} [Decidable c] {p p' : Prog Z V α} (h : NoDraw p) (h' : NoDraw p') :
    NoDraw (if c then p else p') := by split_ifs <;> assumption

/-- Each call is a draw of a salt, or code with no draw that makes a move on any answers. -/
theorem honest_move (s : G.State L) (c : G.Call L) :
    (∃ m i τ, c = .inl (.start m i τ) ∧ Acts s c) ∨
    (NoDraw (honest c s) ∧ ∀ g, Move g s c (eval g (honest c s)).1 (eval g (honest c s)).2 {y | y ∈ asked g (honest c s)}) := by
  by_cases h : Acts s c
  swap
  · rw [honest_idle h]; exact .inr ⟨trivial, fun g => by simpa using Move.idle c h⟩
  rcases c with (⟨m, i, τ⟩ | ⟨m, salts⟩ | ⟨m, links⟩ | ⟨m, got⟩ | ⟨m, macs⟩) | (m | ⟨m, l, y⟩)
  · exact .inl ⟨m, i, τ, rfl, h⟩
  · obtain ⟨i, τ, e⟩ := h
    simp only [honest, steps, e, if_true]
    exact .inr ⟨trivial, fun g => by simpa [naming] using Move.name (g := g) m salts i τ e⟩
  · obtain ⟨i, x, e⟩ := h
    simp only [honest, steps, e]
    refine .inr ⟨noDraw_bind (noDraw_eachOf fun _ => noDraw_ite (noDraw_ask _ _ _) trivial) fun _ => noDraw_bind
      (noDraw_eachOf fun _ => noDraw_eachOf fun _ => noDraw_ite (noDraw_map _ (noDraw_ask _ _ _)) trivial) fun _ => trivial, fun g => ?_⟩
    convert Move.deal (g := g) m links i x _ e rfl using 1
    · simp only [eval_bind, eval_eachOf, eval_pure, apply_ite (eval g), eval_map, eval_ask']; rfl
    · simp only [eval_bind, eval_eachOf, eval_pure, apply_ite (eval g), eval_map, eval_ask']; rfl
    · ext y
      simp only [asked_bind, asked_pure, List.nil_append, List.mem_append, mem_asked_eachOf, apply_ite (asked g), asked_map,
        asked_ask', Set.mem_ofPred_eq, List.mem_ite_nil_right, List.mem_singleton]
      exact ⟨fun k => k.elim (fun ⟨v, U, a, b⟩ => ⟨U, .inr ⟨v, a.1, a.2, b⟩⟩) fun ⟨U, a⟩ => ⟨U, .inl a⟩,
        fun ⟨U, k⟩ => k.elim (fun a => .inr ⟨U, a⟩) fun ⟨v, a, b, c⟩ => .inl ⟨v, U, ⟨a, b⟩, c⟩⟩
  · obtain ⟨u, e⟩ := h
    simp only [honest, steps, e]
    refine .inr ⟨noDraw_bind (noDraw_eachOf fun _ => noDraw_ite (noDraw_map _ (noDraw_ask _ _ _)) trivial) fun _ => noDraw_bind
      (noDraw_eachOf fun _ => noDraw_ite (noDraw_ask _ _ _) trivial) fun _ => trivial, fun g => ?_⟩
    convert Move.echo (g := g) m got u _ e rfl using 1
    · simp only [eval_bind, eval_eachOf, eval_pure, apply_ite (eval g), eval_map, eval_ask']; rfl
    · simp only [eval_bind, eval_eachOf, eval_pure, apply_ite (eval g), eval_map, eval_ask']; rfl
    · ext y
      simp only [asked_bind, asked_pure, List.nil_append, List.mem_append, mem_asked_eachOf, apply_ite (asked g), asked_map,
        asked_ask', Set.mem_ofPred_eq, List.mem_ite_nil_right, List.mem_singleton, eval_eachOf, apply_ite (eval g), eval_map,
        eval_ask', eval_pure]
      exact or_comm
  · obtain ⟨r, e⟩ := h
    simp only [honest, steps, e]
    refine .inr ⟨noDraw_bind (noDraw_eachOf fun _ => noDraw_ite (noDraw_ask _ _ _) trivial) fun _ => trivial, fun g => ?_⟩
    have k : (∀ l ∈ r.peers, macs l = if l ∈ r.peers then get g r l (.echo l r.party (r.both l)) else 0) = Passes g r macs :=
      propext (forall₂_congr fun l hl => by rw [if_pos hl])
    convert Move.finish (g := g) m macs r e using 1
    · simp only [eval_bind, eval_eachOf, eval_pure, apply_ite (eval g), eval_ask', k]
    · simp only [eval_bind, eval_eachOf, eval_pure, apply_ite (eval g), eval_ask', k]
    · ext y
      simp only [asked_bind, asked_pure, List.nil_append, mem_asked_eachOf, apply_ite (asked g), asked_ask', Set.mem_ofPred_eq,
        List.mem_ite_nil_right, List.mem_singleton]
  · obtain ⟨r, e⟩ := h
    simp only [honest, looks, e]
    exact .inr ⟨trivial, fun g => by simpa using Move.result (g := g) m r e⟩
  · obtain ⟨r, e, hl⟩ := h
    simp only [honest, looks, e, if_pos hl]
    refine .inr ⟨fun _ => trivial, fun g => ?_⟩
    convert Move.read (g := g) m l y r e hl using 1
    · rfl
    · rfl
    · ext z; exact List.mem_singleton

end SeedEngine.Setup.Proof
