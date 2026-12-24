import Graupel.Outside.Witness.GameSpec
import Graupel.Outside.Proof.Values
import Graupel.Outside.Proof.CountTests
import Graupel.Witness.RunWon
/-! The deal, single moves and rounds of the game with light signers, for fixed answers of the oracles -/
noncomputable section
namespace Graupel.Outside.Control
open Classical Finset Common Common.Threshold Form
open Function (update update_self update_of_ne)
open Graupel.Control hiding round asks Plays Conf Shape Player breaker
open Common.Hop (eval fixed_eval noDraw_pure noDraw_call noDraw_bind noDraw_map noDraw_each eval_bind eval_map eval_pure eval_call)

section General
variable {Z α : Type} {V : Z → Type} {g : (z : Z) → V z} {P : α → Prop}
theorem sure_eval {p : Prog Z V α} (h : NoDraw p) : Sure g p (· = eval g p) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact h.elim
  | ask z k ih => exact ih _ (h _)
theorem may_not {p : Prog Z V α} (h : ¬ Sure g p P) : May g p fun a => ¬ P a := by
  induction p with
  | ret a => exact h
  | draw q k ih => obtain ⟨b, u⟩ := not_forall.1 h; exact ⟨b, (Classical.not_imp.1 u).1, ih b (Classical.not_imp.1 u).2⟩
  | ask z k ih => exact ih _ h
theorem sure_support (ν : (z : Z) → PMF (V z)) (full : ∀ z, g z ∈ (ν z).support) (p : Prog Z V α) :
    Sure g p (· ∈ ((Env.random ν).law p).support) := by
  by_contra h
  obtain ⟨r, m, u⟩ := may_random ν full (may_not h) (fun _ => none) nofun
  exact u ((PMF.mem_support_bind_iff _ _ _).2 ⟨_, (PMF.mem_support_pure_iff _ _).2 rfl, (PMF.mem_support_map_iff _ _ _).2 ⟨r, m, rfl⟩⟩)
theorem sure_served {Q Q' σ β : Type} {R : Q → Type} {R' : Q' → Type} {f : (x : Q) → R x} {p : Prog Q R α} {r : (x : Q) → Prog Q' R' (R x)}
    {h : (x : Q') → σ → Prog Z V (R' x × σ)} {s : σ} {j : α → β} (hr : ∀ x, Sure g ((r x).serve h s) (· = (f x, s))) (hp : Sure f p P) :
    Sure g ((j <$> p.via r).serve h s) fun y => ∃ a, P a ∧ y = (j a, s) := by
  rw [serve_map, serve_via]
  exact sure_map.2 ((Sure.serve hr hp).mono fun y u => ⟨y.1, u.1, by rw [u.2]⟩)
end General

variable {Λ : Form} {D : Finset Member} {C : Finset Party} {α β : Type} {g : (z : Oracle ⊕ G) → Form.Ans z}
abbrev left (g : (z : Oracle ⊕ G) → Form.Ans z) (z : Oracle) : z.Ans := g (.inl z)
variable (Λ D) in
abbrev Conf := Config (Λ.scheme D) × List Release.Entry
def host (x : Move (Λ.scheme D)) (w : Conf Λ D) : Prog (Oracle ⊕ G) Form.Ans (x.Reply × Conf Λ D) :=
  (fun r => (r.1, r.2, Λ.entries D w.1 x r.1 ++ w.2)) <$> (Λ.model D).answer x w.1
def Plays (g : (z : Oracle ⊕ G) → Form.Ans z) (p : Player Λ D α) (w : Conf Λ D) (P : α × Conf Λ D → Prop) : Prop :=
  Sure g (p.serve host w) P
variable (D C) in
def start (k : Λ.W.Dealt) (K : Dealt) : Conf Λ D :=
  (⟨⟨K.table, C.toList.map .corrupt⟩, fun i => State.first Λ k.1 (K.state Λ.E Λ.T Λ.N i), k, []⟩, [])
variable (g) in
/-- What the two deals fix. -/
structure Fair (k : Λ.W.Dealt) (K : Dealt) : Prop where
  (law : k ∈ ((Env.random G.dist).law Λ.W.deal).support) (opens : ∃ s, Opens K.table.pk s)
  (handle : K.handle = (Λ.named k.1).hash (.sharing K.table.toPublished Λ.T Λ.N))
  (loads : eval (left g) (load K.table.toPublished) = K.table)
theorem sure_dealt {E : Evaluator} {F : Primitives E} {T N} {g : (z : Oracle) → z.Ans} : Sure g (deal F T N) fun d =>
    ∃ K : Dealt, d = (K.table, K.state E T N) ∧ (∃ s, Opens K.table.pk s) ∧ K.handle = F.hash (.sharing K.table.toPublished T N) ∧
      eval g (load K.table.toPublished) = K.table :=
  fun _ _ _ _ _ hs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨⟨_, _, _, _⟩, rfl, ⟨_, opens_key _ _ hs⟩, rfl, rfl⟩
theorem sure_play {A : Threshold.Adversary (Λ.scheme D) α} {P : α × Conf Λ D → Prop}
    (h : ∀ k K y, Fair g k K → Plays g (A (K.table, y)) (start D C k K) P) : Sure g (Λ.play D C A) P := by
  refine sure_bind.2 (Sure.bind (Sure.via (g := fun z => g (.inr z)) (fun _ => rfl)
    (sure_support G.dist (fun z => by cases z <;> exact PMF.mem_support_uniformOfFintype _) _)) fun k law => ?_)
  refine Sure.bind (Sure.via (g := left g) (fun _ => rfl) sure_dealt) ?_
  rintro _ ⟨K, rfl, a, b, c⟩
  exact h k K _ ⟨law, a, b, c⟩
theorem Plays.bind {p : Player Λ D α} {f : α → Player Λ D β} {w P P'} (h : Plays g p w P)
    (h' : ∀ r, P r → Plays g (f r.1) r.2 P') : Plays g (p >>= f) w P' := sure_serve_bind.2 (Sure.mono h h')
theorem Plays.map {p : Player Λ D α} {f : α → β} {w} {P : β × Conf Λ D → Prop} (h : Plays g p w fun r => P (f r.1, r.2)) :
    Plays g (f <$> p) w P := h.bind fun _ u => u
theorem plays_asks {p : Prog Oracle Oracle.Ans α} {P} (h : Sure (left g) p P) (w : Conf Λ D) :
    Plays g (asks Λ D p) w fun y => P y.1 ∧ y.2 = w := by
  induction p with
  | ret a => exact ⟨h, rfl⟩
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask z k ih => exact ih _ h
theorem plays_runs {x} {p : Code Λ.E α} {P} (h : Sure (answers (Λ.named x) (left g) 0) p P) (w : Conf Λ D) :
    Plays g (runs Λ D x p) w fun y => P y.1 ∧ y.2 = w :=
  plays_asks (h.via (by rintro (_ | _ | _) <;> exact rfl)) w
theorem phi_eq (f x keys) : φ (Λ := Λ) f x keys = answers (Λ.named x) f keys := funext fun c => by cases c <;> rfl
/-- The answers to the calls of party i. -/
def local_ (g : (z : Oracle ⊕ G) → Form.Ans z) (k : Λ.W.Dealt) (i : Party) (u : Λ.State) :=
  ψ (left g) u.entries u.base.secrets.keys fun c => Λ.W.test k.1 (k.2.2 i) c.1 i c.2.1 c.2.2
theorem answer_step {w : Conf Λ D} {i run x} {Q : Output × Λ.State → Prop}
    (ok : ¬ w.1.log.Corrupt i ∧ (Λ.model D).allows w.1.log i run x ∧ (x.isLeft → ∀ t, ¬ w.1.log.Started i run t))
    (h : Sure (local_ g w.1.shared.1 i (w.1.state i)) (Λ.move i run x (w.1.state i)) Q) :
    Sure g (host (.step i run x) w) fun r => ∃ o, Q (o, r.2.1.state i) ∧ r.1 = some (o, notes o) ∧
      r.2.1.log = w.1.log.add (.step i run x o (notes o)) ∧ (∀ j, j ≠ i → r.2.1.state j = w.1.state j) ∧ r.2.1.shared = w.1.shared := by
  refine sure_map.2 ?_
  rw [Model.answer, if_pos ok]
  refine sure_skip fun _ => Sure.bind (P := fun y => ∃ o s, Q (o, s) ∧ y = (((o, notes o), s), w.1.shared)) ?_ ?_
  · refine (sure_served ?_ h).mono fun y ⟨a, u, e⟩ => ⟨a.1, a.2, u, e⟩
    rintro ((z | y | ⟨j, y⟩) | c)
    · exact rfl
    · exact rfl
    · exact rfl
    · refine sure_bind.2 ?_
      show Sure g (_ <$> Λ.serve D _ _ _ _ _ (.test c) _) _
      simp only [Form.serve, Option.elim, if_neg ok.1]
      exact rfl
  · rintro _ ⟨o, s, u, rfl⟩
    exact ⟨o, (congrArg (fun s => Q (o, s)) (dif_pos rfl)).mpr u, rfl, rfl, fun _ ne => dif_neg ne, rfl⟩
theorem plays_shown {a : α} {p : Λ.W.Shown → Player Λ D α} {w : Conf Λ D} {P}
    (h : Plays g (p (Λ.W.shown (· ∈ D) w.1.log.Corrupt w.1.shared.1)) w P) : Plays g (shown Λ D a p) w P := by
  refine sure_serve_bind.2 ?_
  rw [serve_call]
  refine sure_map.2 ?_
  simp only [Model.answer]
  rw [if_pos nofun]
  exact h
/-- The same log, states and records. -/
def Still (w w' : Conf Λ D) : Prop := w'.1.log = w.1.log ∧ w'.1.state = w.1.state ∧ w'.1.shared.1 = w.1.shared.1
theorem plays_each {n : ℕ} {f : Fin n → Player Λ D α} {v : Fin n → α} {w : Conf Λ D}
    (h : ∀ i w', Still w w' → Plays g (f i) w' fun r => r.1 = v i ∧ Still w r.2) {w'} (s : Still w w') :
    Plays g (each n f) w' fun r => r.1 = v ∧ Still w r.2 := by
  induction n generalizing w' with
  | zero => exact ⟨Subsingleton.elim .., s⟩
  | succ n ih =>
    refine (h 0 w' s).bind fun r u => (ih (fun i => h i.succ) u.2).bind fun r' u' => ⟨?_, u'.2⟩
    funext i
    exact Fin.cases u.1 (congrFun u'.1) i
theorem quiet_evaluate (γ x) : NoDraw (Λ.evaluate γ x) :=
  noDraw_bind (p := load γ.pub) (fun _ _ _ => trivial) fun _ => noDraw_bind (quiet_blocks _ _) fun _ =>
    noDraw_bind (quiet_output _ _ _) fun _ => noDraw_pure _
variable (g D) in
/-- The answers of the evaluators. -/
def heard (k : Λ.W.Dealt) (γ : Group Λ.W.Entries) (x : Query) : Answers Λ := fun e =>
  if e ∈ Λ.lists.members ∧ e ∉ D then (eval (left g) (Λ.evaluate γ x)).2.map fun y => (y.1, Λ.W.vouch (k.2.1 e) e y.2) else none
theorem plays_asked (γ x) {w w' : Conf Λ D} (s : Still w w') :
    Plays g (asked Λ D γ x) w' fun r => r.1 = heard D g w.1.shared.1 γ x ∧ Still w r.2 := by
  refine plays_each (fun e v s => Plays.map ?_) s
  show Sure g (Prog.serve _ (call _) _) _
  rw [serve_call]
  refine sure_map.2 ?_
  simp only [Model.answer]
  rw [if_pos nofun]
  refine sure_map.2 (sure_map.2 ?_)
  simp only [Form.serve, heard]
  split_ifs
  · refine Sure.next (Sure.via (g := left g) (fun _ => rfl) (sure_eval (quiet_evaluate γ x))) ?_
    rcases eval (left g) (Λ.evaluate γ x) with ⟨l, _ | y⟩
    · exact ⟨rfl, s⟩
    · exact ⟨by rw [← s.2.2]; rfl, s⟩
  · exact ⟨rfl, s⟩

/-! ## Rounds -/
theorem allows_short {w : Log (Λ.scheme D)} (h : w.events.length < 2 ^ 40) (i run x) : (Λ.model D).allows w i run x := by
  have few (w : Log (Λ.scheme D)) : Λ.started D w ≤ w.events.length * 8 ∧ (Λ.attempts D w).ncard ≤ w.events.length * 56 := by
    constructor
    · refine (List.sum_le_card_nsmul _ 8 fun n m => ?_).trans (by simp)
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 m
      split
      · exact Fin.is_lt _
      · omega
    · let f : Event (Λ.scheme D) × Attempt → Digest × Attempt := fun y => (match y.1 with
        | .step _ _ (.inl (.sign ⟨_, _, _, .inr b⟩)) .. => b.1 | _ => 0, y.2)
      refine (Set.ncard_le_ncard (t := ↑((w.events.toFinset ×ˢ univ).image f)) ?_).trans ?_
      · rintro ⟨rid, a⟩ ⟨i, run, ⟨h, s, m, _⟩, I, ⟨o, n, e⟩, rfl, -⟩
        exact mem_coe.2 (mem_image.2 ⟨(_, a), mem_product.2 ⟨List.mem_toFinset.2 e, mem_univ _⟩, rfl⟩)
      · rw [Set.ncard_coe_finset]
        exact card_image_le.trans (by simpa using List.toFinset_card_le _)
  have := few (w.add (.step i run x Output.refused []))
  simp only [Log.add, List.length_cons] at this
  exact ⟨this.1.trans (by omega), this.2.trans (by omega)⟩
/-- The log has at most n events, the corrupt parties are those of C, and each run that was started has a number under m. -/
structure Shape (pub : Table) (C : Finset Party) (n m : ℕ) (w : Log (Λ.scheme D)) : Prop where
  (pub : w.pub = pub) (short : w.events.length ≤ n) (corrupt : ∀ i, w.Corrupt i ↔ i ∈ C)
  (started : ∀ i run c, w.Started i run c → run < m)
variable {pub : Table} {n m run : ℕ} {x : Party → Command types ⊕ Input × Λ.Added}
theorem corrupt_add {w : Log (Λ.scheme D)} {i j y o m} : (w.add (.step j run y o m)).Corrupt i ↔ w.Corrupt i := by
  simp [Log.Corrupt, Log.add]
theorem shape_start (k : Λ.W.Dealt) (K) : Shape K.table C 128 0 (start D C k K).1.log :=
  ⟨rfl, by simpa [start] using card_le_univ C, fun i => by simp [Log.Corrupt, start], fun _ _ _ ⟨_, _, e⟩ => by simp [start] at e⟩
theorem round_steps (l : List Party) (nd : l.Nodup) {w : Conf Λ D} (h : Shape pub C n m w.1.log) (lt : run < m) (clean : ∀ j ∈ l, j ∉ C)
    (fresh : ∀ j ∈ l, (x j).isLeft → ∀ c, ¬ w.1.log.Started j run c) (small : n + l.length ≤ 2 ^ 40)
    {Q : Party → Output × Λ.State → Prop}
    (spec : ∀ j ∈ l, Sure (local_ g w.1.shared.1 j (w.1.state j)) (Λ.move j run (x j) (w.1.state j)) (Q j)) :
    Plays g (round Λ D run x l) w fun r => Shape pub C (n + l.length) m r.2.1.log ∧ r.2.1.shared = w.1.shared ∧
      (∀ j ∈ l, ∃ o, r.1 j = some o ∧ Q j (o, r.2.1.state j) ∧ .step j run (x j) o (notes o) ∈ r.2.1.log.events) ∧
      (∀ j ∉ l, r.1 j = none ∧ r.2.1.state j = w.1.state j) ∧ w.1.log.events ⊆ r.2.1.log.events := by
  induction l generalizing w n with
  | nil => exact ⟨h, rfl, nofun, fun _ _ => ⟨rfl, rfl⟩, fun _ => id⟩
  | cons j l ih =>
    obtain ⟨out, nd⟩ := List.nodup_cons.1 nd
    have other {i} (m : i ∈ l) : i ≠ j := fun e => out (e ▸ m)
    refine Sure.bind (answer_step ⟨fun c => clean j (.head _) ((h.corrupt j).1 c),
      allows_short (by have := h.short; simp at small; omega) .., fresh j (.head _)⟩ (spec j (.head _))) ?_
    rintro ⟨y, w'⟩ ⟨o, q, rfl, log, same, shared⟩
    dsimp only at q log same shared
    have h' : Shape pub C (n + 1) m w'.1.log := log ▸ ⟨h.pub, Nat.succ_le_succ h.short, fun i => corrupt_add.trans (h.corrupt i),
      fun _ _ c s => (Counts.begun_add.1 s).elim (h.started _ _ _) fun e => e.2.1 ▸ lt⟩
    refine Plays.map (Sure.mono (ih (w := w') nd h' (fun i m => clean i (.tail _ m))
      (fun i m u c s => (Counts.begun_add.1 (log ▸ s)).elim (fresh i (.tail _ m) u c) fun e => other m e.1)
      (by simp at small ⊢; omega) fun i m => by rw [same i (other m), shared]; exact spec i (.tail _ m)) ?_)
    rintro r ⟨sh, sh', a, b, c⟩
    rw [log] at c
    refine ⟨by simpa [Nat.add_assoc, Nat.add_comm 1] using sh, sh'.trans shared, fun i m => ?_, fun i m => ?_, fun e m => c (.tail _ m)⟩
    · rcases List.mem_cons.1 m with rfl | m
      · exact ⟨o, update_self .., (b i out).2 ▸ q, c (.head _)⟩
      · obtain ⟨o, e, u⟩ := a i m
        exact ⟨o, (update_of_ne (other m) ..).trans e, u⟩
    · have ne : i ≠ j := fun e => m (e ▸ .head _)
      have u := b i fun u => m (.tail _ u)
      exact ⟨(update_of_ne ne ..).trans u.1, u.2.trans (same i ne)⟩
/-- One round with all signers. A command starts the run m, and a message goes to an earlier run. -/
theorem round_all {S : Finset Party} {w : Conf Λ D} {m'} (h : Shape pub C n m w.1.log) (small : n ≤ 2 ^ 30) (good : ∀ j ∈ S, j ∉ C)
    (le : m ≤ m') (lt : run < m') (fresh : ∀ j, (x j).isLeft → m ≤ run) {Q : Party → Output × Λ.State → Prop}
    (spec : ∀ j ∈ S, Sure (local_ g w.1.shared.1 j (w.1.state j)) (Λ.move j run (x j) (w.1.state j)) (Q j)) :
    Plays g (round Λ D run x S.toList) w fun r => Shape pub C (n + 128) m' r.2.1.log ∧ r.2.1.shared = w.1.shared ∧
      (∀ j ∈ S, ∃ o, r.1 j = some o ∧ Q j (o, r.2.1.state j) ∧ .step j run (x j) o (notes o) ∈ r.2.1.log.events) ∧
      (∀ j ∉ S, r.1 j = none ∧ r.2.1.state j = w.1.state j) ∧ w.1.log.events ⊆ r.2.1.log.events := by
  have len : S.toList.length ≤ 128 := by simpa using card_le_univ S
  refine Sure.mono (round_steps S.toList S.nodup_toList ⟨h.pub, h.short, h.corrupt, fun _ _ _ s => (h.started _ _ _ s).trans_le le⟩ lt
    (fun j m => good j (mem_toList.1 m)) (fun j _ u c s => absurd (h.started _ _ _ s) (not_lt.2 (fresh j u))) (by omega)
    fun j m => spec j (mem_toList.1 m)) ?_
  rintro r ⟨a, b, c, d, e⟩
  exact ⟨⟨a.pub, a.short.trans (by omega), a.corrupt, a.started⟩, b, fun j m => c j (mem_toList.2 m),
    fun j m => d j (mt mem_toList.1 m), e⟩

/-! ## The forger -/
theorem won : Won := fun Λ D C msg count few => by
  refine ⟨fun _ => ⟨⟨Nat.le_add_left 1 3, fun _ => ⟨Nat.le_add_left 1 2, fun _ => ⟨Nat.le_add_left 1 1, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩,
    ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩,
    ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩⟩, chance_one _ fun g => ?_⟩
  refine sure_bind.2 (sure_play fun k K _ fair => ?_)
  have first : Sure (left g) (digest (fun x => call (Oracle.H x)) K.table.pk msg) (· = Graupel.Control.digestOf (left g) K.table.pk msg) := rfl
  refine Sure.mono (plays_asks (P := (· = forged Λ.T Λ.N (left g) K.table.pk msg))
    (first.next ((sure_ask _).next ((sure_ask _).next (sure_pure.2 rfl)))) _) ?_
  rintro _ ⟨e, e'⟩
  rw [e, e']
  have h := shape_start (D := D) (C := C) k K
  generalize (start D C k K) = w at h
  have honest (a c) : (Λ.model D).Honest w.1.log a c ↔ c ∉ C := by simp [Model.Honest, Log.Party, Form.scheme, Form.model, ← h.corrupt]
  have none {i r c} : ¬ w.1.log.Started i r c := fun s => Nat.not_lt_zero _ (h.started _ _ _ s)
  have short {key} {P : Party → Prop} (no : ∀ c, ¬ P c) : ¬ (Λ.model D).Enough w.1.log ⟨key, committee Λ.T Λ.N⟩ P := fun enough =>
    (few.trans_le (le_trans enough (card_le_card fun c m =>
      not_not.1 ((honest ..).not.1 ((mem_filter.1 m).2.resolve_left (no c)))))).false
  have new {did : Party → Request types → Prop} (no : ∀ c r, ¬ did c r) :
      (Λ.model D).New w.1.log did true 4 (forged Λ.T Λ.N (left g) K.table.pk msg) := fun a l => by
    cases l with
    | first => exact fun ⟨r, _, enough, _⟩ => short (fun c => no c r) enough
    | next _ _ _ s => obtain ⟨i, -, r, aux, s, -⟩ := s; exact (none s).elim
  have valid : Sure g (accepts (fun x => call (R := Form.Ans) (Sum.inl (Oracle.H x))) 55 K.table.pk msg
      (forged Λ.T Λ.N (left g) K.table.pk msg).sig) id := by
    have := Sure.via (g' := g) (r := fun z => call (R := Form.Ans) (Sum.inl z)) (fun _ => rfl) (forged_accepted (T := Λ.T) (N := Λ.N) (msg := msg) fair.opens)
    rwa [via_accepts'] at this
  refine sure_map.2 (sure_map.2 (valid.mono fun _ v => ⟨⟨v, .inl (h.pub ▸ rfl), fun a l => ?_⟩, ?_⟩))
  · have : a = ⟨K.table.pk, committee Λ.T Λ.N⟩ := by
      induction l with
      | first => rfl
      | next _ s ih => obtain ⟨aux, s⟩ := s; exact (short (fun c ⟨i, _, r, s⟩ => none s) (ih ▸ s)).elim
    rw [this]
    exact (card_le_card fun c m => not_not.1 ((honest ..).not.1 (mem_filter.1 m).2)).trans_lt few
  · cases count
    · exact fun y => new fun _ _ ⟨_, _, _, s, _⟩ => none s
    · exact fun y => new fun _ _ ⟨_, _, _, _, _, _, s, _⟩ => none s
    · exact fun y z => new fun _ _ ⟨_, _, s, _⟩ => none s
end Graupel.Outside.Control
