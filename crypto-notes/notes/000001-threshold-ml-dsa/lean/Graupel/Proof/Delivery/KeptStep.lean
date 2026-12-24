import Graupel.Statement.Delivery.Kept
open Common
/-! # Graupel: a step with kept streams is a step without them -/
noncomputable section
namespace Graupel.Luck.Keeping
open Classical Finset Function Common Common.Threshold
open Common (via_pure via_bind via_map via_call via_sample via_each via_ite)
variable {E : Evaluator} {α α' β β' : Type} {n : ℕ}
set_option maxRecDepth 8000

/-- A call without the kept streams. -/
def lower : (x : Call (keeping E)) → Code E x.Ans
  | .oracle z => oracle z
  | .hash x => hash (forget x)
  | .prf j x => call (Call.prf j x)
/-- The program p is p' without the kept streams, and f takes them out of the result. -/
def Drops (f : α' → α) (p' : Code (keeping E) α') (p : Code E α) : Prop := f <$> p'.via lower = p
namespace Drops
variable {f : β' → β} {g : α' → α} {p' q' : Code (keeping E) α'} {p q : Code E α}
theorem pure {a b} (h : g a = b) : Drops (E := E) g (Pure.pure a) (Pure.pure b) := congrArg Prog.ret h
theorem bind {k' : α' → Code (keeping E) β'} {k : α → Code E β} (h : Drops g p' p) (hk : ∀ a, Drops f (k' a) (k (g a))) :
    Drops f (p' >>= k') (p >>= k) := by
  rw [← h, Drops, via_bind, _root_.map_bind, bind_map_left]
  exact congrArg _ (funext hk)
theorem next {p' : Code (keeping E) α} {k' : α → Code (keeping E) β'} {k : α → Code E β} (h : Drops id p' p)
    (hk : ∀ a, Drops f (k' a) (k a)) : Drops f (p' >>= k') (p >>= k) := h.bind hk
theorem map {k' : α' → β'} {k : α → β} (h : Drops g p' p) (hk : ∀ a, f (k' a) = k (g a)) : Drops f (k' <$> p') (k <$> p) := by
  rw [← h, Drops, via_map, Functor.map_map, Functor.map_map]
  exact congrArg (· <$> _) (funext hk)
theorem onto {p' : Code (keeping E) α} {k' : α → β'} {k : α → β} (h : Drops id p' p) (hk : ∀ a, f (k' a) = k a) :
    Drops f (k' <$> p') (k <$> p) := h.map hk
theorem ite {c' c : Prop} {_ : Decidable c'} {_ : Decidable c} (hc : c' ↔ c) (h : Drops g p' p) (h' : Drops g q' q) :
    Drops g (if c' then p' else q') (if c then p else q) := by
  by_cases u : c
  · rwa [if_pos u, if_pos (hc.2 u)]
  · rwa [if_neg u, if_neg (mt hc.1 u)]
theorem each {p' : Fin n → Code (keeping E) α'} {p : Fin n → Code E α} (h : ∀ k, Drops g (p' k) (p k)) :
    Drops (g ∘ ·) (Common.each n p') (Common.each n p) := by
  induction n with
  | zero => exact pure (funext fun k => k.elim0)
  | succ n ih =>
    refine (h 0).bind fun a => (ih fun k => h k.succ).bind fun v => pure ?_
    exact funext fun k => Fin.cases rfl (fun _ => rfl) k
theorem all {p' : Fin n → Code (keeping E) α} {p : Fin n → Code E α} (h : ∀ k, Drops id (p' k) (p k)) :
    Drops id (Common.each n p') (Common.each n p) := each h
theorem forEach {m : β' → β} {L : Fin n → Option β'} {k' : Fin n → β' → Code (keeping E) α'} {k : Fin n → β → Code E α}
    (h : ∀ i v, Drops g (k' i v) (k i (m v))) :
    Drops (fun y i => (y i).map g) (Graupel.forEach L k') (Graupel.forEach (fun i => (L i).map m) k) := by
  refine each (g := Option.map g) fun i => ?_
  dsimp only
  cases L i
  · exact pure rfl
  · exact (h ..).map fun _ => rfl
theorem forAll {m : β' → β} {L : Fin n → Option β'} {k' : Fin n → β' → Code (keeping E) α} {k : Fin n → β → Code E α}
    (h : ∀ i v, Drops id (k' i v) (k i (m v))) : Drops id (Graupel.forEach L k') (Graupel.forEach (fun i => (L i).map m) k) := by
  refine all fun i => ?_
  dsimp only
  cases L i
  · exact pure rfl
  · exact (h ..).onto fun _ => rfl
theorem same {L : Fin n → Option β} {k' : Fin n → β → Code (keeping E) α} {k : Fin n → β → Code E α}
    (h : ∀ i v, Drops id (k' i v) (k i v)) : Drops id (Graupel.forEach L k') (Graupel.forEach L k) := by
  refine all fun i => ?_
  cases L i
  · exact pure rfl
  · exact (h ..).onto fun _ => rfl
theorem oracle (z) : Drops (E := E) id (Graupel.oracle z) (Graupel.oracle z) := (id_map _).trans (via_call ..)
theorem hash (x) : Drops (E := E) id (Graupel.hash x) (Graupel.hash (forget x)) := (id_map _).trans (via_call ..)
theorem prf (j x) : Drops (E := E) id (call (Call.prf j x)) (call (Call.prf j x)) := (id_map _).trans (via_call ..)
theorem sample (q : PMF α) : Drops (E := E) id (Common.sample q) (Common.sample q) := (id_map _).trans (via_sample ..)
theorem coins (p string u x) : Drops (E := E) id (Graupel.coins p string u x) (Graupel.coins p string u x) := prf ..
theorem pad (p S m x) : Drops (E := E) id (Graupel.pad p S m x) (Graupel.pad p S m x) := by
  refine onto (all fun _ => ?_) fun _ => rfl
  exact ite Iff.rfl (prf ..) (pure rfl)
theorem openAll (S) {c' : Party → Opener → Code (keeping E) (Digest × α)} {c : Party → Opener → Code E (Digest × α)}
    (h : ∀ j o, Drops id (c' j o) (c j o)) (L r) : Drops id (Graupel.openAll S c' L r) (Graupel.openAll S c L r) := by
  refine onto (all fun _ => ?_) fun _ => rfl
  exact ite Iff.rfl ((h ..).onto fun _ => rfl) (pure rfl)
theorem shake (x) : Drops (E := E) id (Graupel.shake x) (Graupel.shake x) := oracle _
theorem digest (pk msg) : Drops (E := E) id (Common.digest Graupel.shake pk msg) (Common.digest Graupel.shake pk msg) := by
  refine next (shake _) fun _ => next (shake _) fun _ => pure rfl
theorem gated (p S view r) : Drops (E := E) id (Graupel.gated p S view r) (Graupel.gated p S view r) := by
  refine next (same fun _ _ => ?_) fun _ => next (same fun _ _ => ?_) fun _ => onto (same fun _ _ => ?_) fun _ => rfl
  exacts [prf .., prf .., (oracle _).onto fun _ => rfl]
theorem pickChallenge (A μ w) : Drops (E := E) id (Graupel.pickChallenge A μ w) (Graupel.pickChallenge A μ w) := by
  refine next (all fun _ => ?_) fun _ => next (all fun _ => ?_) fun _ => pure rfl
  exacts [shake _, (shake _).onto fun _ => rfl]
end Drops

def block (b : (keeping E).Block) : E.Block := b.1
def kept (k : Kept (keeping E)) : Kept E := ⟨k.string, k.block.1, k.y, k.opener⟩
def batch : Batch (keeping E) → Batch E
  | .committed t L => .committed t fun a => (L a).map (Prod.map kept id)
  | .ready t view x L => .ready t view x fun a => (L a).map kept
  | .dropped => .dropped
def run : Run (keeping E) → Run E
  | .idle => .idle
  | .coinCommitted t string tid r c => .coinCommitted t string tid r c
  | .coinOpened t string tid r L => .coinOpened t string tid r L
  | .bound rid => .bound rid
  | .opened t rid view μ x L => .opened t rid view μ x fun a => (L a).map kept
  | .told t rid view L => .told t rid view fun a => (L a).map (Prod.map kept id)
def state (s : State (keeping E)) : State E := ⟨s.secrets, fun r => run (s.run r), fun d => (s.batch d).map batch⟩
theorem state_put (s : State (keeping E)) (r x) : state (s.put r x) = (state s).put r (run x) :=
  congrArg (fun f => (⟨s.secrets, f, _⟩ : State E)) (comp_update run s.run r x)
theorem state_store (s : State (keeping E)) (d x) : state (s.store d x) = (state s).store d (batch x) :=
  congrArg (fun f => (⟨s.secrets, _, f⟩ : State E)) (comp_update (Option.map batch) s.batch d (some x))
theorem state_alive (s : State (keeping E)) (d) : s.Alive d ↔ (state s).Alive d := by
  unfold State.Alive state
  dsimp only
  rcases s.batch d with _ | _ | _ | _ <;> simp [batch]
theorem commitW (p S string rid a b) :
    Drops (E := E) (Prod.map kept id) (Graupel.commitW p S string rid a b) (Graupel.commitW p S string rid a (block b)) :=
  (Drops.coins ..).next fun _ => (Drops.coins ..).next fun _ => (Drops.pad ..).next fun _ => (Drops.coins ..).next fun _ =>
    (Drops.oracle _).next fun _ => .pure rfl
theorem shareValue (p S view a k) :
    Drops (E := E) id (Graupel.shareValue p S view a k) (Graupel.shareValue p S view a (Prod.map kept id k)) :=
  (Drops.hash _).next fun _ => (Drops.coins ..).next fun _ => (Drops.pad ..).onto fun _ => rfl
theorem shareResponse (p S rid view a k) : Drops (E := E) id (Graupel.shareResponse p S rid view a k)
    (Graupel.shareResponse p S rid view a (Prod.map (Prod.map kept id) id k)) := by
  obtain ⟨⟨k, ct, c⟩, v'⟩ := k
  refine (Drops.hash _).next fun _ => (Drops.all fun _ => ?_).next fun _ => (Drops.hash _).next fun _ =>
    (Drops.hash _).next fun _ => (Drops.all fun _ => ?_).next fun _ => (Drops.coins ..).next fun _ =>
    (Drops.coins ..).next fun _ => (Drops.coins ..).next fun _ => (Drops.oracle _).next fun _ => (Drops.pad ..).next fun _ =>
    (Drops.pad ..).next fun _ => .pure rfl
  exacts [.hash _, .oracle _]
theorem hashed (l : List (keeping E).Block) :
    Drops (E := E) id (l.mapM fun b => hash (.block b)) ((l.map block).mapM fun b => hash (.block b)) := by
  induction l with
  | nil => exact .pure rfl
  | cons b l ih =>
    rw [List.map_cons, List.mapM_cons, List.mapM_cons]
    exact (Drops.hash _).next fun _ => ih.next fun _ => .pure rfl
abbrev result : Output × State (keeping E) → Output × State E := Prod.map id state
theorem stepped (s : State (keeping E)) (r x) : Drops result (step s r x) (step (state s) r x) := by
  have refuse : Drops (E := E) result (pure (Output.refused, s)) (pure (.refused, state s)) := .pure rfl
  have stop : Drops (E := E) result (pure (Output.dropped, s.put r .idle)) (pure (.dropped, (state s).put r .idle)) :=
    .pure (congrArg _ (state_put ..))
  have drop (rid) : Drops (E := E) result (pure (Output.dropped, (s.put r .idle).store rid .dropped))
      (pure (.dropped, ((state s).put r .idle).store rid .dropped)) :=
    .pure (congrArg _ ((state_store ..).trans (by rw [state_put]; rfl)))
  have eb (d) : (state s).batch d = (s.batch d).map batch := rfl
  unfold step
  rw [show (state s).run r = run (s.run r) from rfl, show (state s).secrets = s.secrets from rfl]
  dsimp only
  rcases s.run r with _ | ⟨t, string, tid, o, c⟩ | ⟨t, string, tid, own, L⟩ | rid | ⟨t, rid, view, μ, y, K⟩ | ⟨t, rid, view, K⟩ <;>
    rcases x with t' | ⟨signers, rid', I, msg⟩ | L' | o' | y' | o' | v' <;> dsimp only [run] <;> try exact refuse
  · exact .ite Iff.rfl ((Drops.sample _).next fun _ => (Drops.hash _).next fun _ => (Drops.coins ..).next fun _ =>
      (Drops.oracle _).next fun _ => .pure (congrArg _ (state_put ..))) refuse
  · rw [eb]
    rcases s.batch rid' with _ | _ | ⟨t, view, y, K⟩ | _ <;> try exact refuse
    refine .ite (by simp) ((Drops.digest ..).next fun μ => (Drops.hash _).next fun view' => ?_) refuse
    have taken (a) : ((if a ∈ I then (K a).map kept else none).map (·.opener)) = (if a ∈ I then K a else none).map (·.opener) := by
      split_ifs
      · cases K a <;> rfl
      · rfl
    dsimp only
    rw [funext taken]
    refine (Drops.gated ..).next fun z => .pure (congrArg _ ((state_store ..).trans ?_))
    rw [state_put]
    simp only [run, batch, apply_ite (Option.map kept), Option.map_none]
  · exact .ite Iff.rfl (.pure (congrArg _ (state_put ..))) stop
  · refine .ite Iff.rfl stop (.next (.openAll _ (fun _ _ => ?_) ..) fun z => ?_)
    · exact .oracle _
    rcases z with _ | pieces
    · exact stop
    refine (Drops.oracle _).next fun coin => .next (.all fun _ => .next ?_ fun _ => ?_) fun α => ?_
    iterate 2 exact .oracle _
    have blocks : (List.ofFn fun b => E.eval s.secrets.table (α b)) =
        (List.ofFn fun b => (keeping E).eval s.secrets.table (α b)).map block := by rw [List.map_ofFn]; rfl
    rw [blocks]
    generalize (List.ofFn fun b => (keeping E).eval s.secrets.table (α b)) = l
    refine (Drops.hash _).next fun _ => (hashed l).next fun _ => (Drops.hash _).next fun rid => .ite ?_ ?_ stop
    · rw [eb, Option.map_eq_none_iff, List.forall_mem_map]; rfl
    · simp only [List.getElem?_map]
      refine Drops.bind (Drops.forEach (m := block) fun _ _ => commitW ..) fun z => ?_
      refine Drops.pure (Prod.ext ?_ ((state_store ..).trans ?_))
      · exact congrArg (Output.commitments rid) (funext fun a => by beta_reduce; cases z a <;> rfl)
      · rw [state_put]
        exact congrArg (fun L => State.store _ _ (.committed t L)) (funext fun a => by beta_reduce; cases z a <;> rfl)
  · rw [eb]
    rcases s.batch rid with _ | ⟨t, K⟩ | _ | _ <;> try exact refuse
    refine .ite (forall_congr' fun a => by beta_reduce; cases K a <;> rfl) ((Drops.hash _).onto fun view =>
      congrArg _ ((state_store ..).trans ?_)) (drop rid)
    rw [state_put]
    exact congrArg (fun L => State.store _ _ (.ready t view y' L)) (funext fun a => by beta_reduce; cases K a <;> rfl)
  · refine .ite (not_congr (state_alive ..)) refuse (.ite (not_congr (forall_congr' fun a => by beta_reduce; cases K a <;> simp [kept]))
      (drop rid) (.next (.forAll fun _ _ => .next (.openAll _ (fun _ _ => ?_) ..) fun z => ?_) fun c =>
        .ite Iff.rfl (drop rid) ((Drops.hash _).next fun view' => ?_)))
    · exact .oracle _
    · rcases z with _ | z
      · exact .pure rfl
      · exact (Drops.pickChallenge ..).onto fun _ => rfl
    · have live : (fun a => (do pure (← (K a).map kept, ← (c a).join.join) : Option (Kept E × Pick))) =
          fun a => (do pure (← K a, ← (c a).join.join) : Option (Kept (keeping E) × Pick)).map (Prod.map kept id) :=
        funext fun a => by beta_reduce; cases K a <;> cases (c a).join.join <;> rfl
      rw [live]
      refine .onto (.forAll fun _ _ => ?_) fun _ => Prod.ext rfl ?_
      exacts [shareValue .., state_put ..]
  · refine .ite (not_congr (state_alive ..)) refuse (.ite (by simp) (drop rid) ((Drops.hash _).next fun view' => ?_))
    have live : (fun a => (do pure (← (K a).map (Prod.map kept id), ← v' a) : Option ((Kept E × Pick) × Fin P4))) =
        fun a => (do pure (← K a, ← v' a) : Option ((Kept (keeping E) × Pick) × Fin P4)).map (Prod.map (Prod.map kept id) id) :=
      funext fun a => by beta_reduce; cases K a <;> cases v' a <;> rfl
    rw [live]
    refine .onto (.forAll fun _ _ => ?_) fun _ => Prod.ext rfl ?_
    exacts [shareResponse .., state_put ..]
end Graupel.Luck.Keeping
