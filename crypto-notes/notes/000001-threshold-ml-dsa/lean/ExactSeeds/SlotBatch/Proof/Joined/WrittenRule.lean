import ExactSeeds.SlotBatch.Proof.Joined.WrittenCare
import ExactSeeds.SlotBatch.Statement.Written
import ExactSeeds.Proof.RedrawRule
/-! # The game over the ideal engine under two rules that differ in their coins -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Lined
open Classical Finset Function Common Protocol
open ExactSeeds.Proof.Batch (lifted IsGo Along host_over host_go true_go held_ext several_right many went Ready)

variable {Q₀ Q τ : Type} {R₀ : Q₀ → Type} {R : Q → Type} {Γ : Profile} {ρ : Rule} {c : ρ.Z → Made → PMF ρ.Coins}

/-- Both coins agree on the values `z`, for all new parts and summands that a batch on the request `r` can draw. -/
def Agree (c : ρ.Z → Made → PMF ρ.Coins) {N : ℕ} (r : BatchReq N) (z : ρ.Z) : Prop :=
  ∀ m : Made, m.kept ∈ (many r.kept (nonce 3) 0).support → m.fresh ∈ (many r.fresh (nonce 2) 0).support →
    m.gates ∈ (many r.gates (unif Gate) 0).support → c z m = ρ.coins z m
/-- The requests named so far, and the test that a batch goes on with values on which the coins agree. -/
def goes (c : ρ.Z → Made → PMF ρ.Coins) (Q₀ : Type) (N : ℕ) : Watch (Q₀ ⊕ Ask N ρ) (List (BatchReq N)) where
  ok | .inr (.go b z _), l => ∀ r ∈ l[b]?, Agree c r z | _, _ => True
  next | .inr (.name r), l => l ++ [r] | _, l => l

def firstValues (v : Values Q R Γ.N (recoin ρ c) τ) : Values Q R Γ.N ρ τ :=
  ⟨v.go, v.spoil, v.settle, v.top, v.shift, v.mark, v.low, v.band, v.release⟩
def secondHeld (h : Held ρ) : Held (recoin ρ c) := ⟨h.kept, h.fresh, h.gate, h.parts, h.slot, h.spoils⟩
theorem host_ask (v : Values Q R Γ.N (recoin ρ c) τ) (C : Finset (Fin Γ.N)) (cap : ℕ) (up : (y : Q₀) → Prog Q R (R₀ y))
    (hash : Bytes → Prog Q R Out) (pk : Online.Key) (x : Ask Γ.N ρ) (st : State Γ.N τ) :
    host Γ ρ C cap up hash pk (firstValues v) (.inr x) st =
      Prod.map (reanswer ρ c) id <$> host Γ (recoin ρ c) C cap up hash pk v (.inr (reask ρ c x)) st := by
  cases x with
  | approve | name | restart => rfl
  | join i b | verdict i b p | closeRun i n =>
    simp only [host, reask]
    split
    · rw [apply_ite (Functor.map _)]; rfl
    · rfl
  | go b z named =>
    simp only [host, reask]
    split
    · rw [apply_ite (Functor.map _), map_bind]; rfl
    · rfl
  | spoil b =>
    simp only [host, reask]
    split
    · rw [map_bind]; rfl
    · rfl
  | start i r =>
    simp only [host, reask]
    rw [apply_ite (Functor.map _), apply_ite (Functor.map _), Functor.map_map]
    rfl
  | approved i n =>
    simp only [host, reask]
    split
    · rw [apply_ite (Functor.map _), Functor.map_map]; rfl
    · rfl
  | top | closeAttempt | drop =>
    simp only [host, reask]
    rw [apply_ite (Functor.map _)]; rfl
  | look r w a e =>
    simp only [host, reask]
    rw [apply_ite (Functor.map _)]
    refine if_congr Iff.rfl ?_ rfl
    rw [map_bind]
    refine congrArg _ (funext fun c => ?_)
    split
    all_goals simp only [apply_ite (Functor.map _), map_bind, map_pure]
    all_goals rfl
  | reply i n y =>
    simp only [host, reask]
    split
    · rw [apply_ite (Functor.map _)]
      refine if_congr Iff.rfl rfl ?_
      rw [map_bind]
      refine congrArg _ (funext fun c => ?_)
      rw [apply_ite (Functor.map _)]
      refine if_congr Iff.rfl ?_ rfl
      split
      all_goals simp only [map_bind, map_pure]
      all_goals rfl
    · rfl
theorem along_second (σ : Slots) (A : Mat) (s : Pair) : Along (Q := Q) (R := R) (secondHeld (c := c)) (trueValues Γ.N ρ σ A s)
    (firstValues (trueValues Γ.N (recoin ρ c) σ A s)) := by
  constructor <;> intros <;> rfl
theorem go_second {r : BatchReq Γ.N} {z : ρ.Z} (e : Agree c r z) (σ : Slots) (A : Mat) (s : Pair) (b named) (h : Held ρ) :
    ((trueValues (Q := Q) (R := R) Γ.N (recoin ρ c) σ A s).go b r z named (secondHeld h)).Same
      (secondHeld <$> (trueValues Γ.N ρ σ A s).go b r z named h) := by
  refine (Prog.Same.of_eq (true_go ..)).trans (.trans ?_ (.of_eq (congrArg _ (true_go (ρ := ρ) ..)).symm))
  simp only [map_bind, map_pure]
  refine several_right _ _ _ fun k hk => several_right _ _ _ fun f hf => several_right _ _ _ fun g hg => .of_eq ?_
  refine (congrArg (sample · >>= _) (e _ hk hf hg)).trans ?_
  refine congrArg _ (funext fun ω => congrArg _ (funext fun ζ => congrArg _ (held_ext rfl rfl rfl rfl (funext fun x => ?_) rfl)))
  refine if_congr Iff.rfl (funext fun P => funext fun j => ?_) rfl
  cases P <;> rfl

/-! ## The requests in the state -/

abbrev reqs (st : State Γ.N τ) : List (BatchReq Γ.N) := st.batches.map (·.req)
theorem reqs_set {l : List (Batch Γ.N)} {b : ℕ} {B B' : Batch Γ.N} (e : l[b]? = some B) (r : B'.req = B.req) :
    (l.set b B').map (·.req) = l.map (·.req) := by
  refine List.ext_getElem? fun i => ?_
  rw [List.map_set, List.getElem?_set]
  split_ifs with a l'
  · subst a; simp [e, r]
  · subst a; simp only [List.length_map, not_lt] at l'; simp [List.getElem?_eq_none l']
  · rfl
theorem settle_batches (v : Values Q R Γ.N ρ τ) (r : RunReq Γ.N) (st : State Γ.N τ) :
    Safe (fun _ => True) (fun st' => st'.batches = st.batches) (settle Γ ρ v r st) := by
  unfold settle
  suffices ∀ (l : List Name) (s : State Γ.N τ), s.batches = st.batches → Safe (fun _ => True) (fun st' => st'.batches = st.batches)
      (l.foldlM _ s) from this _ _ rfl
  intro l
  induction l with
  | nil => exact fun s e => e
  | cons a l ih =>
    intro s e
    rw [List.foldlM_cons]
    refine Safe.bind (mid := fun s' => s'.batches = st.batches) ?_ ih
    exact Safe.ite (fun _ => (Safe.trivial _).seq fun _ => e) fun _ => e
theorem host_reqs (v : Values Q R Γ.N ρ τ) (C : Finset (Fin Γ.N)) (cap : ℕ) (up : (y : Q₀) → Prog Q R (R₀ y))
    (hash : Bytes → Prog Q R Out) (pk : Online.Key) (x : Q₀ ⊕ Ask Γ.N ρ) (st : State Γ.N τ) :
    Safe (fun _ => True) (fun r => reqs r.2 = (goes c Q₀ Γ.N).next x (reqs st)) (host Γ ρ C cap up hash pk v x st) := by
  have keep {α : Type} {s : State Γ.N τ} {r : RunReq Γ.N} {a : α} (e : s.batches = st.batches) :
      Safe (fun _ => True) (fun y : α × State Γ.N τ => reqs y.2 = reqs st) ((a, ·) <$> settle Γ ρ v r s) :=
    Safe.map ((settle_batches v r s).weaken fun _ k => congrArg (List.map _) (k.trans e))
  rcases x with y | x
  · exact Safe.map ((Safe.trivial _).weaken fun _ _ => rfl)
  cases x with
  | approve | restart => exact rfl
  | name r => exact List.map_append
  | join i b | closeRun i n =>
    simp only [host]
    split
    · exact Safe.ite (fun _ => rfl) fun _ => rfl
    · exact rfl
  | verdict i b p =>
    simp only [host]
    split
    · rename_i e; exact Safe.ite (fun _ => reqs_set e rfl) fun _ => rfl
    · exact rfl
  | go b z named =>
    simp only [host]
    split
    · rename_i e; exact Safe.ite (fun _ => (Safe.trivial _).seq fun _ => reqs_set e rfl) fun _ => rfl
    · exact rfl
  | spoil b =>
    simp only [host]
    split
    · rename_i e; exact (Safe.trivial _).seq fun _ => reqs_set e rfl
    · exact rfl
  | start i r =>
    simp only [host]
    exact Safe.ite (fun _ => Safe.ite (fun _ => keep rfl) fun _ => rfl) fun _ => rfl
  | approved i n =>
    simp only [host]
    split
    · exact Safe.ite (fun _ => keep rfl) fun _ => rfl
    · exact rfl
  | top | closeAttempt | drop =>
    simp only [host]
    exact Safe.ite (fun _ => rfl) fun _ => rfl
  | look r w a e =>
    simp only [host]
    refine Safe.ite (fun _ => (Safe.trivial _).seq fun _ => ?_) fun _ => rfl
    split
    all_goals repeat' first | exact rfl | exact (Safe.trivial _).seq fun _ => rfl | refine Safe.ite (fun _ => ?_) fun _ => ?_
  | reply i n y =>
    simp only [host]
    split
    · refine Safe.ite (fun _ => rfl) fun _ => (Safe.trivial _).seq fun _ => Safe.ite (fun _ => ?_) fun _ => rfl
      split
      all_goals first | exact rfl | exact (Safe.trivial _).seq fun _ => rfl
    · exact rfl

/-! ## Whole runs -/

variable (W : World) (C : Finset (Fin Γ.N)) (cap : ℕ) (pk : Online.Key) (A : Mat) (s : Pair)
abbrev first := host Γ ρ C cap (fun y => call (R := W.R) y) W.hash pk (trueValues Γ.N ρ Γ.σ A s)
abbrev second := host Γ ρ C cap (fun y => call (R := W.R) y) W.hash pk (firstValues (trueValues Γ.N (recoin ρ c) Γ.σ A s))
theorem step_second (x : W.Q ⊕ Ask Γ.N ρ) (st : State Γ.N (Held ρ)) (ok : (goes c W.Q Γ.N).ok x (reqs st)) :
    (second (c := c) W C cap pk A s x (lifted secondHeld st)).Same (Prod.map id (lifted secondHeld) <$> first W C cap pk A s x st) := by
  rcases x with y | x
  · exact .of_eq (by simp [host, Functor.map_map])
  by_cases g : IsGo x
  · cases x <;> try exact g.elim
    rename_i b z named
    cases e : st.batches[b]? with
    | none => exact .of_eq (by simp only [host, show (lifted (secondHeld (c := c)) st).batches = st.batches from rfl, e]; rfl)
    | some B =>
      rw [first, host_go _ e, second]
      erw [host_go _ (st := lifted (secondHeld (c := c)) st) e]
      by_cases ready : Ready C cap st b B named
      · rw [if_pos ready, if_pos (show Ready C cap (lifted (secondHeld (c := c)) st) b B _ from ready), map_bind]
        exact ((go_second (ok _ (by simp [reqs, e])) _ A s _ _ _).left _).trans (.of_eq (bind_map_left ..))
      · rw [if_neg ready, if_neg (show ¬ Ready C cap (lifted (secondHeld (c := c)) st) b B _ from ready)]; rfl
  · exact .of_eq (host_over (along_second _ _ _) _ _ _ _ _ g st)
theorem run_second {α : Type} {post} (p : Prog (W.Q ⊕ Ask Γ.N ρ) (Two W.R fun _ => Answer ρ) α) (st : State Γ.N (Held ρ))
    (h : (goes c W.Q Γ.N).Holds post p (reqs st)) :
    (p.serve (second (c := c) W C cap pk A s) (lifted secondHeld st)).Same
      (Prod.map id (lifted secondHeld) <$> p.serve (first W C cap pk A s) st) := by
  induction p generalizing st with
  | ret a => rfl
  | draw d k ih =>
    exact Prog.Same.sample_right d (f := fun b => (k b).serve _ _) (f' := fun b => _ <$> (k b).serve _ _) fun b hb => ih b st (h b hb)
  | ask x k ih =>
    refine ((step_second W C cap pk A s x st h.1).left fun r => (k r.1).serve _ r.2).trans ?_
    show Prog.Same _ (_ <$> (first W C cap pk A s x st >>= fun r => (k r.1).serve _ r.2))
    rw [bind_map_left, map_bind]
    exact same_safe (host_reqs (c := c) _ C cap _ _ pk x st) fun r e => ih r.1 r.2 (e ▸ h.2 r.1)
theorem game_second (strong : Bool) (B : Protocol.Forger W Γ ρ) (h : ∀ pk, (goes c W.Q Γ.N).Holds (fun _ _ => True) (B pk) []) :
    W.Pr (Protocol.game W Γ (recoin ρ c) C cap strong (retold ρ c W Γ B)) = W.Pr (Protocol.game W Γ ρ C cap strong B) := by
  refine Prog.Same.pr (Prog.Same.right _ fun a => Prog.Same.right _ fun s => ?_) _
  have e : (retold ρ c W Γ B (a, image a.2 s)).serve (host Γ (recoin ρ c) C cap (fun y => call (R := W.R) y) W.hash (a, image a.2 s)
      (trueValues Γ.N (recoin ρ c) Γ.σ a.2 s)) (State.start (Held.empty _)) =
      (B (a, image a.2 s)).serve (second (c := c) W C cap (a, image a.2 s) a.2 s) (lifted secondHeld (State.start (Held.empty ρ))) := by
    rw [retold, serve_via]
    refine congrArg (Prog.serve · _ _) (funext fun x => funext fun st => ?_)
    rcases x with y | x
    · simp [host]
    · rw [second, host_ask, serve_map, serve_call]; rfl
  refine (Prog.Same.of_eq (congrArg (· >>= _) e)).trans (((run_second W C cap _ a.2 s _ _ (h _)).left _).trans (.of_eq ?_))
  rw [bind_map_left]; rfl
end ExactSeeds.SlotBatch.Joined.Proof.Lined
