import Nunatak.Engine.Proof.Links.Seeds
import Nunatak.Engine.Proof.Links.Table
import Nunatak.Engine.Proof.Links.Proved
/-! # The digests that the honest parties call, and the keys that the engine notes

But for the dealer's first answer under a name, the honest parties of the hosts with stored answers call the digest only under
a salt that the forger holds. After a read of the seeds with no slip, the salt of the request is among the forger's keys if
the second signer's seed with the dealer is known, and among the hidden keys if it is hidden. -/
noncomputable section
namespace Nunatak.Engine.Links
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Hosts

set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

section Run
variable {K : List B32} (I J : Inputs F M) (P P' : Part F M) (st : RunState F M)
theorem asks_weightsOf (x : F.E) : Asks (Open K) (weightsOf (M := M) x) := ⟨trivial, fun _ => trivial⟩
theorem asks_dealerCoins (gs : Fin 6 → B64) : Asks (Open K) (I.dealerCoins gs) := by
  repeat (first | exact trivial | refine ⟨trivial, fun _ => ?_⟩)
theorem asks_acceptsWith (gs : Fin 6 → B64) (first : F.E × FinalPair F) (b : Body F) :
    Asks (Open K) (I.acceptsWith P st gs first b) := by
  obtain ⟨bf, bh, bc, bl, be⟩ := b
  by_cases hj : (Inputs.levelsIn st).length = 4 <;> rcases bl with _ | lv <;> rcases be with _ | t <;>
    simp only [Inputs.acceptsWith, Inputs.otherPasses, hj, if_true, if_false] <;>
    repeat (first | exact trivial | refine ⟨trivial, fun _ => ?_⟩)
variable (h : ∀ p, P = .inr p → (I.seedD I.sid).salt ∈ K)
include h
theorem asks_digests : Asks (Open K) (I.digests P) := by
  rcases P with p | p
  · trivial
  · have := h p rfl
    repeat (first | exact trivial | refine ⟨this, fun _ => ?_⟩)
theorem asks_firstPart : Asks (Open K) (I.firstPart P st) :=
  (asks_digests I P h).bind fun _ => (asks_dealerCoins I _).bind fun _ => trivial
theorem asks_dealer_next : Asks (Open K) (Play.dealer.next I P st) := by
  simp only [Play.dealer, Play.shifted]
  repeat' first
    | exact Asks.pure _
    | exact asks_digests I P h
    | exact asks_firstPart I P st h
    | exact asks_weightsOf _
    | refine Asks.bind ?_ fun _ => ?_
    | refine Asks.ite (fun _ => ?_) fun _ => ?_
theorem asks_dealer_accepts (b : Body F) : Asks (Open K) (Play.dealer.accepts I J P P' st b) := by
  simp only [Play.dealer, Play.shifted]
  repeat' first
    | exact Asks.pure _
    | exact asks_digests I P h
    | exact asks_firstPart I P st h
    | exact asks_weightsOf _
    | exact Asks.sample _
    | refine Asks.bind ?_ fun _ => ?_
    | refine Asks.ite (fun _ => ?_) fun _ => ?_
end Run

section Play
variable {W : World} {Q : Type} {R : Q → Type} {σ : Type} (π : Play F M) (h : Hook F M W Q R σ) (A : Mat) (c : Corruption)
  {P₀ : Call F M → Prop} {P₁ : Q → Prop} (ho : ∀ y s, P₀ y → Asks P₁ (h.ora (.inr y) s))
include ho
theorem asks_partAfter (hm : ∀ k x, P₀ (.mac k x)) (seed : Piece → Sid → Seed F M) (i : ℕ) (r : Run F M) (rq : Request)
    (sd : Sid) (x : Part F M) (mac : B32) (z : RState F M) (s : σ)
    (hP : ∀ P, π.plain (Run.inputs F M A r rq sd seed) (cutPart rq x) = some P →
      Asks P₀ (π.digests (Run.inputs F M A r rq sd seed) P) ∧ ∀ st, Asks P₀ (π.next (Run.inputs F M A r rq sd seed) P st)) :
    Asks P₁ (π.partAfter h A c seed i r rq sd x mac z s) := by
  unfold Play.partAfter
  refine Asks.bind (Asks.serve (Asks.call (hm _ _)) ho s) fun q => ?_
  obtain ⟨mac', s₁⟩ := q
  dsimp only
  split
  · rename_i P e
    have e' : π.plain (Run.inputs F M A r rq sd seed) (cutPart rq x) = some P := by
      split_ifs at e
      exact e
    refine Asks.bind (Asks.serve (hP P e').1 ho _) fun q => Asks.ite (fun _ => ?_) fun _ => trivial
    refine Asks.bind (Asks.serve ?_ ho _) fun _ => trivial
    exact ((hP P e').2 _).bind fun _ => trivial
  · trivial
theorem asks_takeAfter (hS : ∀ seed rq sd z s, Asks P₁ (h.settle seed rq sd z s)) (seed seedS : Piece → Sid → Seed F M)
    (i : ℕ) (r : Run F M) (rq : Request) (sd : Sid) (P : Part F M) (b : Body F) (z : RState F M) (s : σ)
    (ha : ∀ J P' st, Asks P₀ (π.accepts (Run.inputs F M A r rq sd seed) J P P' st b))
    (hn : ∀ st, Asks P₀ (π.next (Run.inputs F M A r rq sd seed) P st)) :
    Asks P₁ (π.takeAfter h A c seed seedS i r rq sd P b z s) := by
  unfold Play.takeAfter
  refine Asks.bind (Asks.serve ?_ ho s) fun q => ?_
  · unfold Play.take Play.send
    repeat' first
      | exact Asks.pure _
      | exact ha _ _ _
      | exact hn _
      | refine Asks.bind ?_ fun _ => ?_
      | refine Asks.ite (fun _ => ?_) fun _ => ?_
  obtain ⟨⟨out, st⟩, s₁⟩ := q
  dsimp only
  split
  · trivial
  · exact Asks.ite (fun _ => Asks.ite (fun _ => (hS _ _ _ _ _).bind fun _ => trivial) fun _ => trivial) fun _ => trivial
end Play

section Host
variable [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (Fpr : PairKey → Sid → Seed F M) (c : Corruption) (a : Rho × Mat)
  (s : Pair) (named : Party → ModPair) (keys : Party → PairKey) (κ : FieldKernel F M) (Θ : SeedTable F M)
/-- The calls at points that the forger may read. -/
def OpenAt (K : List B32) : (EW H E).Q ⊕ Call F M → Prop
  | .inl _ => True
  | .inr y => Open K y
variable {K : List B32}
/-- A program whose calls lie at points that the forger may read runs alike on the table and on its cut to these points. -/
theorem match_oracles_cut {α : Type} {p : Prog ((EW H E).Q ⊕ Call F M) (Two (EW H E).R (Call.Reply F M)) α}
    (hp : Asks (OpenAt H E K) p) (T : Table F M) :
    Match (fun r r' => r.1 = r'.1 ∧ r'.2 = cut (Open K) r.2 ∧ ∀ y, ¬ Open K y → r.2 y = T y)
      (lawWith (oracles H E) p T) (lawWith (oracles H E) p (cut (Open K) T)) := by
  rw [lawWith_oracles, lawWith_oracles]
  refine match_cut _ (hp.via fun y hy => ?_) T
  rcases y with e | q
  · exact Empty.elim e
  · exact Asks.call hy
theorem lawWith_run {α : Type} (p : Ask F M α) (T : Table F M) :
    lawWith (oracles H E) ((plugFive H E Fpr c a s named keys κ Θ).run p) T = lawWith (ro (ν F M)) p T := by
  rw [lawWith_oracles, down, Plug.run, via_via]
  exact congrArg (lawWith _ · T) (via_self p)
theorem asks_run {α : Type} {p : Ask F M α} (hp : Asks (Open K) p) :
    Asks (OpenAt H E K) ((plugFive H E Fpr c a s named keys κ Θ).run p) := hp.via fun _ h => Asks.call h
theorem asks_settleAt (rq : Request) (sd : Sid) (z : RState F M) (st : EagerState F M) :
    Asks (OpenAt H E K) (settleAt H E Fpr c a s named keys κ Θ rq sd z st) := fun _ => trivial
theorem asks_nextBody (I : Inputs F M) (S : Stored F M) (cs : Coins F) (st : RunState F M) :
    Asks (OpenAt H E K) ((plugFive H E Fpr c a s named keys κ Θ).nextBody I S cs st) := by
  refine Asks.bind ?_ fun hs => Asks.bind (Asks.ite (fun _ => (asks_run H E Fpr c a s named keys κ Θ (asks_weightsOf _)).bind
    fun _ => trivial) fun _ => trivial) fun _ => Asks.ite (fun _ => ⟨trivial, fun _ => trivial⟩) fun _ => trivial
  unfold Plug.nextHalves
  generalize Inputs.nextOpenings I.total st = l
  suffices h : ∀ acc, Asks (OpenAt H E K) (l.foldlM _ acc) from h []
  induction l with
  | nil => exact fun _ => trivial
  | cons o l ih => exact fun _ => ih _
theorem asks_plugTake (I : Inputs F M) (S : Stored F M) (cs : Coins F) (st : RunState F M) (b : Body F) :
    Asks (OpenAt H E K) ((plugFive H E Fpr c a s named keys κ Θ).take I S cs st b) :=
  (asks_run H E Fpr c a s named keys κ Θ (asks_acceptsWith _ _ _ _ _ _)).bind fun _ => Asks.ite (fun _ =>
    Asks.ite (fun _ => trivial) fun _ => (asks_nextBody H E Fpr c a s named keys κ Θ _ _ _ _).bind fun _ =>
      Asks.ite (fun _ => trivial) fun _ => trivial) fun _ => trivial
theorem asks_stageClose (A : Mat) (i : ℕ) (r : Run F M) (b : Body F) (rq : Request) (sd : Sid) (seed : Piece → Sid → Seed F M)
    (S : Stored F M) (out : Option (Option (Body F) × Bool)) (st : RunState F M) (z : RState F M) (u : EagerState F M) :
    Asks (OpenAt H E K) (stageClose (plugFive H E Fpr c a s named keys κ Θ) A c i r b rq sd seed S out st z u) := by
  unfold stageClose
  dsimp only
  split
  · trivial
  · exact Asks.ite (fun _ => Asks.ite (fun _ => (asks_settleAt H E Fpr c a s named keys κ Θ _ _ _ _).bind fun _ => trivial)
      fun _ => trivial) fun _ => trivial
end Host

section Noted
variable {c : Corruption} (Fpr : PairKey → Sid → Seed F M) (keys : Party → PairKey) (Θ : SeedTable F M) (rq : Request)
  (sd : Sid) (z : RState F M) (st : EagerState F M)
theorem noted_runs : (noted Fpr c keys Θ rq sd z st).runs = z.runs := slip_runs _ _ _
theorem noted_names : (noted Fpr c keys Θ rq sd z st).names = z.names := slip_names _ _ _
theorem noted_dealt : (noted Fpr c keys Θ rq sd z st).dealt = z.dealt := slip_dealt _ _ _
theorem noted_slips : z.slips <+: (noted Fpr c keys Θ rq sd z st).slips := RState.slips_slip (z.known c rq sd _) _ _
theorem noted_keys : (noted Fpr c keys Θ rq sd z st).forgerKeys = (z.known c rq sd (fetched c Fpr keys Θ rq sd)).forgerKeys :=
  slip_keys _ _ _
theorem noted_sub : z.forgerKeys ⊆ (noted Fpr c keys Θ rq sd z st).forgerKeys := fun k hk => by
  simp [noted_keys, RState.known, hk]
theorem noted_salt (h : ¬ hiddenKey c (rq.plan.roles (lacking 1))) :
    (fetched c Fpr keys Θ rq sd 1 sd).salt ∈ (noted Fpr c keys Θ rq sd z st).forgerKeys := by
  simp only [noted_keys, RState.known, if_neg h]
  simp [keysOf]
theorem noted_apart (hl : (noted Fpr c keys Θ rq sd z st).slips = []) :
    ∀ k ∈ (noted Fpr c keys Θ rq sd z st).forgerKeys, k ∉ (st.fetch c Θ rq sd).hiddenKeys := fun k hk hh =>
  not_of_slip_nil hl (Or.inl ⟨k, noted_keys Fpr keys Θ rq sd z st ▸ hk, hh⟩)
theorem mapParts_noted (φ : PartMap F M) : mapParts φ (noted Fpr c keys Θ rq sd z st) = noted Fpr c keys Θ rq sd (mapParts φ z) st :=
  mapParts_slip φ _ _ _

/-- Each hidden seed that was read at the name of a request has its keys among the hidden keys, under that request's roles. -/
def Noted (names : List (Request × Sid)) (st : EagerState F M) : Prop :=
  ∀ n ∈ st.readSeeds, ∃ rq, (rq, n.2) ∈ names ∧ ∀ k ∈ keysOf (pieceLackedBy rq.plan.roles n.1) (Θ n), k ∈ st.hiddenKeys
variable {Θ rq sd st} {names : List (Request × Sid)} (p : Party)
theorem noteAt_hid : st.hiddenKeys ⊆ (st.noteAt c Θ p (some rq) sd).hiddenKeys := by
  simp only [EagerState.noteAt, EagerState.note]
  split_ifs
  exacts [fun _ h => h, List.subset_append_left _ _, fun _ h => h]
theorem noteAt_read : st.readSeeds ⊆ (st.noteAt c Θ p (some rq) sd).readSeeds := by
  simp only [EagerState.noteAt, EagerState.note]
  split_ifs
  exacts [fun _ h => h, List.subset_append_left _ _, fun _ h => h]
theorem noteAt_mem (h : hiddenKey c p) : (p, sd) ∈ (st.noteAt c Θ p (some rq) sd).readSeeds := by
  simp only [EagerState.noteAt, EagerState.note, if_pos h]
  split_ifs with e
  exacts [e, by simp]
theorem Noted.noteAt (h : Noted Θ names st) (hn : (rq, sd) ∈ names) : Noted Θ names (st.noteAt c Θ p (some rq) sd) := by
  simp only [EagerState.noteAt, EagerState.note]
  split_ifs
  · exact h
  · intro n hn'
    rcases List.mem_append.1 hn' with hn' | hn'
    · obtain ⟨rq', e1, e2⟩ := h n hn'
      exact ⟨rq', e1, fun k hk => List.mem_append_left _ (e2 k hk)⟩
    · obtain rfl := List.mem_singleton.1 hn'
      exact ⟨rq, hn, fun k hk => List.mem_append_right _ hk⟩
  · exact h
theorem Noted.fetch (h : Noted Θ names st) (hn : (rq, sd) ∈ names) : Noted Θ names (st.fetch c Θ rq sd) :=
  ((h.noteAt _ hn).noteAt _ hn).noteAt _ hn
theorem fetch_hid : st.hiddenKeys ⊆ (st.fetch c Θ rq sd).hiddenKeys :=
  fun _ h => noteAt_hid _ (noteAt_hid _ (noteAt_hid _ h))
theorem Noted.mono {names' : List (Request × Sid)} (h : Noted Θ names st) (hn : names ⊆ names') : Noted Θ names' st :=
  fun n hn' => let ⟨rq, e1, e2⟩ := h n hn'; ⟨rq, hn e1, e2⟩
/-- After a read, the salt of a hidden seed of the dealer and the second signer is among the hidden keys. -/
theorem Noted.salt (h : Noted Θ names st) (hn : (rq, sd) ∈ names) (one : ∀ x ∈ names, ∀ y ∈ names, x.2 = y.2 → x.1 = y.1)
    (hh : hiddenKey c (rq.plan.roles (lacking 1))) :
    (fetched c Fpr keys Θ rq sd 1 sd).salt ∈ (st.fetch c Θ rq sd).hiddenKeys := by
  obtain ⟨rq', e1, e2⟩ := h.fetch (c := c) hn (rq.plan.roles (lacking 1), sd) (noteAt_read _ (noteAt_mem _ hh))
  obtain rfl : rq' = rq := one _ e1 _ hn rfl
  rw [fetched_hidden Fpr keys Θ rq' sd hh]
  refine e2 _ ?_
  simp [pieceLackedBy, keysOf]
end Noted
end Nunatak.Engine.Links
