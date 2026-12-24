import ExactSeeds.Robust.Proof.Join.Plan
import ExactSeeds.Robust.Proof.FrontsCalls
import ExactSeeds.SlotBatch.Proof.Joined.CountsPlay
/-! # The calls of the batches that the honest parties make -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof
open Classical Finset Function Common Setup
open RobustTools (Extra Checks)
open SlotRuns.Proof.Hop (quiet_bind bind_quiet quiet_foldlM calls_aside)
open Robust.Proof (quiet_memory quiet_talk calls_front cost)
open SlotBatch.Joined.Proof (few_map few_serve toNat_le)
open SeedEngine.Setting (Few)
namespace Playing

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {H : Bytes → Out} {a : Rho × Mat} {s : Pair} {hid : G.Streams}
  {streams : J.State → G.H → G.Streams} {o : J.extra.Call → Bool}

/-- A mark on calls of the batches, among the calls of honest code, with and without the read of streams. -/
abbrev onInner (o : J.extra.Call → Bool) : J.Inner → Bool := Sum.elim (Sum.elim o fun _ => false) fun _ => false
abbrev onBlind (o : J.extra.Call → Bool) : J.extra.Call ⊕ G.Hash ⊕ J.Hash → Bool := Sum.elim o fun _ => false

theorem quiet_through {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {o : Q' → Bool} {g : (x : Q) → Prog Q' R' (R x)}
    (hg : ∀ x, (g x).Calls o 0) (p : Prog Q R α) : (p.via g).Calls o 0 :=
  Prog.Calls.via (k := 0) (m := 0) (o := fun _ => false) (fun x => (hg x).mono (Nat.zero_le _)) (.none p 0)
theorem calls_blind {α : Type} {p : J.Code α} {n : ℕ} (h : p.Calls (onInner o) n) : (p.via blind).Calls (onBlind o) n := by
  refine (Prog.Calls.via (k := 1) (fun x => ?_) h).mono (Nat.one_mul n).le
  rcases x with (c | _) | z
  · exact (Prog.Calls.call _).mono (Nat.one_mul _).ge
  · trivial
  · exact Prog.Calls.call_zero rfl _
theorem calls_engine (c : J.extra.Call) : (engine c).Calls (onInner o) (o c).toNat := Prog.Calls.call _
theorem quiet_engine {c : J.extra.Call} (h : o c = false) : (engine c).Calls (onInner o) 0 := (calls_engine c).mono (by simp [h])
theorem quiet_oracle (z : G.Hash) : (oracle (J := J) z).Calls (onInner o) 0 := Prog.Calls.call_zero rfl _
theorem quiet_oracle' (z : J.Hash) : (oracle' z).Calls (onInner o) 0 := Prog.Calls.call_zero rfl _
theorem quiet_rules {o : J.Inner → Bool} (i reqs x p) : (rules (J := J) H a s i reqs x p).Calls o 0 := (quiet_memory ..).map
theorem quiet_acts (st : J.State) (i x) : (acts H a s streams st i x).Calls (onInner o) 0 := by
  refine Prog.Calls.map ((calls_front (k := fun _ => 0) (a := 0) (b := 0) (c := 0) (side := side H a s streams st i)
    (hash := fun z => pure (H z)) (fun y => y.elim) (fun z _ => quiet_oracle z) (fun _ => quiet_oracle _) (fun _ => trivial)
    (fun _ _ => (quiet_rules ..).map) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ => .ite (quiet_through (fun _ => quiet_oracle _) _).map trivial) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ => (quiet_through (fun _ => quiet_oracle _) _).map) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) _ _).mono ?_)
  unfold cost
  split <;> simp
theorem quiet_ends {o : J.Inner → Bool} (st : J.State) (i b B out) : (ends H a s st i b B out).Calls o 0 :=
  quiet_bind (quiet_foldlM (fun _ _ => (quiet_rules ..).map) _ _) fun _ => trivial
theorem quiet_account (pk books n j l) {prove : G.Dg → G.accounts.Statement → J.Code (Option G.accounts.Talk)}
    (hp : ∀ g S, (prove g S).Calls (onInner o) 0) : (account oracle' pk books n j l prove).Calls (onInner o) 0 := by
  unfold account
  refine .ite (quiet_bind (quiet_oracle' _) fun st => ?_) trivial
  split
  · trivial
  · refine quiet_bind (hp ..) fun t => ?_
    split
    exacts [quiet_bind (quiet_oracle' _) fun _ => trivial, trivial]

/-- The mark on calls of the batches marks no call that stems from an ask or call without the mark on calls of the program. -/
structure Under (o : J.extra.Call → Bool) (u : J.Calls → Bool) : Prop where
  hash : ∀ z, o (.inl z) → u (.inl (.inl z))
  fix : ∀ t k, o (.inr (.fix t k)) = false
  draw : ∀ i j, o (.inr (.draw j)) → u (.inr (.draw i))
  start : ∀ i j x y, o (.inr (.start j x y)) → u (.inr (.start i x))
  root : ∀ i j b n y, o (.inr (.root j n y)) → u (.inr (.root i b y))
  list : ∀ i j b n y, o (.inr (.list j n y)) → u (.inr (.list i b y))
  round : ∀ i j b n y, o (.inr (.reply j n y)) → u (.inr (.round i b y))
  ready : ∀ i j b n y, o (.inr (.ready j n y)) → u (.inr (.ready i b y))
  opens : ∀ j n, o (.inr (.open j n)) = false
  pads : ∀ j n r, o (.inr (.pads j n r)) = false
  entry : ∀ j n, o (.inr (.entry j n)) = false
  result : ∀ j n, o (.inr (.result j n)) = false

theorem calls_host {u : J.Calls → Bool} (U : Under o u) (x) (st : J.State) :
    (Setup.host H a s hid streams x st).Calls (onInner o) (1 * (u x).toNat) := by
  have zero {α : Type} {p : J.Code α} {n} (h : p.Calls (onInner o) 0) : p.Calls (onInner o) n := h.mono (Nat.zero_le _)
  have book {y : Option J.Book} {k : J.Book → J.Code (J.Answer × J.State)} {n} (hk : ∀ B, (k B).Calls (onInner o) n) :
      (y.elim (pure (.refused, st)) k).Calls (onInner o) n := by
    cases y; exacts [trivial, hk _]
  rcases x with (z | z | z) | x
  · exact ((calls_engine _).mono (toNat_le (U.hash z))).map
  · exact (zero (quiet_oracle z)).map
  · exact (zero (quiet_oracle' z)).map
  cases x <;> (unfold Setup.host; dsimp only)
  case fix => exact .ite (zero (quiet_engine (U.fix ..))).map trivial
  case draw i => exact bind_quiet ((calls_engine _).mono (toNat_le (U.draw i _))) fun _ => by split <;> trivial
  case start i x =>
    cases J.request x _ _
    · trivial
    · refine quiet_bind (quiet_rules ..) fun _ => ?_
      split
      · exact bind_quiet ((calls_engine _).mono (toNat_le (U.start i _ _ _))) fun _ => by split <;> trivial
      · trivial
  case root i b y =>
    refine .ite (book fun B => bind_quiet ((calls_engine _).mono (toNat_le (U.root i _ b _ _))) fun _ => ?_) trivial
    split
    exacts [(quiet_ends ..).map, trivial]
  case list i b y =>
    refine .ite (book fun B => bind_quiet ((calls_engine _).mono (toNat_le (U.list i _ b _ _))) fun _ => ?_) trivial
    split
    exacts [(quiet_ends ..).map, trivial]
  case round i b y =>
    refine .ite (book fun B => bind_quiet ((calls_engine _).mono (toNat_le (U.round i _ b _ _))) fun _ => ?_) trivial
    split
    exacts [(quiet_ends ..).map, trivial]
  case ready i b y =>
    refine .ite (book fun B => bind_quiet ((calls_engine _).mono (toNat_le (U.ready i _ b _ _))) fun _ => ?_) trivial
    split
    · refine quiet_bind (quiet_engine (U.result ..)) fun _ => ?_
      split
      exacts [(quiet_ends ..).map, trivial]
    · trivial
  case opens =>
    refine zero (book fun B => quiet_bind (quiet_engine (U.opens ..)) fun _ => ?_)
    split
    exacts [.map (.ite (quiet_ends ..) trivial), trivial]
  case pads => exact zero (book fun B => (quiet_engine (U.pads ..)).map)
  case entry => exact zero (book fun B => (quiet_engine (U.entry ..)).map)
  case fail => exact .ite (book fun B => zero (quiet_ends ..).map) trivial
  case run i r =>
    cases own _ r
    exacts [trivial, .ite (zero (quiet_acts ..)) trivial]
  case audit i l => cases l.mapM (item (st.party i).books); exacts [trivial, zero (quiet_acts ..)]
  case account =>
    exact zero (quiet_account _ _ _ _ _ fun _ _ =>
      .ite (quiet_talk _ (fun _ _ _ => quiet_oracle' _) (fun _ => .pure _ _) _ _ _) (.pure _ _)).map
  case answer =>
    exact zero (.ite (quiet_bind (quiet_oracle' _) fun _ => .ite (quiet_bind (.call_zero rfl _) fun _ => trivial) trivial) trivial)
  case closeAttempt i x => cases item _ x; exacts [trivial, zero (quiet_acts ..)]
  case drop i k x => cases item _ x; exacts [trivial, zero (quiet_acts ..)]
  all_goals exact zero (quiet_acts ..)

theorem calls_quiet {u : J.Calls → Bool} (U : Under o u) (x) (q : Quiet J) :
    (quiet H a s streams x q).Calls (onBlind o) (1 * (u x).toNat) := by
  rcases x with z | x
  · exact (calls_blind (calls_host U _ _)).map
  cases x
  case account =>
    exact (calls_blind (quiet_account _ _ _ _ _ fun _ _ =>
      quiet_talk _ (fun _ _ _ => quiet_oracle' _) (fun _ => .sample _ _) _ _ _).map).mono (Nat.zero_le _)
  case answer =>
    refine Prog.Calls.mono (a := 0) ?_ (Nat.zero_le _)
    simp only [quiet]
    split
    · exact .ite (quiet_bind (calls_blind (quiet_oracle' _)) fun _ => .ite (fun _ => trivial) trivial) trivial
    · trivial
  all_goals exact (calls_blind (calls_host U _ _)).map

theorem calls_plays {u : J.Calls → Bool} (U : Under o u) {α : Type} {B : J.Caller α} {n : ℕ} (h : B.Calls u n) :
    (plays H a s streams B).Calls o n :=
  calls_aside _ _ ((h.serve (calls_quiet U) _).mono (Nat.one_mul n).le).map

/-- The input of a start that the batches take, among the calls of honest code. -/
def takes : (c : J.extra.Call ⊕ G.Hash ⊕ J.Hash) → Two (Extra.Call.Ans J.extra) (Two Engine.Hash.Ans Setup.Hash.Ans) c → Option J.E.Name
  | .inl c, r => Extra.Call.taken c r
  | .inr _, _ => none
def isStart : J.extra.Call → Bool
  | .inr (.start ..) => true
  | _ => false
theorem takes_starts (c r) (h : (takes (J := J) c r).isSome) : onBlind isStart c := by
  rcases c with (c | c) | z
  · exact absurd h (by simp [takes, Extra.Call.taken])
  · cases c <;> first | rfl | exact absurd h (by simp [takes, Extra.Call.taken])
  · exact absurd h (by simp [takes])

theorem few_quiet {α : Type} {m : ℕ} (x) (q : Quiet J) (S) (k : J.Answers x × Quiet J → Blind J α)
    (hk : ∀ r, Few takes m (k r) (S ∪ (J.taken x r.1).toFinset)) : Few takes m (quiet H a s streams x q >>= k) S := by
  have less (r) : Few takes m (k r) S := (hk r).mono subset_union_left le_rfl
  by_cases e : ∃ i y, x = .inr (.start i y)
  · obtain ⟨i, y, rfl⟩ := e
    simp only [quiet, Setup.host]
    cases J.request y _ _
    · exact less _
    · simp only [Option.elim, via_bind, map_bind, bind_assoc]
      refine Few.bind takes_starts (calls_blind (quiet_rules ..)) fun r => ?_
      split
      · intro r
        cases r
        case started => exact hk _
        all_goals exact (less _).mono (by simp [takes, Extra.Call.taken]) le_rfl
      · exact less _
  · refine Few.bind takes_starts (calls_quiet (u := fun c => decide (∃ i y, c = .inr (.start i y))) ?_ x q |>.mono ?_) less
    · constructor <;> simp [isStart]
    · simp [e]
end Playing
open Playing

theorem playCounts : PlayCounts := by
  intro H Γ G J a s streams α B n K
  refine ⟨calls_plays ?_ K.hashes, calls_plays ?_ K.batchLeaves, calls_plays ?_ K.batchTops, calls_plays ?_ K.latches,
    calls_plays ?_ K.salts, calls_plays ?_ K.starts, calls_plays ?_ K.batchRoots, calls_plays ?_ K.batchLists, calls_plays ?_ K.rounds,
    calls_plays ?_ K.readies, few_map (few_serve (f' := takes) (fun x T S k hk => ?names) (few_map (few_serve few_quiet K.names _)) _)⟩
  case names =>
    rcases x with c | z
    · exact fun r => hk (r, T)
    · simp only [keeps]
      split
      · exact (hk _).mono subset_union_left le_rfl
      · exact fun v => (hk _).mono subset_union_left le_rfl
  all_goals
    constructor
    case hash => rintro (z | (_ | _) | z) <;> exact id
    all_goals intros; first | rfl | assumption
end ExactSeeds.Robust.Join.Proof
