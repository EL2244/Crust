import ExactSeeds.SlotBatch.Proof.Joined.Plan
import ExactSeeds.SlotRuns.Proof.BoxHop
import SeedEngine.Proof.Game.MendFew
/-! The calls of the engine that the honest parties make. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open SlotRuns.Proof.Hop (quiet_bind bind_quiet quiet_foldlM quiet_memory calls_front calls_aside)
open SeedEngine.Setting (Call Few)

section Few
variable {Q Q' α β γ σ : Type} {R : Q → Type} {R' : Q' → Type} {f : (c : Q) → R c → Option β} {f' : (c : Q') → R' c → Option β}
  {m : ℕ}
theorem few_map {p : Prog Q R α} {g : α → γ} {S : Finset β} (h : Few f m p S) : Few f m (g <$> p) S := by
  induction p generalizing S with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask c k ih => exact fun r => ih r (h r)
/-- A host that names only the value of the call that it answers names as few values as the program. -/
theorem few_serve {h : (x : Q') → σ → Prog Q R (R' x × σ)}
    (hh : ∀ x s S (k : R' x × σ → Prog Q R (α × σ)), (∀ r, Few f m (k r) (S ∪ (f' x r.1).toFinset)) → Few f m (h x s >>= k) S)
    {p : Prog Q' R' α} {S : Finset β} (hp : Few f' m p S) (s : σ) : Few f m (p.serve h s) S := by
  induction p generalizing S s with
  | ret a => exact hp
  | draw l k ih => exact fun b => ih b (hp b) s
  | ask c k ih => exact hh c s S _ fun r => ih r.1 (hp r.1) r.2
end Few

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {H : Bytes → Out} {C : Finset G.H} {a : Rho × Mat} {s : Pair}
  {streams : J.State → G.H → G.Streams} {o : J.E.Call → Bool}

/-- A mark on calls of the engine, among the calls of honest code. -/
abbrev onEngine (o : J.E.Call → Bool) : J.E.Call ⊕ G.Hash → Bool := Sum.elim o fun _ => false

theorem calls_engine (c : J.E.Call) : (engine c).Calls (onEngine o) (o c).toNat := Prog.Calls.call _
theorem quiet_engine {c : J.E.Call} (h : o c = false) : (engine c).Calls (onEngine o) 0 :=
  (calls_engine c).mono (by simp [h])
theorem quiet_oracle (z : G.Hash) : (oracle (J := J) z).Calls (onEngine o) 0 := Prog.Calls.call_zero rfl _
theorem quiet_rules {o : J.E.Call ⊕ G.Hash → Bool} (i reqs x p) : (rules (J := J) H C a s i reqs x p).Calls o 0 :=
  (quiet_memory ..).map
theorem quiet_acts (st : J.State) (i x) : (acts H C a s streams st i x).Calls (onEngine o) 0 := by
  refine Prog.Calls.map ((calls_front (a := 0) (b := 0) (side := side H C a s streams st i) (hash := fun z => pure (H z))
    (fun y => y.elim) quiet_oracle (fun _ => trivial) (fun _ _ => quiet_rules ..) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) _ _).mono ?_)
  unfold SlotRuns.Proof.Hop.cost
  split <;> rfl
theorem quiet_ends {o : J.E.Call ⊕ G.Hash → Bool} (st : J.State) (i b B out) : (ends H C a s st i b B out).Calls o 0 :=
  quiet_bind (quiet_foldlM (fun _ _ => (quiet_rules ..).map) _ _) fun _ => trivial

/-- The mark `o` on calls of the engine marks no call that stems from an ask or call without the mark `u`. -/
structure Under (o : J.E.Call → Bool) (u : J.Calls → Bool) : Prop where
  hash : ∀ z, o (.hash z) → u (.inl (.inl z))
  fix : ∀ t, o (.fix t) = false
  draw : ∀ i j, o (.draw j) → u (.inr (.draw i))
  start : ∀ i j x y, o (.start j x y) → u (.inr (.start i x))
  join : ∀ i j b n y e, o (.join j n y e) → u (.inr (.join i b y))
  round : ∀ i j b n y e, o (.reply j n y e) → u (.inr (.round i b y))
  verdict : ∀ i j b n y, o (.verdict j n y) → u (.inr (.verdict i b y))
  result : ∀ j n, o (.result j n) = false

theorem toNat_le {x y : Bool} (h : x → y) : x.toNat ≤ 1 * y.toNat := by cases x <;> cases y <;> simp_all

theorem calls_host {u : J.Calls → Bool} (U : Under o u) (x) (st : J.State) :
    (host H C a s streams x st).Calls (onEngine o) (1 * (u x).toNat) := by
  have zero {α : Type} {p : J.Code α} {n} (h : p.Calls (onEngine o) 0) : p.Calls (onEngine o) n := h.mono (Nat.zero_le _)
  have wait {c : Prop} [Decidable c] {y : Option J.Book} {k : J.Book → J.Code (J.Answer × J.State)} {n}
      (hk : ∀ B, (k B).Calls (onEngine o) n) :
      (if c then y.elim (pure (.refused, st)) k else pure (.refused, st)).Calls (onEngine o) n :=
    .ite (by cases y; exacts [trivial, hk _]) trivial
  rcases x with (z | z) | x
  · exact ((calls_engine _).mono (toNat_le (U.hash z))).map
  · exact (zero (quiet_oracle z)).map
  cases x <;> simp only [host]
  case fix => exact .ite (zero (quiet_engine (U.fix _))).map trivial
  case draw i => exact bind_quiet ((calls_engine _).mono (toNat_le (U.draw i _))) fun _ => by split <;> trivial
  case start i x =>
    cases J.request x _ _
    · trivial
    · refine quiet_bind (quiet_rules ..) fun _ => ?_
      split
      · exact bind_quiet ((calls_engine _).mono (toNat_le (U.start i _ _ _))) fun _ => by split <;> trivial
      · trivial
  case join i b y =>
    exact wait fun B => bind_quiet ((calls_engine _).mono (toNat_le (U.join i _ b _ _ _))) fun _ => by
      split
      exacts [quiet_ends .., trivial]
  case round i b y =>
    exact wait fun B => bind_quiet ((calls_engine _).mono (toNat_le (U.round i _ b _ _ _))) fun _ => by
      split
      exacts [quiet_ends .., trivial]
  case verdict i b y =>
    exact wait fun B => bind_quiet ((calls_engine _).mono (toNat_le (U.verdict i _ b _ _))) fun _ =>
      quiet_bind (quiet_engine (U.result _ _)) fun _ => quiet_ends ..
  case fail => exact wait fun B => zero (quiet_ends ..)
  case run i r =>
    cases own _ r
    · trivial
    · simp only [Option.elim]
      split_ifs
      exacts [zero (quiet_acts ..), trivial]
  case closeAttempt i x => cases item _ x; exacts [trivial, zero (quiet_acts ..)]
  case drop i k x => cases item _ x; exacts [trivial, zero (quiet_acts ..)]
  all_goals exact zero (quiet_acts ..)

theorem calls_plays {u : J.Calls → Bool} (U : Under o u) {α : Type} {B : J.Caller α} {n : ℕ} (h : B.Calls u n) :
    (plays H C a s streams B).Calls o n :=
  calls_aside _ _ ((h.serve (calls_host U) _).mono (Nat.one_mul n).le)

/-- The input of a start that the engine takes, among the calls of honest code. -/
def takes : (c : J.E.Call ⊕ G.Hash) → Two (Call.Ans J.E) Engine.Hash.Ans c → Option J.E.Name
  | .inl c, r => Call.taken c r
  | .inr _, _ => none
def isStart : J.E.Call → Bool
  | .start .. => true
  | _ => false
theorem takes_starts (c r) (h : (takes (J := J) c r).isSome) : onEngine isStart c := by
  rcases c with c | z
  · cases c <;> first | rfl | exact absurd h (by simp [takes, Call.taken])
  · exact absurd h (by simp [takes])

theorem few_host {α : Type} {m : ℕ} (x) (st : J.State) (S) (k : J.Answers x × J.State → J.Code α)
    (hk : ∀ r, Few takes m (k r) (S ∪ (J.taken x r.1).toFinset)) : Few takes m (host H C a s streams x st >>= k) S := by
  have less (r) : Few takes m (k r) S := (hk r).mono subset_union_left le_rfl
  by_cases e : ∃ i y, x = .inr (.start i y)
  · obtain ⟨i, y, rfl⟩ := e
    simp only [host]
    cases J.request y _ _
    · exact less _
    · simp only [Option.elim, bind_assoc]
      refine Few.bind takes_starts (quiet_rules ..) fun r => ?_
      split
      · rintro (_ | ⟨rid, macs⟩)
        · exact (less _).mono (by simp [takes, Call.taken]) le_rfl
        · exact hk _
      · exact less _
  · refine Few.bind takes_starts (calls_host (u := fun c => decide (∃ i y, c = .inr (.start i y))) ?_ x st |>.mono ?_) less
    · constructor <;> simp [isStart]
    · simp [e]

theorem playCounts : PlayCounts := by
  intro H Γ G J C a s streams α B n K
  refine ⟨calls_plays ?_ K.batchHashes, calls_plays ?_ K.batchSteps, calls_plays ?_ K.salts, calls_plays ?_ K.batchTests, ?_⟩
  iterate 4 constructor <;> simp
  refine few_map (few_serve (f' := takes) (fun x T S k hk => ?_) (few_serve few_host K.names _) _)
  rcases x with c | z
  · exact fun r => hk (r, T)
  · simp only [keeps]
    split
    · exact (hk _).mono subset_union_left le_rfl
    · exact fun v => (hk _).mono subset_union_left le_rfl
end ExactSeeds.SlotBatch.Joined.Proof
