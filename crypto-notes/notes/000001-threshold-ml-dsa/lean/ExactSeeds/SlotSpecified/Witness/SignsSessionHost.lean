import ExactSeeds.SlotSpecified.Witness.SignsPlan
import ExactSeeds.Specified.Witness.SignsSessionEngine
import ExactSeeds.SlotSpecified.Proof.SeatHosts
import ExactSeeds.SlotBatch.Proof.Joined.KeysOne
import ExactSeeds.SlotBatch.Proof.Joined.WholeMirrorHost
/-! # What the parties of the game for one key answer to the asks of a batch -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Witness.Signing.Behind
open Classical Finset Function Common Suite
open _root_.ExactSeeds.Joined.Specified.Witness.Signing.Behind
open SlotRuns (Engine)
open SeedEngine.Setting (Call Hash real)
open Joined.Proof.Keys (oneKey)
open Joined.Proof.Keys.One (floor floor_engine floor_still)
open Joined.Proof.Whole.Glass (whose host_frame)
open Joined.Proof.Label (leaves_map leaves_all leaves_mono)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {H : Bytes → Out} {a : Rho × Mat} {s : Pair} {w : J.World}
theorem mem_one {x : J.Calls} {r} (hr : r ∈ (oneKey H ∅ a s x w).support) :
    ∃ y ∈ (lawWith (floor J) (Setup.host H ∅ a s (Setup.reads ∅ w.2) x w.1.1) w.1.2).support, r = (y.1.1, (y.1.2, y.2), w.2) := by
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
  exact ⟨y, hy, rfl⟩
theorem one_frame {x : J.Calls} {r} (hr : r ∈ (oneKey H ∅ a s x w).support) {j} (h : whose x ≠ some j) :
    r.2.1.1.party j = w.1.1.party j := by
  obtain ⟨y, hy, rfl⟩ := mem_one hr
  exact (lawWith_leaves (host_frame x w.1.1) _ y hy).1 j h
theorem floor_eq (c : J.E.Call) (t : Joined.Proof.Keys.One.Floor J) : floor J (.inl c) t =
    (lawWith (ro (Hash.law J.E)) (SeedEngine.Setting.engine J.X c t.2.1) t.2.2).map fun u => (u.1.1, t.1, u.1.2, u.2) := by
  have a : floor J (.inl c) t = ((real J.X).answer c t.2).map fun r => (r.1, t.1, r.2) := by
    show (lawWith (real J.X).answer ((·, t.1) <$> call c) t.2).map _ = _
    rw [lawWith_map, lawWith_call, PMF.map_comp]; rfl
  exact a.trans (PMF.map_comp ..)
theorem one_eq (x : J.Calls) : oneKey H ∅ a s x w = (lawWith (floor J) (Setup.host H ∅ a s (Setup.reads ∅ w.2) x w.1.1) w.1.2).map
    fun y => (y.1.1, (y.1.2, y.2), w.2) := PMF.map_comp ..
theorem one_table {x : J.Calls} {r} (hr : r ∈ (oneKey H ∅ a s x w).support) {z v} (h : w.1.2.2.2 z = some v) : r.2.1.2.2.2 z = some v := by
  obtain ⟨y, hy, rfl⟩ := mem_one hr
  refine lawWith_inv (Inv := fun t : Joined.Proof.Keys.One.Floor J => t.2.2 z = some v) (fun c t i u hu => ?_) _ h y hy
  rcases c with c | c
  · rw [floor_eq] at hu
    obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
    refine lawWith_inv (Inv := fun T : Tab (Hash.Ans J.E) => T z = some v) (fun z' T i u hu => ?_) _ i q hq
    obtain ⟨e, same⟩ := mem_ro _ hu
    rw [e]
    by_cases c : z = z'
    · subst c; rw [update_self, same v i]
    · rwa [update_of_ne c]
  · rw [Joined.Proof.Keys.One.floor_oracle c u hu]; exact i
theorem one_hash (z : J.E.Hash) : oneKey H ∅ a s (.inl (.inl z)) w =
    (ro (Hash.law J.E) z w.1.2.2.2).map fun y => (y.1, (w.1.1, w.1.2.1, w.1.2.2.1, y.2), w.2) := by
  rw [one_eq]
  show (lawWith (floor J) ((·, w.1.1) <$> call (R := Two (Call.Ans J.E) Engine.Hash.Ans) (.inl (.hash z))) w.1.2).map _ = _
  rw [lawWith_map, lawWith_call, floor_eq]
  refine (congrArg (fun p => PMF.map _ (PMF.map _ (PMF.map _ p))) (engine_hash z _ _)).trans ?_
  simp only [PMF.map_comp]
  exact (PMF.map_comp ..).trans (PMF.map_comp ..)

/-- The party does not wait for a reply in its first batch. -/
def Shut (j : G.H) (w : J.World) : Prop := (w.1.1.party j).mind.joined 0 ≠ some true ∨ (w.1.1.party j).books[0]? = none
/-- An ask that calls the engine for the first batch is refused, or it gives what the engine sends. -/
theorem one_sends {j : G.H} {x : J.Ask} {c : J.Book → J.E.Call} {f : ∀ B, (c B).Ans → J.E.Sent}
    (e : ∀ st : J.State, Setup.host H ∅ a s (Setup.reads ∅ w.2) (.inr x) st = if (st.party j).mind.joined 0 = some true then
      (st.party j).books[0]?.elim (pure (.refused, st)) fun B => Setup.engine (c B) >>= fun m => match f B m with
        | .stop => Setup.ends H ∅ a s st j 0 B none
        | m => pure (.batch m, st) else pure (.refused, st))
    {P : ∀ B, (c B).Ans × J.E.Real → Prop}
    (l : ∀ B, (w.1.1.party j).books[0]? = some B → Leaves (P B) (SeedEngine.Setting.engine J.X (c B) w.1.2.2.1))
    {r} (hr : r ∈ (oneKey H ∅ a s (.inr x) w).support) :
    (r = (.refused, w) ∧ Shut j w) ∨ ∃ B m, (w.1.1.party j).books[0]? = some B ∧ P B (m, r.2.1.2.2.1) ∧
      (r.2.1.1.party j).books.map (·.run) = (w.1.1.party j).books.map (·.run) ∧
      (f B m = .stop ∧ r.1 = .stopped ∨ f B m ≠ .stop ∧ r.1 = .batch (f B m)) := by
  obtain ⟨y, hy, rfl⟩ := mem_one hr
  rw [e] at hy
  split at hy
  · cases b : (w.1.1.party j).books[0]? with
    | none => rw [b] at hy; obtain rfl := mem_lawWith_pure.1 hy; exact .inl ⟨rfl, .inr b⟩
    | some B =>
      rw [b] at hy
      obtain ⟨z, hz, hy⟩ := mem_lawWith_seq.1 hy
      have p := floor_engine (l B b) z hz
      refine .inr ⟨B, z.1, rfl, ?_⟩
      split at hy
      · have k := lawWith_leaves (Specified.Proof.Seat.ends_same b none) _ y hy
        rw [show y.2.2 = z.2.2 from floor_still (Joined.Proof.quiet_ends ..) y hy]
        exact ⟨p, (k.1.2 j).2, .inl ⟨‹_›, k.2⟩⟩
      · obtain rfl := mem_lawWith_pure.1 hy
        exact ⟨p, rfl, .inr ⟨fun c => by simp_all, rfl⟩⟩
  · obtain rfl := mem_lawWith_pure.1 hy; exact .inl ⟨rfl, .inl ‹_›⟩
theorem one_shut {j e} (h : Shut j w) {r} (hr : r ∈ (oneKey H ∅ a s (.inr (.round j 0 e)) w).support) : r = (.refused, w) := by
  obtain ⟨y, hy, rfl⟩ := mem_one hr
  simp only [Setup.host] at hy
  split at hy
  · rw [h.resolve_left (not_not.2 ‹_›)] at hy
    obtain rfl := mem_lawWith_pure.1 hy; rfl
  · obtain rfl := mem_lawWith_pure.1 hy; rfl
/-- The party takes no string for its first batch. -/
def Away (j : G.H) (w : J.World) : Prop :=
  Shut j w ∨ ∀ B, (w.1.1.party j).books[0]? = some B → ∀ L, w.1.2.2.1.runs (J.holder j) B.run ≠ .live L
theorem one_away {j} (h : Away j w) (e e') : oneKey H ∅ a s (.inr (.round j 0 e)) w = oneKey H ∅ a s (.inr (.round j 0 e')) w := by
  rw [one_eq, one_eq]
  refine congrArg (PMF.map _) ?_
  simp only [Setup.host]
  split
  · cases b : (w.1.1.party j).books[0]? with
    | none => rfl
    | some B =>
      rcases h with (h | h) | h
      · exact absurd ‹_› h
      · rw [b] at h; cases h
      simp only [Option.elim_some, lawWith_seq, Setup.engine, lawWith_call]
      exact congrArg (PMF.bind · _) ((floor_eq ..).trans (Eq.trans
        (congrArg (fun p => PMF.map _ (lawWith _ p _)) ((engine_idle (h B b) e ()).trans (engine_idle (h B b) e' ()).symm)) (floor_eq ..).symm))
  · rfl
/-- A start is refused, or it adds a book and a run on the program of the name, under the name that the hash gives. -/
theorem one_start {j : G.H} {x rid} (t : w.1.2.2.2 (.name x) = some rid) {r} (hr : r ∈ (oneKey H ∅ a s (.inr (.start j x)) w).support) :
    (r.1 = .refused ∧ r.2.1.1 = w.1.1 ∧ r.2.1.2.2.1.runs = w.1.2.2.1.runs) ∨ ∃ (macs : _) (B : _) (z : _) (n : _) (L : J.E.Live), r.1 = .named rid macs ∧
      (r.2.1.1.party j).books = (w.1.1.party j).books ++ [B] ∧ J.X.parse x = some z ∧ L.req = z ∧ L.view.len = 0 ∧
      r.2.1.2.2.1.runs = SeedEngine.Setting.put w.1.2.2.1.runs (J.holder j) n (.joining L) := by
  obtain ⟨y, hy, rfl⟩ := mem_one hr
  simp only [Setup.host] at hy
  cases q : J.request x (w.1.1.party j).books.length (Setup.byName (w.1.1.party j).books) with
  | none => rw [q] at hy; obtain rfl := mem_lawWith_pure.1 hy; exact .inl ⟨rfl, rfl, rfl⟩
  | some req =>
    rw [q] at hy
    obtain ⟨z, hz, hy⟩ := mem_lawWith_seq.1 hy
    have still : z.2.2 = w.1.2.2 := floor_still (Joined.Proof.quiet_rules ..) z hz
    split at hy
    · obtain ⟨u, hu, hy⟩ := mem_lawWith_seq.1 hy
      rw [Setup.engine, lawWith_call, floor_eq, still] at hu
      obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
      obtain ⟨e₁, e₂⟩ | ⟨macs, z', n, L, e₁, e₂, e₃, e₄, e₅⟩ := engine_start t hv
      · dsimp only at hy
        rw [e₁] at hy
        obtain rfl := mem_lawWith_pure.1 hy
        exact .inl ⟨rfl, rfl, e₂⟩
      · dsimp only at hy
        rw [e₁] at hy
        obtain rfl := mem_lawWith_pure.1 hy
        exact .inr ⟨macs, ⟨x, _, rid, req, none⟩, z', n, L, rfl, by simp only [Setup.State.put, update_self]; rfl, e₂, e₃, e₄, e₅⟩
    · obtain rfl := mem_lawWith_pure.1 hy
      exact .inl ⟨rfl, rfl, congrArg (·.1.runs) still⟩
/-- No party has a book, and no run has begun. -/
def Early (w : J.World) : Prop := (∀ j, (w.1.1.party j).books = []) ∧ ∀ j n, w.1.2.2.1.runs j n = .unused
theorem one_early (h : Early w) {x : J.Calls} (hx : match x with
      | .inl (.inl _) | .inr (.fix ..) | .inr (.draw _) | .inr (.approve ..) => True
      | _ => False) {r} (hr : r ∈ (oneKey H ∅ a s x w).support) : Early r.2 := by
  rcases x with (z | _) | x
  · rw [one_hash] at hr
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact h
  · exact hx.elim
  obtain ⟨y, hy, rfl⟩ := mem_one hr
  have put {i} {p : J.Party} (e : p.books = []) (j) : ((w.1.1.put i p).party j).books = [] := by
    by_cases c : j = i
    · subst c; simpa [Setup.State.put] using e
    · simpa [Setup.State.put, update_of_ne c] using h.1 j
  cases x <;> try exact hx.elim
  case fix t u k =>
    simp only [Setup.host] at hy
    split at hy
    · obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hy
      have := floor_engine (engine_fix t _) z hz
      exact ⟨h.1, fun j n => (congrFun₂ this j n).trans (h.2 j n)⟩
    · obtain rfl := mem_lawWith_pure.1 hy; exact h
  case draw i =>
    obtain ⟨z, hz, hy⟩ := mem_lawWith_seq.1 hy
    have := floor_engine (engine_draw (X := J.X) (J.holder i) w.1.2.2.1) z hz
    split at hy <;> obtain rfl := mem_lawWith_pure.1 hy
    exacts [⟨put (h.1 i), fun j n => (congrFun₂ this j n).trans (h.2 j n)⟩, ⟨h.1, fun j n => (congrFun₂ this j n).trans (h.2 j n)⟩]
  case approve i m =>
    have still := floor_still (Joined.Proof.quiet_acts (o := fun _ => true) .. |>.of_le (by rintro (_ | _) <;> simp [Joined.Proof.onEngine])) y hy
    obtain ⟨z, -, e⟩ := mem_lawWith_map.1 hy
    refine ⟨fun j => ?_, fun j n => (congrArg (·.1.runs j n) still).trans (h.2 j n)⟩
    rw [← e]; exact put (i := i) (by exact h.1 i) j
end ExactSeeds.SlotBatch.Joined.Specified.Witness.Signing.Behind
