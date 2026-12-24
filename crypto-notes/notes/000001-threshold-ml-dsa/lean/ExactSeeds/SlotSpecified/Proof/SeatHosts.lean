import ExactSeeds.SlotSpecified.Proof.Plan
import ExactSeeds.Specified.Proof.SeatLayer
import ExactSeeds.SlotBatch.Proof.Joined.WholeSingle
import ExactSeeds.SlotBatch.Proof.Joined.WholeMirrorHost
import ExactSeeds.SlotBatch.Proof.Joined.WholeTablesHost
import SeedEngine.Setup.Proof.Goals
/-! The hosts on both sides of the move of the layer, call by call. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Proof.Seat
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call real hiddenKeys)
open SeedEngine.Specified (Lots Notes layer)
open SeedEngine.Keyed.Proof (Ends.map Ends.seq Ends.via Ends.mono)
open Joined.Proof.Keys (truePoints)
open Joined.Proof.Whole (Known Quiet valuesOf)
open Joined.Proof.Whole.Single (answered fixed_lower fixed_map floor_inl floor_inr law_fetch valueAt)
open _root_.ExactSeeds.Joined.Specified.Proof.Seat
open Joined.Proof.Whole.ToReal (onNeeds calls_lift quiet_front)
open scoped ENNReal

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} (H : Bytes → Out) (C : Finset G.H) (kid : S.Kid) (s : Pair)
  (O : (l : Use G) → l.Ans) (ω : Lots (Z.Y (mat kid))) (g : (Z.low (mat kid)).long.Streams)

abbrev Hub := Joined.Proof.Whole.Single.Core kid
abbrev Runs (G : Engine Γ) := (z : G.Hash) → Option z.Ans
/-- The calls of the parties, with the layer below them. -/
def lowL (told : Told Z (mat kid)) (salt : Option (Z.Y (mat kid)).Beside) : (c : Needs kid) →
    Runs G × Notes (Z.low (mat kid)) × (real kid.J.X).σ → PMF (c.Ans × Runs G × Notes (Z.low (mat kid)) × (real kid.J.X).σ) :=
  under (under (real kid.J.X).answer (settled kid.J.X (filling (Z.fill _)) ω g)) (toActs kid told salt)
/-- The calls of the parties, on the plain engine. -/
def lowR (known : Known kid) (c : Needs kid) (t : Runs G × (real kid.J.X).σ) : PMF (c.Ans × Runs G × (real kid.J.X).σ) :=
  lawWith (Joined.Proof.Keys.One.floor kid.J) (answered C O known c) t
/-- The game for one key in query form, with the values O at hidden labels. -/
def seatR (c : Joined.Proof.Whole.Handed kid.J) (u : Hub kid) : PMF (c.Ans × Hub kid) := fixed O (Joined.Proof.Whole.Single.step H C kid s c u)
/-- A call with the named points. -/
def tag (y : G.H → G.Wires) (x : kid.J.Calls) : Prog (Joined.Proof.Whole.Handed kid.J) Joined.Proof.Whole.Handed.Ans (kid.J.Answers x) :=
  call (R := Joined.Proof.Whole.Handed.Ans) (y, x)

variable {H C kid s O ω g} {told : Told Z (mat kid)} {salt : Option (Z.Y (mat kid)).Beside} {known : Known kid}
  {T : Runs G} {n : Notes (Z.low (mat kid))} {e : (real kid.J.X).σ}

theorem seatR_eq (y) (x : kid.J.Calls) (u : Hub kid) : seatR H C kid s O (y, x) u =
    (lawWith (lowR C kid O (Joined.Proof.Whole.Single.knownAfter kid u.1 u.2.2.1 x))
      (asking H C kid (truePoints kid.J kid.pk.1.2 s (Joined.Proof.Whole.pointed kid u.1 u.2.2.2 y x)) x u.1) u.2.1.swap).map
      fun r => (r.1.1, r.1.2, r.2.swap, Joined.Proof.Whole.Single.knownAfter kid u.1 u.2.2.1 x,
        Joined.Proof.Whole.pointed kid u.1 u.2.2.2 y x) := by
  simp only [seatR, Joined.Proof.Whole.Single.step, fixed_map, fixed_lower, lawWith_via, PMF.map_comp]
  rfl
theorem lowR_engine {c : kid.J.E.Call} (hc : ∀ t, c ≠ .fix t) :
    lowR C kid O known (.inl (.inl c)) (T, e) = ((real kid.J.X).answer c e).map fun r => (r.1, T, r.2) := by
  have : answered C O known (.inl (.inl c)) = call (R := Two (Call.Ans kid.J.E) Engine.Hash.Ans) (Sum.inl c) := by
    cases c <;> first | rfl | exact absurd rfl (hc _)
  rw [lowR, this, lawWith_call, floor_inl]
theorem lowR_fix (t) : lowR C kid O known (.inl (.inl (.fix t))) (T, e) =
    ((real kid.J.X).answer (.fix known.1) e).map fun r => (r.1, T, r.2) :=
  (lawWith_call _ _ _).trans (floor_inl _ _)
theorem lowR_oracle (z) : lowR C kid O known (.inl (.inr z)) (T, e) = (ro G.uniform z T).map fun r => (r.1, r.2, e) :=
  (lawWith_call _ _ _).trans (floor_inr _ _)
theorem lowR_read (i u) (t) : lowR C kid O known (.inr (i, u)) t = .pure (valueAt C O known.2 u, t) := rfl

theorem lowL_act {c : Needs kid} {a : (Z.low (mat kid)).Act} {f : a.Ans → c.Ans}
    (h : toActs kid told salt c T = (fun v => (f v, T)) <$> call (R := SeedEngine.Specified.Streaming.Act.Ans) a) :
    lowL kid ω g told salt c (T, n, e) = (lawWith (real kid.J.X).answer (settled kid.J.X (filling (Z.fill _)) ω g a n) e).map
      fun r => (f r.1.1, T, r.1.2, r.2) := by
  simp only [lowL, under, h, lawWith_map, lawWith_call, PMF.map_comp]
  rfl
theorem lowL_run {c : kid.J.E.Call} (h₁ : ∀ t, c ≠ .fix t) (h₂ : ∀ j, c ≠ .draw j) :
    lowL kid ω g told salt (.inl (.inl c)) (T, n, e) = (lawWith (real kid.J.X).answer
      (layer kid.J.X (filling (Z.fill _)) {kid.J.E.plus} (Classical.arbitrary _) ω.1 g (.run c) n) e).map
      fun r => (r.1.1, T, r.1.2, r.2) := by
  have h : toActs kid told salt (.inl (.inl c)) T =
      (fun v => (v, T)) <$> call (R := SeedEngine.Specified.Streaming.Act.Ans (S := Z.low (mat kid))) (.run c) := by
    cases c
    case fix => exact absurd rfl (h₁ _)
    case draw => exact absurd rfl (h₂ _)
    all_goals exact rfl
  exact lowL_act (c := .inl (.inl c)) (a := .run c) (f := fun v => v) h
theorem lowL_oracle (z) : lowL kid ω g told salt (.inl (.inr z)) (T, n, e) = (ro G.uniform z T).map fun r => (r.1, r.2, n, e) := by
  simp only [lowL, under, toActs, SeedEngine.Setup.Proof.lawWith_fetch, PMF.map_comp]
  rfl

/-- A program that makes no call, on both sides. -/
theorem couple_still {α : Type} {p : kid.J.Code α} {P : α → Prop} (hp : p.Calls (fun _ => true) 0) (l : Leaves P p) (a b) :
    Coupled (fun r r' => r.1 = r'.1 ∧ P r.1 ∧ r.2 = a ∧ r'.2 = b) 1 0
      (lawWith (fun c => lowL kid ω g told salt (.inl c)) p a) (lawWith (fun c => lowR C kid O known (.inl c)) p b) :=
  couple_calm (o := fun _ => true) (Rel := fun x y => x = a ∧ y = b) (fun _ _ _ h => nomatch h) hp l ⟨rfl, rfl⟩

/-- Calls of the hash pass through the game for one key. -/
theorem relay_hash {α : Type} {p : Prog kid.J.E.Call (Call.Ans _) α} (hp : p.Calls notHash 0) (y streams b a) (u : Hub kid) :
    lawWith (seatR H C kid s O) ((p.serve (relay y streams b) a).via (tag kid y)) u =
      (lawWith (real kid.J.X).answer p u.2.1.1).map fun r => ((r.1, a), u.1, (r.2, u.2.1.2), u.2.2) := by
  induction p generalizing u with
  | ret v => simp only [lawWith, PMF.pure_map]; rfl
  | draw d k ih => exact (congrArg d.bind (funext fun v => ih v (hp v) u)).trans (PMF.map_bind ..).symm
  | ask c k ih =>
    obtain ⟨z, rfl⟩ : ∃ z, c = .hash z := by
      cases c <;> first | exact ⟨_, rfl⟩ | exact absurd hp.1 (by simp [notHash])
    obtain ⟨st, ⟨e, T⟩, kn, y₀⟩ := u
    have one : seatR H C kid s O (y, .inl (.inl z)) (st, (e, T), kn, y₀) =
        ((real kid.J.X).answer (.hash z) e).map fun r => (r.1, st, (r.2, T), kn, y₀) := by
      rw [seatR_eq]
      simp only [asking, Setup.hostOn, Setup.host, Setup.engine, via_map, via_call, lawWith_map, lawWith_call, Prod.swap,
        lowR_engine (c := .hash z) nofun, PMF.map_comp]
      rfl
    refine Eq.trans (show _ = (seatR H C kid s O (y, .inl (.inl z)) (st, (e, T), kn, y₀)).bind fun r =>
      lawWith (seatR H C kid s O) (((k r.1).serve (relay y streams b) a).via (tag kid y)) r.2 from rfl) ?_
    rw [one, PMF.bind_map, lawWith, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 (by simpa [notHash] using hp.2 r.1) _)

/-! ## What asks leave as it is -/

/-- The mark for named streams, the numbers of salts and the salts of batches stay. -/
def Same {J : Setup Γ G} (st st' : J.State) : Prop := st'.known = st.known ∧
  ∀ i, (st'.party i).salts = (st.party i).salts ∧ (st'.party i).books.map (·.run) = (st.party i).books.map (·.run)
theorem Same.refl {J : Setup Γ G} (st : J.State) : Same st st := ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
theorem same_put {J : Setup Γ G} {st : J.State} {i} {p : J.Party} (a : p.salts = (st.party i).salts)
    (b : p.books.map (·.run) = (st.party i).books.map (·.run)) : Same st (st.put i p) := ⟨rfl, fun j => by
  by_cases q : j = i
  · subst q; simp only [Setup.State.put, update_self]; exact ⟨a, b⟩
  · simp only [Setup.State.put, update_of_ne q]; exact ⟨trivial, trivial⟩⟩
theorem ends_same {J : Setup Γ G} {a s} {st : J.State} {i b B} (h : (st.party i).books[b]? = some B) (out) :
    Leaves (fun r => Same st r.2 ∧ r.1 = if out.isSome then .done else .stopped) (Setup.ends H C a s st i b B out) :=
  Ends.seq _ fun _ => ⟨same_put rfl (by
    rw [List.map_set]
    exact List.ext_getElem? fun j => by
      by_cases q : b = j
      · subst q; rw [List.getElem?_set_self (by simpa using (List.getElem?_eq_some_iff.1 h).1), List.getElem?_map, h]; rfl
      · rw [List.getElem?_set_ne q]), rfl⟩
/-- The asks that call the engine. -/
def Drives {J : Setup Γ G} : J.Ask → Prop
  | .fix .. | .draw _ | .start .. | .join .. | .round .. | .verdict .. => True
  | _ => False
theorem asking_same {x : kid.J.Ask} (hx : ¬ Drives x) (key st) : Leaves (fun r => Same st r.2) (asking H C kid key (.inr x) st) := by
  have acts (i y) : Leaves (fun r => Same st r.2) (Setup.acts H C kid.pk.1 (standIn kid.pk.2) (fun _ _ => Classical.arbitrary _) st i y) :=
    Ends.map _ fun _ => same_put rfl rfl
  cases x <;> first | exact absurd trivial hx | simp only [asking, Setup.hostOn, Setup.host]
  case fail i b =>
    refine Ends.via ?_ _
    split
    · cases h : (st.party i).books[b]?
      exacts [Same.refl _, Ends.mono (ends_same h none) fun _ k => k.1]
    · exact Same.refl _
  case run i r =>
    cases Setup.own _ r
    · exact Same.refl _
    · simp only [Option.elim]
      split
      exacts [Ends.map _ fun _ => same_put rfl rfl, Same.refl _]
  case approved => exact Ends.map _ fun _ => same_put rfl rfl
  case reply => exact Ends.map _ fun _ => same_put rfl rfl
  case closeAttempt i x => exact Ends.via (by cases Setup.item _ x; exacts [Same.refl _, acts ..]) _
  case drop i k x => exact Ends.via (by cases Setup.item _ x; exacts [Same.refl _, acts ..]) _
  all_goals exact Ends.via (acts ..) _
theorem asking_calm {x : kid.J.Ask} (hx : ¬ Drives x) (key st) :
    (asking H C kid key (.inr x) st).Calls (onNeeds fun _ => true) 0 := by
  cases x <;> first | exact absurd trivial hx | simp only [asking, Setup.hostOn, Setup.host]
  case fail i b =>
    refine calls_lift ?_
    split
    · cases (st.party i).books[b]?
      exacts [trivial, Joined.Proof.quiet_ends ..]
    · trivial
  case run i r => cases Setup.own _ r; exacts [trivial, .ite (quiet_front ..).map trivial]
  case approved => exact (quiet_front ..).map
  case reply => exact (quiet_front ..).map
  case closeAttempt i x => exact calls_lift (by cases Setup.item _ x; exacts [trivial, Joined.Proof.quiet_acts ..])
  case drop i k x => exact calls_lift (by cases Setup.item _ x; exacts [trivial, Joined.Proof.quiet_acts ..])
  all_goals exact calls_lift (Joined.Proof.quiet_acts ..)
end ExactSeeds.SlotBatch.Joined.Specified.Proof.Seat
