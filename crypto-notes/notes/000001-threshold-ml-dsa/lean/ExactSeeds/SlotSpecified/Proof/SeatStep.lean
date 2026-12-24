import ExactSeeds.SlotSpecified.Proof.SeatHosts
import ExactSeeds.SlotSpecified.Proof.CountHand
/-! The layer below the parties and the layer above them give the same answers to the asks that call the engine. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Proof.Seat
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call real hiddenKeys)
open SeedEngine.Specified (Lots Notes layer)
open Joined.Proof.Keys (truePoints)
open Joined.Proof.Whole (Known kidOf)
open Joined.Proof.Whole.Single (knownAfter)
open _root_.ExactSeeds.Joined.Specified.Proof.Seat
open scoped ENNReal

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} {H : Bytes → Out} {C : Finset G.H} {kid : S.Kid} {s : Pair}
  {O : (l : Use G) → l.Ans} {ω : Lots (Z.Y (mat kid))} {g g' : (Z.low (mat kid)).long.Streams}

/-- The states on both sides. -/
structure Near (w : Lobby S (mat kid)) (n : Notes (Z.low (mat kid))) (e : (real kid.J.X).σ) (v : Seat Z (mat kid)) (u : Hub kid) : Prop where
  state : u.1 = w.1
  low : u.2.1 = (e, w.2.1)
  points : u.2.2.2 = w.2.2
  notes : v.1 = n
  runs : ∀ i, v.2 i = (w.1.party i).books.map (·.run)
  salts : ∀ i, n.1.1.count (kid.J.holder i) = (w.1.party i).salts
  named : w.1.known ≠ none → ∃ (told : Told Z (mat kid)) (τ : (Z.Y (mat kid)).Book), n.2.2 = some (fun _ => .inr told, τ) ∧
    u.2.2.1.2 = Use.table fun l => Z.read _ l ((Z.low _).lengthened τ (Z.spot _ l) (told _))
  cold : w.1.known = none → n.2.2 = none
variable {st : kid.J.State} {T : Runs G} {y₀ y : G.H → G.Wires} {n : Notes (Z.low (mat kid))} {e : (real kid.J.X).σ}
  {runs : G.H → List ℕ} {kn : Known kid} {told : Told Z (mat kid)} {salt : Option (Z.Y (mat kid)).Beside}
theorem Near.keep (h : Near (st, T, y₀) n e (n, runs) (st, (e, T), kn, y₀)) {st' n'} (a : Same st st') (b : Stays n n') (T' e') :
    Near (st', T', y₀) n' e' (n', runs) (st', (e', T'), kn, y₀) :=
  ⟨rfl, rfl, rfl, rfl, fun i => (h.runs i).trans (a.2 i).2.symm, fun i => (congrFun b.2 _).trans ((h.salts i).trans (a.2 i).1.symm),
    fun k => b.1 ▸ h.named (a.1 ▸ k), fun k => b.1 ▸ h.cold (a.1 ▸ k)⟩

/-- What a step gives on both sides. -/
abbrev After {α : Type} (r : α × Lobby S (mat kid) × Notes (Z.low (mat kid)) × (real kid.J.X).σ) (r' : α × Seat Z (mat kid) × Hub kid) :
    Prop := r.1 = r'.1 ∧ Near r.2.1 r.2.2.1 r.2.2.2 r'.2.1 r'.2.2

variable (H C kid s ω g told salt y) in
/-- An ask with the layer below the parties, where y holds the points after it. -/
def runL (x : kid.J.Ask) (st : kid.J.State) (a : Runs G × Notes (Z.low (mat kid)) × (real kid.J.X).σ) :
    PMF (kid.J.Answer × Lobby S (mat kid) × Notes (Z.low (mat kid)) × (real kid.J.X).σ) :=
  (lawWith (lowL kid ω g told salt) (asking H C kid (truePoints kid.J (mat kid) s y) (.inr x) st) a).map
    fun r => (r.1.1, (r.1.2, r.2.1, y), r.2.2)
variable (H C kid s O y) in
/-- A program of the code that hands calls on, with the game for one key below it. -/
def runR {α : Type} (p : kid.J.Caller (α × Seat Z (mat kid))) (u : Hub kid) : PMF (α × Seat Z (mat kid) × Hub kid) :=
  (lawWith (seatR H C kid s O) (p.via (tag kid y)) u).map fun r => (r.1.1, r.1.2, r.2)

theorem law_lift {σ α : Type} (h : (c : Needs kid) → σ → PMF (c.Ans × σ)) (p : kid.J.Code α) (a : σ) :
    lawWith h (p.via fun c => call (R := Needs.Ans kid) (.inl c)) a = lawWith (fun c => h (.inl c)) p a := by
  simp only [lawWith_via, lawWith_call]
theorem runR_call {α : Type} (x : kid.J.Calls) (f : kid.J.Answers x → α × Seat Z (mat kid)) (u : Hub kid) :
    runR H C kid s O y (f <$> call (R := kid.J.Answers) x) u = (seatR H C kid s O (y, x) u).map fun r => ((f r.1).1, (f r.1).2, r.2) := by
  simp only [runR, via_map, via_call, tag, lawWith_map, lawWith_call, PMF.map_comp]
  rfl
/-- The state of the layer after an answer: the old one if the ask was refused. -/
def settle (v : Seat Z (mat kid)) (K : kid.J.Answer → Seat Z (mat kid)) (r : kid.J.Answer × Hub kid) :
    kid.J.Answer × Seat Z (mat kid) × Hub kid := (r.1, if r.1 = .refused then v else K r.1, r.2)
/-- A call of the layer that goes on as one ask. -/
theorem runR_one {β : Type} {c : kid.J.E.Call} {f : c.Ans → β} {k : c.Ans → Notes (Z.low (mat kid))} {dec : kid.J.Answer → c.Ans} {x streams b}
    (hr : relay y streams b c .refused = (fun v => (dec v, v)) <$> call (R := kid.J.Answers) (.inr x)) (v : Seat Z (mat kid)) (runs') (u) :
    runR H C kid s O y ((fun r => (r.2, if r.2 = .refused then v else (r.1.2, runs'))) <$>
      ((fun a => (f a, k a)) <$> call (R := Call.Ans kid.J.E) c).serve (relay y streams b) .refused) u =
      (seatR H C kid s O (y, .inr x) u).map (settle v fun a => (k (dec a), runs')) := by
  rw [serve_map, serve_call, hr, Functor.map_map, Functor.map_map]
  exact runR_call (.inr x) _ u
/-- An ask that does not name streams and is no act of a run. -/
theorem seatR_host {x : kid.J.Ask} (h₁ : ∀ a b c, x ≠ .fix a b c) (h₂ : Joined.Proof.WholeCounts.isAct (.inr x : kid.J.Calls) = false) :
    seatR H C kid s O (y, .inr x) (st, (e, T), kn, y₀) = (lawWith (fun c => lowR C kid O kn (.inl c))
      (Setup.host H C kid.pk.1 (standIn kid.pk.2) (fun _ _ => Classical.arbitrary _) (.inr x) st) (T, e)).map
      fun r => (r.1.1, r.1.2, r.2.swap, kn, y₀) := by
  rw [seatR_eq, ← law_lift]
  cases x <;> first | exact absurd rfl (h₁ _ _ _) | rfl | cases h₂
theorem runL_host {x : kid.J.Ask} (h₁ : ∀ a b c, x ≠ .fix a b c) (h₂ : Joined.Proof.WholeCounts.isAct (.inr x : kid.J.Calls) = false) (a) :
    runL H C kid s ω g y told salt x st a = (lawWith (fun c => lowL kid ω g told salt (.inl c))
      (Setup.host H C kid.pk.1 (standIn kid.pk.2) (fun _ _ => Classical.arbitrary _) (.inr x) st) a).map
      fun r => (r.1.1, (r.1.2, r.2.1, y), r.2.2) := by
  rw [runL, ← law_lift]
  cases x <;> first | exact absurd rfl (h₁ _ _ _) | rfl | cases h₂

variable (st n kn y₀) in
/-- After the code of the parties: the ask was refused and nothing has moved, or the state of the layer is K of the answer. -/
def Mid (K : kid.J.Answer → Seat Z (mat kid)) (r : (kid.J.Answer × kid.J.State) × Runs G × Notes (Z.low (mat kid)) × (real kid.J.X).σ)
    (r' : (kid.J.Answer × kid.J.State) × Runs G × (real kid.J.X).σ) : Prop :=
  r' = (r.1, r.2.1, r.2.2.2) ∧ ((r.1 = (.refused, st) ∧ r.2.2.1 = n) ∨ (r.1.1 ≠ .refused ∧
    Near (r.1.2, r.2.1, y₀) r.2.2.1 r.2.2.2 (K r.1.1) (r.1.2, (r.2.2.2, r.2.1), kn, y₀)))

variable (h : Near (st, T, y₀) n e (n, runs) (st, (e, T), kn, y₀)) (hg : ∀ u, g (.inl u) = g' (.inl u))
include h
theorem after_of_mid {K : kid.J.Answer → Seat Z (mat kid)} {p p'} (c : Coupled (Mid st y₀ n kn K) 1 0 p p') :
    Coupled After 1 0 (p.map fun r => (r.1.1, (r.1.2, r.2.1, y₀), r.2.2))
      ((p'.map fun r => (r.1.1, r.1.2, r.2.swap, kn, y₀)).map (settle (n, runs) K)) := by
  rw [PMF.map_comp]
  refine .map (c.mono ?_ le_rfl le_rfl)
  rintro ⟨⟨a, st'⟩, T', n', e'⟩ _ ⟨rfl, ⟨q, rfl⟩ | ⟨q, m⟩⟩
  · cases q
    refine ⟨rfl, ?_⟩
    simp only [comp_apply, settle, if_true]
    exact h.keep (Same.refl _) ⟨rfl, rfl⟩ T' e'
  · refine ⟨rfl, ?_⟩
    simp only [comp_apply, settle, if_neg q]
    exact m
/-- The end of a batch on both sides. -/
theorem mid_ends {K : kid.J.Answer → Seat Z (mat kid)} {i b B} (hB : (st.party i).books[b]? = some B) (out) {n'} (k : Stays n n')
    (hK : K (if out.isSome then .done else .stopped) = (n', runs)) (T' e') :
    Coupled (Mid st y₀ n kn K) 1 0
      (lawWith (fun c => lowL kid ω g told salt (.inl c)) (Setup.ends H C kid.pk.1 (standIn kid.pk.2) st i b B out) (T', n', e'))
      (lawWith (fun c => lowR C kid O kn (.inl c)) (Setup.ends H C kid.pk.1 (standIn kid.pk.2) st i b B out) (T', e')) := by
  refine (couple_still (Joined.Proof.quiet_ends ..) (ends_same hB out) _ _).mono ?_ le_rfl le_rfl
  rintro ⟨⟨a, st'⟩, _⟩ ⟨_, _⟩ ⟨rfl, ⟨m, rfl⟩, rfl, rfl⟩
  refine ⟨rfl, .inr ⟨by dsimp only; split <;> nofun, ?_⟩⟩
  dsimp only
  rw [hK]
  exact h.keep m k _ _
omit h in
theorem run_eq (h : Near (st, T, y₀) n e (n, runs) (st, (e, T), kn, y₀)) {i b B} (hB : (st.party i).books[b]? = some B) :
    (runs i).getD b 0 = B.run := by
  rw [show runs i = _ from h.runs i, List.getD_eq_getElem?_getD, List.getElem?_map, hB]; rfl
include hg

theorem near_draw (i z) : Coupled After 1 0 (runL H C kid s ω g y₀ told (some z) (.draw i) st (T, n, e))
    (runR H C kid s O y (handOn ω g' told y (.draw i z) (n, runs)) (st, (e, T), kn, y₀)) := by
  obtain ⟨k, e₁, k₀, k₁⟩ := layer_draw (X := kid.J.X) (I := filling (Z.fill _)) (C := {kid.J.E.plus}) (F := Classical.arbitrary _)
    (d := ω.1) (g := g') n (kid.J.holder i) z
  have a : lowL kid ω g told (some z) (.inl (.inl (.draw (kid.J.holder i)))) (T, n, e) =
      ((real kid.J.X).answer (.draw (kid.J.holder i)) e).map fun r => (r.1, T, k r.1, r.2) := by
    refine (lowL_act (c := .inl (.inl (.draw _))) (a := .draw (kid.J.holder i) z) (f := fun v => v) rfl).trans ?_
    rw [show settled _ _ ω g (.draw (kid.J.holder i) z) n = _ from (layer_congr n hg (fun _ _ q => by cases q)).trans e₁, lawWith_map,
      lawWith_call, PMF.map_comp]
    rfl
  have b := fun streams => runR_one (H := H) (C := C) (s := s) (O := O) (y := y) (c := .draw (kid.J.holder i)) (f := fun v => v) (k := k)
    (x := .draw (kid.J.holder.symm (kid.J.holder i))) (streams := streams) (b := 0) rfl (n, runs) runs (st, (e, T), kn, y₀)
  rw [show runR H C kid s O y (handOn ω g' told y (.draw i z) (n, runs)) (st, (e, T), kn, y₀) = _ from by
    simp only [handOn, e₁]; exact b _, Equiv.symm_apply_apply, seatR_host (by simp) rfl, runL_host (by simp) rfl]
  refine after_of_mid h ?_
  simp only [Setup.host, Setup.engine, lawWith_call_seq, a, lowR_engine (c := .draw _) (by simp), PMF.bind_map]
  refine couple_bind (Coupled.refl _) ?_
  rintro ⟨_ | v, e'⟩ _ rfl
  · exact .pure ⟨rfl, .inl ⟨rfl, k₀⟩⟩
  · refine .pure ⟨rfl, .inr ⟨nofun, rfl, rfl, rfl, rfl, fun j => (h.runs j).trans ?_, fun j => ?_, fun q => (k₁ v).1 ▸ h.named q,
      fun q => (k₁ v).1.trans (h.cold q)⟩⟩
    · by_cases q : j = i
      · subst q; simp only [Setup.State.put, update_self]
      · simp only [Setup.State.put, update_of_ne q]
    · refine (congrFun (k₁ v).2 _).trans ?_
      by_cases q : j = i
      · subst q; simp only [Setup.State.put, update_self]; exact congrArg (· + 1) (h.salts j)
      · simp only [Setup.State.put, update_of_ne q, update_of_ne (kid.J.holder.injective.ne q)]; exact h.salts j

theorem near_start (i x) : Coupled After 1 0 (runL H C kid s ω g y₀ told none (.start i x) st (T, n, e))
    (runR H C kid s O y (handOn ω g' told y (.ask (.start i x)) (n, runs)) (st, (e, T), kn, y₀)) := by
  obtain ⟨k, e₁, k₀, k₁⟩ := layer_start (X := kid.J.X) (I := filling (Z.fill _)) (C := {kid.J.E.plus}) (F := Classical.arbitrary _)
    (d := ω.1) (g := g') n (kid.J.holder i) x ()
  have a : lowL kid ω g told none (.inl (.inl (.start (kid.J.holder i) x ()))) (T, n, e) =
      ((real kid.J.X).answer (.start (kid.J.holder i) x ()) e).map fun r => (r.1, T, k r.1, r.2) := by
    rw [lowL_run (by simp) (by simp), layer_congr n hg (fun _ _ q => by cases q), e₁, lawWith_map, lawWith_call, PMF.map_comp]
    rfl
  have b := fun streams => runR_one (H := H) (C := C) (s := s) (O := O) (y := y) (c := .start (kid.J.holder i) x ()) (f := fun v => v)
    (k := k) (x := .start (kid.J.holder.symm (kid.J.holder i)) x) (streams := streams) (b := 0) rfl (n, runs)
    (update runs i (runs i ++ [n.1.1.count (kid.J.holder i)])) (st, (e, T), kn, y₀)
  rw [show runR H C kid s O y (handOn ω g' told y (.ask (.start i x)) (n, runs)) (st, (e, T), kn, y₀) = _ from by
    simp only [handOn, e₁]; exact b _, Equiv.symm_apply_apply, seatR_host (by simp) rfl, runL_host (by simp) rfl]
  refine after_of_mid h ?_
  simp only [Setup.host]
  cases kid.J.request x _ _
  · exact .pure ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  simp only [Option.elim, lawWith_seq]
  refine couple_bind (couple_still (P := fun _ => True) (Joined.Proof.quiet_rules ..) (SeedEngine.Keyed.Proof.Ends.triv _) _ _) ?_
  rintro ⟨⟨o, mind⟩, _⟩ ⟨_, _⟩ ⟨rfl, -, rfl, rfl⟩
  cases o
  case done =>
    simp only [Setup.engine, lawWith_call_seq, a, lowR_engine (c := .start ..) (by simp), PMF.bind_map]
    refine couple_bind (Coupled.refl _) ?_
    rintro ⟨_ | ⟨rid, macs⟩, e'⟩ _ rfl
    · exact .pure ⟨rfl, .inl ⟨rfl, k₀⟩⟩
    · refine .pure ⟨rfl, .inr ⟨nofun, rfl, rfl, rfl, rfl, fun j => ?_, fun j => (congrFun (k₁ _).2 _).trans ((h.salts j).trans ?_),
        fun q => (k₁ _).1 ▸ h.named q, fun q => (k₁ _).1.trans (h.cold q)⟩⟩
      · show update runs i (runs i ++ [n.1.1.count (kid.J.holder i)]) j = _
        by_cases q : j = i
        · subst q
          simp only [Setup.State.put, update_self, List.map_append, List.map_cons, List.map_nil]
          exact congrArg₂ (· ++ [·]) (h.runs j) (h.salts j)
        · simp only [Setup.State.put, update_of_ne q]; exact h.runs j
      · by_cases q : j = i
        · subst q; simp only [Setup.State.put, update_self]
        · simp only [Setup.State.put, update_of_ne q]
  all_goals exact .pure ⟨rfl, .inl ⟨rfl, rfl⟩⟩

theorem near_join (i b v) : Coupled After 1 0 (runL H C kid s ω g y₀ told none (.join i b v) st (T, n, e))
    (runR H C kid s O y (handOn ω g' told y (.ask (.join i b v)) (n, runs)) (st, (e, T), kn, y₀)) := by
  obtain ⟨k, e₁, k₁⟩ := layer_join (X := kid.J.X) (I := filling (Z.fill _)) (C := {kid.J.E.plus}) (F := Classical.arbitrary _)
    (d := ω.1) (g := g') n (kid.J.holder i) ((runs i).getD b 0) v fun _ => ()
  have a : lowL kid ω g told none (.inl (.inl (.join (kid.J.holder i) ((runs i).getD b 0) v fun _ => ()))) (T, n, e) =
      ((real kid.J.X).answer (.join (kid.J.holder i) ((runs i).getD b 0) v fun _ => ()) e).map fun r => (r.1, T, k r.1, r.2) := by
    rw [lowL_run (by simp) (by simp), layer_congr n hg (fun _ _ q => by cases q), e₁, lawWith_map, lawWith_call, PMF.map_comp]
    rfl
  have b' := fun streams => runR_one (H := H) (C := C) (s := s) (O := O) (y := y)
    (c := .join (kid.J.holder i) ((runs i).getD b 0) v fun _ => ()) (f := fun v => v) (k := k)
    (x := .join (kid.J.holder.symm (kid.J.holder i)) b v) (streams := streams) (b := b) rfl (n, runs) runs (st, (e, T), kn, y₀)
  rw [show runR H C kid s O y (handOn ω g' told y (.ask (.join i b v)) (n, runs)) (st, (e, T), kn, y₀) = _ from by
    simp only [handOn, e₁]; exact b' _, Equiv.symm_apply_apply, seatR_host (by simp) rfl, runL_host (by simp) rfl]
  refine after_of_mid h ?_
  simp only [Setup.host]
  split
  swap
  · exact .pure ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  cases hB : (st.party i).books[b]? with
  | none => exact .pure ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  | some B =>
    rw [run_eq h hB] at a
    simp only [Option.elim, Setup.engine, lawWith_call_seq, a, lowR_engine (c := .join ..) (by simp), PMF.bind_map]
    refine couple_bind (Coupled.refl _) ?_
    rintro ⟨m, e'⟩ _ rfl
    cases m
    case stop => exact mid_ends h hB none (k₁ _) rfl _ _
    all_goals exact .pure ⟨rfl, .inr ⟨nofun, h.keep (Same.refl _) (k₁ _) _ _⟩⟩

theorem near_verdict (i b v) : Coupled After 1 0 (runL H C kid s ω g y₀ told none (.verdict i b v) st (T, n, e))
    (runR H C kid s O y (handOn ω g' told y (.ask (.verdict i b v)) (n, runs)) (st, (e, T), kn, y₀)) := by
  obtain ⟨n', e₁, k₁⟩ := layer_verdict (X := kid.J.X) (I := filling (Z.fill _)) (C := {kid.J.E.plus}) (F := Classical.arbitrary _)
    (d := ω.1) (g := g') n (kid.J.holder i) ((runs i).getD b 0) v
  have a : lowL kid ω g told none (.inl (.inl (.verdict (kid.J.holder i) ((runs i).getD b 0) v))) (T, n, e) =
      ((real kid.J.X).answer (.verdict (kid.J.holder i) ((runs i).getD b 0) v) e).map fun r => (r.1, T, n', r.2) := by
    rw [lowL_run (by simp) (by simp), layer_congr n hg (fun _ _ q => by cases q), e₁, lawWith_map, lawWith_call, PMF.map_comp]
    rfl
  have a' (m e') : lowL kid ω g told none (.inl (.inl (.result (kid.J.holder i) m))) (T, n', e') =
      ((real kid.J.X).answer (.result (kid.J.holder i) m) e').map fun r => (r.1, T, n', r.2) := by
    rw [lowL_run (by simp) (by simp), layer_result, lawWith_map, lawWith_call, PMF.map_comp]
    rfl
  have b' := fun streams => runR_one (H := H) (C := C) (s := s) (O := O) (y := y)
    (c := .verdict (kid.J.holder i) ((runs i).getD b 0) v) (f := fun v => v) (k := fun _ => n') (dec := fun _ => ())
    (x := .verdict (kid.J.holder.symm (kid.J.holder i)) b v) (streams := streams) (b := b) rfl (n, runs) runs (st, (e, T), kn, y₀)
  rw [show runR H C kid s O y (handOn ω g' told y (.ask (.verdict i b v)) (n, runs)) (st, (e, T), kn, y₀) = _ from by
    simp only [handOn, e₁]; exact b' _, Equiv.symm_apply_apply, seatR_host (by simp) rfl, runL_host (by simp) rfl]
  refine after_of_mid h ?_
  simp only [Setup.host]
  split
  swap
  · exact .pure ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  cases hB : (st.party i).books[b]? with
  | none => exact .pure ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  | some B =>
    rw [run_eq h hB] at a
    simp only [Option.elim, Setup.engine, lawWith_call_seq, a, lowR_engine (c := .verdict ..) (by simp), PMF.bind_map]
    refine couple_bind (Coupled.refl _) ?_
    rintro ⟨m, e'⟩ _ rfl
    simp only [comp_apply, lawWith_call_seq, a', lowR_engine (c := .result ..) (by simp), PMF.bind_map]
    refine couple_bind (Coupled.refl _) ?_
    rintro ⟨out, e''⟩ _ rfl
    exact mid_ends h hB out k₁ rfl _ _
end ExactSeeds.SlotBatch.Joined.Specified.Proof.Seat
