import ExactSeeds.SlotSpecified.Proof.SeatStep
import ExactSeeds.SlotBatch.Proof.Joined.WholeStoreNames
/-! The two places of the layer give the same answers to replies, to the ask that names streams, and to all other asks. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Proof.Seat
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call real hiddenKeys)
open SeedEngine.Specified (Lots Notes layer)
open Joined.Proof.Keys (truePoints)
open Joined.Proof.Whole (Known Quiet kidOf)
open Joined.Proof.Whole.Single (knownAfter valueAt coupled_support)
open Joined.Proof.Whole.ToReal (onNeeds)
open Joined.Proof.WholeCounts (isAct isAct_cases)
open _root_.ExactSeeds.Joined.Specified.Proof.Seat
open scoped ENNReal

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} {H : Bytes → Out} {C : Finset G.H} {kid : S.Kid} {s : Pair}
  {O : (l : Use G) → l.Ans} {ω : Lots (Z.Y (mat kid))} {g g' : (Z.low (mat kid)).long.Streams}
  {st : kid.J.State} {T : Runs G} {y₀ y : G.H → G.Wires} {n : Notes (Z.low (mat kid))} {e : (real kid.J.X).σ}
  {runs : G.H → List ℕ} {kn : Known kid} {told : Told Z (mat kid)} {salt : Option (Z.Y (mat kid)).Beside}

/-- A call of the layer that goes on as one ask, with calls of the hash after it. -/
theorem runR_then {β : Type} {c : kid.J.E.Call} {post : c.Ans → Prog kid.J.E.Call (Call.Ans _) (β × Notes (Z.low (mat kid)))}
    (hp : ∀ a, (post a).Calls notHash 0) {dec : kid.J.Answer → c.Ans} {x streams b}
    (hr : relay y streams b c .refused = (fun v => (dec v, v)) <$> call (R := kid.J.Answers) (.inr x)) (v : Seat Z (mat kid)) (runs') (u) :
    runR H C kid s O y ((fun r => (r.2, if r.2 = .refused then v else (r.1.2, runs'))) <$>
      (call (R := Call.Ans kid.J.E) c >>= post).serve (relay y streams b) .refused) u =
      (seatR H C kid s O (y, .inr x) u).bind fun r => (lawWith (real kid.J.X).answer (post (dec r.1)) r.2.2.1.1).map
        fun w => settle v (fun _ => (w.1.2, runs')) (r.1, r.2.1, (w.2, r.2.2.1.2), r.2.2.2) := by
  rw [serve_seq, serve_call, hr, bind_map_left, runR, via_map, via_bind, via_call, lawWith_map, tag, lawWith_call_seq, PMF.map_comp,
    PMF.map_bind]
  refine congrArg _ (funext fun r => ?_)
  refine (congrArg (PMF.map _) (relay_hash (hp _) y streams b r.1 r.2)).trans ?_
  rw [PMF.map_comp]
  rfl

/-- The reads of streams of runs. -/
def isRead : Needs kid → Bool
  | .inl _ => false
  | .inr _ => true
theorem asking_cold {x : kid.J.Ask} (hx : ¬ Drives x) (b : Joined.Proof.Keys.One.Bare st) (key) :
    (asking H C kid key (.inr x) st).Calls isRead 0 := by
  rw [(Joined.Proof.WholeCounts.asking_eq (.inr x) st).resolve_left fun ⟨_, _, _, q⟩ => by cases q; exact hx trivial]
  cases h : isAct (.inr x : kid.J.Calls)
  · rw [Joined.Proof.WholeCounts.hostOn_other h]
    exact Joined.Proof.KeyCounts.quiet_via (fun c => Prog.Calls.call_zero rfl _) _
  · obtain ⟨_, _, q, -⟩ := Joined.Proof.Whole.Glass.hostOn_blank (lift := fun c => call (R := Needs.Ans kid) (.inl c)) (H := H) (C := C)
      (pk := kid.pk) (key := key) (key' := key) (read := gathers kid) (c := .inr x) (st := st)
      (by cases x <;> first | trivial | cases h) fun i _ => ⟨(b i).1, (b i).2.2, (b i).2.1⟩
    rw [q]; trivial

variable (h : Near (st, T, y₀) n e (n, runs) (st, (e, T), kn, y₀)) (hg : ∀ u, g (.inl u) = g' (.inl u))
include h

theorem near_other (hO : ∀ u, O u = Z.read _ u (g (Z.spot _ u))) (hid : ∀ u, Z.keyAt (mat kid) u ∈ hiddenKeys {kid.J.E.plus} ↔ Quiet C u)
    (cold : st.known = none → Joined.Proof.Keys.One.Bare st) {x : kid.J.Ask} (hx : ¬ Drives x) :
    Coupled After 1 0 (runL H C kid s ω g y₀ told none x st (T, n, e))
      (runR H C kid s O y (handOn ω g' told y (.ask x) (n, runs)) (st, (e, T), kn, y₀)) := by
  have a : handOn ω g' told y (.ask x) (n, runs) = (·, (n, runs)) <$> call (R := kid.J.Answers) (.inr x) := by
    cases x <;> first | exact absurd trivial hx | rfl
  have b : seatR H C kid s O (y, .inr x) (st, (e, T), kn, y₀) = (lawWith (lowR C kid O kn)
      (asking H C kid (truePoints kid.J (mat kid) s y₀) (.inr x) st) (T, e)).map fun r => (r.1.1, r.1.2, r.2.swap, kn, y₀) := by
    rw [seatR_eq]
    cases x <;> first | exact absurd trivial hx | rfl
  rw [a, runR_call, b, PMF.map_comp, runL]
  have q : (asking H C kid (truePoints kid.J (mat kid) s y₀) (.inr x) st).Calls
      (fun c => onNeeds (fun _ => true) c || (isRead c && decide (st.known = none))) 0 := by
    by_cases k : st.known = none
    · exact ((asking_calm hx _ st).or (asking_cold hx (cold k) _)).of_le fun c => by simp [k]
    · exact (asking_calm hx _ st).of_le fun c => by simp [k]
  refine .map ((couple_calm (Rel := fun a b => a.2 = (n, e) ∧ b = (a.1, e)) ?_ q (asking_same hx _ st) ⟨rfl, rfl⟩).mono ?_ le_rfl le_rfl)
  · rintro ((c | z) | ⟨i, u⟩) ⟨T', _⟩ _ o ⟨rfl, rfl⟩
    · cases o
    · rw [lowL_oracle, lowR_oracle]
      exact couple_same _ fun _ => ⟨rfl, rfl, rfl⟩
    · obtain ⟨t, τ, e₁, e₂⟩ := h.named (by simpa [isRead] using o)
      rw [lowL_act (c := .inr (i, u)) (a := .read (Z.keyAt _ u) (Z.label _ u)) (f := Z.read _ u) rfl, lowR_read]
      simp only [settled, lawWith_pure, PMF.pure_map]
      refine .pure ⟨?_, rfl, rfl⟩
      dsimp only at e₁ e₂ ⊢
      rw [e₁, valueAt, e₂, Joined.Proof.Whole.Store.valuesOf_table, hO]
      unfold SeedEngine.Specified.given
      by_cases c : Quiet C u
      · rw [if_pos c]; exact congrArg _ (if_pos ((hid u).2 c))
      · rw [if_neg c]; exact congrArg _ (if_neg fun m => c ((hid u).1 m))
  · rintro ⟨⟨a, st'⟩, T', _⟩ ⟨_, _⟩ ⟨rfl, m, rfl, rfl⟩
    exact ⟨rfl, h.keep m ⟨rfl, rfl⟩ _ _⟩

theorem near_idle (i) : Coupled After 1 0 (runL H C kid s ω g y₀ told none (.draw i) st (T, n, e))
    (runR H C kid s O y (handOn ω g' told y (.ask (.draw i)) (n, runs)) (st, (e, T), kn, y₀)) := by
  have a : lowL kid ω g told none (.inl (.inl (.draw (kid.J.holder i)))) (T, n, e) = .pure (none, T, n, e) := by
    simp only [lowL, under, toActs, Option.elim, lawWith_pure, PMF.pure_map]
  rw [runL_host (by simp) rfl]
  simp only [Setup.host, Setup.engine, lawWith_call_seq, a, PMF.pure_bind, lawWith_pure, PMF.pure_map, handOn, runR, via_pure]
  exact .pure ⟨rfl, h⟩
include hg

theorem near_round (i b x) : Coupled After 1 0 (runL H C kid s ω g y₀ told none (.round i b x) st (T, n, e))
    (runR H C kid s O y (handOn ω g' told y (.ask (.round i b x)) (n, runs)) (st, (e, T), kn, y₀)) := by
  obtain ⟨x', post, e₁, quiet, stays, n₀, stop⟩ := layer_reply (X := kid.J.X) (I := filling (Z.fill _)) (C := {kid.J.E.plus})
    (F := Classical.arbitrary _) (d := ω.1) (g := g') n (fun _ _ _ _ => rfl) (kid.J.holder i) ((runs i).getD b 0) x ()
  have a : lowL kid ω g told none (.inl (.inl (.reply (kid.J.holder i) ((runs i).getD b 0) x ()))) (T, n, e) =
      ((real kid.J.X).answer (.reply (kid.J.holder i) ((runs i).getD b 0) x' ()) e).bind fun r =>
        (lawWith (real kid.J.X).answer (post r.1) r.2).map fun r => (r.1.1, T, r.1.2, r.2) := by
    rw [lowL_run (by simp) (by simp), layer_congr n hg (fun _ _ q => by cases q), e₁, lawWith_call_seq, PMF.map_bind]
  have b' := fun streams => runR_then (H := H) (C := C) (s := s) (O := O) (y := y)
    (c := .reply (kid.J.holder i) ((runs i).getD b 0) x' ()) quiet
    (x := .round (kid.J.holder.symm (kid.J.holder i)) b x') (streams := streams) (b := b) rfl (n, runs) runs (st, (e, T), kn, y₀)
  rw [show runR H C kid s O y (handOn ω g' told y (.ask (.round i b x)) (n, runs)) (st, (e, T), kn, y₀) = _ from by
    simp only [handOn, e₁]; exact b' _, Equiv.symm_apply_apply, seatR_host (by simp) rfl, runL_host (by simp) rfl, PMF.bind_map]
  have no : Coupled After 1 0 (PMF.pure (Setup.Answer.refused, (st, T, y₀), n, e)) ((lawWith (real kid.J.X).answer (post .stop) e).map
      fun w => settle (n, runs) (fun _ => (w.1.2, runs)) (Setup.Answer.refused, st, (w.2, T), kn, y₀)) := by
    rw [stop, lawWith_pure, PMF.pure_map]
    exact .pure ⟨rfl, by simp only [settle, if_true]; exact h⟩
  have k₀ : Stays n n₀ := by have := stays .stop; rw [stop] at this; exact this.2
  simp only [Setup.host]
  split
  swap
  · rw [lawWith_pure, lawWith_pure, PMF.pure_map, PMF.pure_bind]; exact no
  cases hB : (st.party i).books[b]? with
  | none => simp only [Option.elim]; rw [lawWith_pure, lawWith_pure, PMF.pure_map, PMF.pure_bind]; exact no
  | some B =>
    rw [run_eq h hB] at a
    simp only [Option.elim, Setup.engine, lawWith_call_seq, a, lowR_engine (c := .reply ..) (by simp), PMF.bind_map, PMF.bind_bind,
      PMF.map_bind]
    refine couple_bind (Coupled.refl _) ?_
    rintro ⟨m, e'⟩ _ rfl
    have go (m : kid.J.E.Sent) : Coupled After 1 0 ((lawWith (real kid.J.X).answer (post m) e').bind fun r =>
        PMF.pure (Setup.Answer.batch m, (st, T, y₀), r.1.2, r.2)) ((lawWith (real kid.J.X).answer (post m) e').map fun w =>
        settle (n, runs) (fun _ => (w.1.2, runs)) (Setup.Answer.batch m, st, (w.2, T), kn, y₀)) := by
      refine Coupled.map ((coupled_support (Coupled.refl _) (lawWith_leaves (stays m) e')).mono ?_ le_rfl le_rfl)
      rintro r _ ⟨k, rfl⟩
      refine ⟨rfl, ?_⟩
      simp only [settle, reduceCtorEq, if_false]
      exact h.keep (Same.refl _) k.2 _ _
    cases m
    case stop =>
      simp only [comp_apply, stop, lawWith_pure, PMF.pure_bind]
      rw [← PMF.bind_pure_comp]
      refine couple_bind (couple_still (Joined.Proof.quiet_ends ..) (ends_same hB none) _ _) ?_
      rintro ⟨⟨a, st'⟩, _⟩ ⟨_, _⟩ ⟨rfl, ⟨m, rfl⟩, rfl, rfl⟩
      simp only [comp_apply, Option.isSome_none, Bool.false_eq_true, if_false, stop, lawWith_pure, PMF.pure_map]
      refine .pure ⟨rfl, ?_⟩
      simp only [settle, reduceCtorEq, if_false]
      exact h.keep m k₀ _ _
    all_goals
      simp only [comp_apply, lawWith_pure, PMF.pure_bind]
      refine Eq.mpr (congrArg (Coupled After 1 0 · _) (bind_congr_support _ fun a ha => ?_)) (go _)
      rw [(lawWith_leaves (stays _) e' a ha).1]
      exact PMF.pure_map _ _

theorem near_fix (t v w) : Coupled After 1 0 (runL H C kid s ω g (if st.known = none then y else y₀) told none (.fix t v w) st (T, n, e))
    (runR H C kid s O y (handOn ω g' told y (.ask (.fix t v w)) (n, runs)) (st, (e, T), kn, y₀)) := by
  let table : kid.J.E.Program → kid.J.E.Table := fun P => SeedEngine.Setting.Answers.table fun u => (Z.low (mat kid)).read P u
    (SeedEngine.Specified.given {kid.J.E.plus} (Classical.arbitrary _) n.2.1.1 g' (fun _ => .inr told) (.inl u))
  let n' : Notes (Z.low (mat kid)) := (n.1, n.2.1, some (n.2.2.getD (fun _ => .inr told, n.2.1.1)))
  let streams := Use.table fun u => Z.read (mat kid) u ((Z.low _).lengthened n.2.1.1 (Z.spot _ u) (told _))
  have a (t) : lowL kid ω g told none (.inl (.inl (.fix t))) (T, n, e) =
      ((real kid.J.X).answer (.fix table) e).map fun r => (r.1, T, n', r.2) := by
    refine (lowL_act (c := .inl (.inl (.fix t))) (a := .fix fun _ => .inr told) (f := fun v => v) rfl).trans ?_
    have c := layer_congr (X := kid.J.X) (I := filling (Z.fill _)) (C := {kid.J.E.plus}) (F := Classical.arbitrary _) (d := ω.1)
      (c := .fix fun _ => .inr told) n hg fun _ _ q => by cases q
    rw [show settled kid.J.X (filling (Z.fill _)) ω g (.fix fun _ => .inr told) n =
      (fun _ => ((), n')) <$> call (R := Call.Ans kid.J.E) (Call.fix table) from c, lawWith_map, lawWith_call, PMF.map_comp]
    rfl
  have b := runR_one (H := H) (C := C) (s := s) (O := O) (y := y) (c := .fix table) (f := fun _ => ()) (k := fun _ => n')
    (dec := fun _ => ()) (x := .fix table streams y) (streams := streams) (b := 0) rfl (n, runs) runs (st, (e, T), kn, y₀)
  rw [show runR H C kid s O y (handOn ω g' told y (.ask (.fix t v w)) (n, runs)) (st, (e, T), kn, y₀) = _ from b, seatR_eq, runL]
  by_cases k : st.known = none
  · simp only [asking, Setup.hostOn, Setup.host, if_pos k, knownAfter, Joined.Proof.Whole.pointed, Setup.engine, via_map, via_call,
      lawWith_map, lawWith_call, a, Prod.swap, lowR_fix, PMF.map_comp]
    refine couple_same _ fun r => ⟨rfl, ?_⟩
    simp only [comp_apply, settle, reduceCtorEq, if_false]
    exact ⟨rfl, rfl, rfl, rfl, h.runs, h.salts, fun _ => ⟨told, n.2.1.1, by simp only [n', show n.2.2 = none from h.cold k]; rfl, rfl⟩, nofun⟩
  · simp only [asking, Setup.hostOn, Setup.host, if_neg k, knownAfter, Joined.Proof.Whole.pointed, via_pure, lawWith_pure, PMF.pure_map]
    exact .pure ⟨rfl, by simp only [settle, if_true]; exact h⟩
end ExactSeeds.SlotBatch.Joined.Specified.Proof.Seat
