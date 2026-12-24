import MoulinMajority.Adaptive.OnBytes.Counted.Proof.KemCoreEarly
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.ActsShown
import MoulinMajority.Adaptive.Counted.Proof.PatchFalls
import MoulinMajority.Adaptive.Counted.Proof.WithoutLate
/-! # The real steps after the commit point, and a fall -/
open Common Cost Moulin Moulin.Proof MoulinMajority.IdealSigner
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Adaptive.Code.Bare
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Proof.Box (Ora X)
open MoulinMajority.Adaptive.Code.Game MoulinMajority.Adaptive.Code.Safe MoulinMajority.Safe
open OnBytes (replyLate held)
open OnBytes.Code (waved heldAt)
open Fall (ev_part ev_touch Touched)
open scoped MoulinMajority.Adaptive.Counted
attribute [local irreducible] Counted.tabulated
variable {G : Setup} (k : Kit G)

theorem late_eq [Fair G] [Bad] (c r p) (s : State G) : replyLate c r p s = s.runs[c]?.elim (pure (.quiet, s)) fun a =>
    (takeBy a (fun _ _ => False) r p).elim (pure (.quiet, s)) (onReply aids.η c r a s) := by
  rw [replyLate]
  rcases s.runs[c]? with _ | a
  · rfl
  · simp only [Option.elim_some, ← heard_eq]
    rcases a.heard r p with _ | _ | _
    exacts [rfl, rfl, settle_hooks ..]
theorem late_made : Made (2 ^ 28) fun g => ∀ E β π [Lends E G k β π] δ o [Bad] n c r p (s : State G) wc wr wp ws, n + 4 < 2 ^ 299 → cnt c wc →
    common β r wr → priv p wp → state β n s ws → Cost.Ex E δ (oraPort β o) (pair (tuple [wc, wr, wp]) ws) (replyLate c r p s)
      (Cost.both said (state β (n + 4))) g (4700 * 2 ^ 38 + 8600 * π + 2 ^ 11 * (counts β o).f + (counts β o).B) :=
  ⟨_, fun E β π L δ o _ n c r p s wc wr wp ws hn h₀ h₁ h₂ h₃ => by
    have : Has _ c wc := ⟨h₀⟩; have : Has _ r wr := ⟨h₁⟩; have : Has _ p wp := ⟨h₂⟩; have : Has _ s ws := ⟨h₃⟩; have := L.large
    have up {v c m} (h : Ev E v s (state β n) c m) := h.as (r' := state β (n + 4)) fun _ q => q.mono (by omega)
    rw [tuple3, late_eq]
    refine' exLe (exSome (use2 (ev s.runs) (ev c) ((lateAt_made k).spec E β π _ s.runs c)) (exPure (ev_pair ev_quiet (up (ev s)))) fun a wa e ha => ?x₁) ?x₂
    case x₁ =>
      have : Has _ a wa := ⟨ha⟩
      refine' exSome (r := fun y w => either said (going β (lateKind β G) ⟨a.transcript.task, r :: a.transcript.past⟩ a.party 3) y w ∧
          a.transcript.past.length < 44 ∧ a.result.join = none) ((use2 evEnd ((ev a).two ((ev r).two (ev p))) ?x₃).as ?x₄)
            (exPure (ev_pair ev_quiet (up (ev s)))) fun y wy _ hy => ?x₅
      case x₃ =>
        rintro _ _ - ⟨_, _, rfl, p₀, _, _, rfl, p₁, p₂⟩
        exact (taking_made k (.num 0)).spec E β π _ _ _ _ _ _ _ _ _ a (fun _ _ => False) r p _ 1 _ _ _ p₀ p₁ p₂ fun _ _ _ _ _ => ev_false id
      case x₄ =>
        generalize takeBy a (fun _ _ => False) r p = o
        cases o; exacts [fun _ q => q.1, fun _ q => ⟨q.1.1, q.1.2, q.2 rfl⟩]
      case x₅ =>
        refine' exKeep (use3 (s := state β n) (ev s) (ev c) (ev_running (K := lateKind β G) (rH := fun _ => Cost.both cnt keep) (rK := ready)
          (x := { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }) ha.1.1 nofun (ev a.party)
          (use2 (ev a.transcript) (ev r) fun _ _ p₀ p₁ => (longer_made G).spec E β _ _ _ _ p₀ p₁ hy.2.1) (ev a.own) (ev a.log.head?) evNone
          ((ev a.result).as fun _ q => ⟨q.1, by simp [hy.2.2]⟩))
          fun _ _ _ p₀ p₁ p₂ => (setLate_made k).spec E β π n s c _ _ _ _ p₀ p₁ p₂ ⟨a, e, rfl⟩) fun wz hz =>
          Ex.caseSum (onReply aids.η c r a s) ((ev_snd hy.1).inRound) (fun z => exPure (ev_pair (ev_snd z.ok)
            ((ev_snd hz).inRound.as fun _ q => state.mono (n := n) q (by omega)))) fun z =>
            (exUse2 (ev c) ((ev_snd z.ok).two (ev_snd hz).inRound) ?x₇ (s := Cost.both said (state β (n + 2)))).mono
              (fun _ _ q => ⟨q.1, state.mono (n := n + 2) q.2 (by omega)⟩) le_rfl
        case x₇ =>
          rintro _ _ p₀ ⟨_, _, rfl, p₁, p₂⟩
          exact (settle_made k codes).spec 2 le_rfl E β π δ _ _ _ aids _ hooked n _ c _ _ _ _ _ _ _ (by omega) p₀ p₁.twice p₂
            ⟨List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1, rfl, rfl, rfl, hy.2.2⟩
    case x₂ => exact billed β π (counts β o).f (counts β o).B 0 0 L.large.2.1 (by decide +kernel),
  have : Sized (settle_made k codes).code (3 * 2 ^ 26) := ⟨Sized.out.trans (by decide +kernel)⟩
  Sized.out.trans (by decide +kernel)⟩
theorem next_hooks [Bad] (c r p) (s : State G) : State.answer realHooks (.next c r p) s = State.answer aids.η (.next c r p) s := by
  simp only [State.answer, show ∀ c p s, State.settle (G := G) realHooks c p s = State.settle aids.η c p s from settle_hooks _]
theorem open_hooks [Bad] (c ts msg) (s : State G) : State.open realHooks c ts msg s = State.open aids.η c ts msg s := by
  simp only [State.open, show ∀ c p s, State.settle (G := G) realHooks c p s = State.settle aids.η c p s from settle_hooks _]
/-- A signing session that opens has few attempts. -/
theorem open_waved [Fair G] [Bad] {β n w} {s : State G} (h : state β n s w) (c ts msg) :
    Leaves (fun y => ∀ u, said y.1.1 u → waved ts y.1.1 u) (State.open aids.η c ts msg s) := by
  rw [open_eq]
  obtain ⟨adds, -, p, -⟩ := h.2.1
  have p := p c
  rcases e : s.runs[c]? with _ | a; · exact fun _ p => ⟨p, nofun⟩
  simp only [e, Option.elim_some] at p ⊢
  rcases e' : a.result with _ | _ | b; iterate 2 exact fun _ p => ⟨p, nofun⟩
  simp only [Option.join_some, Option.elim_some]
  split_ifs with o; swap; · exact fun _ p => ⟨p, nofun⟩
  have q := p.2.2.2.2.2.2.2.1
  rw [show (less adds a).result = _ from e'] at q
  have lt τ m := image_lt q.2.2 (o.2.2 τ m)
  exact .map _ (.of_forall (fun _ _ p => ⟨p, fun _ _ => ⟨few_tries o.2.1 lt, lt⟩⟩) _)

/-! ## A fall -/
/-- The parties of all runs and shares. -/
def owners (z : Stand G) : List (Party G) := z.w.runs.map (·.party) ++ z.s.runs.map (·.party) ++ z.s.stored.map (·.1)
theorem count_owners (z : Stand G) (p : Party G → Bool) :
    (owners z).countP p = z.w.runs.countP (p ·.party) + z.s.runs.countP (p ·.party) + z.s.stored.countP (p ·.1) := by
  simp only [owners, List.countP_append, List.countP_map]; rfl
theorem may_made : Made (2 ^ 8) fun c => ∀ E β π [Lends E G k β π] n (z : Stand G) (j : Party G) wz, G.Bears z.fallen → bared β n z wz →
    Ev E (pair (code j) wz) (z.May j) (sized 2) c (2 ^ 11 + 4 * π) :=
  ⟨_, fun E β π _ n z j wz ht hz => by
    have : Has seat j (code j) := ⟨rfl, seat_size j⟩
    have g₀ : Ev E (pair (code j) wz) z.fallen flags _ _ := (ev_part 1).place 5 fun _ e => e ▸ mem_fallen (F := z.fallen) ▸ hz.2.1.2.2.2.2.2.2
    have g₁ : Ev E (pair (code j) wz) _ (upto 64) _ _ := table.get (f := fun ρ : ℕ => #(G.members ρ ∩ z.fallen))
      ((ev_part 2).holds hz.2.2) (x := G.committee j) (b := 257) inferInstance
    have g₂ : Ev E (pair (code j) wz) #(G.members (G.committee j) ∩ z.fallen) (sized 8) _ _ := g₁.as fun _ u => sized_le (by decide +kernel) (upto_sized u)
    have g₃ : Ev E (pair (code j) wz) (G.f (G.committee j)) (upto 63) _ _ := inferInstance
    have g₄ : Ev E (pair (code j) wz) (G.f (G.committee j)) (sized 7) _ _ := g₃.as fun _ u => sized_le (by decide +kernel) (upto_sized u)
    exact (Ev.test inferInstance (may_iff ht).symm).le (by omega), Sized.out.trans (by decide +kernel)⟩
theorem held_made : Made (2 ^ 18) fun c => ∀ E β π [Lends E G k β π] n (z : Stand G) (j : Party G) wz, n < 2 ^ 299 → bared β n z wz →
    Ev E (pair (code j) wz) (held z j) (heldAt (2 ^ 38 * (n + 1)) false j) c ((owners z).countP (· = j) * (2 ^ 40 + 2 * π) + 2 ^ 12) :=
  ⟨_, fun E β π _ n z j w lt h => by
    have hj : Ev E (pair (code j) w) j seat .fst 1 := ⟨_, _, rfl, ⟨rfl, seat_size j⟩, le_rfl⟩
    have S := (ev_part (E := E) (v := code j) 1).holds h.2.1
    have e₂ := h.2.1.1
    have n₃ := List.countP_le_length (l := z.s.runs) (p := fun a => a.party = j)
    have n₄ := List.countP_le_length (l := z.s.stored) (p := fun y => y.1 = j)
    have L := S.place (r' := lates β) 0 fun _ u => u.2.1
    have C := ev_map (Acts.ev_kept (g := fun a => a.own) (s := Cost.both cnt keep) (ev_latesOf L hj)
      (fun i => use2 L.inRound (ev_snd i.ok) ((lateAt_made k).spec E β π _ _ _)) (fun a u p => (ev_id p).place 2 fun _ g => g.2.2.2.1) (by omega))
      fun y => (ev_snd y.ok).comp (Fall.points_made.spec E _)
    have D := ev_map (f := fun y => (y.2.1, Counted.vec y.2.2))
      ((ev_storedOf (S.place 2 fun _ u => u.2.2.2.1) hj).as fun _ u => u.le (List.countP_eq_length_filter ..).ge) fun y =>
      codePair (h := (⟨_, _, rfl, y.ok.2.1.1, le_rfl⟩ : Ev E (pair _ y.w) y.a.2.1 _ (.comp .fst (.comp .snd .snd)) 5))
        (h' := evVec (h := (⟨_, _, rfl, y.ok.2.2, le_rfl⟩ : Ev E (pair _ y.w) y.a.2.2 _ (.comp .snd (.comp .snd .snd)) 5)))
    have := Nat.size_le.2 ((n₃.trans e₂.1).trans_lt lt); have := Nat.size_le.2 ((n₄.trans e₂.2).trans_lt lt)
    refine (ev_five evEnd evEnd evEnd (codePair (h := C.paid (q := 2 ^ 38) (by omega)) (h' := D.paid (q := 2 ^ 38) (by omega))) evEnd ?_).le ?_
    · rintro _ _ _ u _ - - - d -
      refine ⟨⟨d.1.trans ?_, d.2.trans (by omega)⟩, nofun⟩
      simp only [held, Stand.history, OnBytes.Counted.points, List.map_map]; rfl
    · simp only [count_owners, Nat.add_mul, Nat.mul_add, Nat.mul_left_comm _ 2 π]; omega, Sized.out.trans (by decide +kernel)⟩
theorem without_made : Made (2 ^ 12) fun c => ∀ E β π [Lends E G k β π] n (z : Stand G) (j : Party G) wz, n < 2 ^ 299 → z.w.tables = [] → z.May j →
    bared β n z wz → Ev E (pair (code j) wz) (z.without j) (bared β n) c ((owners z).countP (· = j) * 2 ^ 12 + 2 ^ 13 + 4 * π) :=
  ⟨_, fun E β π _ n z j w lt e may h => by
    have hj : Ev E (pair (code j) w) j seat .fst 1 := ⟨_, _, rfl, ⟨rfl, seat_size j⟩, le_rfl⟩
    have S := (ev_part (E := E) (v := code j) 1).holds h.2.1
    have F : Ev E (pair (code j) w) (@Setup.corrupt (Bad.of (z.without j).fallen) G) flags _ _ :=
      (table.put (f := (· ∈ z.fallen)) (f' := (· ∈ insert j z.fallen)) (S.place 5 fun _ u => mem_fallen (F := z.fallen) ▸ u.2.2.2.2.2.2) hj (ev_true trivial)
        (by simp) fun _ e => by simp [e]).as fun _ p => by rw [mem_fallen, Stand.fallen_without]; exact p
    have C := (ev_part (E := E) (v := code j) 2).holds h.2.2
    have mine : #(G.members (G.committee j) ∩ insert j z.fallen) = #(G.members (G.committee j) ∩ z.fallen) + 1 := by
      rw [inter_insert_of_mem (by simp [Setup.members]), card_insert_of_notMem fun e => may.1 (mem_inter.1 e).2]
    have old := table.get C (ev (G.committee j))
    have C' := table.put (f' := fun ρ => #(G.members ρ ∩ (z.without j).fallen)) C (ev (G.committee j))
      ((Ev.wantCode (e := #(G.members (G.committee j) ∩ z.fallen) + 1)).as fun _ u => ⟨u.1, by
        have := may.2 (G.committee j); have := t_le (G := G) (ρ := G.committee j) Manned.out; unfold Setup.f at *; omega⟩)
      (by rw [Stand.fallen_without, mine]) fun ρ e => by rw [Stand.fallen_without, inter_insert_of_notMem (by simpa [Setup.members] using e.symm)]
    obtain ⟨⟨l, q, p⟩, p', n₁, n₃⟩ := h.1
    have n₂ := h.2.1.1
    have parties : l.map (·.party) = z.w.runs.map (·.party) := by simpa [comp_def, fixed] using congrArg (List.map (·.party)) q
    have count : l.countP (·.party = j) = z.w.runs.countP (·.party = j) := by simpa [List.countP_map, comp_def] using congrArg (List.countP (· = j)) parties
    let stop (a : PrepRun G) : PrepRun G := { a with wait := if a.party = j then none else a.wait }
    have W := (ev_part (E := E) (v := code j) (w := w) 0).comp (c' := .fst) (e' := ()) (r' := same (place 0 w).fst) fun _ e => ⟨_, 1, rfl, congrArg _ e, le_rfl⟩
    have T := ev_touch (r := maybe (earlyRun β)) (f := fun i => (l.map stop)[i]?)
      ((ev_earliesOf (W.holds p) hj).as fun _ g => g.le (numbers_length (i := inferInstance) ..).le) (part 1 .start W) fun i e u g =>
        (ev_earlyAt (W.holds p).inRound (ev_snd g)).comp (c' := .pair (.num 1) (.comp (six (placeCode 0) (placeCode 1) (placeCode 2) (placeCode 3) (.num 0)
          (placeCode 5)) .snd)) (m' := 64) fun y g => by
          obtain ⟨a, (o : l[i]? = _), rfl⟩ := mem_numbers.1 e
          simp only [List.getElem?_map, o, Option.map_some, stop, if_true] at g ⊢
          exact ⟨_, _, rfl, ⟨rfl, ⟨g.2.1.1, nofun⟩, g.2.2.1, g.2.2.2.1, g.2.2.2.2.1, g.2.2.2.2.2.1, rfl, g.2.2.2.2.2.2.2⟩, by decide⟩
    have := Nat.size_le.2 ((List.countP_le_length (p := fun a => decide (a.party = j))).trans_lt ((List.length_map _ ▸ parties ▸ (List.length_map _).trans_le n₁).trans_lt lt))
    refine (ev_bared (z := z.without j) (((ev_three (part (x := ()) (r := fun _ u => u = num l.length) 0 p.1 W) (T.paid (q := 2 ^ 11) (by omega))
        (part 2 p.2.2 W)).two (ev_passes ((ev_part 0).holds h.1))).as ?_)
      (@ev_state G β E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Bad.of _) _ _ ((List.length_map _).trans_le n₂.1) n₂.2
        ((hj.two (S.place (r' := lates β) 0 fun _ u => u.2.1)).comp fun _ ⟨_, _, e, p, p'⟩ => e ▸ p.1 ▸ (Fall.stopped_made G).spec E β _ j _ p'
          (n₂.1.trans_lt (lt.trans (by decide))))
        (S.place 1 fun _ u => u.2.2.1) (S.place 2 fun _ u => u.2.2.2.1) (S.place 3 fun _ u => u.2.2.2.2.1) (S.place 4 fun _ u => u.2.2.2.2.2.1) F le_rfl le_rfl)
      C').le ?_
    · rintro _ ⟨_, _, rfl, ⟨_, t, _, rfl, g₀, g, g'⟩, g''⟩
      refine ⟨⟨l.map stop, ?_, g₀.trans (by simp), g.table fun i e => ?_, indexed.congr Run.party (by simp [stop]) g'⟩, g'', (List.length_map _).trans_le n₁, n₃⟩
      · have : ∀ a : PrepRun G, fixed (stop a) = stop (fixed a) := fun _ => rfl
        simp only [List.map_map, comp_def, this, Stand.without]
        rw [← comp_def stop, ← List.map_map, q, List.map_map]
        refine List.map_congr_left fun a _ => ?_
        simp only [comp_def, stop, fixed, renamed, Run.mk.injEq, Prod.mk.injEq, Private.mk.injEq, true_and, and_true]
        refine ⟨funext fun i => ?_, rfl⟩
        split_ifs; swap; · rfl
        rw [@own_eq G (Bad.of z.fallen) _ e a _ (fun _ => rfl) []]
        cases o : a.transcript.sid <;> simp [World.own, strip, o, Prod.mk_zero_zero]
      · have := p.2.1 i
        cases o : l[i]? <;> simp only [List.getElem?_map, o, Option.map_some, Option.map_none] at this ⊢
        · exact this
        · simp only [stop]; rwa [if_neg fun u => e (.inr (mem_numbers.2 ⟨_, o, u⟩))]
    · have : wd 64 ≤ 8 := by decide +kernel
      simp only [count_owners, count, Nat.add_mul]; omega, Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Adaptive.Code.Bare
