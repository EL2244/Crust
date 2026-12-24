import MoulinHelped.Adaptive.Counted.Proof.RoundBase
/-! # The streams and the messages of a round after a fall -/
open Common Cost Moulin Moulin.Proof MoulinMajority.IdealSigner
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Moulin.Proof MoulinMajority MoulinHelped Cost.Val Common Simulator Safe
open Cost.Data (code)
open Moulin.Engine (nth)
open Stored (Note up)
open scoped ENNReal
variable {G : Setup} (k : Kit G)

/-- The streams π, where the pad of j with h moves by y. -/
def relinked [Bad] (π : Table G) (j h : Party G) (y : Vals) : Table G := π + movePads {j, h} .online h (Pi.single j y)
theorem late_relinked [Bad] (π : Table G) (j h : Party G) (y : Vals) :
    lateOf (relinked π j h y) = lateOf π + movePads {j, h} .online h (Pi.single j y) := by
  funext a b u
  by_cases e : u = .online
  · simp only [lateOf, relinked, if_pos e, Pi.add_apply]
  · simp only [lateOf, if_neg e, Pi.add_apply, zero_add]; exact (if_neg e).symm
theorem ev_couple [Fair G] {E v c c' m m'} {j h : Party G} (p : Ev E v j seat c m) (q : Ev E v h seat c' m') : Ev E v ({j, h} : Finset (Party G)) seatSet
    (.comp insert_made.code (.pair (.comp insert_made.code (.pair (.num 0) c')) c)) (m + m' + 2 ^ 21 + 5) :=
  (((ev (∅ : Finset (Party G))).insertParty q (by simp)).insertParty p (card_le_two.trans (by decide))).le (by omega)
/-- The streams T, where those from a to b move as in M. -/
def bumped (T M : Table G) (a b : Party G) : Table G := update T a (update (T a) b (T a b + M a b))
theorem bumped_made (G : Setup) : Made (2 ^ 11) fun c => ∀ E [Fair G] (t : Task G) T M (a b : Party G) wT wM, streams t T wT → streams t M wM → a ∈ seats t →
    b ∈ seats t → Ev E (pair (pair wT wM) (pair (code a) (code b))) (bumped T M a b) (streams t) c (2 ^ 36 + 2 ^ 13) :=
  ⟨_, fun E _ t T M a b wT wM hT hM ha hb => by
    have A : Ev E (pair (pair wT wM) (pair (code a) (code b))) a seat _ _ := fetch ⟨rfl, seat_size a⟩
    have B : Ev E (pair (pair wT wM) (pair (code a) (code b))) b seat _ _ := evAt (.comp .snd .snd) ⟨rfl, seat_size b⟩ rfl
    have X := (fetch (r := atSeats t (atSeats t arc)) hT).atParty A ha
    exact ((fetch (r := atSeats t (atSeats t arc)) hT).setSeat A (X.setSeat B (call2 (f := (· + ·)) (Star.addArc_made.spec E) (X.atParty B hb)
      (((fetch (r := atSeats t (atSeats t arc)) hM).atParty A ha).atParty B hb)))).le (by omega), Sized.out.trans (by decide +kernel)⟩
theorem bumped_eq [Bad] (T : Table G) {j h : Party G} (e : j ≠ h) (y : Party G → Vals) : let M := movePads {j, h} .online h y
    bumped (bumped T M j h) M h j = T + M := by
  intro M; funext a b
  have z (p : ¬ (a = j ∧ b = h)) (q : ¬ (a = h ∧ b = j)) : M a b = 0 := funext fun u => by
    show moveArc _ _ _ _ a b u = 0
    rw [moveArc, if_neg (c := b = h ∧ _) fun g => p ⟨by simpa [(mem_erase.1 g.2.1).1] using (mem_sdiff.1 (mem_erase.1 g.2.1).2).1, g.1⟩,
      if_neg (c := a = h ∧ _) fun g => q ⟨g.1, by simpa [(mem_erase.1 g.2.1).1] using (mem_sdiff.1 (mem_erase.1 g.2.1).2).1⟩, ite_self]
  by_cases p : a = h <;> by_cases q : a = j <;> by_cases p' : b = h <;> by_cases q' : b = j <;> simp_all [bumped, update_apply]
theorem relinked_made (G : Setup) : Made (2 ^ 15) fun c => ∀ E [Fair G] [Bad] (t : Task G) T (j h : Party G) y wT wF wy,
    streams t (lateOf T) wT → flags G.corrupt wF → vals y wy → j ∈ seats t → h ∈ seats t → j ≠ h →
    Ev E (pair (pair wT (pair wF wy)) (pair (code j) (code h))) (relinked T j h y) (fun T => streams t (lateOf T)) c (2 ^ 40 + 2 ^ 38) :=
  ⟨_, fun E _ _ t T j h y wT wF wy hT hF hy hj hh e => by
    generalize hv : pair (pair wT (pair wF wy)) (pair (code j) (code h)) = v
    have at' {α} {r : Cost.Rep α} {x u c n} (p : r x u) [Inside (pair (pair wT (pair wF wy)) (pair (code j) (code h))) u c n] :
      Ev E v x r c n := hv ▸ fetch p
    have J := at' (r := seat) (x := j) ⟨rfl, seat_size j⟩; have H := at' (r := seat) (x := h) ⟨rfl, seat_size h⟩
    have M : Ev E v (movePads {j, h} .online h (Pi.single j y)) (streams t) _ _ := ((at' hF).two ((ev_couple J H).two ((evTag 4).two (H.two
      (((Ev.blank (x := (0 : Party G → Vals)) (r := atSeats t vals)).setSeat J (at' hy)).two evEnd))))).comp (by
        rintro _ ⟨_, _, rfl, p₀, _, _, rfl, p₁, _, _, rfl, rfl, _, _, rfl, ⟨rfl, -⟩, _, _, rfl, p₂, rfl⟩
        exact (Star.pads_made G).spec E t _ .online h _ _ _ _ p₀ p₁ (by simp [hj, hh]) p₂)
    have bump {u M T c m a ca ma b cb mb} (p : streams t M u) (g : Ev E (pair v u) T (streams t) c m) (A : Ev E v a seat ca ma) (B : Ev E v b seat cb mb) ha hb :=
      use2 (g.two (ev_snd p)) (A.two B).inRound (e := bumped T M a b) (by
        rintro _ _ ⟨_, _, rfl, p₀, p₁⟩ ⟨_, _, rfl, ⟨rfl, -⟩, rfl, -⟩; exact (bumped_made G).spec E t T M a b _ _ p₀ p₁ ha hb)
    refine (M.keep fun u p => (bump p (bump p (at' hT).inRound J H hj hh) H J hh hj).as fun _ g => by rwa [bumped_eq _ e, ← late_relinked] at g).le ?_
    simp only [Code.sizes]; omega, Sized.out.trans (by decide +kernel)⟩
/-- The messages of the signers in H less their pads with j. -/
def unpadded {α : Type} (H : Finset (Party G)) (j : Party G) (T : Table G) (spoke : Party G → Option α) (sent : Party G → Vals) (i : Party G) : Vals :=
  if i ∈ H ∧ (spoke i).isSome then sent i - padAmong T {i, j} i else 0
theorem unpadded_made : Made (2 ^ 16) fun c => ∀ E β π [Lends E G k β π] (α : Type) (r : Party G → Cost.Rep α) (t : Task G) H (j : Party G) T spoke sent
    wt wT wH ws wm, task t wt → streams t (lateOf T) wT → seatSet H wH → (∀ i, maybe (r i) (spoke i) (ws.get (code i).path)) → atSeats t vals sent wm →
    j ∈ t.signers → H ⊆ t.signers → Ev E (pair (pair (pair wt wT) (pair wH (code j))) (pair ws wm)) (unpadded H j T spoke sent) (atSeats t vals) c
      (11 * 2 ^ 38 + 2 ^ 8 * π) :=
  ⟨_, fun E β π _ α r t H j T spoke sent wt wT wH ws wm ht hT hH hs hm hj e => by
    generalize hv : pair (pair (pair wt wT) (pair wH (code j))) (pair ws wm) = v
    have at' {α} {r : Cost.Rep α} {x u c n} (p : r x u) [Inside (pair (pair (pair wt wT) (pair wH (code j))) (pair ws wm)) u c n] :
      Ev E v x r c n := hv ▸ fetch p
    have cell (i : Held seat) (q : i.a ∈ H.sort (· ≤ ·)) : Ev E (pair v i.w) (unpadded H j T spoke sent i.a) vals _ _ :=
      have q := (mem_sort _).1 q; have I := ev_snd (E := E) (v := v) i.ok
      have S := keyedBy.get (P := fun _ => True) (key := code) (r := fun i => maybe (r i)) (at' (x := spoke) fun i _ => hs i).inRound I trivial
      evIte ((ev ((spoke i.a).isSome = true)).test (by simp [q])) (fun _ => ev_subV ((at' hm).inRound.atParty I (signer_seat (e q)))
        (use2 ((at' ht).two (at' hT)).inRound ((ev_couple I (at' (r := seat) (x := j) ⟨rfl, seat_size j⟩).inRound).two I) (by
          rintro _ _ ⟨_, _, rfl, p₀, p₁⟩ ⟨_, _, rfl, p₂, rfl, -⟩
          exact (among_made k).spec E β π t T _ _ 2 _ _ _ p₀ p₁ p₂ (signer_seat (e q)) (by simp [signer_seat hj, signer_seat (e q)]) card_le_two (by decide)))) fun _ => Ev.blank
    refine ((evCells (s := 2 ^ 30) ((at' hH).as fun _ p => seatSet_sort p (few_signers ht.2.1 e)) cell).as fun _ p i _ => p.table (fun i q => ?_) i).le ?_
    · rw [unpadded, if_neg fun g => q ((mem_sort _).2 g.1)]; exact Blank.out
    · clear cell; simp only [Code.sizes]; omega, Sized.out.trans (by decide +kernel)⟩

section
variable (j h : Party G) (z : Stand G × Stored.Side G) (d : Transcript G) (H : Finset (Party G)) (π : Table G) (pads : Vals)
/-- The pad that j is to have, with the tables after the calls of a round that closes. -/
def wanted : Stored.Over G (Vals × Stored.Side G) := letI := Bad.of (insert j z.1.fallen)
  (Stored.sender z d j).elim ((Stored.sender z d h).elim (pure (pads, z.2)) fun y => if ∀ i ∈ H, (z.2.spoke d i).isSome then
      (fun r => (r.1 - ∑ i ∈ H, r.2.sent d i, r.2)) <$> Stored.close { y.1 with party := h } y.2 z.1.s z.2 else pure (pads, z.2))
    fun y => pure (z.2.sent d j - (y.2.body (additiveShares d.task j y.1.own.2)).sum, z.2)
def patched (r : Vals × Stored.Side G) : Stand G × Stored.Side G := let π' := @relinked G (Bad.of z.1.fallen) π j h (r.1 - pads)
  ({ z.1 with links := z.1.links.map fun y => if y.1 = d then (d, π') else y },
    { r.2 with sent := update r.2.sent d (unpadded H j π' (r.2.spoke d) (r.2.sent d)) })
theorem patchRound_eq : Stored.patchRound j z d = let H := d.task.signers \ insert j z.1.fallen; let π := (z.1.links.lookup d).getD 0
    H.min.elim (pure z) fun h => patched j h z d H π (padAmong π (insert j H) j) <$> wanted j h z d H (padAmong π (insert j H) j) := by
  unfold Stored.patchRound wanted
  refine congrArg (Option.elim _ _) (funext fun h => ?_)
  cases Stored.sender z d j with
  | some y => rfl
  | none =>
    cases Stored.sender z d h with
    | none => rfl
    | some y => dsimp only [Option.elim]; split_ifs <;> rfl
end
end MoulinHelped.Adaptive.Code
