import Moulin.ASpec
/-! A phase holds at most two challenges for each nonce. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Fields MM Spec Classical
variable {o : Ops} {U : Setup} {P : SP}

def FewPicks (P : SP) : Prop := P.dead = false → ∀ φ ∈ P.phases, φ.picks.length ≤ 2 * (nonces φ.I).length
theorem FewPicks.set {t : Nat} {ψ : RPhase} {Q : SP} (h : FewPicks P) (d : P.dead = false) (e : Q.phases = P.phases.set t ψ)
    (k : ψ.picks.length ≤ 2 * (nonces ψ.I).length) : FewPicks Q := fun _ φ m => by
  rw [e] at m
  exact (List.mem_or_eq_of_mem_set m).elim (h d φ) fun z => z ▸ k
attribute [local irreducible] form evalH picksOf Counted Spec.tagsFor shuts valV in
theorem few_online {cs k t φ x sum lk} (h : FewPicks P) (d : P.dead = false) (m : φ ∈ P.phases) : FewPicks (Spec.online o U P cs k t φ x sum lk).2.1 := by
  unfold Spec.online
  dsimp only
  split
  · split
    · exact h
    split
    · exact h
    · next L z => exact h.set d rfl (Nat.le_of_eq (length_picks z))
  split
  · split
    · exact h
    · exact h.set d rfl (h d φ m)
  · exact h
attribute [local irreducible] form evalH keyOf in
theorem few_free {t φ g bit x} (h : FewPicks P) (d : P.dead = false) (m : φ ∈ P.phases) : FewPicks (Spec.free o P t φ g bit x).2.1 := by
  unfold Spec.free
  dsimp only
  split
  · exact h.set d rfl (h d φ m)
  split
  · exact h
  split
  · exact h.set d rfl (h d φ m)
  · exact nofun
attribute [local irreducible] form evalH inMask pubH Masks in
theorem few_begin {cs k own ms I M} (h : FewPicks P) : FewPicks (Spec.begin o U P cs k own ms I M).2.1 := by
  unfold Spec.begin
  split
  · exact h
  · exact fun d φ m => (List.mem_append.1 m).elim (h d φ) fun z => by rw [List.mem_singleton.1 z]; exact Nat.zero_le _
attribute [local irreducible] Spec.online Plan.read valsRead mates phasePlan in
theorem few_steps {rid cs k φ t r b} (h : FewPicks P) (d : P.dead = false) (m : φ ∈ P.phases) : FewPicks (steps o U P rid cs k φ t r b).2.1 := by
  unfold steps opening Spec.check
  dsimp only
  repeat' split
  all_goals first | exact h | exact few_online h d m
attribute [local irreducible] steps Spec.free Spec.begin valsRead peers in
theorem few_late (h : FewPicks P) (d : P.dead = false) {e : Entry} (he : e ∈ [Entry.begin, .assist, .phase, .free, .handed]) (inp msg : Bytes) :
    FewPicks (call o U P e inp msg).2.1 := by
  have g : ∀ {p x}, phaseAt P p = some x → x.1 ∈ P.phases := fun z => List.mem_of_getElem? (openAt_get ((phaseAt_eq P _).symm.trans z)).1
  unfold call
  dsimp only
  rw [if_neg (by rw [d]; nofun)]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl <;> dsimp only
  · repeat' split
    all_goals first | exact h | exact few_begin h
  · repeat' split
    all_goals first | exact h | exact few_begin h
  · split
    · next z => exact few_steps h d (g z)
    · exact h
  · split
    · next z _ =>
      split
      · exact few_free h d (g z)
      · exact h
    · exact h
  · unfold Spec.handed
    split
    · split
      · exact h
      · exact nofun
    · exact h
theorem few_call (hI : SInv U P) (h : FewPicks P) (e : Entry) (inp msg : Bytes) : FewPicks (call o U P e inp msg).2.1 := by
  by_cases hS : Stuck P
  · rw [stuck_call hI hS]; exact h
  by_cases he : e ∈ [Entry.begin, .assist, .phase, .free, .handed]
  · exact few_late h (alive hS).1 he inp msg
  rcases three (o := o) hI hS e inp msg with ⟨-, _, z, -⟩ | ⟨x, -, n, d | g⟩
  · rw [z]; exact h
  · rcases d.2.2 with z | ⟨t, z, -⟩ <;> rw [z]
    · exact nofun
    · exact h
  have p := pinv hI
  have k : x.1.ph = (pub P).ph → ¬ Ready U (pub P) → FewPicks (call o U P e inp msg).2.1 := fun a b _ φ m => by
    have z := congrArg Pub.ph g.pub
    rw [a, (p.idle b).2] at z
    rw [List.map_eq_nil_iff.1 z] at m; cases m
  have dd := g.dead
  cases n with
  | first rid rc th z => exact k rfl fun ⟨_, a, _⟩ => by rw [(p.fresh z).1] at a; cases a
  | run c th hr hc | pass c th hr hc | moved c th hr hc | close hr hc => exact k rfl fun ⟨_, a, _⟩ => by rw [hc] at a; cases a
  | post cs c th hr hc z =>
    refine k rfl fun ⟨_, a, b, y⟩ => ?_
    cases hc.symm.trans a
    rcases z with z | z
    · rw [z.1] at b; cases b
    · omega
  | write cs c th q hr hc hk => exact k rfl fun ⟨_, _, b, _⟩ => by rw [hk] at b; cases b
  | ready cs c th st un wh hr hc hk z => exact k rfl fun ⟨_, a, _, y⟩ => by cases hc.symm.trans a; omega
  | report => exact fun z => by rw [z] at dd; simp at dd
  | _ => exact absurd (by decide) he
theorem few_from (o : Ops) (l : List Call) : ∀ {P : SP}, SInv U P → FewPicks P → FewPicks (after U o P l) := by
  induction l with
  | nil => exact fun _ h => h
  | cons c l ih => exact fun hI h => ih (sinv_call hI ..) (few_call hI h c.e c.inp c.msg)
theorem few_after (o : Ops) (hI : SInv U P) (h : P.rid = none) (l : List Call) : FewPicks (after U o P l) :=
  few_from o l hI fun _ φ m => by
    rw [(hI.idle fun ⟨_, a, _⟩ => by rw [(hI.fresh h).2.1] at a; cases a).2] at m; cases m
end Threshold.Moulin
