import MoulinMajority.Sealed.Adaptive.Moves.Witness.SignsStatement
import MoulinMajority.Sealed.Adaptive.Moves.Witness.SignsStatic
import MoulinMajority.Sealed.Adaptive.Moves.Witness.Tidy
import MoulinMajority.Sealed.Adaptive.Moves.Witness.Controls
import MoulinMajority.Sealed.Adaptive.Moves.Same.Main
/-! # The static run, step by step, in the game with falls -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness
open Classical Finset Common Common.Threshold
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Adaptive.Sessions hiding Given
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X Finds)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.ByteMove.Hand (Tri Sit)
open MoulinMajority.Witness.More (fineTable)
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same
namespace Carry
variable {G : Setup} {T : Site} {K : MoulinMajority.Kem} {o : Tables G} {i : Party G}

/-! ## What a step adds to a machine -/
theorem step_named (W : Gear G) (d : Desk G) (x) : Leaves (fun y => ∃ l, y.2.named = d.named ++ l ∧ ∀ r ∈ l, y.1.stored = some r.2.1 ∧ y.1.name = r.1) (d.step W i x) := by
  have idle {w : Said G} {e : Desk G} (h : e.named = d.named) : Leaves (fun y : Said G × Desk G => ∃ l, y.2.named = d.named ++ l ∧ ∀ r ∈ l, y.1.stored = some r.2.1 ∧ y.1.name = r.1) (pure (w, e) : Acts G _) :=
    ⟨[], h.trans (List.append_nil _).symm, nofun⟩
  have give (p x) : Leaves (fun y => ∃ l, y.2.named = d.named ++ l ∧ ∀ r ∈ l, y.1.stored = some r.2.1 ∧ y.1.name = r.1) (d.give W i p x) := by
    unfold Desk.give
    split
    swap; · exact idle rfl
    refine leaves_any _ fun y => ?_
    split
    swap; · exact idle rfl
    rename_i z
    refine ⟨_, rfl, fun r m => ?_⟩
    cases z
    exacts [(nomatch m), by cases List.mem_singleton.1 (show r ∈ [_] from m); exact ⟨rfl, rfl⟩]
  unfold Desk.step
  split
  · exact idle rfl
  · exact idle rfl
  · have ite {P : Said G × Desk G → Prop} {c : Prop} [Decidable c] {p q : Acts G _} (h : Leaves P p) (h' : Leaves P q) : Leaves P (if c then p else q) := by split_ifs; exacts [h, h']
    split
    · exact ite (leaves_any _ fun _ => ite (idle rfl) (leaves_any _ fun _ => leaves_any _ fun _ => idle rfl)) (idle rfl)
    · exact idle rfl
  · exact idle (by split_ifs <;> rfl)
  · exact give ..
  · exact leaves_any _ fun _ => leaves_after (give ..) fun _ u => u
theorem at_named (s : Machine G) (c) : ∃ l, (stepAt T K o i s c).2.2.named = s.2.named ++ l ∧ ∀ r ∈ l, (stepAt T K o i s c).1.stored = some r.2.1 ∧ (stepAt T K o i s c).1.name = r.1 := by
  rw [stepAt_eq]; exact used_leaves (step_named ..) ..
theorem at_made (s : Machine G) (c) : s.1.2.made ⊆ (stepAt T K o i s c).2.1.2.made := by rw [stepAt_eq]; exact (purse_kept ..).2.2
/-- A new process is a copy, or its task holds the hash of its committee. -/
theorem at_fresh (s : Machine G) (c) {p} (free : s.2.procs p = none) : ∀ a ∈ (stepAt T K o i s c).2.2.procs p, (∃ p', s.2.procs p' = some a) ∨
    a.proc.t.Ok ∧ a.proc.parts.getD 3 [] = List.ofFn (pointAt T o s.1.2.pk (.inl (.inr (.hash (cohort (G := G) a.proc.t.committee).raw)))) := by
  have give (q x) : Leaves (fun y : Said G × Desk G => y.2.procs p = none) (s.2.give (gear K G) i q x) := by
    unfold Desk.give
    split
    swap; · exact free
    rename_i a ha
    refine leaves_any _ fun y => ?_
    split
    swap; · exact free
    exact (update_of_ne (by rintro rfl; cases free.symm.trans ha) ..).trans free
  rw [stepAt_eq]
  generalize eval o (ordered (eval o (T.cohorts s.1.2.pk)) i s c) = x
  intro a m
  replace m : (usedBy K i (pointAt T o s.1.2.pk) ((s.2.step (gear K G) i x).via (Wish.real i s.1.1.1 s.1.1.2)) s.1.2).1.2.procs p = some a := m
  have none' {P : Acts G (Said G × Desk G)} (h : Leaves (fun y => y.2.procs p = none) P) (m : (usedBy K i (pointAt T o s.1.2.pk) (P.via (Wish.real i s.1.1.1 s.1.1.2)) s.1.2).1.2.procs p = some a) : False := by
    cases (used_leaves h ..).symm.trans m
  unfold Desk.step at m
  split at m
  · exact (none' (by exact free) m).elim
  · exact (none' (by exact free) m).elim
  · rename_i q t src parts
    split at m
    swap; · exact (none' (by exact free) m).elim
    rename_i y _
    by_cases h : s.2.procs q = none ∧ t.Ok ∧ i ∈ everyone t
    swap; · rw [if_neg h] at m; exact (none' (by exact free) m).elim
    rw [if_pos h, Hop.via_bind, usedBy_bind, used_unsent (p := admits t y.2 parts) ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩] at m
    dsimp only at m
    by_cases ad : eval (answers T K o i s.1) (admits t y.2 parts) = true
    swap; · rw [if_pos ad] at m; exact (none' (by exact free) m).elim
    rw [if_neg (not_not.2 ad)] at m
    have := used_leaves (K := K) (i := i) (P := fun z : Said G × Desk G => ∀ a ∈ z.2.procs p, a.proc.t = t ∧ a.proc.parts = parts) (leaves_any _ fun _ => leaves_any _ fun _ a e => by
      by_cases u : p = q
      · subst u; cases (update_self ..).symm.trans e; exact ⟨rfl, rfl⟩
      · cases free.symm.trans ((update_of_ne u ..).symm.trans e)) _ _ _ _ a m
    rw [this.1, this.2]
    exact .inr ⟨h.2.1, (of_decide_eq_true ad).1⟩
  · rename_i q q'
    replace m : (if s.2.procs q' = none then { s.2 with procs := update s.2.procs q' (s.2.procs q) } else s.2).procs p = some a := m
    split_ifs at m
    · by_cases u : p = q'
      · subst u; exact .inl ⟨q, (update_self p (s.2.procs q) s.2.procs).symm.trans m⟩
      · exact .inl ⟨p, (update_of_ne u (s.2.procs q) s.2.procs).symm.trans m⟩
    · exact .inl ⟨p, m⟩
  · exact (none' (give ..) m).elim
  · refine (none' ?_ m).elim
    exact leaves_any _ fun _ => leaves_after (give ..) fun _ u => u

/-! ## The table -/
open MoulinMajority.Sealed.OnBytes.Moves.Making.Seen (seed cx Sent told told_cons told_append Accepts seen seen_mem rule start Clear)
abbrev kem : MoulinMajority.Kem := MoulinMajority.ByteMove.Wit.plainKem
abbrev site : Site := ⟨MoulinMajority.Sealed.OnBytes.Moves.Making.Seen.site.context⟩
abbrev Old := MoulinMajority.Sealed.OnBytes.Moves.Making.Seen.Board
variable (A A' : MoulinMajority.Table Tri)
abbrev low := MoulinMajority.Sealed.OnBytes.Moves.Making.Seen.Next.tbl fineTable A A' 0
def lifted : Tables six
  | .inl z => fineTable z
  | .inr (.inl f) => MoulinMajority.Sealed.OnBytes.Moves.Making.Seen.Next.funs A A' f
  | .inr (.inr (.inl (.streams k n))) => fun u => MoulinMajority.Sealed.OnBytes.Moves.Making.Seen.Next.spares A' k n u.down
  | .inr (.inr (.inl x)) => cutSpot x 0
  | .inr (.inr (.inr x)) => cutMore x 0
/-- The whole names: the hash of the committee, or 0 for a task. -/
def whole (m : MoulinMajority.Sealed.OnBytes.Moves.Made) : Dig := if m.cx = [] then block 64 (cx m.old) 0 else 0
theorem down_lifted : Same.downTable (G := six) (C := ∅) whole (lifted A A') = low A A' := by
  funext z
  rcases z with z | f | x | x
  · rfl
  · rfl
  · rcases x with _ | ⟨_, _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
    case streams => exact funext fun u => congrArg _ (use_down_up u)
    all_goals rfl
  · cases x with
    | half k a b h => exact funext fun n => congrFun (MoulinMajority.Sealed.OnBytes.Moves.Making.Seen.Next.prf_zero (T := A) (T' := A') (w := "pair") (List.ofFn k) (by decide +kernel) (by decide +kernel) _) n
    | context => exact funext fun n => by show nth (fun _ : Fin 64 => (0 : Fin 256)) _ = 0; unfold nth; split <;> rfl
    | _ => rfl
abbrev keys : Party six → Bytes := keysOf kem seed
theorem cohorts_lifted : eval (lifted A A') (site.cohorts keys) = cx :=
  (cohorts_same (G := six) (C := ∅) (ν := whole) site (Fin.ofNat 256) keys).symm.trans (by rw [down_lifted]; exact MoulinMajority.Sealed.OnBytes.Moves.Making.Seen.Next.cohorts_at)
theorem six_fit : six.Fit := (tie_ok (G := six) (C := ∅)).2 (MoulinMajority.Witness.trio_ok 2)
theorem site_even : site.Even kem := ⟨MoulinMajority.Sealed.OnBytes.Moves.Making.Seen.even_codes.2.1, MoulinMajority.Sealed.OnBytes.Moves.Making.Seen.even_codes.1⟩
theorem block_ofFn (v : Dig) : block 64 (List.ofFn v) 0 = v := funext fun k => by
  rw [block, Nat.mul_zero, Nat.zero_add, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact k.2), List.getElem_ofFn]
theorem cx_hash {ρ} (ne : (six.members ρ).Nonempty) : cx ρ = hashAt site kem (lifted A A') seed ρ := (congrFun (cohorts_lifted A A') ρ).symm.trans (cohorts_at ne)
theorem named_move (parts S key ρ) : Same.Named (G := six) (C := ∅) whole (lifted A A') keys cx parts (.reshare S key ρ) := by
  have e : eval (lifted A A') (valueMore keys cx (.context parts key.committee ρ)) = (0 : Dig) := by
    rw [valueMore]
    swap; · nofun
    swap; · nofun
    rcases h : further keys cx (.context parts key.committee ρ) with _ | f
    · rfl
    obtain rfl : f = hashIn "task" parts := by unfold further at h; dsimp only at h; split_ifs at h; exact (Option.some.inj h).symm
    exact funext fun n => congrFun (MoulinMajority.Sealed.OnBytes.Moves.Making.Seen.Next.hash_zero (T := A) (T' := A') (w := "task") (by decide +kernel) (by decide +kernel) (by decide) parts) n
  refine ⟨0, e ▸ Hop.fixed_eval _ (quiet_more ..).1, if_neg fun e => ?_⟩
  have := congrArg List.length e
  rw [List.length_drop, List.length_ofFn] at this
  cases this

/-! ## One step on both sides -/
abbrev up (s : (MoulinMajority.Sealed.OnBytes.Moves.Making.onBytes MoulinMajority.Sealed.OnBytes.Moves.Making.Seen.site kem Tri).State) : Machine six := upState (G := six) (C := ∅) (T := site) (index := Fin.ofNat 256) (K := kem) whole s
/-- The names fit the static machine. -/
def Fitted (s : (MoulinMajority.Sealed.OnBytes.Moves.Making.onBytes MoulinMajority.Sealed.OnBytes.Moves.Making.Seen.site kem Tri).State) : Prop :=
  s.1.2.pk = keys ∧ Fills whole six cx s.2 ∧ ∀ p, ∀ a ∈ s.1.1.2.procs p, Same.Named (G := six) (C := ∅) whole (lifted A A') keys cx a.proc.parts a.proc.t
theorem fitted_start (i) : Fitted A A' (start.state i) := ⟨rfl, ⟨fun ρ ne => (congrArg List.ofFn (if_pos rfl)).trans (show List.ofFn (block 64 (cx ρ) 0) = cx ρ by rw [cx_hash A A' ne]; exact congrArg List.ofFn (block_ofFn _)), nofun⟩, fun _ => nofun⟩
variable {A A'}
theorem both_step {c : Old} {i : Sit} {x} (up₀ : ¬ c.log.Corrupt i) (ac : x.isLeft → ∀ t, ¬ c.log.Started i 0 t) (fit : Fitted A A' (c.state i)) :
    ∃ y s', eval (low A A') (rule.answer (.step i 0 x) c) = (some (y, []), ⟨c.log.add (.step i 0 x y []), update c.state i s', c.shared⟩) ∧
      stepAt site kem (lifted A A') i (up (c.state i)) (Same.upBidden (G := six) (C := ∅) x) = (y.up, up s') ∧ Fitted A A' s' ∧ ∀ z ∈ y.trusts, z ∈ MoulinMajority.Sealed.OnBytes.Moves.Making.joining x := by
  obtain ⟨y, s', e, e', pk, fl, kp⟩ := sameStep six ∅ site (Fin.ofNat 256) kem whole (lifted A A') cx i 0 x c.log.Corrupt (fun _ => False) c.shared keys (c.state i)
    (by rw [fit.1, ← cohorts_lifted A A']; exact Hop.fixed_eval _ (quiet_cohorts ..).1) fit.2.1 (fit.1 ▸ fit.2.2)
  rw [down_lifted] at e
  have e₀ : fixed (low A A') (((MoulinMajority.Sealed.OnBytes.Moves.Making.onBytes MoulinMajority.Sealed.OnBytes.Moves.Making.Seen.site kem Tri).step i 0 x () (c.state i)).serve
      ((MoulinMajority.Sealed.OnBytes.Moves.Making.onBytes MoulinMajority.Sealed.OnBytes.Moves.Making.Seen.site kem Tri).link c.log.Corrupt i) c.shared) = .pure (((y, []), s'), c.shared) := e
  have st : stepAt site kem (lifted A A') i (up (c.state i)) (Same.upBidden (G := six) (C := ∅) x) = (y.up, up s') := by
    erw [step_on, serve_on, Hop.fixed_map, Hop.fixed_map, fixed_machine, PMF.pure_map, PMF.pure_map] at e'
    have := pure_inj e'
    exact Prod.ext (congrArg (·.1.1.1) this) (congrArg (·.1.2) this)
  refine ⟨y, s', ?_, st, ⟨pk.trans fit.1, fl, fun p a m => ?_⟩, ?_⟩
  · rw [Model.answer, if_pos ⟨up₀, trivial, ac⟩, eval_bind, eval_bind]
    erw [eval_of e₀]
    refine congrArg (fun u => (some (y, []), (⟨c.log.add (.step i 0 x y []), u, c.shared⟩ : Old))) (congrArg (fun e => @update _ _ e c.state i s') (Subsingleton.elim ..))
  · cases h : (c.state i).1.1.2.procs p with
    | some b =>
      obtain ⟨a', m', e₁, e₂⟩ := kp p b h
      cases m.symm.trans m'
      rw [e₁, e₂]; exact fit.2.2 p b h
    | none =>
      rcases at_fresh (T := site) (K := kem) (o := lifted A A') (i := i) (up (c.state i)) (Same.upBidden (G := six) (C := ∅) x) (p := p) (congrArg (Option.map _) h) (a.up whole)
        (by rw [st]; exact congrArg (Option.map _) m) with ⟨q, e⟩ | ⟨ok, e⟩
      · obtain ⟨b, mb, e⟩ := Option.map_eq_some_iff.1 e
        have e₁ : b.proc.t = a.proc.t := by simpa [MoulinMajority.Sealed.OnBytes.Moves.Seat.up, MoulinMajority.Sealed.OnBytes.Proc.up] using congrArg (·.proc.t.down ∅) e
        have e₂ : b.proc.parts = a.proc.parts := congrArg (·.proc.parts) e
        exact e₁ ▸ e₂ ▸ fit.2.2 q b mb
      · obtain ⟨⟨t, _, _, parts, _⟩, _⟩ := a
        cases t with
        | batch => trivial
        | reshare => exact named_move ..
        | keygen ρ =>
          have ne : (six.members ρ).Nonempty := ok.2.1
          rw [show (up (c.state i)).1.2.pk = keys from fit.1] at e
          have e : parts.getD 3 [] = _ := e.trans (at_cohort six_fit site_even ne)
          exact (if_pos rfl).trans (show block 64 (cx ρ) 0 = block 64 (parts.getD 3 []) 0 from congrArg (block 64 · 0) ((cx_hash A A' ne).trans e.symm))
  · have := MoulinMajority.Sealed.OnBytes.Moves.Making.Vetted.bytes_trusts i 0 x () (c.state i)
    exact MoulinMajority.Sealed.OnBytes.leaves_at (MoulinMajority.Sealed.OnBytes.Moves.Making.leaves_first _ this c.shared) (((y, []), s'), c.shared) (by rw [e₀]; exact (PMF.mem_support_pure_iff ..).2 rfl)
end Carry
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness
