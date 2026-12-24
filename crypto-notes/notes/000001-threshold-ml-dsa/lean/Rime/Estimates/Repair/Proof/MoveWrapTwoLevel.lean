import Rime.Estimates.Repair.Proof.MoveWrapLevel
import Rime.Estimates.Repair.Proof.MoveWrapOneDefs
import Rime.Estimates.Repair.Proof.MoveWrapSmall
open Common.Hop Rime.Estimates.Keygen
noncomputable section
namespace Rime.Estimates.Repair.Moves.Wrap
open Classical Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Keygen (Asks asks_bind via_congr via_ite via_call leaves_mono)
variable {G : Setting} {T : Signer G} {β : Type}

def place (o : Sent G) : WX G := (o.gid, number o.i, number o.q, o.ct)
def canon (G : Setting) : WX G := (0, 0, 0, (G.W.kem.enc (G.W.kem.gen 0).1 0).1)
def Own (l : List (Sent G)) (m : ℕ) (x : WX G) : Prop := ((l.find? (·.m = m)).map place).elim True (· = x)
def Unique (l : List (Sent G)) : Prop := ∀ a ∈ l, ∀ b ∈ l, a.m = b.m → a = b
theorem num_inj {i j : Party G} : number i = number j ↔ i = j :=
  ⟨fun h => Fin.ext (by simpa [number] using h), fun h => h ▸ rfl⟩
theorem own_iff {l : List (Sent G)} {o : Sent G} {j : Party G}
    (h : l.find? (·.m = o.m) = some o ∨ (l.find? (·.m = o.m) = none ∧ j = o.i)) :
    Own l o.m (o.gid, number j, number o.q, o.ct) ↔ j = o.i := by
  rcases h with h | ⟨h, hj⟩
  · simp only [Own, h, Option.map_some, Option.elim, place, Prod.mk.injEq, true_and, and_true, num_inj]; exact eq_comm
  · simp only [Own, h, Option.map_none, Option.elim, hj]
theorem find_unique {l : List (Sent G)} (hU : Unique l) {o : Sent G} (ho : o ∈ l) : l.find? (·.m = o.m) = some o := by
  rcases e : l.find? (·.m = o.m) with _ | o'
  · exact absurd (List.find?_eq_none.1 e o ho) (by simp)
  · have h' := List.find?_some e; simp only [decide_eq_true_eq] at h'
    exact e.trans (congrArg some (hU o' (List.mem_of_find?_eq_some e) o ho h'))

def canonR (l : List (Sent G)) : (y : Still.Call T ⊕ Spot G) → Mid T (Two Still.Call.Reply Spot.Ans y)
  | .inr (.wrap m gid j q ct) => if Own l m (gid, j, q, ct) then side (.wrap m 0 0 0 (canon G).2.2.2)
      else side (.wrap m gid j q ct)
  | y => call y
def unpad : (y : Still.Call T ⊕ Spot G) → Mid T (Two Still.Call.Reply Spot.Ans y)
  | .inr (.pad m) => do hash (.pad (← side (.wrap m 0 0 0 (canon G).2.2.2)))
  | y => call y
theorem keeps_canon (l : List (Sent G)) : Keeps (T := T) (canonR l) := by
  rintro (x | c) hy
  · rfl
  · cases c <;> first | rfl | exact hy.elim
theorem keeps_unpad : Keeps (T := T) unpad := by
  rintro (x | c) hy
  · rfl
  · cases c <;> first | rfl | exact hy.elim
theorem streamOf_canon {l : List (Sent G)} {o : Sent G} {j : Party G}
    (h : l.find? (·.m = o.m) = some o ∨ (l.find? (·.m = o.m) = none ∧ j = o.i)) :
    (streamOf 3 o j : Mid T _).via (canonR l) = (streamOf 4 o j).via unpad := by
  have e := own_iff (j := j) h
  simp only [streamOf, show ¬ 4 ≤ 3 by decide, show 3 ≤ 4 by decide, false_and, if_false, le_refl, true_and, if_true,
    Hop.via_bind, Keygen.via_call, hash, below, side, canonR, e]
  split_ifs <;> rfl
theorem plain_canon (l : List (Sent G)) (key : Key) (gid : Dig) (j q : Party G) (ct : G.W.kem.CT) :
    (plain key gid j q ct : Mid T _).via (canonR l) = (plain key gid j q ct).via unpad :=
  (via_quiet (keeps_canon l) (plain_quiet ..)).trans (via_quiet keeps_unpad (plain_quiet ..)).symm
theorem give_canon {s : Over G} {l : List (Sent G)} (hl : s.sent = l) (n : ℕ) (h : Home G) (gid : Dig) (i q : Party G)
    (ek : G.W.kem.EK) (m k : ℕ) : (give 3 s n h gid i q ek m k : Mid T _).via (canonR l) = (give 4 s n h gid i q ek m k).via unpad := by
  subst hl; unfold give
  by_cases hv : G.W.kem.valid ek
  · rcases e : s.sent.find? (·.m = m) with _ | o'
    · have hn (ct : G.W.kem.CT) := streamOf_canon (T := T) (l := s.sent) (o := ⟨m, k, gid, i, q, ct, n⟩) (j := i) (Or.inr ⟨e, rfl⟩)
      simp only [hv, if_true, e, Option.getD_none, show ¬ 5 ≤ 3 by decide, show ¬ 5 ≤ 4 by decide, false_and, if_false,
        show 2 ≤ 3 by decide, show 2 ≤ 4 by decide, true_and, Hop.via_bind, Hop.via_pure, Keygen.via_ite, Keygen.via_call, hn, plain_canon, side, below,
        canonR, unpad]
    · have hm : o'.m = m := by simpa using List.find?_some e
      have ho := streamOf_canon (T := T) (l := s.sent) (o := o') (j := i) (Or.inl (hm ▸ e))
      simp only [hv, if_true, e, Option.getD_some, show ¬ 5 ≤ 3 by decide, show ¬ 5 ≤ 4 by decide, false_and, if_false,
        show 2 ≤ 3 by decide, show 2 ≤ 4 by decide, true_and, Hop.via_bind, Hop.via_pure, Keygen.via_ite, Keygen.via_call, ho, plain_canon, side, below,
        canonR, unpad]
  · simp only [hv, Bool.false_eq_true, if_false]; rfl
theorem offers_canon {s : Over G} {l : List (Sent G)} (hl : s.sent = l) (hU : Unique l) (k : ℕ) (gid : Dig) (q : Party G)
    (dk : G.W.kem.DK) (b : Party G × Parcel G) :
    (offers 3 s k gid q dk b : Mid T _).via (canonR l) = (offers 4 s k gid q dk b).via unpad := by
  simp only [offers, show 2 ≤ 3 by decide, show 2 ≤ 4 by decide, if_true]
  split
  next o e =>
    have ho := streamOf_canon (T := T) (j := b.1) (Or.inl (find_unique hU (hl ▸ List.mem_of_find?_eq_some e)))
    simp only [show ¬ 5 ≤ 3 by decide, show ¬ 5 ≤ 4 by decide, false_and, if_false, Hop.via_map, ho]
  next => simp only [Hop.via_map, plain_canon]
theorem checked_gifted {lv : ℕ} {s : Over G} {r : RecoveryData G} {no : β} {f f' : Dig → Over G → Mid T (β × Over G)}
    (hf : ∀ g s', Gifted s s' → f g s' = f' g s') : checked lv s r no f = checked lv s r no f' := by
  unfold checked; congr 1; funext o; rcases o with _ | g
  · rfl
  · dsimp only; split_ifs
    · rfl
    · exact hf _ _ ⟨rfl, rfl⟩
theorem unique_step {s : Over G} (hU : Unique s.sent) {m k : ℕ} {gid : Dig} {i q : Party G} {ct : G.W.kem.CT} {n : ℕ} :
    Unique (if Honest q ∧ (s.sent.find? (·.m = m)).isNone then
      { s with sent := s.sent ++ [(s.sent.find? (·.m = m)).getD ⟨m, k, gid, i, q, ct, n⟩] } else s).sent := by
  split_ifs with h
  · have e : s.sent.find? (·.m = m) = none := Option.isNone_iff_eq_none.1 h.2
    simp only [e, Option.getD_none]
    intro a ha b hb hab
    rcases List.mem_append.1 ha with ha | ha <;> rcases List.mem_append.1 hb with hb | hb
    · exact hU a ha b hb hab
    · rw [List.mem_singleton.1 hb] at hab ⊢; exact absurd (List.find?_eq_none.1 e a ha) (by simp [hab])
    · rw [List.mem_singleton.1 ha] at hab ⊢; exact absurd (List.find?_eq_none.1 e b hb) (by simp [← hab])
    · rw [List.mem_singleton.1 ha, List.mem_singleton.1 hb]
  · exact hU
theorem give_unique {lv : ℕ} {s : Over G} (hU : Unique s.sent) {n : ℕ} {h : Home G} {gid : Dig} {i q : Party G} {ek : G.W.kem.EK}
    {m k : ℕ} : Leaves (fun y => Unique y.2.sent) (give lv s n h gid i q ek m k : Mid T _) := by
  unfold give
  refine leaves_if (fun _ => leaves_bind (leaves_true _) fun _ _ => ?_) fun _ => hU
  dsimp only
  repeat' first
    | exact unique_step hU
    | (refine leaves_if (fun _ => ?_) fun _ => ?_)
    | (refine leaves_bind (leaves_true _) fun _ _ => ?_)

variable [M : Caps]
theorem act_unique {lv : ℕ} (x : Call T) {s : Over G} (hU : Unique s.sent) : Leaves (fun y => Unique y.2.sent) (act lv x s) := by
  cases x with
  | give n q ek =>
    unfold act; dsimp only
    split
    · refine leaves_if (fun _ => ?_) fun _ => give_unique hU
      split
      · refine give_unique ?_; exact hU
      · exact hU
    · exact hU
  | _ => exact leaves_mono (act_gifted _ (by intro _ _ _ h; cases h) s) fun y hy => hy.2 ▸ hU
theorem act_canon (x : Call T) {s : Over G} (hU : Unique s.sent) : (act 3 x s).via (canonR s.sent) = (act 4 x s).via unpad := by
  have al : Alike 3 4 := ⟨by decide, by decide, by decide, by decide⟩
  cases x with
  | give n q ek =>
    unfold act; dsimp only
    split
    · split_ifs
      · split
        · refine give_canon ?_ _ _ _ _ _ _ _ _; rfl
        · rfl
      · refine give_canon ?_ _ _ _ _ _ _ _ _; rfl
    · rfl
  | take k r q l =>
    unfold act; dsimp only; split
    · rw [checked_via (keeps_canon _), checked_via keeps_unpad, checked_congr al.one]
      refine checked_gifted fun g s' hg => ?_
      split
      next c hc =>
        simp only [Hop.via_bind, via_quiet (keeps_canon _) (asks_pairOf ..), via_quiet keeps_unpad (asks_pairOf ..), via_mapM,
          offers_canon (s := { s' with pairs := c, takes := s'.takes + 1 }) hg.2 hU, Keygen.via_call, below, canonR, unpad, Keygen.via_ite,
          Hop.via_map, via_quiet (keeps_canon _) (asks_cover ..), via_quiet keeps_unpad (asks_cover ..), cover_congr al.eq6 al.seven,
          Hop.via_pure]
      next => rfl
    · rfl
  | _ =>
    exact (via_quiet (keeps_canon _) (asks_act _ (by intro _ _ _ h; cases h) (by intro _ _ _ _ h; cases h) s)).trans
      ((act_alike al _ (by intro _ _ _ h; cases h) (by intro _ _ _ _ h; cases h) s).trans
        (via_quiet keeps_unpad (asks_act _ (by intro _ _ _ h; cases h) (by intro _ _ _ _ h; cases h) s)).symm)
end Rime.Estimates.Repair.Moves.Wrap
