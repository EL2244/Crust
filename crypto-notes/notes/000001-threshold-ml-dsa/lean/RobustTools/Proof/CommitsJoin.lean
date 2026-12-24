import RobustTools.Proof.CommitsStep
/-! The act of a commit. -/
noncomputable section
namespace RobustTools.Proof.Commit
open Finset Function Classical Common Committing
open scoped ENNReal
variable {H : Type} [Fintype H] {S : Committing H}

omit [Fintype H] in
theorem entry_congr {y y' : S.Goal} {rings} {last last' : Prop} {m m' u : S.Entry} (e : last ↔ last')
    (h : last → y = y' ∧ ∀ c ∈ rings, m c = m' c) : y.entry rings last m u = y'.entry rings last' m' u := funext fun c => by
  simp only [Goal.entry, ← e]
  split_ifs with a b
  · rw [(h b).1, (h b).2 c a]
  all_goals rfl

namespace Pub
variable (p : Pub S) (κ : S.Key) (j : H) (a : S.Frame) (y : S.Goal)
def Last : Prop := ∀ l ∈ (a.P \ S.corrupt).erase j, p.seat κ l ≠ none
def chair (h : S.Dg) : Chair S := ⟨a, h, none, none, False, False, False, fun _ => True⟩
def joined (h : S.Dg) : Pub S := { p.put κ j (chair a h) with
  tight := update p.tight κ (p.Last κ j a ∧ y.Tight a.rings), fin := update p.fin κ (if p.Last κ j a then some j else none),
  goal := update p.goal κ y }
/-- The commit is not refused. -/
def Takes : Prop := j ∈ a.P \ S.corrupt ∧ p.seat κ j = none ∧ a.rings.Nonempty ∧ (∀ l x, p.seat κ l = some x → x.frame = a) ∧ y.Ok

variable {p κ j a y} {T : Tb S} {w : Draws S} {h : S.Dg} {r A : ℕ} {c : ℝ≥0∞}
omit [Fintype H]
theorem takes_iff : (p.state w).Open κ j a ∧ ¬ (p.state w).Split κ a ∧ y.Ok ↔ p.Takes κ j a y := by
  simp [State.Open, State.Split, Takes, state, fill, and_assoc]
theorem others_iff : (p.state w).Others κ a.P j ↔ p.Last κ j a := by simp [State.Others, Last, state]
theorem joined_seat (κ' l) : (p.joined κ j a y h).seat κ' l = if (κ', l) = (κ, j) then some (chair a h) else p.seat κ' l := put_seat ..

namespace Takes
variable (inv : p.Inv) (t : p.Takes κ j a y)
include t
theorem open' {l x} (hx : p.seat κ l = some x) : ¬ p.Full κ x.frame.P := fun f => f j (t.2.2.2.1 l x hx ▸ t.1) t.2.1
theorem back {κ' l x} (hx : (p.joined κ j a y h).seat κ' l = some x) :
    p.seat κ' l = some x ∧ (κ', l) ≠ (κ, j) ∨ κ' = κ ∧ l = j ∧ x = chair a h := by
  rw [joined_seat] at hx
  split_ifs at hx with e
  · cases e; cases hx; exact .inr ⟨rfl, rfl, rfl⟩
  · exact .inl ⟨hx, e⟩
theorem forth {κ' l x} (hx : p.seat κ' l = some x) : (p.joined κ j a y h).seat κ' l = some x ∧ (κ', l) ≠ (κ, j) := by
  have : (κ', l) ≠ (κ, j) := fun e => by cases e; simp [t.2.1] at hx
  exact ⟨by rw [joined_seat, if_neg this, hx], this⟩
theorem full {κ' P} (f : p.Full κ' P) : (p.joined κ j a y h).Full κ' P := fun l hl => by
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (f l hl)
  simp [(t.forth hx).1]
include inv
theorem fin : p.fin κ = none := by_contra fun n => by
  obtain ⟨z, e⟩ := Option.ne_none_iff_exists'.1 n
  obtain ⟨x, hx, f, -⟩ := inv.fin κ z e
  exact t.open' hx f
theorem val {κ' l} (e : (κ', l) ≠ (κ, j)) (fr) : (p.joined κ j a y h).val w κ' l fr = p.val w κ' l fr := by
  by_cases k : κ' = κ
  · subst k
    have : j ≠ l := fun c => e (c ▸ rfl)
    refine entry_congr ?_ ?_ <;> simp only [joined, update_self, t.fin inv] <;> split_ifs <;> simp [this]
  · simp only [Pub.val, joined, update_of_ne k]
theorem val_self : (p.joined κ j a y h).val w κ j a =
    y.entry a.rings ((p.state w).Others κ a.P j) ((p.state w).total κ a.P j) (w (κ, j)).1 := by
  have last : (p.joined κ j a y h).fin κ = some j ↔ p.Last κ j a := by simp [joined]
  refine entry_congr (last.trans others_iff.symm) fun l => ⟨by simp [joined], fun c hc => ?_⟩
  simp only [State.total, Finset.sum_apply]
  refine sum_congr rfl fun l' hl => ?_
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (last.1 l l' hl)
  simp [state, hx, fill, Pub.val, Goal.entry, t.2.2.2.1 _ _ hx, hc, t.fin inv]
theorem state' : sealed (p.state w) κ j a y (w (κ, j)) = (p.joined κ j a y h).state w := by
  refine congrArg₂ (State.mk · · p.freed) (funext₂ fun κ' l => ?_) (by rw [propext others_iff]; rfl)
  refine (Commit.put_seat { p.state w with tight := _ } κ κ' j l _).trans ?_
  rw [joined_seat]
  split_ifs with e
  · cases e; simp only [Option.map_some, fill, chair, t.val_self inv, Option.map_none]
  · exact congrArg (Option.map · _) (funext fun x => by simp only [fill, t.val inv e])
theorem table : update (p.table T w) (point (p.state w) κ j a y (w (κ, j))) (some h) = (p.joined κ j a y h).table T w := funext fun z => by
  by_cases e : z = point (p.state w) κ j a y (w (κ, j))
  · subst e
    simp [Pub.table, point, laid, joined_seat, chair, t.val_self inv]
  · rw [update_of_ne e]
    cases z with
    | root => rfl
    | commit κ' l m σ =>
      by_cases k : (κ', l) = (κ, j)
      · cases k
        simp only [Pub.table, laid, t.2.1, joined_seat, if_true]
        rw [if_neg (by simp), if_neg]
        rintro ⟨_, ⟨⟩, b⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj b
        exact e (congrArg (Hash.commit κ j · _) (t.val_self inv))
      · simp only [Pub.table, laid, joined_seat, if_neg k, t.val inv k]
theorem inv' : (p.joined κ j a y h).Inv := by
  have ne {κ' l x} (hx : p.seat κ' l = some x) (f : p.Full κ' x.frame.P) : κ' ≠ κ := fun e => by subst e; exact t.open' hx f
  refine ⟨fun κ' l x hx => ?_, fun κ' z e => ?_, fun κ' l x hx f => ?_, fun κ' l x hx g => ?_, fun κ' e => ?_, fun κ' v x hx ρ hs n => ?_⟩
  · rcases t.back hx with ⟨h₀, -⟩ | ⟨rfl, rfl, rfl⟩
    · refine ⟨(inv.frame _ _ _ h₀).1, (inv.frame _ _ _ h₀).2.1, fun l' x' hx' => ?_⟩
      rcases t.back hx' with ⟨hx', -⟩ | ⟨rfl, rfl, rfl⟩
      · exact (inv.frame _ _ _ h₀).2.2 _ _ hx'
      · exact (t.2.2.2.1 _ _ h₀).symm
    · refine ⟨t.1, t.2.2.1, fun l' x' hx' => ?_⟩
      rcases t.back hx' with ⟨hx', -⟩ | ⟨-, rfl, rfl⟩
      · exact t.2.2.2.1 _ _ hx'
      · rfl
  · by_cases k : κ' = κ
    · subst k
      simp only [joined, update_self] at e
      split_ifs at e with last <;> cases e
      refine ⟨chair a h, by simp [joined_seat], fun l hl => ?_, by simpa [joined] using t.2.2.2.2, by simp [joined, last, chair]⟩
      rw [joined_seat]
      split_ifs with c
      · simp
      · exact last l (mem_erase.2 ⟨fun d => c (d ▸ rfl), hl⟩)
    · simp only [joined, update_of_ne k] at e ⊢
      obtain ⟨x, hx, f, b⟩ := inv.fin κ' z e
      exact ⟨x, (t.forth hx).1, t.full f, b⟩
  · by_cases k : κ' = κ
    · subst k
      have fr : x.frame = a := by
        rcases t.back hx with ⟨hx, -⟩ | ⟨-, rfl, rfl⟩
        exacts [t.2.2.2.1 _ _ hx, rfl]
      have : p.Last κ' j a := fun l' hl => by
        have := f l' (fr ▸ (mem_erase.1 hl).2)
        rwa [joined_seat, if_neg (by simpa using (mem_erase.1 hl).1)] at this
      simp [joined, this]
    · simp only [joined, update_of_ne k]
      refine inv.full κ' l x (((t.back hx).resolve_right fun e => k e.1).1) fun l' hl => ?_
      have := f l' hl
      rwa [joined_seat, if_neg (by simp [k])] at this
  · rcases t.back hx with ⟨hx, -⟩ | ⟨rfl, rfl, rfl⟩
    · exact inv.given _ _ _ hx g
    · exact absurd rfl g
  · obtain ⟨l, x, hx, f, b⟩ := inv.sums κ' e
    exact ⟨l, x, (t.forth hx).1, t.full f, b⟩
  · rcases t.back hx with ⟨hx, -⟩ | ⟨rfl, rfl, rfl⟩
    · obtain ⟨b, f, d⟩ := inv.risky _ _ _ hx ρ hs n
      refine ⟨b, t.full f, d.imp_right (And.imp (fun b => by simpa only [joined, update_of_ne (ne hx f)] using b) fun d l hl z hz => ?_)⟩
      exact d l hl z ((t.back hz).resolve_right fun e => ne hx f e.1).1
    · exact absurd rfl ρ
omit inv in
theorem seen {g} (hg : g ∈ (p.joined κ j a y h).Seen T) : g ∈ insert h (p.Seen T) := by
  rcases hg with b | b | ⟨κ', l, x, hx, b⟩
  · exact .inr (.inl b)
  · exact .inr (.inr (.inl b))
  rcases t.back hx with ⟨hx, -⟩ | ⟨rfl, rfl, rfl⟩
  · exact .inr (.inr (.inr ⟨_, _, _, hx, b⟩))
  · exact .inl (b.elim Eq.symm nofun)
theorem good (new : h ∉ p.Seen T) (g : p.Good T w) : (p.joined κ j a y h).Good T w := by
  refine ⟨fun ⟨κ', v, x, ρ, d, hx, r, hs, hρ, b, b', m, st, z⟩ => g.1 ?_, fun ⟨κ', l, m, b, s⟩ => g.2 ⟨κ', l, m, b, fun x hx => s x (t.forth hx).1⟩⟩
  rcases t.back hx with ⟨hx, -⟩ | ⟨rfl, rfl, rfl⟩
  · refine ⟨κ', v, x, ρ, d, hx, r, hs, hρ, b, b', m, fun l hl => (st l hl).imp_left fun ⟨x', hx', o, e⟩ => ?_, z⟩
    rcases t.back hx' with ⟨hx', ne⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨x', hx', o, t.val inv ne _ ▸ e⟩
    · exact absurd (.inr (.inl ⟨_, hs, _, Option.ne_none_iff_exists'.2 ⟨_, hρ⟩, o⟩)) new
  · cases r
end Takes
end Pub

namespace Pub
variable {p : Pub S} {κ : S.Key} {j : H} {a : S.Frame} {y : S.Goal} {T : Tb S} {w : Draws S} {h : S.Dg} {r A : ℕ} {c : ℝ≥0∞}
theorem Takes.knows (inv : p.Inv) (t : p.Takes κ j a y) : (p.joined κ j a y h).Knows w ↔ p.Knows w := forall_congr' fun κ' => by
  refine and_congr (forall_congr' fun l => ?_) ?_
  · by_cases e : (κ', l) = (κ, j)
    · cases e; simp [joined_seat, t.2.1, chair]
    · simp only [joined_seat, if_neg e, t.val inv e]
  · by_cases k : κ' = κ
    · subst k
      have : p.sums κ' = none := by_contra fun n => by
        obtain ⟨l, x, hx, f, -⟩ := inv.sums κ' n
        exact t.open' hx f
      simp [joined, put, this]
    · have e (l) : (κ', l) ≠ (κ, j) := by simp [k]
      simp only [total, joined_seat, if_neg (e _), t.val inv (e _)]
      rfl

theorem step_commit (inv : p.Inv) (clean : p.Clean T) {g} (hg : After g r A c) (size : (p.Seen T).encard + (1 + r : ℕ) ≤ A) :
    p.Small (p.Good T) (p.next T (.commit κ j a y) g) (c + A / Fintype.card S.Dg) := by
  by_cases t : p.Takes κ j a y
  swap
  · refine (hg.2 none p T inv clean (le_trans (by gcongr; omega) size)).mono le_self_add fun w _ x => ⟨x, le_of_eq ?_⟩
    simp only [next, eager, takes_iff, if_neg t]
    exact (mean_pure ..).trans (if_neg id)
  refine (Small.draw (unif S.Dg) (Bad := (· ∈ p.Seen T)) (X := p.Good T)
    (g := fun h w => g (some h, (p.joined κ j a y h).state w, (p.joined κ j a y h).table T w) w) (fun _ _ => hg.1 ..)
    (fun h _ new => ((hg.2 (some h) _ T (t.inv' inv) ⟨clean.1, fun z κ' l x hx e => ?_⟩ (le_trans ?_ size)).of fun _ => t.knows inv).mono le_rfl
      fun w _ x => ⟨t.good inv new x, le_rfl⟩) (rare (le_self_add.trans size))).mono le_rfl fun w _ x => ⟨x, le_of_eq ?_⟩
  · rcases t.back hx with ⟨hx, -⟩ | ⟨rfl, rfl, rfl⟩
    · exact clean.2 z _ _ _ hx e
    · exact new (.inl ⟨z, e⟩)
  · rw [Nat.cast_add, ← add_assoc]
    gcongr
    exact (Set.encard_le_encard fun g => t.seen).trans (Set.encard_insert_le _ _)
  · have n : p.table T w (point (p.state w) κ j a y (w (κ, j))) = none := by
      simp only [table, point, laid, t.2.1]
      rw [if_neg (by simp)]
      exact by_contra fun k => x.2 ⟨κ, j, _, k, fun x hx => by simp [t.2.1] at hx⟩
    simp only [next, eager, takes_iff, if_pos t, ro_none _ n, mean_map]
    exact mean_congr _ fun h _ => (if_neg id).trans (by rw [t.state' inv (h := h), t.table inv])
end Pub
end RobustTools.Proof.Commit
