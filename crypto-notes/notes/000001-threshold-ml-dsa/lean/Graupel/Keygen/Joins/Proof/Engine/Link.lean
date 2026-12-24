import Graupel.Keygen.Joins.Proof.Engine.Hosts
/-! # Key generation before any later game: the relation between the run on stand-ins and the ideal game -/
noncomputable section
namespace Graupel.Keygen.Whole.Joins.Bridge
open Classical Finset Function Common
open _root_.Graupel.Keygen.Joins (After Naming Formed inside)
open _root_.Graupel.Keygen.Whole.Order _root_.Graupel.Keygen.Whole.Bridge
variable {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {D α : Type} {F : After D α}

/-! ## The record of formed shares -/
section
variable {s s' : Run} {t t' : Answers} {i : Party} {x : Reply} {y : Option (Message ⊕ Secrets) × Run} {lift : Party → RQ}
variable (T N C) in
/-- The share of each party that has sent in round 29, on the view of this round. -/
def recordAt (lift : Party → RQ) (s : Run) : Formed := fun j => (s.sent j 29).map fun v => (s.secrets T N C j v).share + lift j
theorem share_congr (hp : s'.points T N C = s.points T N C) {v v' : View} (hv : v'.came = v.came) (j : Party) :
    (s'.secrets T N C j v').share = (s.secrets T N C j v).share := by
  simp only [Run.secrets, View.opened, hp, hv]
theorem record_step (ho : Orderly T N C loads s t) (hi : i ∈ honest N C) (h : Stepped T N C loads s i x t' y) (d : D)
    (o : Option D × F.S) : (raisedNote T N C F (lift i) i (s.round i) d y (recordAt T N C lift s, o)).1 = recordAt T N C lift y.2 := by
  cases h with
  | ignored => rfl
  | failed => rfl
  | stored => rfl
  | sent v' u ht hι =>
    have hr := ht.range
    generalize e : (s.note i x).send T N C i (s.round i + 1) v' u = m
    have sent (j κ) : m.2.sent j κ = if j = i ∧ κ = s.round i + 1 then some v' else s.sent j κ := by
      rw [← e, send_sent, note_sent, update_twice]
    have points (l : 25 ≤ s.round i) : m.2.points T N C = s.points T N C := e ▸
      points_congr (note_draws ..) (note_streams ..) (ht.named (by omega) s i) (ht.extra (by omega) s i)
    have view : m.2.view i = v' := by
      rw [Run.view, sent, if_pos ⟨rfl, by rw [← e, send_round, update_self]⟩]; rfl
    funext j
    simp only [raisedNote, recordAt, sent, view]
    by_cases c : s.round i = 28
    · rw [if_pos c]
      by_cases a : j = i
      · subst a; rw [if_pos ⟨rfl, by omega⟩]; exact update_self ..
      · rw [if_neg fun b => a b.1]
        refine (update_of_ne a ..).trans (congrArg (Option.map · _) (funext fun v => ?_))
        rw [share_congr (points (by omega)) rfl]
    · rw [if_neg c, if_neg fun b => c (by omega)]
      show (s.sent j 29).map _ = (s.sent j 29).map _
      rcases b : s.sent j 29 with _ | v
      · rw [Option.map_none, Option.map_none]
      · obtain ⟨z, hz⟩ := echo_of_sent ho b
        have := (ho.range i 28 z (hz i hi)).2.2.2
        rw [Option.map_some, Option.map_some, share_congr (points (by omega)) rfl]
/-- Once a party has stored, the record holds the shares of all honest parties on the view of round 31. -/
theorem record_settled (ho : Orderly T N C loads s t) (hs : Settled T N C s t (s.at N C 31)) :
    recordAt T N C lift s = fun j => if j ∈ honest N C then some (sharesAt T N C lift s j) else none := by
  funext j
  split_ifs with hj
  · rw [recordAt, hs.common 29 (by omega) (by omega) j hj, Option.map_some,
      share_congr (s := s) rfl ((hs.kept 29 (by omega)).1 (by omega)).1]; rfl
  · rcases e : s.sent j 29 with _ | v
    · rw [recordAt, e]; rfl
    · exact absurd (ho.range j 29 v e).1 hj
end

/-! ## The run on stand-ins -/
section
variable (T N C loads F) (w : Held) (K : Party × Party → Key) (lift : Party → RQ)
/-- What holds at each state of the run. -/
structure Good (a : Stage F × Answers) : Prop where
  order : Orderly T N C loads (a.1.2.1.holding N C a.1.1 w) a.2
  early : a.1.1 = none → ∀ j, a.1.2.1.round j = 21
  keys : a.1.2.1.keys = K
  last : ∀ j, a.1.2.1.round j = 32 → j ∈ honest N C
  formed : a.1.2.2.1 = recordAt T N C lift a.1.2.1
variable {T N C loads F w K lift} (ho : Orders) (hf : Fit T N C) {x : Call F ⊕ Names} {a : Stage F × Answers}
theorem Good.records (h : Good T N C loads F w K lift a) :
    ∀ r ∈ (lawWith (ro dist) (fixed T N C loads F w lift x a.1) a.2).support, r.1.2.2.2.1 = recordAt T N C lift r.1.2.2.1 := by
  obtain ⟨⟨n, s, f, o⟩, t⟩ := a
  obtain rfl : f = recordAt T N C lift s := h.formed
  intro r hr
  rcases x with (m | z | ⟨i, x, d⟩) | σ
  · obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 (fixed_later s n _ m ▸ hr); rfl
  · obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 (fixed_call s n _ z ▸ hr); rfl
  · by_cases hi : i ∈ honest N C
    · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 (fixed_honest s n _ hi x d ▸ hr)
      exact record_step (s := s.holding N C n w) h.order hi (stepped hy).1 d o
    · rw [fixed_step, if_pos hi] at hr
      rw [mem_lawWith_pure.1 hr]
  · rw [fixed_name] at hr
    rw [mem_lawWith_pure.1 hr]
    cases n <;> rfl
include ho hf
theorem Good.step (h : Good T N C loads F w K lift a) :
    ∀ r ∈ (under (ro dist) (fixed T N C loads F w lift) x a).support, Good T N C loads F w K lift r.2 := fun r hr => by
  obtain ⟨o, e, -⟩ := (ho T N C loads D α F hf).2.1 w lift x a h.order h.early r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  have m := (moved hy).1
  refine ⟨o, e, ?_, ?_, h.records y hy⟩ <;> dsimp only <;> generalize y.1.2.1 = n at m <;> generalize y.1.2.2.1 = s at m <;> cases m
  · exact h.keys
  · exact h.keys
  · rename_i st; exact st.fixed.2.2.1.trans h.keys
  · exact h.last
  · nofun
  · rename_i i _ _ hi st
    intro j hj
    by_cases e : j = i
    exacts [e ▸ hi, h.last j ((round_other st e).symm.trans hj)]
theorem Good.settled (h : Good T N C loads F w K lift a) (hb : a.1.2.1.stored.isSome) :
    Settled T N C (a.1.2.1.holding N C a.1.1 w) a.2 (a.1.2.1.at N C 31) := (ho T N C loads D α F hf).2.2.2 _ _ h.order hb
theorem Good.shares (h : Good T N C loads F w K lift a) (hb : a.1.2.1.stored.isSome) :
    a.1.2.2.1 = fun j => if j ∈ honest N C then some (sharesAt T N C lift a.1.2.1 j) else none :=
  h.formed.trans (record_settled (s := a.1.2.1.holding N C a.1.1 w) h.order (h.settled ho hf hb))
/-- After the first store the view of round 31 and the shares stay. -/
theorem Good.stays (h : Good T N C loads F w K lift a) (hb : a.1.2.1.stored.isSome) :
    ∀ r ∈ (under (ro dist) (fixed T N C loads F w lift) x a).support, r.2.1.2.1.stored.isSome ∧
      r.2.1.2.1.at N C 31 = a.1.2.1.at N C 31 ∧ sharesAt T N C lift r.2.1.2.1 = sharesAt T N C lift a.1.2.1 := fun r hr => by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  have m := (moved hy).1
  dsimp only
  generalize y.1.2.1 = n at m; generalize y.1.2.2.1 = s at m
  cases m with
  | still => exact ⟨hb, rfl, rfl⟩
  | named => exact ⟨hb, rfl, rfl⟩
  | step i x z hi st => rcases late h.order (h.settled ho hf hb) hb hi st with rfl | ⟨-, rfl | rfl⟩ <;> exact ⟨hb, rfl, rfl⟩
end

/-! ## The relation -/
variable (T N C F) (P : Public) (κ : Made) (I : Whole.Ideal) (R : Others) (K : Party × Party → Key)
/-- What party j holds once it stores on the view of round 31. -/
def will (s : Run) (j : Party) : Secrets := let p := s.secrets T N C j (s.at N C 31)
  inside N { p with share := p.share + lifted C κ j }
/-- The view of round 31 is fine, and the shares give the opening key. -/
def Sound (s : Run) : Prop := Fine P κ I.tuple R (s.at N C 31) ∧ Opening T N C κ (sharesAt T N C (lifted C κ) s)
/-- The change d gives the keys that the stored table names, and what each honest party stores. -/
def Gives (s : Run) (d : Naming D) : Prop :=
  d.change.moved (chosenKeys P κ I) = keysAt P κ I.tuple R (s.at N C 31) ∧
  (d.formed N C (chosenKeys P κ I) = fun j => if j ∈ honest N C then some (sharesAt T N C (lifted C κ) s j) else none) ∧
  ∀ j, (d.stored T N C (chosenKeys P κ I) K j).secrets = will T N C κ s j
/-- The two states of the later game, before and after the first store. -/
def Games (s : Run) (g : Option D × F.S) (u : Under F) : Prop :=
  s.stored = none ∧ g.1 = none ∧ u = (.naming (chosenKeys P κ I), g.2) ∨
  s.stored.isSome ∧ Sound T N C P κ I R s ∧ ∃ d S, u = (.storing (chosenKeys P κ I) d S, g.2) ∧ g.1 = some d.origin ∧
    (∀ j, j ∈ S ↔ s.round j = 32) ∧ Gives T N C P κ I R K s d
def Tie (a : Stage F × Answers) (b : ((Kit × Bool × Run) × Under F) × Answers) : Prop :=
  a.2 = sow P b.2 ∧ b.1.1 = (chosenKit P κ I R, a.1.1.isSome, mirror N C P κ I R a.1.1 a.1.2.1) ∧
    Games T N C F P κ I R K a.1.2.1 a.1.2.2.2 b.1.2
/-- A party has stored on a view that is not fine, or on shares that do not give the opening key. -/
def Spoilt (s : Run) : Prop := s.stored.isSome ∧ ¬ Sound T N C P κ I R s

variable {T N C F P κ I R K}
/-- The change at the first store on a fine view. -/
theorem gives_first (hc : ∀ k, |I.prepared.centre k| ≤ 1 / 2) (hI : I.Close κ.value) {s s' : Run}
    (hf : Fine P κ I.tuple R (s.at N C 31)) (hk : s.keys = K) (hs : s'.stored = s.stored) (hp : s'.points T N C = s.points T N C) (d : D) :
    Gives T N C P κ I R K s (naming T N C (chosenKit P κ I R) s' (s.at N C 31) d) := by
  have share (j) : (naming T N C (chosenKit P κ I R) s' (s.at N C 31) d).share C (chosenKeys P κ I) j =
      sharesAt T N C (lifted C κ) s j := by
    rw [sharesAt, ← share_congr hp rfl j, add_comm]; rfl
  refine ⟨change_moved T N C s' hc hI hf, funext fun j => if_congr Iff.rfl (congrArg some (share j)) rfl, fun j => ?_⟩
  have table : (naming T N C (chosenKit P κ I R) s' (s.at N C 31) d).change.table (chosenKeys P κ I).table = (s.at N C 31).table :=
    change_table T N C s' hf
  rw [Naming.stored, will, table, share]
  simp only [naming, Kit.change, hs, ← hk]
  rfl
end Graupel.Keygen.Whole.Joins.Bridge
