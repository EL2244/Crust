import SeedEngine.Proof.Game.MidPlainLink
import SeedEngine.Proof.Game.MidUnfold
import SeedEngine.Proof.Game.SumsSame
/-! Stores, salts and the known streams keep the invariant. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {m : Mid G} {Γ : Ghost G} {pend : Option (G.H × ℕ)} {i j : G.H} {n n' : ℕ} {h h' : Past G} {B : G.Record} {T : G.Track}

namespace Plain

theorem put_kept {t : G.Store} {s : G.S} {l : G.Las s} {a} (e : t s l = some a) (s' l' v y) : t.put s' l' v y s l = some a := by
  unfold Store.put
  split_ifs with hc
  · by_cases hs : s = s'
    · subst hs
      rw [update_self]
      by_cases hl : l = l'
      · subst hl; rw [hc.1] at e; cases e
      · rw [update_of_ne hl, e]
    · rw [update_of_ne hs, e]
  · exact e

theorem offset_las {P : G.Program} (hP : P.Shape X) (T : G.Track) (t : G.Table) {las las' : G.H → G.Lass}
    (e : ∀ j s l, P.needs s l → las j s l = las' j s l) (v : G.View) (y : G.Spot) :
    P.offset T t las v y = P.offset T t las' v y := by
  unfold Program.offset
  congr 1
  refine sum_congr rfl fun l _ => ?_
  have hN : Near P (some l) (T.world t v.rid (las l) l).toHand (T.world t v.rid (las' l) l).toHand :=
    ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  exact (hN.tied hP (fun _ => e l) fun _ _ => rfl).term_same hP _ fun p _ => hN.tiedLoose hP (e l) p

theorem store (hX : X.Ok M) (hs : Inv X M m Γ none) (s l v y) :
    Inv X M (m.1, m.2.1.setF { m.2.1.F with store := m.2.1.F.store.put s l v y }, m.2.2) Γ none where
  base := { hs.base with
    store := fun s' l' v' y' e => by
      change Store.put _ _ _ _ _ s' l' = _ at e
      unfold Store.put at e
      split_ifs at e with hc
      · by_cases hs' : s' = s
        · subst hs'
          rw [update_self] at e
          by_cases hl : l' = l
          · subst hl; rw [update_self] at e; cases e; exact hc.2
          · rw [update_of_ne hl] at e; exact hs.base.store _ _ _ _ e
        · rw [update_of_ne hs'] at e; exact hs.base.store _ _ _ _ e
      · exact hs.base.store _ _ _ _ e
    stood := fun j s' l' w e => ⟨put_kept (hs.base.stood j s' l' w e).1 _ _ _ _, (hs.base.stood j s' l' w e).2⟩ }
  run i' n' h hh := by
    obtain ⟨B, T, hB, hT, hr⟩ := hs.run i' n' h hh
    have hP : h.P.Shape X := (hX.good _ _ hr.name.1).1.shape
    refine ⟨B, T, hB, hT, { hr with
      las := fun s' l' hn => (hr.las s' l' hn).imp fun _ k => ⟨put_kept k.1 _ _ _ _, k.2⟩
      done := fun a y' b c d e => ?_ }⟩
    have k := hr.done a y' b c d e
    refine ⟨k.1, k.2.1, fun q => (k.2.2 q).trans ?_⟩
    congr 2
    refine offset_las hP _ _ (fun j s' l' hn => ?_) _ _
    obtain ⟨w, k, -⟩ := hr.las s' l' hn
    by_cases hj : j ∈ G.corrupt
    · simp only [if_pos hj, Store.at, k, put_kept k]
    · simp only [if_neg hj]
  idle := hs.idle
  name rid B hB := by
    obtain ⟨T, hT, hn⟩ := hs.name rid B hB
    exact ⟨T, hT, { hn with }⟩
  blank := hs.blank
  sent := hs.sent
  told := hs.told
  made := hs.made
  holds := hs.holds

/-- Before the streams are named no run has started. -/
theorem no_hist (hs : Inv X M m Γ pend) (hk : m.1.known = none) (i n) : Γ.hist i n = none := by
  cases e : Γ.hist i n with
  | none => rfl
  | some h =>
    obtain ⟨B, T, -, -, hr⟩ := hs.run i n h e
    have := hr.honest.2.1
    rw [hk] at this; cases this

theorem no_record (hs : Inv X M m Γ pend) (hk : m.1.known = none) (rid) : m.2.1.F.records rid = none := by
  cases e : m.2.1.F.records rid with
  | none => rfl
  | some B =>
    obtain ⟨T, -, hn⟩ := hs.name rid B e
    obtain ⟨j, x, hx⟩ := hn.one
    obtain ⟨n, h, hh, -⟩ := (hn.started j).1.1 (by rw [hx]; rfl)
    rw [no_hist hs hk] at hh; cases hh

/-- The state after the streams are named. -/
def fixed (m : Mid G) (k : G.Program → G.Table) : Mid G :=
  let V : Vault G := { m.2.1 with
    F := { m.2.1.F with known := some (m.2.1.F.known.getD fun P => (k P).src) }
    kside := some (m.2.1.kside.getD fun P => (k P).side) }
  ({ m.1 with known := some (m.1.known.getD k) }, V, m.2.2.marks V.streams)

theorem fixed_again (hs : Inv X M m Γ pend) {k₀ : G.Program → G.Table} (hk : m.1.known = some k₀) (k : G.Program → G.Table) :
    fixed m k = m := by
  obtain ⟨s, V, Tp⟩ := m
  have h1 := hs.base.known.1
  have h2 := hs.base.known.2
  have h3 := hs.base.marked
  simp only at hk h1 h2 h3
  rw [hk] at h1 h2 h3
  simp only [fixed, Tape.marks, hk, h1, h2, h3, Option.map_some, Option.getD_some, Option.isSome_some, if_true]
  rw [← hk]
  simp only [Option.map_some] at h1 h2
  rw [← h1, ← h2]

theorem fix (hs : Inv X M m Γ none) (k : G.Program → G.Table) : Inv X M (fixed m k) Γ none := by
  cases hk : m.1.known with
  | some k₀ => rw [fixed_again hs hk]; exact hs
  | none =>
    have h1 := hs.base.known.1
    have h2 := hs.base.known.2
    have h3 := hs.base.marked
    rw [hk] at h1 h2 h3
    have hm : (fixed m k).2.2 = { m.2.2 with marked := some (fixed m k).2.1.streams, early := fun x => m.2.2.tab (.name x) ≠ none } := by
      simp only [fixed, Tape.marks, h3, Option.map_none, Option.isSome_none, Bool.false_eq_true, if_false]
    refine ⟨⟨by rw [hm]; exact hs.base.good, ?_, hs.base.fair, ?_, ?_, fun i a e => ?_, hs.base.once, hs.base.store,
      by rw [hm]; exact hs.base.stood⟩, fun i n h hh => ?_, hs.idle, fun rid B hB => ?_, hs.blank, hs.sent, hs.told, hs.made, hs.holds⟩
    · exact tape_fit (.mark (fixed m k).2.1.streams) m.2.2 hs.base.fit ((), (fixed m k).2.2) (by simp [tape, fixed, Tape.marks])
    · simp only [fixed, hk, h1, h2, Option.map_none, Option.getD_none, Option.map_some, and_self]
    · rw [hm]; simp only [fixed, Option.map_some]
    · have := (hs.base.salt i a e).2.1
      rw [hk] at this; cases this
    · rw [no_hist hs hk] at hh; cases hh
    · have : m.2.1.F.records rid = some B := hB
      rw [no_record hs hk] at this; cases this

/-- The state after a salt is drawn. -/
def drew (m : Mid G) (i : G.H) (r : G.Dg × Tape G) : Mid G := (m.1, m.2.1.setF { m.2.1.F with
  count := update m.2.1.F.count i (m.2.1.F.count i + 1), salt := update m.2.1.F.salt i (some r.1)
  stood := update m.2.1.F.stood i m.2.1.F.store }, r.2)

theorem draw (hs : Inv X M m Γ none) (hi : i ∉ G.corrupt) (hk : m.1.known.isSome) {r : G.Dg × Tape G}
    (hr : r ∈ (tape X (.salt (m.2.1.F.store.at none)) m.2.2).support) (hb : ¬ r.2.bad) : Inv X M (drew m i r) Γ none := by
  have e := mem_tape_salt hr
  have fit := tape_fit (.salt _) _ hs.base.fit r hr
  obtain ⟨a, Tp⟩ := r
  simp only at e hb fit
  subst e
  simp only [not_or, not_exists, not_and] at hb
  have up (j) : m.2.1.F.count j ≤ update m.2.1.F.count i (m.2.1.F.count i + 1) j := by
    by_cases hj : j = i
    · subst hj; rw [update_self]; omega
    · rw [update_of_ne hj]
  refine ⟨⟨?_, fit, hs.base.fair, hs.base.known, hs.base.marked, fun j b e => ?_, hs.base.once, hs.base.store,
    fun j s l w e => ?_⟩, fun i' n' h hh => ?_, hs.idle, fun rid B hB => ?_, hs.blank, hs.sent, hs.told, hs.made, hs.holds⟩
  · simp only [drew, not_or, not_exists, not_and]; exact hb
  · by_cases hj : j = i
    · subst hj
      have e' : update m.2.1.F.salt j (some a) j = some b := e
      rw [update_self] at e'; cases e'
      refine ⟨hi, hk, Set.mem_insert _ _, fun x hx => hb.2.2 _ (hs.base.fit.early x hx).2, ?_, fun n h hh e => ?_⟩
      · show Γ.hist j (update m.2.1.F.count j (m.2.1.F.count j + 1) j) = none
        rw [update_self]
        cases hh : Γ.hist j (m.2.1.F.count j + 1) with
        | none => rfl
        | some h => obtain ⟨B, T, -, -, k⟩ := hs.run _ _ h hh; have := k.salt.2; omega
      · obtain ⟨B, T, -, -, k⟩ := hs.run _ _ h hh
        exact hb.2.1 (e ▸ k.salt.1)
    · have e' : update m.2.1.F.salt i (some a) j = some b := e
      rw [update_of_ne hj] at e'
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hs.base.salt j b e'
      refine ⟨a1, a2, Set.mem_insert_of_mem _ a3, a4, ?_, a6⟩
      show Γ.hist j (update m.2.1.F.count i (m.2.1.F.count i + 1) j) = none
      rw [update_of_ne hj]; exact a5
  · have e' : update m.2.1.F.stood i m.2.1.F.store j s l = some w := e
    have st : m.2.1.F.store s l = some w := by
      by_cases hj : j = i
      · subst hj; rwa [update_self] at e'
      · rw [update_of_ne hj] at e'; exact (hs.base.stood j s l w e').1
    refine ⟨st, fun b x eb hx => ?_⟩
    have eb' : update m.2.1.F.salt i (some a) j = some b := eb
    show (if m.2.2.tab (.name x) = none then m.2.1.F.store.at none else m.2.2.las x) s l = w.1
    split_ifs with c
    · simp [Store.at, st]
    · by_cases hj : j = i
      · subst hj
        rw [update_self] at eb'; cases eb'
        exact absurd (hx.resolve_left c) (hb.2.2 _ c)
      · rw [update_of_ne hj] at e' eb'
        exact (hs.base.stood j s l w e').2 b x eb' hx
  · obtain ⟨B, T, hB, hT, k⟩ := hs.run i' n' h hh
    exact ⟨B, T, hB, hT, { k with
      salt := ⟨Set.mem_insert_of_mem _ k.salt.1, k.salt.2.trans (up i')⟩
      las := fun s l hl => (k.las s l hl).imp fun _ w => ⟨w.1, w.2.1, (congrFun₂
        (if_neg (k.name.2.1.trans_ne (Option.some_ne_none _))) s l).trans w.2.2⟩ }⟩
  · obtain ⟨T, hT, hn⟩ := hs.name rid B hB
    exact ⟨T, hT, { hn with }⟩

end Plain

end SeedEngine.Proof.Game
