import Refine.NunatakCores.Proof.Batch.Safe.Sums.Terms
/-! # The ties and the cells find what they read -/
noncomputable section
namespace Refine.NunatakCores.Prep.Sound
open Aeneas Aeneas.Std Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan Wire Public Family)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Layout Slot Fresh Piece Origin)
open Common (Bytes)
open Refine.NunatakCores.Proof Refine.SeedEngine.Batch.Proof.Safe
variable {sh : key.Share} {y : State}

theorem reply_sure (h : Mid sh y) (d : sumsAt y.x.plan y.layout ≤ y.x.done) : Fine (reply y) fun r => r.length = attempts y.order * 1536 := by
  obtain ⟨⟨a, -, r, -⟩, R, e⟩ := h.1.lays.difference
  have t := reply_there h.2 a e d (.inr r)
  exact (shownQ_fine ⟨R.1, t⟩).mono fun _ u => u ▸ h.2.sized.publics _ _ R.1 t
theorem sides_sure (h : Mid sh y) (e : sh.group.profile.form = .Exact) (d : y.x.done = sumsAt y.x.plan y.layout)
    (s : y.shared.length = y.core.length) : Fine (sides sh.group.profile y) fun y' => Then sh y y' ∧ y' = { y with x := y'.x, shared := [] } := by
  have L := h.1.lays
  have t := L.difference.1.2.2.2.2.2
  rw [if_pos e] at t
  unfold sides
  refine .need s ((reply_sure h d.ge).bind fun r _ => (each_fine (fun _ x => Next y.x x) (.refl h.2) fun i hi x n => ?_).bind fun x n =>
    .pure ⟨h.moved n rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩, rfl⟩)
  split
  · exact .pure n
  · rename_i z ez
    obtain ⟨⟨⟨w, rd, -⟩, g⟩, -⟩ := (L.upper hi).ties.2 z ez
    refine (give_fine (ring := .Residue) n.1 ?_ (Exists.intro _ rfl)).mono fun _ => n.trans
    rw [Party.MayGive, n.2.1.1]
    refine ⟨w, g, n.1.until ?_⟩
    rw [n.2.1.2.2.2.1, rd, d, sumsAt, t]
theorem transposed_length (A : Mat) (w : List Fq) : (transposed A w).length = w.length / 1536 * 1280 :=
  runs_length _ _ _ fun _ => flat_length _
theorem factors_sure (h : Mid sh y) (d : AtLink y.x.plan 1 y.x.done) (A : Mat) :
    Fine (factors sh.group.profile A y) fun y' => Then sh y y' ∧ y' = { y with x := y'.x } := by
  have L := h.1.lays
  obtain ⟨-, -, -, K, -⟩ := h.2.at
  obtain ⟨k, hk, ek⟩ := id d
  obtain ⟨z, hz⟩ : ∃ z, y.x.link = some z := Option.isSome_iff_exists.1 (by rw [K.there, show y.x.plan.link = some k from hk]; rfl)
  have wl := K.weights z hz k hk ek.ge
  unfold factors
  refine (mapM_fine (fun a => a.length = attempts y.order * 1280 ∧ ∀ c ∈ a, c < q) fun t mt => ?_).bind fun all ⟨l9, ha⟩ =>
    (each_fine (fun _ x => Next y.x x) (.refl h.2) fun i hi x n => ?_).bind fun x n => .pure ⟨h.next n, rfl⟩
  · refine (each_fine (fun _ (a : List ℕ) => a.length = y.core.length) (by simp) fun i hi a ea => ?_).bind fun w ew => .pure ⟨?_, fun c m => ?_⟩
    · split
      · exact .pure ea
      rename_i u eu
      obtain ⟨⟨⟨w, -⟩, -⟩, lt, sd, -⟩ := (L.upper hi).ties.2 u eu
      obtain ⟨a9, ab⟩ := h.2.sized.weights z hz u.tie.val (by omega) (if_neg (by simp [sd, w.2.1]))
      have e : y.x.link.elim [] (·.weights.getD u.tie.val []) = z.weights[u.tie.val]! := by
        rw [hz, Option.elim_some, List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]; rfl
      rw [e]
      obtain ⟨b1, b2⟩ := ab _ (bang_mem (i := t) (by have := List.mem_range.1 mt; omega))
      refine .need ⟨a9, ?_, b2⟩ (.pure (by rw [scatter_length, ea]))
      rw [b1, tied, sd]
      simpa using w.2.2
    · rw [List.length_map, transposed_length, asQ_length, ew, h.1.lengths.2.1, Nat.mul_div_cancel _ (by omega)]
    · obtain ⟨v, -, rfl⟩ := List.mem_map.1 m
      exact ZMod.val_lt v
  · split
    swap
    · exact .pure n
    rename_i f ef
    obtain ⟨u, eu, ef⟩ := Option.map_eq_some_iff.1 ef
    obtain ⟨-, -, -, f', e1, e2⟩ := (L.upper hi).ties.2 u eu
    obtain rfl : f' = f := by rw [e1] at ef; cases ef; rfl
    obtain ⟨lt, e3⟩ := List.getElem?_eq_some_iff.1 e2
    have lt' : f'.val < y.x.plan.factors.val.length := by simpa [nats] using lt
    have m : x.MayWeigh f'.val (all.map (toSlot sh.group.profile 1280 i)) := by
      rw [Party.MayWeigh, n.2.1.1, n.2.1.2.2.2.1]
      refine ⟨n.1.until n.2.1.2.2.2.1.le, d, lt', by simpa using l9, fun a ma => ?_⟩
      obtain ⟨v, mv, rfl⟩ := List.mem_map.1 ma
      refine ⟨?_, fun c mc => ?_⟩
      · rw [nonce_lanes _ _ _ (ha v mv).1, ← e3, bang lt']; simp [nats]
      · obtain ⟨b, -, mc⟩ := List.mem_flatMap.1 mc
        obtain ⟨g, -, rfl⟩ := List.mem_map.1 mc
        by_cases o : b * 1280 + g < v.length
        · exact (ha v mv).2 _ (bang_mem o)
        · rw [getElem!_neg v _ o]; exact (by decide : 0 < q)
    exact .need m (.pure (n.trans (weigh_next n.1 m)))
theorem cells_sure (h : Mid sh y) (d : y.x.done = knownAt y.x.plan y.layout) (A : Mat) :
    Fine (cells sh.group.profile A y) fun y' => Then sh y y' ∧ y' = { y with x := y'.x, difference := y'.difference } ∧ Celled y' := by
  have L := h.1.lays
  unfold cells
  refine (reply_sure h (d ▸ le_max_right ..)).bind fun r er => ?_
  have ed : (differences sh.group.profile A r y.g).length = attempts y.order * 1536 := by
    have := h.1.lengths.2.2.1
    unfold differences
    split_ifs
    · rw [List.length_map, er]
    · rw [List.length_mapIdx, plus_length, rounding_length, er]; omega
  generalize differences sh.group.profile A r y.g = D at ed ⊢
  have ei : (if sh.group.profile.form = .Exact then D.map (nearest · sh.group.profile.middle.val) else r.map ZMod.val).length =
      attempts y.order * 1536 := by split_ifs <;> simp [*]
  dsimp only
  generalize (if sh.group.profile.form = .Exact then D.map (nearest · sh.group.profile.middle.val) else r.map ZMod.val) = index at ei ⊢
  refine (each_fine (fun s x => Next y.x x ∧ ∀ t < s, ∀ u ∈ nats (slot y.layout t).j.val, (x.mem.publics u).There)
    ⟨.refl h.2, by simp⟩ fun s hs x n => ?_).bind fun x n => .pure ⟨h.moved n.1 rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩, rfl, ed, fun M m u mu => ?_⟩
  · have J := (L.upper hs).j
    refine (each_fine (fun i x' => Next x x' ∧ ∀ e < i, (x'.mem.publics (nats (slot y.layout s).j.val)[e]!).There) ⟨.refl n.1.1, by simp⟩
      fun i hi x' n' => ?_).mono fun x' n' => ⟨n.1.trans n'.1, fun t ht u mu => ?_⟩
    · have lt : i < (slot y.layout s).j.val.length := by omega
      obtain ⟨a, b, c⟩ := J.2 _ (List.getElem_mem lt)
      have st := (n.1.trans n'.1).2.1
      refine (reveal_fine n'.1.1 ?_).mono fun x'' t => ⟨n'.1.trans t.1, fun e he => ?_⟩
      · rw [Party.MayShow, st.1, nats_cell lt, core_lanes L.row y.order s ei]
        exact ⟨a, b, n'.1.1.until (by rw [st.2.2.2.1, c, d])⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 he with o | rfl
        · exact t.1.2.2.publics _ (n'.2 e o)
        · exact t.2
    · rcases Nat.lt_succ_iff_lt_or_eq.1 ht with o | rfl
      · exact n'.1.2.2.publics _ (n.2 t o u mu)
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mu
        rw [← bang hi]
        exact n'.2 i (by simpa [nats, J.1] using hi)
  · obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem m
    refine n.2 s (L.slots.1 ▸ hs) u ?_
    rwa [slot, bang hs]

end Refine.NunatakCores.Prep.Sound
