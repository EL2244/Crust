-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.TagPassLaw`.
import MoulinHelped.Adaptive.Static.Proof.Fast.TagPassFrame
import MoulinHelped.Adaptive.Static.Proof.Simulation.HandPin
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Tags
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.Hand
open Moulin.Engine (nth)
open scoped ENNReal
attribute [local irreducible] Check.instFintypeF4 instFintypeF8
variable {G : Setup} {g : Oracles} {s : State G} {Γ : Ghost G} {w w₀ : World G} {ds : List (Due G)} {D : Due G} {I : SessionId G}
  {v : Party G → OutputShares} {C : Crowd G} {no of : ℕ} {mk : Prop}

def fetch (no of : ℕ) (n : Noise G) : Loc := fun k => if k.val < 6 then nth n no k else nth n of k
def place (no of : ℕ) (mk : Prop) (n : Noise G) (x : Loc) : Noise G :=
  fun m k => if k.val < 6 ∧ m.val = no ∨ mk ∧ 6 ≤ k.val ∧ m.val = of then x k else n m k
def mix (mk : Prop) (z x : Loc) : Loc := fun k => if k.val < 6 ∨ mk then x k else z k
def trim (mk : Prop) (x : Loc) : Loc := ![x 0, x 1, x 2, x 3, if mk then 0 else x 4, 0, x 6, x 7]
theorem nth_place (n : Noise G) (x : Loc) (m : ℕ) (k : Fin 8) : nth (place no of mk n x) m k =
    if m < G.maxRuns ∧ (k.val < 6 ∧ m = no ∨ mk ∧ 6 ≤ k.val ∧ m = of) then x k else nth n m k := by
  rw [nth_eq, nth_eq]
  by_cases h : m < G.maxRuns
  · rw [dif_pos h, dif_pos h]; exact if_congr (and_iff_right h).symm rfl rfl
  · rw [dif_neg h, dif_neg h, if_neg fun c => h c.1]
theorem fetch_place (h : no < G.maxRuns) (h' : mk → of < G.maxRuns) (n : Noise G) (x : Loc) :
    fetch no of (place no of mk n x) = mix mk (fetch no of n) x := funext fun k => by
  simp only [fetch, mix, nth_place]
  by_cases a : k.val < 6
  · simp [a, h]
  · by_cases b : mk
    · simp [a, b, h' b, not_lt.1 a]
    · simp [a, b]
theorem mean_place (Ψ : Noise G → ℝ≥0∞) :
    avg (unif (Noise G)) (fun n => avg (unif Loc) fun x => Ψ (place no of mk n x)) = avg (unif (Noise G)) Ψ := by
  rw [← Up.mean_unif_prod fun y : Noise G × Loc => Ψ (place no of mk y.1 y.2)]
  refine Up.mean_unif_onto (AddMonoidHom.mk' (fun y : Noise G × Loc => place no of mk y.1 y.2) fun a b => ?_) (fun n => ⟨(n, fetch no of n), ?_⟩) Ψ
  · funext m k; simp only [place, Prod.fst_add, Prod.snd_add, Pi.add_apply]; split_ifs <;> rfl
  · funext m k
    show (if _ then _ else _) = _
    split_ifs with h
    · rcases h with ⟨a, rfl⟩ | ⟨-, a, rfl⟩
      · simp only [fetch, if_pos a, nth_eq, dif_pos m.2]
      · simp only [fetch, if_neg (not_lt.2 a), nth_eq, dif_pos m.2]
    · rfl
theorem loc_congr {n n' : Noise G} (h : ∀ k : Fin 8, k.val < 6 → nth n' C.no k = nth n C.no k)
    (h' : ∀ k : Fin 8, 6 ≤ k.val → nth n' C.keyNo k = nth n C.keyNo k) : loc s C Γ n' = loc s C Γ n := by
  simp only [loc, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h' 6 (by decide), h' 7 (by decide)]
theorem loc_fresh (h : ∀ k ≠ 0, drew s C.no k = none) (n : Noise G) : loc s C Γ n = trim (C.t.receivers = ∅) (fetch C.no C.keyNo n) := by
  simp only [loc, h 3 (by decide), h 4 (by decide), h 5 (by decide), Option.isSome_none, Bool.false_eq_true, if_false]
  unfold trim; congr

section
variable (hG : G.Ok) (good : Good s Γ g w₀ ds) (same : w.committed = w₀.committed)
  (new : mk → ∀ C ∈ crowds s w₀ ds, (∃ ρ, C.t = .keygen ρ) → C.of ≠ of) (n : Noise G) (x : Loc)
include same
theorem ideal_place : ideal s Γ w ds (place ds.length of mk n x) = ideal s Γ w ds n := by
  have : mask s Γ (crowds s w ds) (place ds.length of mk n x) = mask s Γ (crowds s w ds) n := funext fun m => by
    rw [crowds_alike same, mask, mask]
    rcases e : (crowds s w₀ ds)[m]? with _ | C
    · rfl
    · have : m < ds.length := crowds_count (s := s) (w := w₀) ▸ (List.getElem?_eq_some_iff.1 e).1
      simp only [Option.elim, nth_place, this.ne, and_false, false_or, show ¬ 6 ≤ (5 : Fin 8).val by decide, false_and, if_false]
  rw [ideal, this]; rfl
include hG good new
theorem Good.member_place : member s Γ w ds (place ds.length of mk n x) = member s Γ w ds n := by
  have recs (y) (hy : y ∈ s.stored) (k : Fin 8) (hk : 6 ≤ k.val) : nth (place ds.length of mk n x) y.2.1.keyNo k = nth n y.2.1.keyNo k := by
    obtain ⟨-, C₀, h₀, m⟩ := pin_rec hG good.well hy
    rw [nth_place, if_neg fun c => c.2.elim (fun c => by omega) fun c => new c.1 C₀ h₀ m.make (m.of.trans c.2.2)]
  have lc (C) (hC : C ∈ crowds s w₀ ds) (T : Tests C) : loc s C Γ (place ds.length of mk n x) = loc s C Γ n := by
    refine loc_congr (fun k hk => ?_) fun k hk => ?_
    · rw [nth_place, if_neg fun c => c.2.elim (fun c => (good.index_lt hC).ne c.2) fun c => by omega]
    · rcases e : C.t with ρ | _ | ⟨S, key, ρ⟩
      · rw [nth_place, if_neg fun c => c.2.elim (fun c => by omega) fun c => new c.1 C hC ⟨ρ, e⟩ (by simpa only [Crowd.keyNo, e] using c.2.2)]
      · exact absurd (by rw [e]) T
      · obtain ⟨i, hi⟩ := honest_nonempty hG (crowd_facts good.well.tidy hC).1
        obtain ⟨y, hy, -⟩ := (holds_key good.well hC (.inr ⟨ρ, e⟩)).2.2 i hi
        simpa only [Crowd.keyNo, e] using recs _ hy k hk
  have both (m) : (realGap s Γ (crowds s w ds) (place ds.length of mk n x)).pre m = (realGap s Γ (crowds s w ds) n).pre m ∧
      (realGap s Γ (crowds s w ds) (place ds.length of mk n x)).post m = (realGap s Γ (crowds s w ds) n).post m := by
    rw [crowds_alike same]
    simp only [realGap]
    rcases e : (crowds s w₀ ds)[m]? with _ | C
    · simp only [Option.elim, and_self]
    · have hC := List.mem_of_getElem? e
      have H := good.hides C hC
      by_cases T : Tests C
      · simp only [Option.elim, lc C hC T, and_self]
      · rw [if_neg T, good.no_at e] at H
        simp only [Option.elim, H, T, if_false, Pi.zero_apply, and_self]
  have e1 : (realGap s Γ (crowds s w ds) (place ds.length of mk n x)).state (ideal s Γ w ds n).2.1 =
      (realGap s Γ (crowds s w ds) n).state (ideal s Γ w ds n).2.1 := state_same (fun b _ => (both _).2) fun y hy => by
    obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hy
    simp only [realGap, recs y' hy' 6 (by decide), recs y' hy' 7 (by decide)]
  unfold member
  dsimp only
  rw [ideal_place same, e1, world_congr fun m _ => (both m).1]
end

structure Coupling (μ : PMF OutputShares) (add : OutputShares → Table G → Party G → OutputShares) (un : OutputShares → OutputShares) (coin : Elt → Party G → OutputShares) (mk mk' : Prop)
    (pre : OutputShares → Loc → Party G → OutputShares) : Prop where
  real : ∀ (z : Loc) (Ψ : (Party G → OutputShares) → ℝ≥0∞), avg μ (fun y => avg (unif (Table G)) fun π => Ψ (add y π)) =
    avg (unif Loc) fun x => avg μ fun y => avg (unif (Table G)) fun π => Ψ (add (un y) π + coin (x 5) + pre y (trim mk' (mix mk z x)))
  ideal : ∀ (e : Elt) (Ψ : (Party G → OutputShares) → ℝ≥0∞), avg μ (fun y => avg (unif (Table G)) fun π => Ψ (add (un y) π)) =
    avg μ fun y => avg (unif (Table G)) fun π => Ψ (add (un y) π + coin e)
def coinOf (t : Task G) (st : Prop) (e : Elt) : Party G → OutputShares :=
  bump t (if st then 0 else row (Pi.single (match t with | .reshare .. => 7 | _ => 6) e))
def Couples (s : State G) (Γ : Ghost G) (w : World G) (a : PrepRun G) (κ : PrepResult G) (μ : PMF OutputShares) : Prop := let t := a.transcript.task
  ∃ (st : Prop) (pre : OutputShares → Loc → Party G → OutputShares) (r₁ r₂ : OutputShares → Elt → Elt → Elt),
    Coupling μ (w.added a κ) t.untagged (coinOf t st) (∃ ρ, t = .keygen ρ) (t.receivers = ∅) pre ∧ ∀ y ∈ μ.support, ∀ π,
      let C := fresh w (w.due a κ s) (w.added a κ (t.untagged y) π)
      (Tests C → (∀ k ∈ [0, 1, 3, 4], element (C.totT .tagTest) k = 0) ∧ (C.t.receivers = ∅ → cut (16, 32) (C.totT .macKeys) = 0)) ∧
        if Tests C then Hides s C (Γ.put w.committed.length (pre y) (r₁ y) (r₂ y) st) w else pre y = 0
theorem after_new (t : Task G) : t.afterCommit.receivers = t.receivers := by
  rcases t with _ | ⟨S, key, K, _ | k, w, T⟩ | _ <;> rfl
variable {a : PrepRun G} {κ : PrepResult G} (firsts : Firsts) (kept : Kept') (hG : G.Ok) (good : Good s Γ g w₀ ds)
  (ps : (virt w₀ s).Passing s.takes (virt w s) a κ I) (same : w.committed = w₀.committed) (hn : w₀.committed.lookup I = none)
include good ps hn
omit good ps in
theorem virt_none : ¬ ((virt w₀ s).committed.lookup I).isSome := by
  have e {l : List (SessionId G × (Party G → OutputShares))} : (l.lookup I).isSome ↔ I ∈ l.map (·.1) := by
    simp only [List.lookup_isSome_iff, List.mem_map, beq_iff_eq, eq_comm (a := I)]
  rw [e, show (virt w₀ s).committed.map (·.1) = w₀.committed.map (·.1) from
    List.ext_getElem (by simp [virt, Gap.world]) fun _ _ _ => by simp [virt, Gap.world], ← e, hn]
  nofun
include firsts hG in
theorem pass_facts : let D := w.due a κ s; let t := a.transcript.task
    (virt w s).Pays D ∧ D.base.sid = some I ∧ ds.length < G.maxRuns ∧ (∀ j, D.raw j .wideMask = 0) ∧ (w.Sound Task.plan a.transcript → t.receivers = ∅ →
      ∃ c : ℕ → OutputShares, ∀ j ∈ t.holders \ G.corrupt, ∀ x ≠ .pad, D.raw j x = curve t.f (c · x) (G.point j)) := by
  have sane := ps.sane
  rw [if_neg (virt_none hn)] at sane
  have owes : (virt w s).Owes ds := by
    unfold World.Owes; rw [ps.grows.passed]
    exact good.well.owes.imp fun D y h => ⟨h.1, ps.grows.pays D h.2⟩
  obtain ⟨h1, h2, -, -, h5, -, h7⟩ := firsts G (virt w s) ds a κ I s hG sane owes ps.run.1 ps.run.2.1 ps.run.2.2
  have len := owes.length_eq
  have x := (List.forall₂_iff_get.1 (h1 0)).2 ds.length (by simp) (by simp [World.with, len])
  simp only [List.get_eq_getElem, List.getElem_concat_length, World.with, len] at x
  exact ⟨⟨x.2.1, x.2.2, x.2.3, x.2.4, x.2.5⟩, x.1, len ▸ h2, fun j => (h5 j).1, h7⟩
include kept hG same in
theorem pass_ready (sd : w.Sound Task.plan a.transcript) (y π) :
    Ready (virt (w.with I (w.added a κ y π)) s) g s (ds ++ [w.due a κ s]) a κ I := by
  have := ((kept G g hG).2 _ _ _ good.well).2.1 _ a κ I ps
  rw [if_neg (virt_none hn)] at this
  have := this sd y π 0
  rw [show (fun j => Pi.single .wideMask ((0 : Party G → Vals) j) : Party G → OutputShares) = 0 from funext fun _ => Pi.single_zero _, add_zero] at this
  rw [virt_with (good.length same ▸ good.unnoted)]
  exact this
omit good ps hn in
theorem fresh_t (v) : (fresh w (w.due a κ s) v).t = a.transcript.task.afterCommit := Transcript.after_t _
omit ps hn in
include same in
theorem new_key {v} (W : Well (virt (w.with I v) s) g s (ds ++ [w.due a κ s])) (lt : ds.length < G.maxRuns) (m : ∃ ρ, a.transcript.task = .keygen ρ) :
    (∀ C₀ ∈ crowds s w₀ ds, (∃ ρ, C₀.t = .keygen ρ) → C₀.of ≠ (fresh w (w.due a κ s) 0).keyNo) ∧ (fresh w (w.due a κ s) 0).keyNo < G.maxRuns := by
  have len := good.length same
  obtain ⟨ρ, m⟩ := m
  have m' (v) : (fresh w (w.due a κ s) v).t = .keygen ρ := by rw [fresh_t, m]; rfl
  have k : (fresh w (w.due a κ s) 0).keyNo = w.of w.committed.length := by rw [Crowd.keyNo, m']; rfl
  rw [k]
  refine ⟨fun C₀ h₀ m₀ e => ?_, lt_of_le_of_lt (List.countP_le_length.trans (List.length_take_le ..)) (len ▸ lt)⟩
  have := make_unique W.owes (show C₀ ∈ crowds s (w.with I v) (ds ++ [w.due a κ s]) by
    rw [good.crowds_with same]; exact List.mem_append_left _ h₀) (good.fresh_mem same) m₀ ⟨ρ, m' v⟩ e
  exact absurd (good.index_lt h₀) (by rw [this, len]; exact lt_irrefl _)
omit hn in
include same in
theorem coin_eq {v} (W : Well (virt (w.with I v) s) g s (ds ++ [w.due a κ s])) (p r₁ r₂ st of) (n : Noise G) :
    bump I.1 (mask s (Γ.put ds.length p r₁ r₂ st) (crowds s (w.with I v) (ds ++ [w.due a κ s])) n ds.length) =
      coinOf a.transcript.task st (fetch ds.length of n 5) := by
  have tI : I.1 = a.transcript.task := by obtain ⟨r, -, rfl⟩ := Option.map_eq_some_iff.1 ps.run.2.2; rfl
  rw [good.crowds_with same, mask, ← crowds_count (s := s) (w := w₀) (ds := ds), List.getElem?_concat_length, crowds_count, tI]
  unfold coinOf
  have e : (fresh w (w.due a κ s) v).no = ds.length := (good.length same).symm
  have op : ¬ Opened s (fresh w (w.due a κ s) v) := fun ⟨τ, hτ, u⟩ => good.no_tag same W τ hτ u.1
  simp only [Option.elim, Shut, Tests, e, Ghost.put, update_self, op, Crowd.coinAt, fresh_t]
  rcases a.transcript.task with _ | _ | _
  · simp only [Task.afterCommit, Bool.false_eq_true, not_false_eq_true, true_and, and_true, ite_not]; rfl
  · rfl
  · simp only [Task.afterCommit, Bool.false_eq_true, not_false_eq_true, true_and, and_true, ite_not]; rfl
omit ps hn in
include same in
theorem loc_eq (v Γ') (n : Noise G) : loc s (fresh w (w.due a κ s) v) Γ' n =
    trim (a.transcript.task.receivers = ∅) (fetch ds.length (fresh w (w.due a κ s) 0).keyNo n) := by
  have len := good.length same
  rw [loc_fresh fun k hk => by rw [← good.none_new hk, len]; rfl, fresh_t, after_new, len]; rfl
include firsts kept hG same in
theorem passes_at {μ : PMF OutputShares} {Φ Φ' : Z3 G → ℝ≥0∞} {c} (sd : w.Sound Task.plan a.transcript) (cp : Couples s Γ w a κ μ)
    (h : ∀ Γ' v, Good s Γ' g (w.with I v) (ds ++ [w.due a κ s]) → Ready (virt (w.with I v) s) g s (ds ++ [w.due a κ s]) a κ I →
      pot s Γ' (w.with I v) (ds ++ [w.due a κ s]) ≤ pot s Γ w₀ ds →
      avg (unif (Noise G)) (fun n => Φ (member s Γ' (w.with I v) (ds ++ [w.due a κ s]) n)) ≤
        avg (unif (Noise G)) (fun n => Φ' (ideal s Γ' (w.with I v) (ds ++ [w.due a κ s]) n)) + c) :
    avg (unif (Noise G)) (fun n => avg μ fun x => avg (unif (Table G)) fun π =>
      Φ ((member s Γ w ds n).1.with I (w.added a κ x π), (member s Γ w ds n).2)) ≤
    avg (unif (Noise G)) (fun n => avg (μ.map a.transcript.task.untagged) fun x => avg (unif (Table G)) fun π =>
      Φ' ((ideal s Γ w ds n).1.with I (w.added a κ x π), (ideal s Γ w ds n).2)) + c := by
  obtain ⟨st, pre, r₁, r₂, K, H⟩ := cp
  obtain ⟨-, -, lt, -⟩ := pass_facts firsts hG good ps hn
  have len := good.length same
  have R := pass_ready kept hG good ps same hn sd
  have new := fun m => (new_key good same (R 0 0).well lt m).1
  have kn := fun m => (new_key good same (R 0 0).well lt m).2
  have lc := loc_eq (a := a) (κ := κ) good same
  generalize (fresh w (w.due a κ s) 0).keyNo = of at new kn lc
  have mp := good.member_place hG same new
  have step (y) (hy : y ∈ μ.support) (π) : avg (unif (Noise G)) (fun n => Φ ((member s Γ w ds n).1.with I
      (w.added a κ (a.transcript.task.untagged y) π + coinOf a.transcript.task st (fetch ds.length of n 5) + pre y (trim (a.transcript.task.receivers = ∅) (fetch ds.length of n))),
        (member s Γ w ds n).2)) ≤ avg (unif (Noise G)) (fun n => Φ' ((ideal s Γ w ds n).1.with I
          (w.added a κ (a.transcript.task.untagged y) π + coinOf a.transcript.task st (fetch ds.length of n 5)), (ideal s Γ w ds n).2)) + c := by
    have W := (R (a.transcript.task.untagged y) π).well
    obtain ⟨g', p'⟩ := good.with same W lt ps.grows.parted (H y hy π).1 (by rw [len]; exact (H y hy π).2)
    have := h _ _ g' (R _ π) p'
    simp only [good.member_with same, good.ideal_with same, coin_eq good ps same W _ _ _ _ of, lc] at this
    exact this
  generalize member s Γ w ds = M at mp step ⊢
  generalize ideal s Γ w ds = M' at step ⊢
  let A (n : Noise G) (y π) := Φ ((M n).1.with I (w.added a κ (a.transcript.task.untagged y) π + coinOf a.transcript.task st (fetch ds.length of n 5) +
    pre y (trim (a.transcript.task.receivers = ∅) (fetch ds.length of n))), (M n).2)
  calc _ = avg (unif (Noise G)) fun n => avg (unif Loc) fun x => avg μ fun y => avg (unif (Table G)) fun π =>
        A (place ds.length of (∃ ρ, a.transcript.task = .keygen ρ) n x) y π := by
        refine Up.mean_congr _ fun n _ => (K.real (fetch ds.length of n) fun v => Φ ((M n).1.with I v, (M n).2)).trans (Up.mean_congr _ fun x _ => ?_)
        simp only [A, mp, fetch_place lt kn]
        rfl
    _ = avg μ fun y => avg (unif (Table G)) fun π => avg (unif (Noise G)) fun n => A n y π := by
        rw [mean_place fun n => avg μ fun y => avg (unif (Table G)) fun π => A n y π, Up.mean_comm]
        exact Up.mean_congr _ fun y _ => Up.mean_comm ..
    _ ≤ _ := Up.mean_mono _ fun y hy => Up.mean_mono _ fun π _ => step y hy π
    _ = _ := by
        simp only [Up.mean_add, Up.mean_const, Up.mean_map]
        congr 1
        rw [Up.mean_congr _ fun y _ => Up.mean_comm .., Up.mean_comm]
        exact Up.mean_congr _ fun n _ => (K.ideal _ fun v => Φ' ((M' n).1.with I v, (M' n).2)).symm
end MoulinHelped.Adaptive.Tags
