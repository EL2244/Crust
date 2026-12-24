import Refine.SeedEngine.Proof.Honest.VerdictMath
/-! # Verdict passes if the blinded sums add up to zero -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Verdict
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof.Codes Refine.SeedEngine.Batch.Proof.Relay
open seed_engine.program hiding Ring Unit
open Common (Bytes)

/-- The state in which a target computes its message. -/
def ready (aes : Cipher) (k : keys.Keys) (x : Party) : Party := if x.Prepares then x.withBlinds aes k else x
theorem ready_fields (aes k) (x : Party) : (ready aes k x).plan = x.plan ∧ (ready aes k x).me = x.me ∧ (ready aes k x).g = x.g ∧
    (ready aes k x).claims = x.claims := by
  unfold ready; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
theorem verdict_ok {aes k} {x y : Party} {m : Bytes} (h : x.verdict aes k = .ok (.ok m, y)) :
    (x.Prepares → x.claims.length = x.plan.folds.val.length) ∧ ∃ out kept,
      ((ranks x.plan).filter fun v => x.Prepares ∧ holder x.plan v ≠ x.me).mapM ((ready aes k x).toTarget k) = some out ∧
      (ready aes k x).toTarget k ((allTargets x.plan).idxOf x.me) = some kept ∧ m = out.flatten ∧
      y.kept = kept ∧ y.plan = x.plan ∧ y.g = x.g := by
  unfold Party.verdict at h
  by_cases c : x.Prepares
  · simp only [if_pos c] at h
    obtain ⟨h1, h⟩ := need_bind.1 h
    obtain ⟨out, h2, h⟩ := draws_bind.1 h
    obtain ⟨kept, h3, h⟩ := draws_bind.1 h
    simp only [halts_pure, Prod.mk.injEq, Except.ok.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [ready, if_pos c]
    exact ⟨fun _ => (h1 c).1, out, kept, h2, h3, rfl, rfl, rfl, rfl⟩
  · simp only [if_neg c] at h
    obtain ⟨h1, h⟩ := need_bind.1 h
    obtain ⟨out, h2, h⟩ := draws_bind.1 h
    obtain ⟨kept, h3, h⟩ := draws_bind.1 h
    simp only [halts_pure, Prod.mk.injEq, Except.ok.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [ready, if_neg c]
    exact ⟨fun c' => (c c').elim, out, kept, h2, h3, rfl, rfl, rfl, rfl⟩

variable {P : Plan}
theorem whole (h : OnFields P) : Whole (checkRings P) := fun i hi => by
  rw [getElem!_pos (checkRings P) i hi]; exact h.rings_whole (List.getElem_mem hi)
theorem rank_holder {a : ℕ} (ha : a ∈ ranks P) : (allTargets P).idxOf (holder P a) = a := by
  have := mem_ranks.1 ha
  rw [holder, getElem!_pos (allTargets P) a this]
  exact List.Nodup.idxOf_getElem (listed_nodup _) a this
theorem exists_rank {j : ℕ} (hj : j ∈ allTargets P) : ∃ a ∈ ranks P, holder P a = j := List.mem_map.1 (map_holder P ▸ hj)
theorem prepares_target {j : ℕ} (hj : j ∈ members (preparers P)) : j ∈ allTargets P := by
  simp only [members, Finset.mem_filter, Finset.mem_range] at hj
  simp [allTargets, mem_listed, hj]

/-- The elements before their pads. -/
def base (z : Party) (v : ℕ) : List Vec :=
  if z.Prepares then (z.plan.folds.val.zip z.claims).map (z.blinded v) else (checkRings z.plan).map (.zero · 1)
theorem base_each {z : Party} (h : OnFields z.plan) (hl : z.Prepares → z.claims.length = z.plan.folds.val.length) (v m : ℕ) :
    Each m (checkRings z.plan) (base z v) := by
  unfold base
  split
  · rename_i c
    refine ⟨by simp [checkRings, hl c], fun i hi => ?_⟩
    have hi' : i < z.plan.folds.val.length := by simpa [checkRings] using hi
    have w := whole h i hi
    have e : (checkRings z.plan)[i]! = z.plan.folds.val[i].ring := by simp [checkRings, hi']
    rw [e] at w ⊢
    rw [getElem!_pos (_ : List Vec) i (by simpa [hl c] using hi')]
    simp only [List.getElem_map, List.getElem_zip, Party.blinded]
    rcases w with w | w <;> simp [w, Vec.Fills]
  · refine ⟨by simp, fun i hi => ?_⟩
    have w := plain_of (whole h i hi)
    rw [getElem!_pos (checkRings z.plan) i hi] at w ⊢
    rw [getElem!_pos (_ : List Vec) i (by simpa using hi)]
    simpa using Vec.Fills.zero m 1 w 1

section Sent
variable (aes : Cipher) (P) (k : ℕ → keys.Keys) (g : Bytes) (x : ℕ → Party)
/-- The padded elements of holder j toward rank v. -/
def padded? (j v : ℕ) : Option (List Vec) :=
  covered (k j) (checkRings P) (holder P v) g ((listed (preparers P ||| 2 ^ holder P v)).erase j) (base (ready aes (k j) (x j)) v)
def elems (j v i : ℕ) : Vec := ((padded? P aes k g x j v).getD [])[i]!
def text' (j v : ℕ) : Bytes := bytesOf (deg P) (checkRings P) (elems P aes k g x j v)
variable {aes P k g x} {x' : ℕ → Party} {m : ℕ → Bytes} (h : Outgoing aes P k (rounds P + 1) g x x' m)
include h

theorem prepares {j} (hj : j ∈ allTargets P) : (x j).Prepares ↔ (preparers P).testBit j := by
  rw [Party.Prepares, (h.state j hj).1, h.me hj]
theorem each_base {j} (hj : j ∈ allTargets P) (v : ℕ) : Each (deg P) (checkRings P) (base (ready aes (k j) (x j)) v) := by
  obtain ⟨y, e, -⟩ := h.verdict hj rfl
  obtain ⟨e1, e2, -, e4⟩ := ready_fields aes (k j) (x j)
  have e0 := e1.trans (h.state j hj).1
  have := base_each (z := ready aes (k j) (x j)) (e0 ▸ h.plain) (fun c => by
    rw [e4, e1]; exact (verdict_ok e).1 (by simpa only [Party.Prepares, e1, e2] using c)) v (deg P)
  rwa [e0] at this
theorem target_eq {j} (hj : j ∈ allTargets P) {v b} (e : (ready aes (k j) (x j)).toTarget (k j) v = some b) :
    (padded? P aes k g x j v).isSome ∧ b = text' P aes k g x j v := by
  obtain ⟨e1, e2, e3, -⟩ := ready_fields aes (k j) (x j)
  have e0 := e1.trans (h.state j hj).1
  have : (ready aes (k j) (x j)).toTarget (k j) v =
      (padded? P aes k g x j v).map fun l => (List.zipWith (encode (deg P)) (checkRings P) l).flatten := by
    unfold Party.toTarget padded? base holder
    simp only [e0, e2.trans (h.me hj), e3.trans (h.state j hj).2.2.1]
  obtain ⟨l, e5, rfl⟩ := Option.map_eq_some_iff.1 (this ▸ e)
  have := (covered_ok h.plain.degree (fun r hr => plain_of (h.plain.rings_whole hr)) (each_base h hj v) e5).1
  exact ⟨by simp [e5], by rw [zip_bytes this.1, text']; congr 1; funext i; rw [elems, e5, Option.getD_some]⟩
theorem elems_ok {j} (hj : j ∈ allTargets P) {v} (e : (padded? P aes k g x j v).isSome) {i} (hi : i < (checkRings P).length) :
    (elems P aes k g x j v i).Fills (deg P) 1 (checkRings P)[i]! 1 ∧ val (elems P aes k g x j v i) = val (base (ready aes (k j) (x j)) v)[i]! +
      ∑ l ∈ (members (preparers P ||| 2 ^ holder P v)).erase j, sgn (j < l) (pad (k j) (checkRings P) (holder P v) g l i) := by
  obtain ⟨l, e⟩ := Option.isSome_iff_exists.1 e
  obtain ⟨a, b⟩ := covered_ok h.plain.degree (fun r hr => plain_of (h.plain.rings_whole hr)) (each_base h hj v) e
  rw [elems, e, Option.getD_some]
  refine ⟨a.2 i hi, ?_⟩
  rw [b i hi, ← List.sum_toFinset _ ((listed_nodup _).erase _), (h.on hj).1, h.me hj]
  congr 2
  ext l; simp [(listed_nodup _).mem_erase_iff, ← listed_toFinset]
/-- The message and the kept bytes of the target with rank a. -/
theorem sent {a} (ha : a ∈ ranks P) : (padded? P aes k g x (holder P a) a).isSome ∧ (x' (holder P a)).kept = text' P aes k g x (holder P a) a ∧
    (x' (holder P a)).stage = .Verdict ∧ (x' (holder P a)).plan = P ∧ (x' (holder P a)).g = g ∧
    ((preparers P).testBit (holder P a) → ∀ v ∈ ranks P, (padded? P aes k g x (holder P a) v).isSome) ∧
    m (holder P a) = if (preparers P).testBit (holder P a) then
      (((ranks P).filter (· ≠ a)).map (text' P aes k g x (holder P a))).flatten else [] := by
  have hj := holder_mem ha
  obtain ⟨y, e, ey⟩ := h.verdict hj rfl
  obtain ⟨-, out, kept, e1, e2, e3, e4, e5, e6⟩ := verdict_ok e
  rw [(h.state _ hj).1, h.me hj] at e1 e2
  rw [rank_holder ha] at e2
  obtain ⟨o1, o2⟩ := target_eq h hj e2
  rw [mapM_some] at e1
  refine ⟨o1, by rw [ey, ← o2, ← e4], by rw [ey], by rw [ey, ← (h.state _ hj).1, ← e5], by rw [ey, ← (h.state _ hj).2.2.1, ← e6], ?_⟩
  by_cases c : (preparers P).testBit (holder P a)
  · have f : ((ranks P).filter fun v => (x (holder P a)).Prepares ∧ holder P v ≠ holder P a) = (ranks P).filter (· ≠ a) :=
      List.filter_congr fun v hv => by
        have : holder P v = holder P a ↔ v = a := ⟨holder_inj hv ha, fun e => e ▸ rfl⟩
        simp [prepares h hj, c, this]
    rw [f] at e1
    have all : ∀ v ∈ (ranks P).filter (· ≠ a), ∃ b, (ready aes (k (holder P a)) (x (holder P a))).toTarget (k (holder P a)) v = some b :=
      fun v hv => by
        obtain ⟨b, -, eb⟩ := List.mem_map.1 (e1 ▸ List.mem_map_of_mem hv)
        exact ⟨b, eb.symm⟩
    refine ⟨fun _ v hv => ?_, ?_⟩
    · by_cases ev : v = a
      · exact ev ▸ o1
      · obtain ⟨b, eb⟩ := all v (by simp [hv, ev])
        exact (target_eq h hj eb).1
    · rw [if_pos c, e3]
      congr 1
      refine (List.map_injective_iff.2 (Option.some_injective _)) ?_
      rw [← e1, List.map_map]
      exact List.map_congr_left fun v hv => by
        obtain ⟨b, eb⟩ := all v hv
        rw [eb, (target_eq h hj eb).2]; rfl
  · have f : ((ranks P).filter fun v => (x (holder P a)).Prepares ∧ holder P v ≠ holder P a) = [] :=
      List.filter_eq_nil_iff.2 fun v _ => by simp [prepares h hj, c]
    rw [f] at e1
    obtain rfl : out = [] := by simpa using e1.symm
    exact ⟨fun c' => (c c').elim, by simp [c, e3]⟩
end Sent

end Refine.SeedEngine.Batch.Proof.Verdict
