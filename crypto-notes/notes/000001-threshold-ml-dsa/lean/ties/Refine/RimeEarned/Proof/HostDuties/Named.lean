import Refine.RimeEarned.Proof.HostBound.Counts
import Refine.RimeEarned.Statement.HostDuties
/-! # A ration serves the key of its grant -/
noncomputable section
namespace Refine.RimeEarned.Dutiful
open Classical Rust RimeCapped Host Rations
open Fips204 (Bytes)
variable {φ : Fns} {h : Host} {account gid b tr : Bytes} {a : ℕ}
theorem has_at (e : h.caller account = some a) (k : (h.callers[a]!.ration tr).isSome) : h.Has account tr := by
  obtain ⟨ha, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.1 e
  rw [getElem!_pos h.callers a ha] at k
  exact ⟨_, List.getElem_mem ha, of_decide_eq_true hp, k⟩
/-- A change at one place that keeps the account, and opens no ration but perhaps that under t. -/
theorem has_modify {h' : Host} {g : Caller → Caller} {t} (e : h'.callers = h.callers.modify a g) (hg : ∀ c, (g c).account = c.account ∧
    ∀ u ≠ t, (g c).ration u = c.ration u) (k : h'.Has account tr) :
    h.Has account tr ∨ tr = t ∧ ∃ ha : a < h.callers.length, h.callers[a].account = account := by
  obtain ⟨c, m, ec, k⟩ := k
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (e ▸ m)
  rw [List.getElem_modify] at ec k
  rw [List.length_modify] at hi
  split at k
  · next c =>
    subst c
    rw [if_pos rfl, (hg _).1] at ec
    by_cases c : tr = t
    · exact .inr ⟨c, hi, ec⟩
    · exact .inl ⟨_, List.getElem_mem hi, ec, (hg _).2 tr c ▸ k⟩
  · next c => exact .inl ⟨_, List.getElem_mem hi, by rwa [if_neg c] at ec, k⟩
theorem files_only {h' : Host} {g : Caller → Caller} (e : h'.callers = h.callers.modify a g)
    (hg : ∀ c, (g c).account = c.account ∧ (g c).ration = c.ration) (k : h'.Has account tr) : h.Has account tr :=
  (has_modify (t := 0 :: tr) e (fun c => ⟨(hg c).1, fun _ _ => by rw [(hg c).2]⟩) k).elim id fun k => absurd (congrArg List.length k.1) (by simp)
theorem put_keeps (t) (n : Caller → ℕ) (c : Caller) : (c.put t (n c)).account = c.account ∧ ∀ u ≠ t, (c.put t (n c)).ration u = c.ration u :=
  ⟨rfl, fun _ e => if_neg e⟩
theorem some_of {o : Option ℕ} {K : ℕ} (c : ¬ ∀ n ∈ o, n < K) : o.isSome := by
  cases o
  · exact (c nofun).elim
  · rfl
/-- A request begins a session only on a ration, and opens none. -/
theorem request_named (fresh now) : let h' := (h.request φ account fresh now b).2
    (∀ gid, h.begun h' gid ≠ 0 → ∃ x ∈ h.proc.key gid, h.Has account x.a.g.key) ∧ ∀ c tr, h'.Has c tr → h.Has c tr := by
  have no : (∀ gid, h.begun h gid ≠ 0 → ∃ x ∈ h.proc.key gid, h.Has account x.a.g.key) ∧ ∀ c tr, h.Has c tr → h.Has c tr :=
    ⟨fun _ k => (k (begun_short le_rfl)).elim, fun _ _ => id⟩
  unfold Host.request
  split
  · exact no
  · exact no
  next a step cm ha _ =>
  split
  · exact no
  split
  · exact no
  split
  · unfold Host.commit
    split
    · exact no
    next x hx =>
    split
    · exact no
    next c =>
    have s := some_of fun l => c (.inr (.inl l))
    have keep {h' : Host} (e : h'.callers = h.callers.modify a fun c => c.put x.a.g.key ((c.ration x.a.g.key).getD 0 - x.a.g.ρ.K)) (c tr)
        (k : h'.Has c tr) : h.Has c tr := (has_modify e (put_keeps _ _) k).elim id fun ⟨e, ha, ec⟩ =>
      ⟨_, List.getElem_mem ha, ec, by rwa [e, ← getElem!_pos h.callers a ha]⟩
    dsimp only
    rcases (RimeEarned.commit φ h.proc account fresh b).1 with r | ⟨d, z⟩
    · exact ⟨fun _ k => (k (begun_short le_rfl)).elim, keep rfl⟩
    · refine ⟨fun gid k => ?_, keep rfl⟩
      obtain rfl : cm = gid := by_contra fun e => k ((begun_one rfl).trans (if_neg e))
      exact ⟨x, hx, has_at ha s⟩
  cases List.findIdx? _ h.slots with
  | none => exact no
  | some i =>
    rw [Option.elim_some]
    unfold Host.advance
    dsimp only
    split
    iterate 3 exact ⟨fun _ k => (k (begun_short (by simp))).elim, fun _ _ => id⟩
    split
    · exact ⟨fun _ k => (k (begun_short (Nat.zero_le _))).elim, fun _ _ ⟨_, m, _⟩ => nomatch m⟩
    · exact ⟨fun _ k => (k (begun_short (by simp))).elim, fun _ _ => id⟩
theorem named : Named := by
  refine ⟨fun φ h account gid b fd e => ?_, fun φ h account fresh now b => (request_named fresh now).1, fun φ rowOf w w' account tr c k => ?_⟩
  · unfold Host.install at e
    generalize e' : (_ >>= _ : Except Why (Bytes × Host)) = r at e
    rcases r with _ | r
    · cases e
    obtain ⟨a, ha, e'⟩ := bind_ok e'
    obtain ⟨x, hx, e'⟩ := bind_ok e'
    obtain ⟨_, hn, -⟩ := bind_ok e'
    refine ⟨x, must_ok hx, has_at (must_ok ha) (by_contra fun c => ?_)⟩
    rw [need, if_neg c] at hn; cases hn
  cases c with
  | takeUp a date => exact .inl (by unfold Host.takeUp at k; split at k <;> exact k)
  | «admit» c =>
    refine .inl ?_
    unfold Host.admit need at k
    split at k
    · exact k
    split at k; swap
    · exact k
    obtain ⟨u, m, e, k⟩ := k
    rcases List.mem_append.1 m with m | m
    · exact ⟨u, m, e, k⟩
    · rw [List.mem_singleton.1 m] at k; cases k
  | grant c gid n =>
    dsimp only at k ⊢
    cases ha : w.host.caller c with
    | none => unfold Host.grant at k; rw [ha] at k; exact .inl k
    | some a =>
      cases hx : w.host.proc.key gid with
      | none => unfold Host.grant at k; rw [ha, hx] at k; exact .inl k
      | some x =>
        have e : (w.host.grant c gid n).2.callers = w.host.callers.modify a (·.put x.a.g.key n) := by unfold Host.grant; rw [ha, hx]; rfl
        refine (has_modify e (put_keeps _ fun _ => n) k).imp_right fun ⟨e, hi, ec⟩ => ⟨gid, n, x, hx, e.symm, ?_⟩
        obtain ⟨_, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.1 ha
        rw [← ec, of_decide_eq_true hp]
  | install c gid b =>
    refine .inl ?_
    unfold Host.install at k
    generalize e : (_ >>= _ : Except Why (Bytes × Host)) = r at k
    rcases r with _ | ⟨_, h⟩
    · exact k
    iterate 4 obtain ⟨_, -, e⟩ := bind_ok e
    dsimp only at e
    split at e
    · cases e; exact k
    obtain ⟨_, -, e⟩ := bind_ok e
    cases e
    exact files_only rfl (by exact fun _ => ⟨rfl, rfl⟩) k
  | approveSet gid set => exact .inl (by unfold Host.approveSet at k; split at k <;> exact k)
  | approveMessage | withdrawMessage | withdrawSet | expire | sweep => exact .inl k
  | request c fresh now b h' e => subst e; exact .inl ((request_named fresh now).2 _ _ k)
end Refine.RimeEarned.Dutiful
