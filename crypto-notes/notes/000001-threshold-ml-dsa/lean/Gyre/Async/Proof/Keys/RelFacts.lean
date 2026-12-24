import Gyre.Async.Proof.Keys.TrueKey
import Gyre.Async.Proof.Signing.RelMove
import Gyre.Async.Proof.Signing.RelTell
import Gyre.Async.Proof.Signing.Stage
open Gyre.Async.Game Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Coupling.Tell
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {E : Env L} {ω ω' : Ω I}
variable {σ σ' σf : State ℕ (V L)} {ms msf : List (Sd L × ℕ × ℕ)} {Δ : Shift L}

theorem noLuckOn (h : OnRun E ω ω' σ σf msf Δ) : (E.c ω).NoLuck σ := h.below.noLuck h.luck
theorem goodOn (h : OnRun E ω ω' σ σf msf Δ) : (E.c ω).Good := (Env.good h.fit).1
theorem presOn (h : OnRun E ω ω' σ σf msf Δ) {s st run pub} (hu : σ.Had (.used s st run pub))
    (hs : (∃ r, st = .w r) ∨ st = .coms ∨ st = .rho) : run = 1 ∧ (E.c ω).Prescribed .none σ s st pub := by
  rcases Top.usedPrescribed _ (goodOn h) σ h.now.reach (noLuckOn h) s st run pub hu with k | k
  · exact k
  · rcases hs with ⟨r, rfl⟩ | rfl | rfl <;> exact nomatch k.2.1.2
theorem held_joined {c : Ctx Fq (V L) ℕ} (hr : c.Reachable .none σ) {s st pub} (hp : c.Prescribed .none σ s st pub) :
    σ.Joined s := by
  obtain ⟨x, hx, hm⟩ := prescribed_held hp
  obtain ⟨-, s', k, e, j, sh, hj⟩ := Basic.held_ok _ hr hx hm
  cases e
  exact ⟨j, sh, x, hx, hj⟩
theorem one_pub {c : Ctx Fq (V L) ℕ} {s pub pub'} (hT : ¬ σ.TwoReads s) (hu : σ.Had (.used s .coms 1 pub))
    (hu' : σ.Had (.used s .coms 1 pub')) (hp : c.Prescribed .none σ s .coms pub) (hp' : c.Prescribed .none σ s .coms pub') :
    pub = pub' := by
  obtain ⟨D, eD⟩ := List.length_eq_one_iff.1 hp.1
  obtain ⟨D', eD'⟩ := List.length_eq_one_iff.1 hp'.1
  have no := fun k => hT (.inl ⟨_, _, _, _, _, _, hu, hu', k⟩)
  obtain rfl : D = D' := by
    by_contra e
    exact no (.inl ⟨0, D, D', by rw [eD]; rfl, by rw [eD']; rfl, e⟩)
  have m1 : pub.msgs = [] := by simpa [Step.needs] using hp.2.1.2.1
  have m2 : pub'.msgs = [] := by simpa [Step.needs] using hp'.2.1.2.1
  obtain ⟨a, ea, -⟩ : ∃ acks, pub.acks = some acks ∧ σ.Had (.held (.fix s acks)) := by simpa [Step.needs] using hp.2.1.2.2
  obtain ⟨a', ea', -⟩ : ∃ acks, pub'.acks = some acks ∧ σ.Had (.held (.fix s acks)) := by simpa [Step.needs] using hp'.2.1.2.2
  obtain rfl : a = a' := by
    by_contra e
    exact no (.inr (.inr (.inr (.inl ⟨a, ea, a', ea', e⟩))))
  have keys : ∀ {q : Pub ℕ (V L)}, q.deals = [D] → c.Prescribed .none σ s .coms q →
      q.vals.map (·.1) = c.circ.reads s (c.shape .none s 1 D) .coms := fun {q} e k => by
    have := k.2.2.1
    simp only [Ctx.needsOn, Ctx.needs, Ctx.needList, Step.attemptNo, Pub.deal, e, List.headD_cons] at this
    split at this
    · obtain ⟨j, -, e⟩ := Option.map_eq_some_iff.1 this
      exact (Prod.mk.inj e).2.symm
    · cases this
  have hv : pub.vals = pub'.vals := by
    have e := (keys eD hp).trans (keys eD' hp').symm
    refine List.ext_getElem (by simpa using congrArg List.length e) fun n h1 h2 => ?_
    have e1 : pub.vals[n].1 = pub'.vals[n].1 := by
      have := congrArg (·[n]?) e
      simpa [h1, h2] using this
    refine Prod.ext e1 ?_
    by_contra ne
    exact no (.inr (.inr (.inr (.inr ⟨_, _, _, List.getElem_mem h1, e1 ▸ List.getElem_mem h2, ne⟩))))
  cases pub; cases pub'
  simp_all
theorem onePubOn (h : OnRun E ω ω' σ σf msf Δ) {s run run' pub pub'} (hu : σ.Had (.used s .coms run pub))
    (hu' : σ.Had (.used s .coms run' pub')) : pub = pub' := by
  obtain ⟨rfl, k⟩ := presOn h hu (.inr (.inl rfl))
  obtain ⟨rfl, k'⟩ := presOn h hu' (.inr (.inl rfl))
  exact Tell.one_pub (Top.pointsTrue _ (goodOn h) σ h.now.reach (noLuckOn h) s).2 hu hu' k k'

def usedOf : Fact ℕ (V L) → Option (Sd L × Step × Pub ℕ (V L)) := fun | .used s st _ pub => some (s, st, pub) | _ => none
theorem used_eq (σ : State ℕ (V L)) : used σ = σ.procs.flatMap (·.mem.filterMap usedOf) := rfl
theorem usedOf_some {y : Fact ℕ (V L)} {z} (h : usedOf y = some z) : ∃ run, y = .used z.1 z.2.1 run z.2.2 := by
  cases y <;> cases h
  exact ⟨_, rfl⟩
theorem mem_used {s st pub} : (s, st, pub) ∈ used σ ↔ ∃ run, σ.Had (.used s st run pub) := by
  rw [used_eq, List.mem_flatMap]
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 h
    obtain ⟨run, rfl⟩ := usedOf_some e
    exact ⟨run, x, hx, hy⟩
  · rintro ⟨run, x, hx, hy⟩
    exact ⟨x, hx, List.mem_filterMap.2 ⟨_, hy, rfl⟩⟩
def pairsOf (p : Game.Setup L) : Sd L × Step × Pub ℕ (V L) → List (Sd L × ℕ × ℕ) :=
  fun | (s, .coms, pub) => (p.kept s pub).map (s, ·) | _ => []
theorem pairs_eq (σ : State ℕ (V L)) : pairs E σ = ((used σ).flatMap (pairsOf E.p)).dedup := rfl
theorem mem_pairsOf {p : Game.Setup L} {y} {s z} (h : (s, z) ∈ pairsOf p y) : ∃ pub, y = (s, .coms, pub) ∧ z ∈ p.kept s pub := by
  obtain ⟨s', st, pub⟩ := y
  cases st <;> simp only [pairsOf, List.not_mem_nil, List.mem_map, Prod.mk.injEq] at h
  obtain ⟨z', hz, rfl, rfl⟩ := h
  exact ⟨pub, rfl, hz⟩
theorem mem_pairs {s z} : (s, z) ∈ pairs E σ ↔ ∃ run pub, σ.Had (.used s .coms run pub) ∧ z ∈ E.p.kept s pub := by
  rw [pairs_eq, List.mem_dedup, List.mem_flatMap]
  constructor
  · rintro ⟨y, hy, h⟩
    obtain ⟨pub, rfl, hz⟩ := mem_pairsOf h
    obtain ⟨run, k⟩ := mem_used.1 hy
    exact ⟨run, pub, k, hz⟩
  · rintro ⟨run, pub, k, hz⟩
    exact ⟨_, mem_used.2 ⟨run, k⟩, List.mem_map_of_mem hz⟩
theorem kept_nodup (p : Game.Setup L) (s : Sd L) (pub) : (p.kept s pub).Nodup :=
  ((List.nodup_range' ..).filter _).product List.nodup_range
theorem cap_tried {p : Game.Setup L} (h : p.Capped σ) : (tried σ).length ≤ p.N := by
  refine le_trans (List.subperm_of_subset (tried_nodup σ) fun ⟨s, r⟩ k => ?_).length_le h.1
  obtain ⟨run, pub, k⟩ := mem_tried.1 k
  exact List.mem_dedup.2 (List.mem_filterMap.2 ⟨_, mem_used.2 ⟨run, k⟩, rfl⟩)
theorem origin_out {s : Sd L} {o} (h : s.out = some o) : Game.origin s = Game.origin o.sid := by
  obtain ⟨hd, src⟩ := s
  cases src with
  | nil => cases h
  | cons x rest =>
    cases h
    cases rest with
    | nil => rfl
    | cons y rest => simp [Game.origin, Sid.origin, List.getLast?_cons]
theorem cap_keys (h : OnRun E ω ω' σ σf msf Δ) {ks : List ℕ} (hn : ks.Nodup)
    (hk : ∀ κ ∈ ks, ∃ s pub, σ.Had (.used s .rho 1 pub) ∧ Game.origin s = κ) : ks.length ≤ E.p.NG := by
  refine le_trans ?_ h.now.cap.2.1
  rw [← List.length_map (fun o : Out ℕ (V L) => Game.origin o.sid)]
  refine (List.subperm_of_subset hn fun κ k₀ => ?_).length_le
  obtain ⟨s, pub, k, rfl⟩ := hk κ k₀
  have hs := (presOn h k (.inr (.inr rfl))).2.2.2.2.2.1
  have : s.fromBlank = true := by
    generalize E.c ω = c at hs
    rw [Ctx.hasStep_none, decide_eq_true_eq, Ctx.steps] at hs
    rcases hs with hs | hs
    · rcases List.mem_append.1 hs with hs | hs
      · simp at hs
      · split at hs
        · simp at hs
        · split at hs
          · assumption
          · simp at hs
        · simp at hs
    · exact nomatch hs.1
  simp only [Sid.fromBlank, Bool.and_eq_true, Option.any_eq_true] at this
  obtain ⟨-, o, ho, -⟩ := this
  exact List.mem_map.2 ⟨o, List.mem_dedup.2 (List.mem_filterMap.2 ⟨_, mem_used.2 ⟨1, k⟩, ho⟩), (origin_out ho).symm⟩

theorem filter_set {α β : Type} (f : α → List β) (q : β → Bool) (a : α) : ∀ (l : List α) (i : ℕ), i < l.length →
    (∀ y ∈ l, (f y).filter q = []) → ((l.set i a).flatMap f).filter q = (f a).filter q
  | y :: l, 0, _, h => by
    rw [List.set_cons_zero, List.flatMap_cons, List.filter_append, List.filter_flatMap,
      List.flatMap_eq_nil_iff.2 fun z hz => h z (List.mem_cons_of_mem _ hz), List.append_nil]
  | y :: l, i + 1, hi, h => by
    rw [List.set_cons_succ, List.flatMap_cons, List.filter_append, h y List.mem_cons_self,
      filter_set f q a l i (by simpa using hi) fun z hz => h z (List.mem_cons_of_mem _ hz), List.nil_append]
theorem filter_dedup {β : Type} [DecidableEq β] (q : β → Bool) : ∀ l : List β, l.dedup.filter q = (l.filter q).dedup
  | [] => rfl
  | y :: l => by
    by_cases hy : y ∈ l
    · rw [List.dedup_cons_of_mem hy, filter_dedup q l, List.filter_cons]
      split
      · rename_i k
        rw [List.dedup_cons_of_mem (List.mem_filter.2 ⟨hy, k⟩)]
      · rfl
    · rw [List.dedup_cons_of_notMem hy, List.filter_cons, List.filter_cons, filter_dedup q l]
      split
      · rw [List.dedup_cons_of_notMem fun k => hy (List.mem_filter.1 k).1]
      · rfl
theorem pairs_new {pid x s pub tl} {z : Res ℕ (V L)} (hm : ∀ y, y ∈ ms ↔ y ∈ pairs E σ) (hx : σ.running pid = some x)
    (e : z.facts = .used s .coms 1 pub :: tl) (ht : ∀ s' st' run pub', .used s' st' run pub' ∉ tl)
    (hn : ∀ y ∈ E.p.kept s pub, (s, y) ∉ ms) :
    (pairs E (σ.add pid x z)).filter (· ∉ ms) = (E.p.kept s pub).map (s, ·) := by
  have old : ∀ y ∈ σ.procs, ((y.mem.filterMap usedOf).flatMap (pairsOf E.p)).filter (· ∉ ms) = [] := fun y hy =>
    List.filter_eq_nil_iff.2 fun w hw => by
      obtain ⟨v, hv, hw⟩ := List.mem_flatMap.1 hw
      have : w ∈ pairs E σ := List.mem_dedup.2 (List.mem_flatMap.2 ⟨v, List.mem_flatMap.2 ⟨y, hy, hv⟩, hw⟩)
      simpa using (hm w).2 this
  have hp := (Basic.running_some.1 hx).1
  have nil : tl.filterMap usedOf = [] := List.filterMap_eq_nil_iff.2 fun y hy => by
    cases k : usedOf y with
    | none => rfl
    | some v =>
      obtain ⟨run, rfl⟩ := usedOf_some k
      exact (ht _ _ _ _ hy).elim
  rw [pairs_eq, filter_dedup, used_eq, List.flatMap_assoc]
  simp only [State.add]
  rw [filter_set _ _ _ _ _ (List.getElem?_eq_some_iff.1 hp).1 old]
  simp only [e, List.filterMap_append, List.filterMap_cons, usedOf, nil, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.filter_append]
  rw [show (List.filter (fun y => decide (y ∉ ms)) (List.flatMap (pairsOf E.p) (List.filterMap usedOf x.mem))) = [] from
    old x (List.mem_of_getElem? hp), List.append_nil, List.filter_eq_self.2, List.Nodup.dedup]
  · rfl
  · exact (kept_nodup _ _ _).map fun _ _ k => (Prod.mk.inj k).2
  · intro y hy
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hy
    simpa using hn w hw

theorem same_chunk {c c' : Ctx Fq (V L) ℕ} (h : Both.Same₃ c c') : (∀ s pub, c'.shapeOn .none s pub = c.shapeOn .none s pub) ∧
    (∀ s η vals y k, c'.newVal s η vals y k = c.newVal s η vals y k) ∧
    ∀ s η vals y k j, (c'.newChunk s η vals y k j).1 = (c.newChunk s η vals y k j).1 := by
  rw [h]
  exact ⟨fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
end Gyre.Async.Coupling.Tell
