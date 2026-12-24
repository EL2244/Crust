import Gyre.Async.Proof.Keys.LuckGame
import Gyre.Async.Proof.Lemmas.LuckCols
import Gyre.Async.Quantum.Proof.Hashed.LiftInv
import Gyre.Async.Quantum.Proof.Hashed.LiftNew
import Gyre.Async.Quantum.Proof.Hashed.OpensBase
open Gyre.Async.Coupling Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Lifts
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Basic Gyre.Async.Base Gyre.Async.Game Gyre.Async.Rename Classical
variable {L : Type} [Field L] [Algebra Fq L] {S : Scene L} {σ : State ℕ (V L)} {x : Proc ℕ (V L)} {way : Way (V L)}
theorem record_mono {k n : ℕ} (h : k ≤ n) (hn : n ≤ S.l.length) : (S.at' k).2 ⊆ (S.at' n).2 := by
  induction n, h using Nat.le_induction with
  | base => exact fun _ h => h
  | succ n _ ih =>
    rw [S.at_succ (List.getElem?_eq_getElem hn)]
    exact fun _ h => List.mem_append_right _ (ih (by omega) h)
theorem mem_D {y} : y ∈ S.D ↔ y.1 ∈ (S.at' S.l.length).2 ∧ y.2 = S.h y.1 := by
  simp only [Scene.D, Link.graph, List.mem_toFinset, List.mem_map]
  exact ⟨fun ⟨_, h, e⟩ => e ▸ ⟨h, rfl⟩, fun ⟨h, e⟩ => ⟨_, h, Prod.ext rfl e.symm⟩⟩
theorem tabled : ∀ y ∈ S.D, y.2 = S.h y.1 := fun _ h => (mem_D.1 h).2
theorem go_step {y σ'} (h : S.go σ y = some σ') :
    ∃ a, named S.p S.τ S.ς σ y.1 = some a ∧ step S.dig S.c y.2 a σ = some σ' ∧ S.p.Capped σ' := by
  obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 h
  obtain ⟨a, h3, h4⟩ := Option.bind_eq_some_iff.1 h1
  exact ⟨a, h3, h4, of_decide_eq_true h2⟩
theorem grows_at {k n : ℕ} (h : k ≤ n) (hn : n ≤ S.l.length) :
    ∀ x ∈ (S.at' k).1.procs, ∃ x' ∈ (S.at' n).1.procs, x'.party = x.party ∧ ∀ y ∈ x.mem, y ∈ x'.mem := by
  induction n, h using Nat.le_induction with
  | base => exact fun x hx => ⟨x, hx, rfl, fun _ h => h⟩
  | succ n _ ih =>
    intro x hx
    obtain ⟨w, hw, e, hm⟩ := ih (by omega) x hx
    rw [S.at_succ (List.getElem?_eq_getElem hn)]
    cases hg : S.go (S.at' n).1 S.l[n] with
    | none => exact ⟨w, hw, e, hm⟩
    | some σ' =>
      obtain ⟨a, -, h1, -⟩ := go_step hg
      obtain ⟨w', h2, e', hm'⟩ := grows h1 hw
      exact ⟨w', h2, e'.trans e, fun y hy => hm' _ (hm y hy)⟩
theorem mem_used {y} : y ∈ Game.used σ ↔ ∃ run, σ.Had (.used y.1 y.2.1 run y.2.2) := by
  simp only [Game.used, List.mem_flatMap, List.mem_filterMap]
  refine ⟨fun ⟨x, hx, z, hz, e⟩ => ?_, fun ⟨run, x, hx, hz⟩ => ⟨x, hx, _, hz, rfl⟩⟩
  split at e
  · cases e
    exact ⟨_, x, hx, hz⟩
  · cases e
open Gyre.Async.Coupling.Luck (dedup_le) in
theorem capped_of {σ'} (hσ : S.p.Capped σ)
    (hn : ∀ s st run pub, (∀ k, st ≠ .pre k) → σ'.Had (.used s st run pub) → σ.Had (.used s st run pub)) : S.p.Capped σ' := by
  have key : ∀ y ∈ Game.used σ', (∀ k, y.2.1 ≠ .pre k) → y ∈ Game.used σ := fun y hy hk =>
    (mem_used.1 hy).elim fun run h => mem_used.2 ⟨run, hn _ _ _ _ hk h⟩
  refine ⟨(dedup_le fun z hz => ?_).trans hσ.1, (dedup_le fun z hz => ?_).trans hσ.2.1, (dedup_le fun z hz => ?_).trans hσ.2.2⟩
  · obtain ⟨⟨s, st, pub⟩, hy, e⟩ := List.mem_filterMap.1 hz
    exact List.mem_filterMap.2 ⟨_, key _ hy (by rintro k rfl; cases e), e⟩
  · obtain ⟨⟨s, st, pub⟩, hy, e⟩ := List.mem_filterMap.1 hz
    exact List.mem_filterMap.2 ⟨_, key _ hy (by rintro k rfl; cases e), e⟩
  · obtain ⟨⟨s, st, pub⟩, hy, e⟩ := List.mem_flatMap.1 hz
    exact List.mem_flatMap.2 ⟨_, key _ hy (by rintro k rfl; cases e), e⟩
theorem reads_loc {a pid b} (h : named S.p S.τ S.ς σ a = some (.loc pid b)) (hx : σ.running pid = some x) :
    reads S.p S.u S.H S.h S.τ S.ς S.π (.act a way) σ = actPts S.p S.h S.c x way b := by
  simp only [reads, h, hx, Option.elim_some, Scene.c]
theorem small {s : Sd L} (h : S.c.committeeOk s.committee = true) : s.n ≤ 128 := (Digests.moves_of_ok (p := S.p) rfl h).1
theorem lg_le {s : Sd L} (h : s.n ≤ 128) : Plan.lg s.m ≤ 7 := by
  have : s.m ≤ 128 := (List.length_filter_le _ _).trans (Dealing.positions_length.le.trans h)
  unfold Plan.lg
  split
  · omega
  · exact Nat.succ_le_of_lt ((Nat.log2_lt (by omega)).2 (by omega))
variable (U : Pull S.c σ) (hx : x ∈ σ.procs)
include U hx
theorem summed_joined {b z} (h : z ∈ summed S.c x b) : ∃ j sh, .joined z.1 j sh ∈ x.mem := by
  replace h := List.mem_append.1 h
  rcases h with h | h
  swap
  · split at h
    · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 h)
      exact ⟨_, _, (live_some hy).2⟩
    · cases h
  obtain ⟨⟨s, i, H, l, lf⟩, h', rfl⟩ := List.mem_map.1 h
  clear h
  rcases List.mem_append.1 h' with h | h <;> clear h'
  swap
  · obtain ⟨_, _, k⟩ := stubs_got h
    exact (U.sender x hx _ _ _ k).2
  unfold tested at h
  split at h
  · simp only [Option.mem_toList, Option.bind_eq_some_iff] at h
    obtain ⟨H, hH, pay, -, h⟩ := h
    split at h
    · obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 h
      cases e
      exact U.first x hx _ _ _ (Dealing.firstHd_mem hH).1
    · cases h
  · rename_i s' b' i' hs
    cases e1 : S.c.live x s' <;> cases e2 : countedHere .none x s' b' i' <;>
      simp only [e1, e2, Option.bind_none, Option.bind_some, Option.map_none, Option.map_some, Option.getD_none, Option.getD_some,
        List.not_mem_nil, List.mem_map, Prod.mk.injEq] at h
    obtain ⟨_, -, rfl, -⟩ := h
    exact ⟨_, _, (live_some e1).2⟩
  · rename_i s' b' i' l' hs
    cases e2 : countedHere .none x s' b' i' <;> simp only [e2, Option.map_none, Option.map_some, Option.getD_none,
      Option.getD_some, List.not_mem_nil, List.mem_filterMap, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, pay, hp, h⟩ := h
    split at h <;> cases h
    exact (U.sender x hx _ _ _ (help_name hp)).2
  · cases h
theorem summed_ok {b z} (h : z ∈ summed S.c x b) : S.c.committeeOk z.1.committee = true :=
  let ⟨_, _, k⟩ := summed_joined U hx h
  (U.position x hx _ _ _ k).2.2.1
theorem cols_lt (hS : S.Ok) {s j sh} (h : .joined s j sh ∈ x.mem) (prev) : (S.c.cols s prev).length < 2 ^ 30 := by
  have ro := (U.position x hx _ _ _ h).2.2.1
  have r : Coupling.Luck.Ranges S.p s := Luck.ranges_of ro (U.sized x hx _ _ _ h).1 (U.sized x hx _ _ _ h).2
    (degree_le _).2 hS.ok.2.1
  have h1 : S.c.circ.rows s prev ≤ 2 ^ 28 := r.rows_le S.u S.H prev
  have h2 : S.c.nmask s prev ≤ 34 := Luck.masks_le s prev
  have h3 := Nat.div_le_self (S.c.circ.rows s prev + S.c.nmask s prev + s.f) (s.f + 1)
  have h4 := Nat.div_le_self ((if prev = [] then 2 * s.chunks else 0) + s.f) (s.f + 1)
  have h5 : (if prev = [] then 2 * s.chunks else 0) ≤ 6 := by have := Luck.chunks_le s; split_ifs <;> omega
  have h6 := r.m
  have h7 := r.f
  have h8 := r.t
  rw [Luck.cols_count]
  omega
omit U hx
theorem leads_len {D : Digs ℕ (V L)} {s i H l z} (h : leads D way s i H l z = true) : (way.leaf l z.h).length = Plan.lg s.m + 1 := by
  simp only [leads, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2.1
theorem way_leaf {b s i H l lf} (hz : (s, i, H, l, lf) ∈ tested S.c x b) (hv : valid S.dig S.c way s i H l lf.h lf = true)
    (hs : s.n ≤ 128) : ∀ y ∈ leafPts S.p S.h lf ++ pathPts S.h (S.h (stubIn (stub S.dig lf))).1 (s.members.idxOf lf.h)
      (way.leaf l lf.h), y ∈ wayPts S.p S.h S.c x way b := fun y hy => by
  have n := (Turn.valid_names hv).2
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, hz, ?_⟩))
  refine List.mem_ite_nil_right.2 ⟨⟨n.1, n.2.1, n.2.2.1, n.2.2.2.1⟩, ?_⟩
  rwa [List.take_of_length_le (show (way.leaf l lf.h).length ≤ 8 from
    (leads_len (Turn.valid_spec hv).2.1).le.trans (Nat.succ_le_succ (lg_le hs)))]
theorem way_stub {b s i H l z} (hz : (s, i, H, l, z) ∈ stubs x b) (hv : leads S.dig way s i H l z = true) (hs : s.n ≤ 128) :
    ∀ y ∈ stubIn z :: pathPts S.h (S.h (stubIn z)).1 (s.members.idxOf z.h) (way.leaf l z.h),
      y ∈ wayPts S.p S.h S.c x way b := fun y hy => by
  have n := (Turn.leads_spec hv).2
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hz, ?_⟩))
  refine List.mem_ite_nil_right.2 ⟨⟨n.1, n.2.1, n.2.2.1, n.2.2.2.1⟩, ?_⟩
  rwa [List.take_of_length_le ((leads_len hv).le.trans (Nat.succ_le_succ (lg_le hs)))]
theorem way_total {b s i H l} (hz : (s, i, H, l) ∈ summed S.c x b) (hv : (way.path l).length ≤ 7) :
    let w := In.list (totLeaf s H.b i l (way.total l))
    ∀ y ∈ w :: pathPts S.h (S.h w).1 (s.members.idxOf l) (way.path l), y ∈ wayPts S.p S.h S.c x way b := fun y hy => by
  refine List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hz, ?_⟩)
  dsimp only
  rwa [List.take_of_length_le hv]
theorem tested_counted {s n i hs w} (h : w ∈ tested S.c x (.deal (.rebuild s n i hs))) : w.1 = s ∧ w.2.1 = i ∧
    countedHere .none x s n i = some w.2.2.1 ∧ ∀ w' ∈ tested S.c x (.deal (.rebuild s n i hs)), w'.2.2.2.1 = w.2.2.2.1 := by
  cases e1 : S.c.live x s <;> cases e2 : countedHere .none x s n i <;>
    simp only [tested, e1, e2, Option.bind_none, Option.bind_some, Option.map_none, Option.map_some, Option.getD_none,
      Option.getD_some, List.not_mem_nil, List.mem_map] at h ⊢
  obtain ⟨_, -, rfl⟩ := h
  exact ⟨rfl, rfl, rfl, fun _ ⟨_, _, e⟩ => e ▸ rfl⟩
theorem stubs_names {s n i l w} (h : w ∈ stubs x (.deal (.confirm s n i l))) : w.1 = s := by
  cases e2 : countedHere .none x s n i with
  | none => simp [stubs, e2] at h
  | some H =>
  cases e3 : complaintOf .none x s n i H l with
  | none => simp [stubs, e2, e3] at h
  | some zs =>
  simp only [stubs, e2, e3, Option.bind_some, Option.map_some, Option.getD_some, List.mem_map] at h
  obtain ⟨_, -, rfl⟩ := h
  rfl
theorem keyed_cases {b s i H l h k} (hz : (s, i, H, l, h, k) ∈ keyed S.c x b) :
    (∃ lf, (s, i, H, l, lf) ∈ tested S.c x b ∧ lf.h = h ∧ ((∃ m, countedHere .none x s m i = some H ∧
      let lvs := (tested S.c x b).map (·.2.2.2.2)
      (∀ lf ∈ lvs, (s, i, H, l, lf) ∈ tested S.c x b) ∧ placesOk .none s lvs ∧ k = (S.c.keyFrom s lvs).headD 0) ∨
      ∃ m, .got s l (.help i m k lf) ∈ x.mem)) ∨ ∃ z, (s, i, H, l, z) ∈ stubs x b ∧ z.h = h := by
  unfold keyed at hz
  split at hz
  · rename_i s' m i' hs
    simp only [stubs, List.append_nil, Option.mem_toList, Option.map_eq_some_iff, Option.filter_eq_some_iff,
      Prod.mk.injEq] at hz
    obtain ⟨⟨a1, a2, a3, a4, a5⟩, ⟨h1, h2⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hz
    have h0 := List.mem_of_mem_head? h1
    obtain ⟨rfl, rfl, h3, h4⟩ := tested_counted h0
    refine .inl ⟨a5, h0, rfl, .inl ⟨m, h3, fun lf hl => ?_, h2, rfl⟩⟩
    obtain ⟨⟨b1, b2, b3, b4, b5⟩, h5, rfl⟩ := List.mem_map.1 hl
    obtain ⟨rfl, rfl, h6, -⟩ := tested_counted h5
    obtain rfl := Option.some.inj (h6.symm.trans h3)
    obtain rfl : b4 = _ := h4 _ h5
    exact h5
  · simp only [tested, List.nil_append, Option.mem_toList, Option.map_eq_some_iff, Option.filter_eq_some_iff,
      Prod.mk.injEq] at hz
    obtain ⟨⟨a1, a2, a3, a4, a5⟩, ⟨h1, -⟩, rfl, rfl, rfl, rfl, rfl, -⟩ := hz
    have h0 := List.mem_of_mem_head? h1
    obtain rfl := stubs_names h0
    exact .inr ⟨a5, h0, rfl⟩
  · rename_i s' m i' l' hs
    cases e : countedHere .none x s' m i' <;> simp only [e, Option.map_none, Option.map_some, Option.getD_none,
      Option.getD_some, List.not_mem_nil, List.mem_filterMap, Option.bind_eq_some_iff] at hz
    obtain ⟨j, hj, pay, hp, hz⟩ := hz
    split at hz <;> cases hz
    refine .inl ⟨_, ?_, rfl, .inr ⟨_, help_name hp⟩⟩
    simp only [tested, e, Option.map_some, Option.getD_some]
    exact List.mem_filterMap.2 ⟨_, hj, by rw [hp]; rfl⟩
  · cases hz
theorem trees_cases {b s n i l r} (h : (s, n, i, l, r) ∈ trees S.c x b) :
    (∃ m ks N y prev, b = .deal (.deal s m ks N) ∧ S.c.live x s = some y ∧ (S.c.actDeal .none x s m ks N).isSome ∧
      S.c.prevFor .none x s m = some prev ∧ n = prev.length + 1 ∧ i = y.1 ∧ l ∈ s.members ∧ l ≠ i ∧
        r = S.c.mkRoot s i prev N l (Ctx.keyOf ks l) (S.c.mkItem s i prev N ks y.2 l)) ∨
    ∃ H y H' key item, b = .deal (.good s i H) ∧ S.c.live x s = some y ∧ l = y.1 ∧
      x.frame s i (1, none, H.b, 0) = some (.deal H' key item) ∧ n = H.prev.length + 1 ∧
        r = S.c.mkRoot s i H.prev H.N l key item := by
  unfold trees at h
  split at h
  · rename_i s' m ks N
    cases e1 : (S.c.live x s').filter fun _ => (S.c.actDeal .none x s' m ks N).isSome <;> cases e2 : S.c.prevFor .none x s' m <;>
      simp only [e1, e2, Option.bind_none, Option.bind_some, Option.map_none, Option.map_some, Option.getD_none, Option.getD_some,
        List.not_mem_nil, List.mem_map, Prod.mk.injEq, List.mem_filter, decide_eq_true_eq] at h
    obtain ⟨_, h1, rfl, rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨h2, h3⟩ := Option.filter_eq_some_iff.1 e1
    exact .inl ⟨m, ks, N, _, _, rfl, h2, h3, e2, rfl, rfl, h1.1, h1.2, rfl⟩
  · simp only [Option.mem_toList, Option.bind_eq_some_iff] at h
    obtain ⟨y, hy, pay, hp, h⟩ := h
    split at h <;> cases h
    exact .inr ⟨_, y, _, _, _, rfl, hy, rfl, hp, rfl, rfl⟩
  · cases h
theorem vecs_cases {b s st j k e} (h : (s, st, j, k, e) ∈ vecs S.c x b) :
    (∃ salts y pub, b = .arith (.mulSend s st salts) ∧ S.c.live x s = some y ∧ (S.c.actMulSend .none x s st salts).isSome ∧
      S.c.gate .none x s st 2 = some pub ∧ j = y.1 ∧ k ∈ s.positions ∧ e = (vecFor (S.c.colsOn .none s pub st j (S.c.myPt x s))
        (S.c.masksOn .none s pub st j (S.c.myPt x s)) k, salts.getD (k - 1) 0)) ∨
    ∃ y, S.c.live x s = some y ∧ k = y.1 ∧ .got s j (.mulVec st e.1 e.2) ∈ x.mem := by
  unfold vecs at h
  split at h
  · rename_i s' st' salts
    cases e1 : (S.c.live x s').filter fun _ => (S.c.actMulSend .none x s' st' salts).isSome <;> cases e2 : S.c.gate .none x s' st' 2 <;>
      simp only [e1, e2, Option.bind_none, Option.bind_some, Option.map_none, Option.map_some, Option.getD_none, Option.getD_some,
        List.not_mem_nil, List.mem_map, Prod.mk.injEq] at h
    obtain ⟨_, h1, rfl, rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨h2, h3⟩ := Option.filter_eq_some_iff.1 e1
    exact .inl ⟨salts, _, _, rfl, h2, h3, e2, rfl, h1, rfl⟩
  · rename_i s' st' js m
    cases e1 : S.c.live x s' <;> simp only [e1, Option.map_none, Option.map_some, Option.getD_none, Option.getD_some,
      List.not_mem_nil, List.mem_filterMap, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, pay, hp, h⟩ := h
    split at h <;> cases h
    obtain ⟨h1, h2⟩ := Opening.frame_mem hp
    simp only [Pay.name, Prod.mk.injEq, true_and, Option.some.injEq, and_true] at h2
    subst h2
    exact .inr ⟨_, e1, rfl, h1⟩
  · cases h
end Gyre.Async.Hashed.Lifts
