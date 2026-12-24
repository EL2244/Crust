import Frm.LssRun
namespace Frm.Lss
open Classical Lean.Grind
variable {Pt R K Pb L X O : Type} [CommRing K] [Mod K X] [Mod K O] {S : Par Pt R K} {B : BoxPar Pt X O}

section core
variable {x0 : X} {sh : Pt → Cache Pb (R → X)} {c : Cache Pb X} {v sv : Vis X} (h : Core S x0 sh c v sv) {i : Pt} {r : Req Pt L X O}
  (hr : Lin K r.G r.fn) (hg : ∀ g ∈ r.G, (sh i g).isSome)
include h hr hg
theorem Core.row {k : R} (hk : k ∈ S.rows i) : r.fn (fun g => (sh i).val (fun _ => 0) g k) =
    r.fn fun g => S.row (S.com i) 0 (v.at K (g, S.com i)) k + Mod.smul (S.ell (S.com i) k) (c.val x0 g) :=
  hr.reads _ _ fun g x => by
    obtain ⟨h1, -, h3⟩ := h.held i g (hg g x)
    cases hy : c g with
    | none => rw [hy] at h1; cases h1
    | some y => simp only [Cache.val, h3, hy, Option.map_some, Option.getD_some, Par.share, hk, if_true]
theorem Core.entry : S.entry sv (i, r, r.fn (c.val x0)) = (i, r, S.ent i r ((sh i).val fun _ => 0)) := by
  simp only [Par.entry, Prod.mk.injEq, true_and]
  funext k
  by_cases hk : k ∈ S.rows i
  · simp only [Par.ent, hk, if_true, h.row hr hg hk, ← hr.lin, h.link]
  · simp only [Par.ent, hk, if_false]
end core

structure Inv (S : Par Pt R K) (B : BoxPar Pt X O) (ps : Pt → St Pt R Pb L X O) (c : Cache Pb X) (v : Vis X)
    (T : List (Pt × Msg Pt R L X O)) (sv : Vis X) (b : BSt Pt Pb L X O) : Prop where
  core : Core S B.x0 (fun i => (ps i).sh) c v sv
  cache : b.c = c
  log : ∀ x ∈ b.log, Lin K x.2.1.G x.2.1.fn ∧ x.1 ∈ x.2.1.W ∧ B.Q x.2.1.W ∧ (∀ g ∈ x.2.1.G, ((ps x.1).sh g).isSome) ∧
    x.2.2 = x.2.1.fn (c.val B.x0)
  tags : T = b.log.map (S.entry sv)
  own : ∀ i x, x ∈ (ps i).own ↔ (i, x) ∈ T
  got : ∀ i r, lookup (ps i).got r = if (i, r) ∈ b.allowed then some (r.fn (c.val B.x0)) else none
  asked : ∀ i r, (i, r) ∈ b.allowed → b.Asked i r

variable {ps : Pt → St Pt R Pb L X O} {c c' : Cache Pb X} {v v' sv : Vis X} {T : List (Pt × Msg Pt R L X O)} {b : BSt Pt Pb L X O}

theorem Inv.start (v : Vis X) : Inv S B (fun _ => ({} : St Pt R Pb L X O)) (fun _ => none) v [] v ⟨fun _ => none, [], []⟩ :=
  ⟨⟨fun _ => rfl, fun _ h => h, fun _ _ h => (by cases h)⟩, rfl, fun _ h => (by cases h), rfl,
    fun _ _ => (by simp), fun _ _ => (by simp [lookup]), fun _ _ h => (by cases h)⟩
theorem Inv.same (h : Inv S B ps c v T sv b) (ec : Ext c c') {x} (hx : x ∈ b.log) :
    x.2.1.fn (c'.val B.x0) = x.2.1.fn (c.val B.x0) :=
  (h.log x hx).1.reads _ _ fun g hg => ec.val _ (h.core.held x.1 g ((h.log x hx).2.2.2.1 g hg)).1

theorem Inv.grow (h : Inv S B ps c v T sv b) {i : Pt} {a : Cache Pb (R → X)}
    (hc : Core S B.x0 (put (fun j => (ps j).sh) i a) c' v' sv) (ec : Ext c c') (ea : Ext (ps i).sh a) :
    Inv S B (put ps i { ps i with sh := a }) c' v' T sv { b with c := c' } := by
  refine ⟨by rw [put_map St.sh]; exact hc, rfl, fun x hx => ?_, h.tags, fun j x => ?_, fun j r => ?_, h.asked⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h.log x hx
    refine ⟨h1, h2, h3, fun g hg => ?_, by rw [h5]; exact (h.same ec hx).symm⟩
    by_cases e : x.1 = i
    · rw [e, put_self]; exact ea.some (e ▸ h4 g hg)
    · rw [put_ne _ _ e]; exact h4 g hg
  · rw [put_keep St.own ps i ?_]
    · exact h.own j x
    · rfl
  · rw [put_keep St.got ps i ?_, h.got]
    · by_cases ha : (j, r) ∈ b.allowed
      · obtain ⟨w, hw⟩ := h.asked j r ha
        simp only [ha, if_true]; exact congrArg some (h.same ec hw).symm
      · simp only [ha, if_false]
    · rfl

theorem Inv.send (h : Inv S B ps c v T sv b) {i : Pt} {r : Req Pt L X O} (hr : Lin K r.G r.fn) (hi : i ∈ r.W) (hq : B.Q r.W)
    (hg : ∀ g ∈ r.G, ((ps i).sh g).isSome) :
    Inv S B (put ps i { ps i with own := (r, S.ent i r ((ps i).sh.val fun _ => 0)) :: (ps i).own }) c v
      ((i, r, S.ent i r ((ps i).sh.val fun _ => 0)) :: T) sv { b with log := (i, r, r.fn (c.val B.x0)) :: b.log } := by
  have k := put_keep St.sh ps i (t := { ps i with own := (r, S.ent i r ((ps i).sh.val fun _ => 0)) :: (ps i).own }) rfl
  refine ⟨by simp only [k]; exact h.core, h.cache, fun x hx => ?_, ?_, fun j x => ?_, fun j r' => ?_, fun j r' ha => ?_⟩
  · simp only [k]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hr, hi, hq, hg, rfl⟩
    · exact h.log x hx
  · simp only [List.map_cons, h.core.entry hr hg, ← h.tags]
  · by_cases e' : j = i
    · subst e'; rw [put_self]; simp only [List.mem_cons, h.own, Prod.mk.injEq, true_and]
    · rw [put_ne _ _ e']; simp only [List.mem_cons, h.own, Prod.mk.injEq, e', false_and, false_or]
  · rw [put_keep St.got ps i ?_]
    · exact h.got j r'
    · rfl
  · obtain ⟨w, hw⟩ := h.asked j r' ha; exact ⟨w, List.mem_cons_of_mem _ hw⟩

theorem Inv.vis (h : Inv S B ps c v T sv b) {sv' : Vis X} (e : Ext v v') (hl : ∀ k, v'.at K k = sv'.at K k)
    (hu : ∀ k, v' k = none → sv' k = none) : Inv S B ps c v' T sv' b := by
  have at' : ∀ k, (v k).isSome → v'.at K k = v.at K k := fun k hk => by simp only [Vis.at, e k hk]
  refine ⟨⟨hl, hu, fun i g hg => ?_⟩, h.cache, h.log, ?_, h.own, h.got, h.asked⟩
  · obtain ⟨h1, h2, h3⟩ := h.core.held i g hg
    exact ⟨h1, e.some h2, by rw [at' _ h2]; exact h3⟩
  · rw [h.tags]; apply List.map_congr_left; intro x hx
    obtain ⟨h1, _, _, h4, _⟩ := h.log x hx
    simp only [Par.entry, Prod.mk.injEq, true_and]
    funext k
    rw [h1.reads (fun g => S.row (S.com x.1) 0 (sv.at K (g, S.com x.1)) k)
      (fun g => S.row (S.com x.1) 0 (sv'.at K (g, S.com x.1)) k) fun g hg => by
      simp only [← hl, ← h.core.link, at' _ (h.core.held x.1 g (h4 g hg)).2.1]]
theorem Inv.set (h : Inv S B ps c v T sv b) {k : Nat × Nat} (u : Nat → X) (hk : v k = none) :
    Inv S B ps c (put v k (some u)) T (put sv k (some u)) b := by
  refine h.vis (fun k' h' => put_ne _ _ fun e => by rw [e, hk] at h'; contradiction) (fun k' => ?_) fun k' hw => ?_
  · by_cases e : k' = k
    · subst e; simp only [Vis.at, put_self]
    · simp only [Vis.at, put_ne _ _ e]; exact h.core.link k'
  · by_cases e : k' = k
    · subst e; rw [put_self] at hw; cases hw
    · rw [put_ne _ _ e] at hw ⊢; exact h.core.unset _ hw
theorem Inv.fix (h : Inv S B ps c v T sv b) (k : Nat × Nat) : Inv S B ps c (v.fix K k) T (sv.fix K k) b :=
  h.vis (v.fix_ext k) (fun k' => by rw [Vis.fix_at, Vis.fix_at]; exact h.core.link k') fun k' hk => by
    rw [Vis.fix, put_ne _ _ (Vis.fix_none hk).1]; exact h.core.unset _ (Vis.fix_none hk).2
theorem Par.Hides.peek {cor : Pt → Bool} (hS : S.Hides cor) {j : Pt} (hj : cor j = true) (ρ : Nat → X) (x : X) :
    S.share ρ x j = fun k => if k ∈ S.rows j then S.row (S.com j) 0 ρ k else 0 := by
  funext k
  by_cases hk : k ∈ S.rows j
  · simp only [Par.share, hk, if_true, hS j hj k hk, Mod.zero_smul, madd_zero]
  · simp only [Par.share, hk, if_false]

theorem Inv.of_tag (h : Inv S B ps c v T sv b) {j : Pt} {r : Req Pt L X O} {e : R → O} (hx : (j, r, e) ∈ T) :
    (j, r, r.fn (c.val B.x0)) ∈ b.log ∧ e = S.ent j r ((ps j).sh.val fun _ => 0) := by
  rw [h.tags] at hx
  obtain ⟨⟨j', r', w⟩, hy, he⟩ := List.mem_map.1 hx
  obtain ⟨h1, _, _, h4, h5⟩ := h.log _ hy
  simp only at h1 h4 h5
  subst h5
  rw [h.core.entry h1 h4] at he
  cases he; exact ⟨hy, rfl⟩

theorem Inv.passes (hQ : S.Quorum B.cor B.Q) (h : Inv S B ps c v T sv b) {i : Pt} {r : Req Pt L X O} {e : Pt → R → O}
    (hi : (i, r, e i) ∈ T) (hf : ∃ x, S.Code (S.com i) r.W e x)
    (ht : ∀ j ∈ r.W.filter (· ≠ i), B.cor j = true ∨ (j, r, e j) ∈ T) :
    (b.Asked i r ∧ ∀ j ∈ r.W, B.cor j = false → b.Asked j r) ∧ S.value (S.com i) r.W e = r.fn (c.val B.x0) := by
  have all : ∀ j ∈ r.W, B.cor j = false → (j, r, e j) ∈ T := fun j hj hc => by
    by_cases e' : j = i
    · subst e'; exact hi
    · rcases ht j (List.mem_filter.2 ⟨hj, by simpa using e'⟩) with h' | h'
      · rw [hc] at h'; cases h'
      · exact h'
  refine ⟨⟨⟨_, (h.of_tag hi).1⟩, fun j hj hc => ⟨_, (h.of_tag (all j hj hc)).1⟩⟩, ?_⟩
  obtain ⟨hr, hW, hq, _, _⟩ := h.log _ (h.of_tag hi).1
  simp only at hr hW hq
  obtain ⟨k, hk, Bs, a, hB, ha⟩ := hQ _ hq
  rw [hk i hW] at hf ⊢
  refine value_true hr (fun x hx => ⟨(hB x hx).1, (hB x hx).2.2⟩) ha (ρ := fun g => v.at K (g, k)) (fun x hx => ?_) hf
  obtain ⟨a1, a2⟩ := h.of_tag (all x.1 (hB x hx).1 (hB x hx).2.1)
  rw [a2, Par.ent, if_pos (hB x hx).2.2, h.core.row hr (h.log _ a1).2.2.2.1 (hB x hx).2.2, hk x.1 (hB x hx).1]

theorem Inv.take (h : Inv S B ps c v T sv b) {i : Pt} {r : Req Pt L X O} (ha : b.Asked i r) :
    Inv S B (put ps i { ps i with got := (r, r.fn (c.val B.x0)) :: (ps i).got }) c v T sv
      { b with allowed := (i, r) :: b.allowed } := by
  have k := put_keep St.sh ps i (t := { ps i with got := (r, r.fn (c.val B.x0)) :: (ps i).got }) rfl
  refine ⟨by simp only [k]; exact h.core, h.cache, by simp only [k]; exact h.log, h.tags, fun j x => ?_, fun j r' => ?_,
    fun j r' hm => ?_⟩
  · rw [put_keep St.own ps i ?_]
    · exact h.own j x
    · rfl
  · by_cases e : j = i
    · subst e; rw [put_self]
      by_cases e' : r = r'
      · subst e'; simp [lookup]
      · have := h.got j r'
        simp only [lookup, List.find?_cons, e', decide_false, List.mem_cons, Prod.mk.injEq, true_and, Ne.symm e', false_or] at this ⊢
        exact this
    · rw [put_ne _ _ e, h.got]; simp only [List.mem_cons, Prod.mk.injEq, e, false_and, false_or]
  · rcases List.mem_cons.1 hm with e | hm
    · cases e; exact ha
    · exact h.asked j r' hm

end Frm.Lss
