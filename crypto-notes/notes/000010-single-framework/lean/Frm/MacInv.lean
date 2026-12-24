import Frm.MacRun
namespace Frm.Mac
open Classical Lean.Grind Frm.Lss
variable {Pt R K Pb L X O : Type} [CommRing K] [Mod K X] [Mod K O] {S : Par Pt R K} {B : BoxPar Pt X O} {ω : Keys Pt K}

def tru (S : Par Pt R K) (v : Fix Pt R K X) (c : Nat) (r : Req Pt L X O) (y : O) (k : R) : O := visE S v c r k + Mod.smul (S.ell c k) y
noncomputable def tE (S : Par Pt R K) (v : Fix Pt R K X) (i : Pt) (r : Req Pt L X O) (y : O) : R → O :=
  fun k => if k ∈ S.rows i then tru S v (S.com i) r y k else 0
def tB (S : Par Pt R K) (v : Fix Pt R K X) (ω : Keys Pt K) (i : Pt) (r : Req Pt L X O) (y : O) : Tri Pt R O :=
  fun j k t => visM v (S.com i) r j i k t + Mod.smul (-ω i j t) (tru S v (S.com i) r y k)
theorem mem_sent {cor} {v : Fix Pt R K X} {T : List (Pt × Req Pt L X O × O)} {i r e} :
    (i, r, e, none) ∈ T.flatMap (sent S cor v) ↔ ∃ y, (i, r, y) ∈ T ∧ e = tE S v i r y := by
  simp only [List.mem_flatMap, sent, List.mem_cons, Prod.mk.injEq, reduceCtorEq, and_false, false_or, and_true, List.not_mem_nil,
    or_false]
  exact ⟨fun ⟨⟨_, _, y⟩, h, a, b, c⟩ => by subst a b; exact ⟨y, h, c⟩, fun ⟨y, h, c⟩ => ⟨_, h, rfl, rfl, c⟩⟩

structure Inv (S : Par Pt R K) (B : BoxPar Pt X O) (ω : Keys Pt K) (ps : Pt → St Pt R Pb L X O) (c : Cache Pb X)
    (v : Fix Pt R K X) (T : List (Pt × Msg Pt R L X O)) (sv : Fix Pt R K X) (b : BSt Pt Pb L X O) : Prop where
  core : Core S B.cor ω (fun i => (ps i).sh) c v sv
  cache : b.c = c
  log : ∀ x ∈ b.log, Lin K x.2.1.G x.2.1.fn ∧ x.1 ∈ x.2.1.W ∧ B.Q x.2.1.W ∧ (∀ g ∈ x.2.1.G, ((ps x.1).sh g).isSome) ∧
    x.2.2 = x.2.1.fn (c.val B.x0)
  tags : T = b.log.flatMap (sent S B.cor sv)
  own : ∀ i r e β, (r, e, β) ∈ (ps i).own ↔ ∃ y, (i, r, y) ∈ b.log ∧ e = tE S sv i r y ∧ β = tB S sv ω i r y
  got : ∀ i r, lookup (ps i).got r = if (i, r) ∈ b.allowed then some (r.fn (c.val B.x0)) else none
  asked : ∀ i r, (i, r) ∈ b.allowed → b.Asked i r

variable {ps : Pt → St Pt R Pb L X O} {c c' : Cache Pb X} {v v' sv : Fix Pt R K X} {T : List (Pt × Msg Pt R L X O)}
  {b : BSt Pt Pb L X O}

theorem Inv.start (v : Fix Pt R K X) : Inv S B ω (fun _ => ({} : St Pt R Pb L X O)) (fun _ => none) v [] v ⟨fun _ => none, [], []⟩ :=
  ⟨⟨fun _ => rfl, rfl, fun _ h => h, fun h => h, fun _ _ h => (by cases h)⟩, rfl, fun _ h => (by cases h), rfl,
    fun _ _ _ _ => (by simp), fun _ _ => (by simp [lookup]), fun _ _ h => (by cases h)⟩
theorem Inv.same (h : Inv S B ω ps c v T sv b) (ec : Ext c c') {x} (hx : x ∈ b.log) :
    x.2.1.fn (c'.val B.x0) = x.2.1.fn (c.val B.x0) :=
  (h.log x hx).1.reads _ _ fun g hg => ec.val _ (h.core.held x.1 g ((h.log x hx).2.2.2.1 g hg)).1

theorem Inv.grow (h : Inv S B ω ps c v T sv b) {i : Pt} {a : Cache Pb (Hold Pt R X)}
    (hc : Core S B.cor ω (put (fun j => (ps j).sh) i a) c' v' sv) (ec : Ext c c') (ea : Ext (ps i).sh a) :
    Inv S B ω (put ps i { ps i with sh := a }) c' v' T sv { b with c := c' } := by
  refine ⟨by rw [put_map St.sh]; exact hc, rfl, fun x hx => ?_, h.tags, fun j r e β => ?_, fun j r => ?_, h.asked⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h.log x hx
    refine ⟨h1, h2, h3, fun g hg => ?_, by rw [h5]; exact (h.same ec hx).symm⟩
    by_cases e : x.1 = i
    · rw [e, put_self]; exact ea.some (e ▸ h4 g hg)
    · rw [put_ne _ _ e]; exact h4 g hg
  · rw [put_keep St.own ps i ?_]
    · exact h.own j r e β
    · rfl
  · rw [put_keep St.got ps i ?_, h.got]
    · by_cases ha : (j, r) ∈ b.allowed
      · obtain ⟨w, hw⟩ := h.asked j r ha
        simp only [ha, if_true]; exact congrArg some (h.same ec hw).symm
      · simp only [ha, if_false]
    · rfl

theorem Inv.send (h : Inv S B ω ps c v T sv b) {i : Pt} {r : Req Pt L X O} (hr : Lin K r.G r.fn) (hi : i ∈ r.W) (hq : B.Q r.W)
    (hg : ∀ g ∈ r.G, ((ps i).sh g).isSome) {e m β} (he : e = S.ent i r fun g => ((ps i).sh.val (hold0 K) g).1)
    (hm : m = onM r ((ps i).sh.val (hold0 K))) (hβ : β = onB r ((ps i).sh.val (hold0 K))) :
    Inv S B ω (put ps i { ps i with own := (r, e, β) :: (ps i).own }) c v ((i, r, e, some m) :: (i, r, e, none) :: T) sv
      { b with log := (i, r, r.fn (c.val B.x0)) :: b.log } := by
  have k := put_keep St.sh ps i (t := { ps i with own := (r, e, β) :: (ps i).own }) rfl
  have hs := h.core.sent (x0 := B.x0) hr hg
  have e1 : e = tE S sv i r (r.fn (c.val B.x0)) := by
    have := congrArg (fun l => l.getLast?.map fun y => y.2.2.1) hs
    rw [he]; exact (Option.some.inj this).symm
  have e2 : β = tB S sv ω i r (r.fn (c.val B.x0)) := by
    rw [hβ]; funext j k t; exact h.core.beta hr hg j k t
  refine ⟨by simp only [k]; exact h.core, h.cache, fun x hx => ?_, ?_, fun j r' e' β' => ?_, fun j r' => ?_, fun j r' ha => ?_⟩
  · simp only [k]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hr, hi, hq, hg, rfl⟩
    · exact h.log x hx
  · simp only [List.flatMap_cons, hs, ← h.tags, he, hm]; rfl
  · by_cases e' : j = i
    · subst e'; rw [put_self]; simp only [List.mem_cons, h.own, Prod.mk.injEq, true_and]
      constructor
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨y, a, b⟩)
        · exact ⟨_, .inl ⟨rfl, rfl⟩, e1, e2⟩
        · exact ⟨y, .inr a, b⟩
      · rintro ⟨y, ⟨rfl, rfl⟩ | a, b⟩
        · exact .inl ⟨rfl, b.1.trans e1.symm, b.2.trans e2.symm⟩
        · exact .inr ⟨y, a, b⟩
    · rw [put_ne _ _ e']; simp only [List.mem_cons, h.own, Prod.mk.injEq, e', false_and, false_or]
  · rw [put_keep St.got ps i ?_]
    · exact h.got j r'
    · rfl
  · obtain ⟨w, hw⟩ := h.asked j r' ha; exact ⟨w, List.mem_cons_of_mem _ hw⟩

theorem Inv.vis (h : Inv S B ω ps c v T sv b) {sv' : Fix Pt R K X} (e : Ext v.1 v'.1) (ek : v.2.isSome → v'.2 = v.2)
    (hl : ∀ k, v'.at k = sv'.at k) (hk : v'.keys = sv'.keys) (hu : ∀ k, v'.1 k = none → sv'.1 k = none)
    (hu' : v'.2 = none → sv'.2 = none) : Inv S B ω ps c v' T sv' b := by
  have at' : ∀ k, (v.1 k).isSome → v'.at k = v.at k := fun k hk => by simp only [Fix.at, e k hk]
  have a1 : ∀ x ∈ b.log, ∀ g ∈ x.2.1.G, sv'.at (g, S.com x.1) = sv.at (g, S.com x.1) := fun x hx g hg => by
    rw [← hl, ← h.core.link, at' _ (h.core.held x.1 g ((h.log x hx).2.2.2.1 g hg)).2.1]
  have aE : ∀ x ∈ b.log, visE S sv' (S.com x.1) x.2.1 = visE S sv (S.com x.1) x.2.1 := fun x hx =>
    funext fun k => (h.log x hx).1.reads _ _ fun g hg => by rw [a1 x hx g hg]
  have aM : ∀ x ∈ b.log, visM sv' (S.com x.1) x.2.1 = visM sv (S.com x.1) x.2.1 := fun x hx => by
    funext i j k t; exact (h.log x hx).1.reads _ _ fun g hg => by rw [a1 x hx g hg]
  refine ⟨⟨hl, hk, hu, hu', fun i g hg => ?_⟩, h.cache, h.log, ?_, fun i r e' β => ?_, h.got, h.asked⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h.core.held i g hg
    exact ⟨h1, e.some h2, by rw [ek h3]; exact h3, by rw [at' _ h2, Fix.keys, ek h3]; exact h4⟩
  · rw [h.tags, List.flatMap_def, List.flatMap_def]; congr 1; apply List.map_congr_left; intro x hx
    obtain ⟨h1, _, _, h4, h5⟩ := h.log x hx
    simp only [sent, aE x hx, aM x hx]
    cases hG : x.2.1.G with
    | cons g l =>
      have h3 := (h.core.held x.1 g (h4 g (by rw [hG]; exact List.mem_cons_self ..))).2.2.1
      rw [← hk, ← h.core.linkK, Fix.keys, Fix.keys, ek h3]
    | nil =>
      have z : ∀ y, x.2.1.fn y = 0 := fun y => (h1.reads _ _ fun g hg => by rw [hG] at hg; cases hg).trans h1.zero
      simp only [visE, h5, z, smul_zero, madd_zero, ite_self]
  · rw [h.own]
    refine exists_congr fun y => and_congr_right fun hx => ?_
    simp only [tE, tB, tru, aE _ hx, aM _ hx, funext_iff]
theorem Inv.set (h : Inv S B ω ps c v T sv b) {k : Nat × Nat} (u) (hk : v.1 k = none) :
    Inv S B ω ps c (put v.1 k (some u), v.2) T (put sv.1 k (some u), sv.2) b := by
  refine h.vis (fun k' h' => put_ne _ _ fun e => by rw [e, hk] at h'; contradiction) (fun _ => rfl) (fun k' => ?_) h.core.linkK
    (fun k' hw => ?_) h.core.unsetK
  · by_cases e : k' = k
    · subst e; simp only [Fix.at, put_self]
    · simp only [Fix.at, put_ne _ _ e]; exact h.core.link k'
  · by_cases e : k' = k
    · subst e; simp only [put_self] at hw; cases hw
    · simp only [put_ne _ _ e] at hw ⊢; exact h.core.unset _ hw
theorem Inv.keys (h : Inv S B ω ps c v T sv b) (a) (hk : v.2 = none) : Inv S B ω ps c (v.1, some a) T (sv.1, some a) b :=
  h.vis (Ext.refl _) (fun e => by rw [hk] at e; cases e) h.core.link rfl h.core.unset fun e => nomatch e

theorem Inv.take (h : Inv S B ω ps c v T sv b) {i : Pt} {r : Req Pt L X O} (ha : b.Asked i r) :
    Inv S B ω (put ps i { ps i with got := (r, r.fn (c.val B.x0)) :: (ps i).got }) c v T sv
      { b with allowed := (i, r) :: b.allowed } := by
  have k := put_keep St.sh ps i (t := { ps i with got := (r, r.fn (c.val B.x0)) :: (ps i).got }) rfl
  refine ⟨by simp only [k]; exact h.core, h.cache, by simp only [k]; exact h.log, h.tags, fun j r' e β => ?_, fun j r' => ?_,
    fun j r' hm => ?_⟩
  · rw [put_keep St.own ps i ?_]
    · exact h.own j r' e β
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

end Frm.Mac
