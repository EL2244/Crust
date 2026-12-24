import Flurry.Proof.EndStep
import Flurry.Proof.Base.Ring
import Common.Tools.RingRot
import Common.MLDSA
import Common.Basic
import Common.Dist
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # The last step: Open keeps the invariant -/
noncomputable section
open Common
namespace Flurry.Ending
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {g : Fn G} {rho : Rho} {A : Mat} {n₀ : ℕ} {t : Vec 6 Fq} {make : Maker}
  {K K' : Kept G} {m m' : Mem G} {X : Dig → Party G → Cover} {k : Key G}

/-- The guard of Open passed for the new key k, and m' is the public state after the step. -/
structure Opens (m m' : Mem G) (k : Key G) : Prop where
  honest : k.i ∉ G.C
  maker : k.i ∈ k.D
  new : ∀ e ∈ m.opened, e.2.1 = k.kid → e.2.2 = k.toOpening ∧ e.1 ≠ k.i
  opened : m'.opened = (k.i, k.kid, k.toOpening) :: m.opened
  sums : m'.sums = (k.i, k.kid, k.sum) :: m.sums
  finished : m'.finished = m.finished
  revealed : m'.revealed = m.revealed
def more (X : Dig → Party G → Cover) (k : Key G) (u : Cover) := update X k.kid (update (X k.kid) k.i u)
theorem Opens.oldSum (o : Opens m m' k) {x} (h : x ∈ m.sums) : x ∈ m'.sums := o.sums ▸ List.mem_cons_of_mem _ h
theorem Opens.old (o : Opens m m' k) {j kid e} (h : (j, kid, e) ∈ m.opened) : (j, kid, e) ∈ m'.opened :=
  o.opened ▸ List.mem_cons_of_mem _ h
theorem Opens.other (o : Opens m m' k) {j kid e} (h : (j, kid, e) ∈ m'.opened) (ne : kid ≠ k.kid) : (j, kid, e) ∈ m.opened := by
  rcases List.mem_cons.1 (o.opened ▸ h) with h | h
  · exact absurd (Prod.mk.inj (Prod.mk.inj h).2).1 ne
  · exact h
theorem Opens.same (o : Opens m m' k) {j e} (h : (j, k.kid, e) ∈ m'.opened) : e = k.toOpening := by
  rcases List.mem_cons.1 (o.opened ▸ h) with h | h
  · exact (Prod.mk.inj (Prod.mk.inj h).2).2
  · exact (o.new _ h rfl).1
theorem Opens.at_old (o : Opens m m' k) {β : Type} (f : Dig → Party G → β) (u : β) {j kid e} (h : (j, kid, e) ∈ m.opened) :
    update f k.kid (update (f k.kid) k.i u) kid j = f kid j := by
  by_cases ek : kid = k.kid
  · subst ek; rw [update_self, update_of_ne (o.new _ h rfl).2]
  · rw [update_of_ne ek]
theorem key_other {kid e x u} (ne : kid ≠ k.kid) : keyOf g (more X k u) kid e x = keyOf g X kid e x := by
  simp only [keyOf, more, update_of_ne ne]
theorem Held.unplanted (h : Held g rho A n₀ t m K) (o : Opens m m' k) : K.plant k.kid = none := by
  by_contra hp
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hp
  obtain ⟨-, j, e, x, he, -, hw, -⟩ := h.plant _ p hp
  obtain rfl := (o.new _ he rfl).1
  obtain ⟨e', he'⟩ := hw k.i (mem_sdiff.2 ⟨o.maker, o.honest⟩)
  exact (o.new _ he' rfl).2 rfl
/-- The fields that read cells, the log and set points hold after the new key's cell is written. -/
theorem Held.write (h : Held g rho A n₀ t m K) (o : Opens m m' k) {sp u}
    (cells : K'.cells = update K.cells (.piece k.grp k.i, sp) (some (k.ds k.i, u))) (opens : K'.opens = more K.opens k u)
    (log : K'.log = (.inl (.commit (.piece k.grp k.i) sp), k.ds k.i) :: K.log) (fresh : K'.fresh = K.fresh)
    (dead : K'.dead = (K.dead ∨ ∃ d, (.inl (.commit (.piece k.grp k.i) sp), d) ∈ K.log)) (set : K'.set = K.set)
    (count : K'.count ≤ K.count + 1)
    (whole : ∀ j kid e, (j, kid, e) ∈ m'.opened → (∀ i ∈ e.D \ G.C, m'.Opened kid i) → K'.plant kid ≠ none)
    (plant : ∀ kid p, K'.plant kid = some p → p.1 < K'.count ∧ ∃ j e x, (j, kid, e) ∈ m'.opened ∧ (j, kid, x) ∈ m'.sums ∧
      (∀ i ∈ e.D \ G.C, m'.Opened kid i) ∧ (p.1 = n₀ → keyOf g K'.opens kid e x = t))
    (apart : ∀ kid kid' p p', K'.plant kid = some p → K'.plant kid' = some p' → p.1 = p'.1 → kid = kid') :
    Held g rho A n₀ t m' K' := by
  have l : ∀ e ∈ K.log, e ∈ K'.log := fun e he => log ▸ List.mem_cons_of_mem _ he
  have good : K'.Good → K.Good := good_of l (fresh ▸ .refl _) fun d => dead ▸ .inl d
  have same : K'.Good → ∀ st sd d, (.inl (.commit st sd), d) ∈ K.log → K'.cells (st, sd) = K.cells (st, sd) :=
    fun x st sd d hd => by
      rw [cells, update_of_ne]
      intro e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact x.2.2 (dead ▸ .inr ⟨d, hd⟩)
  refine ⟨count.trans (by rw [o.opened]; exact Nat.succ_le_succ h.count), fun grp sd j hj => ?_, fun j kid e he => ?_,
    whole, plant, fun i grp r ds hf => ?_, fun i r msg ct hr => (h.told i r msg ct (o.revealed ▸ hr)).mono l, ?_, apart⟩
  · rw [cells, update_of_ne, h.bare grp sd j hj]
    intro e
    exact o.honest ((Label.piece.inj (Prod.mk.inj e).1).2 ▸ hj)
  · rcases List.mem_cons.1 (o.opened ▸ he) with he | he
    · obtain ⟨rfl, rfl, rfl⟩ : j = k.i ∧ kid = k.kid ∧ e = k.toOpening := by simpa using he
      exact ⟨sp, log ▸ List.mem_cons_self .., fun _ => by rw [cells, update_self, opens, more, update_self, update_self]⟩
    · obtain ⟨sd, h1, h2⟩ := h.cell j kid e he
      exact ⟨sd, l _ h1, fun x => by rw [same x _ _ _ h1, h2 (good x), opens, more, o.at_old K.opens u he]⟩
  · obtain ⟨e, pad, x, h1, h0, h2, h3⟩ := h.fin i grp r ds (o.finished ▸ hf)
    refine ⟨e, pad, x, o.old h1, o.oldSum h0, fun j hj => ?_, h3⟩
    obtain ⟨a1, sd, a2, a3⟩ := h2 j hj
    exact ⟨a1, sd, l _ a2, fun x v hv => a3 (good x) v (same x _ _ _ a2 ▸ hv)⟩
  · obtain ⟨own, inj, ho⟩ := h.set
    rw [set]; exact ⟨own, inj, fun y hy => ⟨(ho y hy).1.mono fun _ x => o.revealed ▸ x, (ho y hy).2⟩⟩
theorem Opens.back (o : Opens m m' k) {kid} (ne : kid ≠ k.kid) {i} (h : m'.Opened kid i) : m.Opened kid i :=
  h.imp fun _ he => o.other he ne
theorem Held.kept_plant (h : Held g rho A n₀ t m K) (o : Opens m m' k) {kid p u} (ne : kid ≠ k.kid)
    (hp : K.plant kid = some p) : p.1 < K.count ∧ ∃ j e x, (j, kid, e) ∈ m'.opened ∧ (j, kid, x) ∈ m'.sums ∧
      (∀ i ∈ e.D \ G.C, m'.Opened kid i) ∧ (p.1 = n₀ → keyOf g (more K.opens k u) kid e x = t) := by
  obtain ⟨h1, j, e, x, h3, h2, h4, h5⟩ := h.plant kid p hp
  exact ⟨h1, j, e, x, o.old h3, o.oldSum h2, fun i hi => (h4 i hi).imp fun _ => o.old, fun c => (key_other ne).trans (h5 c)⟩
theorem Held.shown (h : Held g rho A n₀ t m K) (o : Opens m m' k) (hF : ¬ Final k.D k.i (m.Opened k.kid)) (n sp u s) :
    Held g rho A n₀ t m' (shown K n k sp u s) := by
  have ne : ∀ {kid}, K.plant kid ≠ none → kid ≠ k.kid := fun x e => x (e ▸ h.unplanted o)
  refine h.write o rfl rfl rfl rfl rfl rfl (Nat.le_succ _) (fun j kid e he hw => ?_)
    (fun kid p hp => h.kept_plant o (ne (hp ▸ nofun : K.plant kid ≠ none)) hp) h.apart
  by_cases ek : kid = k.kid
  · subst ek
    obtain rfl := o.same he
    refine absurd (fun i hi hne => ?_) hF
    obtain ⟨e', he'⟩ := hw i hi
    rcases List.mem_cons.1 (o.opened ▸ he') with he' | he'
    · exact absurd (Prod.mk.inj he').1 hne
    · exact ⟨e', he'⟩
  · exact h.whole j kid e (o.other he ek) fun i hi => o.back ek (hw i hi)
theorem plain_sub (x y : Cover) : plain (x - y) = plain x - plain y := rfl
theorem plain_rot (r : ZMod 512) (x : Cover) : plain (rot r x) = rot r (plain x) := by
  obtain ⟨e, sg, -, h⟩ := ringFacts.2.2.2.2.2 r 6
  funext i
  simp only [plain, h]
  split_ifs <;> rfl
/-- The last opener's vector adds to the rest. -/
theorem key_new (o : Opens m m' k) (u : Vec 6 Fq) :
    keyOf g (more K.opens k (k.body - ofPlain (rot (-turnAt g k.kid k.D k.i) u))) k.kid k.toOpening k.sum = restOf g K k + u := by
  have e : ∀ j ∈ k.D.erase k.i, (if j ∈ G.C then padAt g (.piece k.grp j) (k.ds j) else
      more K.opens k (k.body - ofPlain (rot (-turnAt g k.kid k.D k.i) u)) k.kid j) =
      if j ∈ k.D ∩ G.C then padAt g (.piece k.grp j) (k.ds j) else K.opens k.kid j := fun j hj => by
    obtain ⟨ne, hj⟩ := mem_erase.1 hj
    simp only [mem_inter, hj, true_and, more, update_self, update_of_ne ne]
  rw [keyOf, vecOf, ← add_sum_erase _ _ o.maker, if_neg o.honest, sum_congr rfl fun j hj => congrArg _ (e j hj), more,
    update_self, update_self, restOf, ← sub_sub]
  simp only [plain_sub, plain_rot]
  rw [show plain (ofPlain (rot (-turnAt g k.kid k.D k.i) u)) = rot (-turnAt g k.kid k.D k.i) u from rfl, rot_sub, rot_rot_neg]
  abel
theorem Held.planted (h : Held g rho A n₀ t m K) (o : Opens m m' k) (hF : Final k.D k.i (m.Opened k.kid)) (n sp s) {v}
    (aim : K.count = n₀ → v = t - restOf g K k) : Held g rho A n₀ t m' (planted g K n k sp s v) := by
  have pl : ∀ kid, kid ≠ k.kid → (Ending.planted g K n k sp s v).plant kid = K.plant kid := fun _ ne => update_of_ne ne ..
  have now : (Ending.planted g K n k sp s v).plant k.kid = some (K.count, v) := update_self ..
  have me : (k.i, k.kid, k.toOpening) ∈ m'.opened := o.opened ▸ List.mem_cons_self ..
  refine h.write o rfl rfl rfl rfl rfl rfl le_rfl (fun j kid e he hw => ?_) (fun kid p hp => ?_) fun kid kid' p p' hp hp' e => ?_
  · by_cases ek : kid = k.kid
    · rw [ek, now]; nofun
    · rw [pl _ ek]; exact h.whole j kid e (o.other he ek) fun i hi => o.back ek (hw i hi)
  · by_cases ek : kid = k.kid
    · subst ek
      obtain rfl : (K.count, v) = p := Option.some.inj (now.symm.trans hp)
      refine ⟨Nat.lt_succ_self _, k.i, _, _, me, o.sums ▸ List.mem_cons_self .., fun i hi => ?_,
        fun c => (key_new o v).trans (by rw [aim c]; exact add_sub_cancel _ _)⟩
      by_cases ei : i = k.i
      · exact ⟨_, ei ▸ me⟩
      · exact (hF i hi ei).imp fun _ => o.old
    · obtain ⟨a1, a2⟩ := h.kept_plant o (u := k.body - ofPlain (rot (-turnAt g k.kid k.D k.i) v)) ek (pl _ ek ▸ hp)
      exact ⟨Nat.lt_succ_of_lt a1, a2⟩
  · by_cases a : kid = k.kid <;> by_cases b : kid' = k.kid
    · exact a.trans b.symm
    · obtain rfl : (K.count, v) = p := Option.some.inj (now.symm.trans (a ▸ hp))
      exact absurd e (h.plant _ _ (pl _ b ▸ hp')).1.ne'
    · obtain rfl : (K.count, v) = p' := Option.some.inj (now.symm.trans (b ▸ hp'))
      exact absurd e (h.plant _ _ (pl _ a ▸ hp)).1.ne
    · exact h.apart _ _ _ _ (pl _ a ▸ hp) (pl _ b ▸ hp') e
/-- Open refuses with no change but in the log, or it passes its tests and follows openLaw. -/
theorem open_cases (g : Fn G) (rho : Rho) (A : Mat) (hI : m.Inv) (K : Kept G) (n : ℕ) (e : Opening G) (sum : Cover) :
    (∃ K', More K K' ∧ ∀ make, atFixed g (code A make) rho A (.open n e sum) (m, K) = .pure (none, m, K')) ∨
    ∃ k m' K', Opens m m' k ∧ More K K' ∧ m.opened.length < G.U ∧ ∀ make, atFixed g (code A make) rho A (.open n e sum) (m, K) =
      (unif Seed).bind fun sp => (openLaw g A make m n k K' sp).map fun K'' => (some sp, m', K'') := by
  simp only [atFixed, step, act_run_bind, mem_run, need_run, test_run, pure_bind]
  cases ha : m.offers n with
  | none => exact .inl ⟨K, .refl K, fun _ => rfl⟩
  | some a =>
    dsimp only
    by_cases ht : a.grp = e.grp ∧ a.i ∈ e.D ∧ G.T ≤ #e.D ∧ a.sent.1 = e.ds a.i ∧ m.opened.length < G.U
    swap
    · exact .inl ⟨K, .refl K, fun _ => by simp only [if_neg ht]; rfl⟩
    let kid : Dig := g (.inr (.g (.key e)))
    let k : Key G := ⟨e, a.i, kid, true, a.sent.2, sum, none, false, fun _ => initial G.T (G.row #e.D).B #e.D, none⟩
    let m' : Mem G := { m with
      offers := update m.offers n none, keys := update m.keys n (some k)
      opened := (a.i, kid, e) :: m.opened, sums := (a.i, kid, sum) :: m.sums }
    let K1 := Kept.note K (.inl (.key e)) kid
    simp only [if_pos ht, sec_run, fx_bind, fx_map]
    by_cases hg : ∀ x ∈ m.opened, x.2.1 = k.kid → x.2.2 = k.toOpening ∧ x.1 ≠ k.i
    · refine .inr ⟨k, m', K1, ⟨(hI.offers n a ha).2.1, ht.2.1, hg, rfl, rfl, rfl, rfl⟩, .note .., ht.2.2.2.2, fun make => ?_⟩
      have e1 : Common.fixed g (((code A make).open m n k).run K1) =
          (unif Seed).bind fun sp => (openLaw g A make m n k K1 sp).map (some sp, ·) := by
        rw [← fx_open]; show Common.fixed g ((test _ >>= _ : Act _ _ _).run K1) = _
        rw [act_run_bind, test_run, pure_bind, if_pos hg]
      erw [fx_key, PMF.pure_map, PMF.pure_bind]
      dsimp only
      erw [fx_bind, fx_map, e1]
      simp only [PMF.map_bind, PMF.bind_bind, PMF.map_comp, PMF.bind_map]
      rfl
    · refine .inl ⟨K1, .note .., fun make => ?_⟩
      have e1 : Common.fixed g (((code A make).open m n k).run K1) = .pure (none, K1) := by
        show Common.fixed g ((test _ >>= _ : Act _ _ _).run K1) = _
        rw [act_run_bind, test_run, pure_bind, if_neg hg]; rfl
      erw [fx_key, PMF.pure_map, PMF.pure_bind]
      dsimp only
      erw [fx_bind, fx_map, e1, PMF.pure_map, PMF.pure_bind]
      rfl
end Flurry.Ending
