import RobustTables.Proof.Batches.Over.Collect.Points
import RobustTables.Proof.Batches.Over.Collect.Forms
import SeedEngine.Proof.SharingTools

/-! # A party takes a result: the relation is kept -/
noncomputable section
namespace RobustTables.Batch.Over.Collect
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (Sort' withRounds spread gather naming)
open MoulinTables.Run.Over (nonceX shown kitOf tossOf ownOf)
open MoulinTables.Run.Laws (Fresh nonceFrom kitFrom)
open MoulinTables.Run.Touch (setAt)
open RobustTools (Extra)
open Firm
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {X : Rules F C C'} {ε : ℝ}

/-! ## Items -/
theorem at_unique (ok : Y.Ok) {rid rid' S S' a a' y} (u : Y.At rid S a y) (u' : Y.At rid' S' a' y) : rid = rid' ∧ S = S' ∧ a = a' := by
  rcases u with rfl | rfl | rfl <;> rcases u' with h | h | h <;> first | exact ok.names _ _ _ _ _ _ (by injection h) | cases h
theorem learn_at (ok : Y.Ok) (m : Mine F) {rid S a y} (out : (F.setting C C').Result) (u : Y.At rid S a y) : learn Y m rid S out (some y) = owned out a y := by
  have h : ∃ a, Y.At rid S a y := ⟨a, u⟩
  rw [learn, dif_pos h, (at_unique ok h.choose_spec u).2.2]
theorem fits {t : Bytes} {o : Request F} (e : X.request t = some o) : o.Fits := of_decide_eq_true (Option.filter_eq_some_iff.1 e).2
theorem batch_iff (J : Joined Y E X ε) {rid : F.Dg} {S} (h : p.T ≤ #S) (y) : Y.batch y = Y.lot rid S ↔ ∃ a, Y.At rid S a y :=
  ((J.fine.ok.items _).2 y).symm.trans ((J.names.lots rid S h).2 y)
theorem mem_leaves {b a : Name} {j : p.Party} : a ∈ Y.firm.leaves b j ↔ .attempt a ∈ Y.items b ∧ j ∈ members a := by
  simp only [Firm.leaves, Firm.attempts, List.mem_filter, List.mem_filterMap, decide_eq_true_eq]
  refine and_congr_left fun _ => ⟨?_, fun h => ⟨_, h, rfl⟩⟩
  rintro ⟨y, h, e⟩
  cases y <;> cases e
  exact h
theorem leaves_nodup (J : Joined Y E X ε) (b : Name) (j : p.Party) : (Y.firm.leaves b j).Nodup :=
  ((J.fine.ok.items b).1.filterMap fun y y' a h h' => by cases y <;> cases h; cases y' <;> cases h'; rfl).filter _
theorem mem_request {o : Request F} {rid a j} : a ∈ o.leaves Y rid j ↔ (∃ i : F.Index, i.val < o.nonces ∧ Y.name rid o.crew i = a) ∧ j ∈ members a := by
  simp only [Request.leaves, List.mem_filter, List.mem_map, List.mem_finRange, true_and, decide_eq_true_eq]
theorem request_nodup (ok : Y.Ok) (o : Request F) (rid j) : (o.leaves Y rid j).Nodup :=
  (((List.nodup_finRange _).filter _).map (name_one ok rid o.crew)).filter _

/-! ## What a member shows -/
theorem claimed_eq (hR : F.R.Ok ε) {g : Ora Y} {V j m n a} (h : Matches C' g V j m n (.attempt a)) (k : Y.firm.Keys) :
    claimed {j} m a 0 0 k j = claimed C'.1 n a (V.nonces a).x (V.nonces a).mask k j := by
  obtain ⟨s, x₁, x₂, μ, -⟩ := h
  have me := mem_singleton_self j
  simp only [claimed]
  congr 1
  · refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp only [Named.share₁, Points.fill_mem (hR.slots _).2.1 _ _ me, s, x₁]
    · simp only [Named.share₂, Points.fill_mem (hR.slots _).2.2 _ _ me, s, x₂]
  · exact (funext fun i => Points.fill_mem hR.zero.2.2 _ _ me).trans μ
theorem remade_eq {g : Fns Y E} (sh : Shared g) (j A a c) : remade g.left j A a c = remade g.right j A a c := by
  have e (z : Y.firm.Early) (h : ¬ Apart (Y := Y) (.inr (.inl z))) : g.left.early z = g.right.early z := sh.same _ h
  simp only [remade, e (.noise ..) id, e (.pad ..) id]

variable {g : Fns Y E} {key : Key} {c : Guess F} {υ : F.Dg → Finset p.Party → F.Rounds} {ω : Drawn F}
  {s : Home Y} {u : E.Mem × E.Sim} {f : (F.setting C C').Func} {r : Copy Y E} {G G' : Y.firm.Front} {W : Y.firm.Held} {V : Vault p}
  {j : p.Party} {n : ℕ} {rid : F.Dg} {o : Request F} {out : (F.setting C C').Result}
/-- The record of a run that has passed. -/
theorem passed (R : Rel X g key c υ ω (s, u, f) (r, G, W, V)) (e : s.runs j n = some (rid, o)) (st : f.stand j n = .passed out) :
    ∃ B y got, f.records rid = some B ∧ B.req.prog = o.program (X.layout o) ∧ B.first = some (out.digest, y) ∧ o.Fits ∧
      out = B.result (f.streams B.req.prog rid) () rid j out.digest got y := by
  obtain ⟨⟨B, t, rec, bx, rq⟩, bd, -⟩ := R.noted.runs j n rid o e
  obtain ⟨-, -, t', o', bx', rq', req⟩ := R.sound.request rid B rec
  obtain rfl : t = t' := Sum.inr.inj (bx.symm.trans bx')
  obtain rfl : o = o' := Option.some.inj (rq.symm.trans rq')
  rcases bd with h | ⟨_, h⟩ | h | ⟨out', B', y, got, h, rec', fst, res⟩ <;> cases (show _ = _ from st.symm.trans h)
  obtain rfl : B = B' := Option.some.inj (rec.symm.trans rec')
  exact ⟨B, y, got, rec, req, fst, fits rq, res⟩
/-- The points of the new items. -/
theorem matches_new (vo : ValuesOut) (J : Joined Y E X ε) (R : Rel X g key c υ ω (s, u, f) (r, G, W, V)) (rc : Recorded X f rid o) {B y got d}
    (rec : f.records rid = some B) (req : B.req.prog = o.program (X.layout o)) (fst : B.first = some (d, y)) {z} {a : F.Index} (at' : Y.At rid o.crew a z)
    (mk : o.Makes Y rid z) : Matches C' g.right V j (owned (B.result (f.streams B.req.prog rid) () rid j d got y) a z)
      (namedFor (knownAt f B.req.prog rid) y (s.fixed.getD 0).1 V a z) z := by
  have fs : B.first ≠ none := by rw [fst]; nofun
  have deep := R.sound.first rid B rec fs
  have kn := (R.sound.request rid B rec).1
  obtain ⟨b, hc, -, hb, -⟩ := R.twin.link rid B rec
  have crew : B.req.prog.preparers = o.crew := by rw [req]; rfl
  obtain ⟨k₀, hk⟩ := R.noted.known kn
  have st : f.streams B.req.prog rid = pick (G := F.setting C C') (f.hid rid) (knownAt f B.req.prog rid) := by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 kn
    simp only [Func.streams, knownAt, show f.known = _ from hv]; rfl
  have yl := (R.linked.streams rid _ _ b hc).2.2 (hb fs) a
  have back : withRounds (withRounds (knownAt f B.req.prog rid) 0) (υ rid B.req.prog.preparers) = knownAt f B.req.prog rid := by rw [hk]; rfl
  rw [back, crew] at yl
  replace yl := st ▸ yl
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (R.stocked.recorded rid o rc)
  obtain ⟨-, v₁, v₂, v₃, -⟩ := (R.stocked.values rid o.crew v hv).2 B.req.prog a
  have off (U) (h : U ≠ C') : f.streams B.req.prog rid U = knownAt f B.req.prog rid U := by rw [st]; exact if_neg h
  obtain ⟨a', at'', lt⟩ := mk
  obtain ⟨-, -, rfl⟩ := at_unique J.names at' at''
  rcases at' with rfl | rfl | rfl
  · exact matches_attempt vo J.frame req deep lt (by rw [show V.nonces _ = _ from v₁]; exact yl.1.symm) (by rw [show V.nonces _ = _ from v₁]; exact yl.2.1.symm)
  · exact matches_kit vo J.frame req deep lt (v₂.trans yl.2.2.1.symm) off yl.2.2.2.2
  · exact matches_coin vo J.frame req deep lt (by rw [show V.coins _ = _ from v₃]; exact yl.2.2.2.1) off yl.2.2.2.2
theorem stage_put {β : Type} (v : p.Party → Name → β) (j b x l b') : update v j (update (v j) b x) l b' = if l = j ∧ b' = b then x else v l b' := by
  by_cases e : l = j
  · subst e; simp [update_apply]
  · simp [e]
/-- The relation after a party has taken a result. -/
theorem rel_collect (vo : ValuesOut) (J : Joined Y E X ε) (sh : Shared g) (R : Rel X g key c υ ω (s, u, f) (r, G, W, V)) (e : s.runs j n = some (rid, o))
    (lk : s.front.stage j (Y.lot rid o.crew) = .locked) (st : f.stand j n = .passed out)
    (gain : Gained rid o.crew (namedFor (r.known rid (o.program (X.layout o))) ((((r.func.records rid).bind (·.first)).map (·.2)).getD 0)
      (r.home.fixed.getD 0).1 V) (r.home.fixed.getD 0).2 G G') (all : ∀ a y, Y.At rid o.crew a y → G'.names (some y) ≠ none)
    (σ : Name → Salt) {φ ψ : Name → Salt × Sent} (L : Set Name)
    (hφ : ∀ a, φ a = if a ∈ o.leaves Y rid j then (σ a, remade g.left j key.1.2 a
      (claimed {j} (learn Y (s.mine j) rid o.crew out (some (.attempt a))) a 0 0 (g.left.keys a) j)) else s.front.formed j a)
    (hψ : ∀ a, ψ a = if a ∈ Y.firm.leaves (Y.lot rid o.crew) j then (σ a, trueCommit g.right j C' key G' V a) else G'.formed j a) :
    Rel X g key c υ ω ({ s with
        front := Front.move { s.front with formed := update s.front.formed j φ } j (Y.lot rid o.crew) .ready
        mine := update s.mine j (learn Y (s.mine j) rid o.crew out), has := update s.has j (s.has j ∪ {y | o.Makes Y rid y})
        takers := update s.takers (Y.lot rid o.crew) (insert j (s.takers (Y.lot rid o.crew))) }, u, f)
      ({ r with home := { r.home with
        front := r.home.front.move j (Y.lot rid o.crew) .ready, has := update r.home.has j (r.home.has j ∪ {y | o.Makes Y rid y})
        takers := update r.home.takers (Y.lot rid o.crew) (insert j (r.home.takers (Y.lot rid o.crew))) } },
      { G'.move j (Y.lot rid o.crew) .ready with formed := update G'.formed j ψ, live := L }, W, V) := by
  obtain ⟨B, y, got, rec, req, fst, ft, res⟩ := passed R e st
  obtain ⟨rc, -, hj, hk⟩ := R.noted.runs j n rid o e
  have same : r.func.records = f.records ∧ r.func.known = f.known := ⟨congrArg (·.records) R.twin.same, congrArg (·.known) R.twin.same⟩
  have kn : r.known rid (o.program (X.layout o)) = knownAt f B.req.prog rid := by rw [Copy.known, same.2, req]; rfl
  rw [kn, same.1, rec, Option.bind_some, fst, show r.home.fixed = s.fixed from R.copied.fixed] at gain
  replace gain : Gained rid o.crew (namedFor (knownAt f B.req.prog rid) y (s.fixed.getD 0).1 V) (s.fixed.getD 0).2 G G' := gain
  have bt := batch_iff J (rid := rid) ft.2.1
  set b := Y.lot rid o.crew
  have field {β : Type} (k : Y.firm.Front → β) (h : ∀ G x y, k { G with names := x, points := y } = k G) : k G' = k G := by rw [gain.same, h]
  have stg : G'.stage = G.stage := field (·.stage) fun _ _ _ => rfl
  have frm : G'.formed = G.formed := field (·.formed) fun _ _ _ => rfl
  have canon {a z} (at' : Y.At rid o.crew a z) : G'.names (some z) = some (namedFor (knownAt f B.req.prog rid) y (s.fixed.getD 0).1 V a z) := by
    obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 (all a z at')
    rcases gain.new z m hm with h | ⟨a', at'', rfl, -⟩
    · obtain ⟨rid', o', a', B', d, y', -, rec', fst', at'', rfl, -⟩ := R.fronts.named z m h
      obtain ⟨rfl, -, rfl⟩ := at_unique J.names at' at''
      obtain rfl : B = B' := Option.some.inj (rec.symm.trans rec')
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (fst.symm.trans fst'))
      exact hm
    · obtain ⟨-, -, rfl⟩ := at_unique J.names at' at''
      exact hm
  have old {z} (h : z ∈ s.has j) : Y.batch z ≠ b := fun q => (R.fronts.has j z h).2.2.2.1 (q ▸ lk)
  have grow {l z} (h : z ∈ s.has l) : z ∈ update s.has j (s.has j ∪ {y | o.Makes Y rid y}) l := by
    by_cases q : l = j
    · subst q; rw [update_self]; exact .inl h
    · rwa [update_of_ne q]
  have cases' {l z} (h : z ∈ update s.has j (s.has j ∪ {y | o.Makes Y rid y}) l) : z ∈ s.has l ∨ (l = j ∧ o.Makes Y rid z) := by
    by_cases q : l = j
    · subst q; rw [update_self] at h; exact h.imp_right fun h => ⟨rfl, h⟩
    · rw [update_of_ne q] at h; exact .inl h
  have pass {l b'} (h : update s.front.stage j (update (s.front.stage j) b .ready) l b' = .passed) : s.front.stage l b' = .passed := by
    rw [stage_put] at h
    split_ifs at h
    exact h
  refine { R with
    copied := { R.copied with
      has := by dsimp only; rw [R.copied.has], takers := by dsimp only; rw [R.copied.takers], stage := by dsimp only [Front.move]; rw [R.copied.stage] }
    noted := { R.noted with has := fun l z h => ?_, takers := fun b' l h => ?_ }
    stocked := { R.stocked with }
    fronts := {
      chosen := (field (·.chosen) fun _ _ _ => rfl).trans R.fronts.chosen, summed := (field (·.summed) fun _ _ _ => rfl).trans R.fronts.summed
      spoiled := (field (·.spoiled) fun _ _ _ => rfl).trans R.fronts.spoiled
      stage := fun l b' => ?_, audits := fun l b' K a h h' m => grow (R.fronts.audits l b' K a (pass h) h' m)
      chose := fun l b' h => R.fronts.chose l b' (pass h), dealer := ⟨fun q => ?_, fun q => ?_, R.fronts.dealer.2.2⟩
      named := fun z m h => ?_, has := fun l z h => ?_ }
    desks := { R.desks with named := fun z m h => ?_, marks := fun l z h => ?_ } }
  · exact (cases' h).elim (R.noted.has l z) fun h => ⟨rid, o, rc, h.2⟩
  · by_cases q : b' = b ∧ l = j
    · obtain ⟨rfl, rfl⟩ := q
      exact ⟨rid, o, rc, rfl, fun z h => by dsimp only; rw [update_self]; exact .inr h⟩
    · have : l ∈ s.takers b' := by
        by_cases w : b' = b
        · subst w
          dsimp only at h
          rw [update_self] at h
          exact (mem_insert.1 h).resolve_left fun x => q ⟨rfl, x⟩
        · dsimp only at h
          rwa [update_of_ne w] at h
      obtain ⟨rid', o', a₁, a₂, a₃⟩ := R.noted.takers b' l this
      exact ⟨rid', o', a₁, a₂, fun z h => grow (a₃ z h)⟩
  · dsimp only [Front.move]
    rw [stage_put, stage_put, stg]
    split_ifs
    · simp
    · exact R.fronts.stage l b'
  · obtain ⟨m, a₁, a₂⟩ := R.fronts.dealer.1 q
    refine ⟨m, gain.key.trans a₁, fun l => ?_⟩
    by_cases w : l = j
    · subst w; dsimp only; rw [update_self]; exact a₂ l
    · dsimp only; rw [update_of_ne w]; exact a₂ l
  · exact (hk (R.fronts.dealer.2.1 q).2).elim
  · rcases gain.new z m h with h' | ⟨a, at', rfl, pt⟩
    · obtain ⟨rid', o', a', B', d, y', a₁, a₂, a₃, a₄, a₅, a₆⟩ := R.fronts.named z m h'
      exact ⟨rid', o', a', B', d, y', a₁, a₂, a₃, a₄, a₅, fun x q => ((gain.old z m h').2 x q).trans (a₆ x q)⟩
    · exact ⟨rid, o, a, B, _, y, rc, rec, fst, at', rfl, pt⟩
  · dsimp only [Front.move]
    by_cases h₀ : z ∈ s.has l
    · obtain ⟨a₁, a₂, a₃, a₄, m, a₅, a₆, a₇⟩ := R.fronts.has l z h₀
      have ne : ¬ (l = j ∧ Y.batch z = b) := fun q => old (q.1 ▸ h₀) q.2
      rw [stage_put, if_neg ne, frm]
      by_cases w : l = j
      · subst w
        have off : ¬ ∃ a, Y.At rid o.crew a z := fun q => old h₀ ((bt z).2 q)
        rw [update_self, update_self, update_self, learn, dif_neg off]
        refine ⟨a₁, a₂, a₃, a₄, m, (gain.old z m a₅).1, a₆, fun a q => ⟨(a₇ a q).1, fun mem => ?_⟩⟩
        subst q
        rw [hφ, hψ, if_neg fun x => off (let ⟨i, _, x⟩ := (mem_request.1 x).1; ⟨i, .inl (congrArg _ x.symm)⟩),
          if_neg fun x => old h₀ (((J.fine.ok.items b).2 _).1 (mem_leaves.1 x).1), frm]
        exact (a₇ a rfl).2 mem
      · rw [update_of_ne w, update_of_ne w, update_of_ne w]
        exact ⟨a₁, a₂, a₃, a₄, m, (gain.old z m a₅).1, a₆, a₇⟩
    · obtain ⟨rfl, mk⟩ := (cases' h).resolve_left h₀
      obtain ⟨a, at', lt⟩ := id mk
      have bz := (bt z).2 ⟨a, at'⟩
      have mt := matches_new (j := l) (got := got) vo J R rc rec req fst at' mk
      rw [← res] at mt
      rw [stage_put, if_pos ⟨rfl, bz⟩, update_self, update_self, update_self, learn_at J.names _ _ at']
      refine ⟨(mem_sdiff.1 hj).2, hk, nofun, nofun, _, canon at', mt, fun x q => ⟨fun w => ?_, fun mem => ?_⟩⟩
      · exact (w.elim nofun fun w => h₀ (R.desks.marks l z w).1).elim
      subst q
      have nx : Y.name rid o.crew a = x := by
        rcases at' with q | q | q <;> cases q
        rfl
      rw [hφ, hψ, if_pos (mem_request.2 ⟨⟨a, lt, nx⟩, mem⟩), if_pos (mem_leaves.2 ⟨((J.fine.ok.items b).2 _).2 bz, mem⟩), learn_at J.names _ _ at',
        trueCommit, Front.at', canon at', Option.getD_some, remade_eq sh, claimed_eq J.fine.ok.rings mt,
        show g.left.keys x = g.right.keys x from sh.same (.inr (.inr x)) id]
      exact ⟨rfl, rfl⟩
  · have := R.desks.named z m h
    rcases z with _ | z
    exacts [gain.key.trans this, (gain.old z m this).1]
  · obtain ⟨a₁, a₂, a₃⟩ := R.desks.marks l z h
    obtain ⟨-, -, -, -, m, a₅, -⟩ := R.fronts.has l z a₁
    exact ⟨grow a₁, a₂.trans gain.key.symm, a₃.trans (a₅.trans (gain.old z m a₅).1.symm)⟩

end RobustTables.Batch.Over.Collect
