import Nilas.Proof.UHandsOffFrame
import Nilas.Proof.UFrame
/-! # Step D, moves off run `u`: the layer's host -/
noncomputable section
namespace Nilas.U.Hands
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ}

/-- The desk `d` with run `u`'s record, key and slots taken from `dR`. -/
def putBack (u : ℕ) (dR d : Desk P I U) : Desk P I U :=
  { d with s := putUH u (dR.s.2.runs u) d.s, keys := update d.keys u (dR.keys u), slots := update d.slots u (dR.slots u) }
variable {u : ℕ} {dR : Desk P I U}
theorem putBack_raise (d : Desk P I U) (c f) : putBack u dR (d.raise c f) = (putBack u dR d).raise c f := by
  unfold Desk.raise putBack; split_ifs <;> rfl
/-- Two records of run `u` with one wipe give the same twins. -/
theorem twins_putU {g : State P I} {ro : Option (Run I.PK P.b)} (hw : ro.map wipe = (g.runs u).map wipe) :
    Twins (putU u ro g) ↔ Twins g := by
  have corr : ∀ (g g' : State P I), (∀ ℓ, (g.runs ℓ).map wipe = (g'.runs ℓ).map wipe) → Twins g → Twins g' := by
    intro g g' e ⟨ℓ, ℓ', r, r', hr, hr', c⟩
    have get : ∀ m q, g.runs m = some q → ∃ q', g'.runs m = some q' ∧ q'.h = q.h ∧ q'.L = q.L ∧ q'.opened = q.opened := by
      intro m q hq
      have := e m
      rw [hq] at this
      rcases h : g'.runs m with _ | q'
      · rw [h] at this; cases this
      · rw [h] at this
        have w := (Option.some.inj this).symm
        exact ⟨q', rfl, (congrArg Run.h w :), (congrArg Run.L w :), (congrArg Run.opened w :)⟩
    obtain ⟨q, eq, h1, l1, o1⟩ := get ℓ r hr
    obtain ⟨q', eq', h2, l2, o2⟩ := get ℓ' r' hr'
    refine ⟨ℓ, ℓ', q, q', eq, eq', ?_⟩
    rw [h1, h2, l1, l2, o1, o2]; exact c
  have e : ∀ ℓ, ((putU u ro g).runs ℓ).map wipe = (g.runs ℓ).map wipe := fun ℓ => by
    by_cases c : ℓ = u
    · subst c; simp only [putU, update_self]; exact hw
    · simp only [putU, update_of_ne c]
  exact ⟨corr _ _ e, corr _ _ fun ℓ => (e ℓ).symm⟩
theorem putBack_after (d : Desk P I U) (s b) (hs : (dR.s.2.runs u).map wipe = (s.2.runs u).map wipe) :
    putBack u dR (d.after s b) = (putBack u dR d).after (putUH u (dR.s.2.runs u) s) b := by
  unfold Desk.after
  rw [putBack_raise, show Twins (putUH u (dR.s.2.runs u) s).2 = Twins s.2 from propext (twins_putU hs)]
  rfl
theorem putBack_runs (d : Desk P I U) {ℓ : ℕ} (ne : ℓ ≠ u) : (putBack u dR d).s.2.runs ℓ = d.s.2.runs ℓ :=
  update_of_ne ne ..
theorem putBack_inGroup {d : Desk P I U} (hw : (dR.s.2.runs u).map wipe = (d.s.2.runs u).map wipe)
    (ℓ : ℕ) : (putBack u dR d).InGroup ℓ ↔ d.InGroup ℓ := by
  by_cases c : ℓ = u
  · subst c
    have e : (putBack ℓ dR d).s.2.runs ℓ = dR.s.2.runs ℓ := update_self ..
    unfold Desk.InGroup
    rw [e, show (putBack ℓ dR d).grp = d.grp from rfl]
    constructor
    · rintro ⟨r, hr, g⟩
      rw [hr] at hw
      rcases h : d.s.2.runs ℓ with _ | r'
      · rw [h] at hw; cases hw
      · rw [h] at hw
        have w := Option.some.inj hw
        have ep : r.p = r'.p := (congrArg Run.p w : (wipe r).p = (wipe r').p)
        have eL : r.L = r'.L := (congrArg Run.L w : (wipe r).L = (wipe r').L)
        have ei : r.i = r'.i := (congrArg Run.i w : (wipe r).i = (wipe r').i)
        exact ⟨r', rfl, by rw [← ep, ← eL, ← ei]; exact g⟩
    · rintro ⟨r, hr, g⟩
      rw [hr] at hw
      rcases h : dR.s.2.runs ℓ with _ | r'
      · rw [h] at hw; cases hw
      · rw [h] at hw
        have w := Option.some.inj hw
        have ep : r'.p = r.p := (congrArg Run.p w : (wipe r').p = (wipe r).p)
        have eL : r'.L = r.L := (congrArg Run.L w : (wipe r').L = (wipe r).L)
        have ei : r'.i = r.i := (congrArg Run.i w : (wipe r').i = (wipe r).i)
        exact ⟨r', rfl, by rw [ep, eL, ei]; exact g⟩
  · unfold Desk.InGroup; rw [putBack_runs d c]; rfl

theorem map_congr_leaves {Q : Type} {R : Q → Type} {α β : Type} {X : α → Prop} {p : Prog Q R α} {f g : α → β}
    (hp : Leaves X p) (e : ∀ a, X a → f a = g a) : f <$> p = g <$> p := by
  rw [← bind_pure_comp, ← bind_pure_comp]
  exact bind_congr_leaves hp fun a h => by simp only [e a h]
/-- A move off run `u` leaves run `u`'s record. -/
theorem keepU_boxHost (x : Move P I) {s : Held P I} {pu : Option ℕ} (hx : HostOff u pu s.2 x)
    (hg : (s.2.runs u).map (·.p) = pu) : Leaves (fun y => y.2.2.runs u = s.2.runs u) (boxHost P I U x s) := by
  have e := boxHost_putUH (U := U) (ro := s.2.runs u) x hx hg hg
  have e' : putUH u (s.2.runs u) s = s := by
    simp only [putUH, putU, update_eq_self]
  rw [e'] at e
  rw [e]
  exact Leaves.map _ (Leaves.of_forall (fun y => by simp only [putUH, putU, update_self]) _)
theorem plain_putBack (J : Set (Handle P U)) (x : Move P I) {d : Desk P I U} {pu : Option ℕ} (hx : HostOff u pu d.s.2 x)
    (hro : (dR.s.2.runs u).map (·.p) = pu) (hg : (d.s.2.runs u).map (·.p) = pu)
    (hw : (dR.s.2.runs u).map wipe = (d.s.2.runs u).map wipe) :
    plain P I J x (putBack u dR d) = (fun y => (y.1, putBack u dR y.2)) <$> plain P I J x d := by
  unfold plain
  rw [show (putBack u dR d).s = putUH u (dR.s.2.runs u) d.s from rfl, show (putBack u dR d).b = d.b from rfl,
    boxHost_putUH x hx hro hg, boxed_map, Functor.map_map, Functor.map_map]
  refine map_congr_leaves (leaves_boxed (keepU_boxHost x hx hg) J d.b) fun y hy => ?_
  rw [putBack_after _ _ _ (by rw [hy]; exact hw)]
theorem put_putBack {d : Desk P I U} {ℓ : ℕ} (ne : ℓ ≠ u) (r : Run I.PK P.b) :
    (putBack u dR d).s.put ℓ r = putUH u (dR.s.2.runs u) (d.s.put ℓ r) := put_putUH ne r
theorem keys_putBack {d : Desk P I U} {ℓ : ℕ} (ne : ℓ ≠ u) (t) :
    ({ putBack u dR d with keys := update (putBack u dR d).keys ℓ t } : Desk P I U) = putBack u dR { d with keys := update d.keys ℓ t } := by
  simp only [putBack]
  congr 1
  exact update_comm (Ne.symm ne) ..
theorem record_putBack {d : Desk P I U} (hw : (dR.s.2.runs u).map wipe = (d.s.2.runs u).map wipe)
    (c : Prop) {ℓ : ℕ} (ne : ℓ ≠ u) (n k : ℕ) : (putBack u dR d).record c ℓ n k = putBack u dR (d.record c ℓ n k) := by
  unfold Desk.record
  rw [putBack_raise, putBack_runs d ne]
  have hs : (putBack u dR d).slots ℓ = d.slots ℓ := update_of_ne ne ..
  have eg : ∀ ℓ', (putBack u dR d).InGroup ℓ' ↔ d.InGroup ℓ' := putBack_inGroup hw
  simp only [hs, eg]
  congr 1
  simp only [putBack]
  congr 1
  exact update_comm (Ne.symm ne) ..

theorem put_runs_u {ℓ : ℕ} (ne : ℓ ≠ u) (q : Held P I) (r' : Run I.PK P.b) : (q.put ℓ r').2.runs u = q.2.runs u :=
  update_of_ne (Ne.symm ne) ..
theorem openTarget_putBack {d : Desk P I U} {ℓ : ℕ} (ne : ℓ ≠ u) (hw : (dR.s.2.runs u).map wipe = (d.s.2.runs u).map wipe)
    (S ds salt sum terms) (r : Run I.PK P.b) :
    openTarget P I ℓ S ds salt sum terms r (putBack u dR d) =
      (fun y => (y.1, putBack u dR y.2)) <$> openTarget P I ℓ S ds salt sum terms r d := by
  unfold openTarget
  rw [show (putBack u dR d).b = d.b from rfl, _root_.map_bind]
  refine congrArg _ (funext fun y => ?_)
  split
  · simp only [_root_.map_bind, map_pure]
    refine congrArg _ (funext fun b => congrArg _ (funext fun off => congrArg _ (funext fun t =>
      congrArg _ (funext fun z => congrArg pure (Prod.ext rfl ?_)))))
    dsimp only
    rw [putBack_after _ _ _ (by rw [put_runs_u ne]; exact hw), put_putBack ne]
    congr 1
    simp only [putBack]
    congr 1
    exact update_comm (Ne.symm ne) ..
  · simp only [map_pure]
    rw [put_putBack ne, putBack_after _ _ _ (by rw [put_runs_u ne]; exact hw)]
theorem revealTarget_putBack {d : Desk P I U} {ℓ : ℕ} (ne : ℓ ≠ u) (hw : (dR.s.2.runs u).map wipe = (d.s.2.runs u).map wipe)
    (n salt ds sum ctx M) (r : Run I.PK P.b) :
    revealTarget P I ℓ n salt ds sum ctx M r (putBack u dR d) =
      (fun y => (y.1, putBack u dR y.2)) <$> revealTarget P I ℓ n salt ds sum ctx M r d := by
  unfold revealTarget
  rw [show (putBack u dR d).b = d.b from rfl, show (putBack u dR d).s.1 = d.s.1 from rfl, _root_.map_bind]
  refine congrArg _ (funext fun y => ?_)
  split
  · simp only [_root_.map_bind, map_pure]
    refine congrArg _ (funext fun b => congrArg _ (funext fun off => congrArg _ (funext fun x =>
      congrArg _ (funext fun z => congrArg pure (Prod.ext rfl ?_)))))
    have hp : ∀ (L : List (ℕ × Vouch × Bytes)) (r' : Run I.PK P.b),
        Held.put ((d.s.1, { (putBack u dR d).s.2 with log := L }) : Held P I) ℓ r' =
          putUH u (dR.s.2.runs u) (Held.put (d.s.1, { d.s.2 with log := L }) ℓ r') :=
      fun L r' => put_putUH (ro := dR.s.2.runs u) (s := (d.s.1, { d.s.2 with log := L })) ne r'
    dsimp only
    rw [hp, putBack_raise, putBack_after _ _ _ (by rw [put_runs_u ne]; exact hw)]
    rfl
  · simp only [map_pure]
    rw [put_putBack ne, putBack_after _ _ _ (by rw [put_runs_u ne]; exact hw)]

theorem plain_J {J J' : Set (Handle P U)} (hJ : ∀ h : Handle P U, h.1.val ≠ u → (h ∈ J ↔ h ∈ J')) (x : Move P I)
    {d : Desk P I U} {pu : Option ℕ} (hx : HostOff u pu d.s.2 x) : plain P I J x d = plain P I J' x d := by
  unfold plain
  rw [boxed_J (A := {h : Handle P U | h.1.val ≠ u}) (fun h m => hJ h m) _ (commits_boxHost x hx)]
/-- Off run `u`, the two sets of deferred handles agree where it matters. -/
theorem sets_agree {ℓ : ℕ} (ne : ℓ ≠ u) (G : Prop) :
    ∀ h : Handle P U, h.1.val ≠ u → (h ∈ (if u ≤ ℓ ∧ G then Set.univ else (∅ : Set (Handle P U))) ↔
      h ∈ (if u + 1 ≤ ℓ ∧ G then Set.univ else ofRun P U u)) := by
  intro h hh
  have e : (u ≤ ℓ ∧ G) ↔ (u + 1 ≤ ℓ ∧ G) := ⟨fun c => ⟨by omega, c.2⟩, fun c => ⟨by omega, c.2⟩⟩
  by_cases c : u + 1 ≤ ℓ ∧ G
  · simp only [if_pos c, if_pos (e.2 c), Set.mem_univ]
  · simp only [if_neg c, if_neg (fun c' => c (e.1 c')), Set.mem_empty_iff_false, false_iff]
    exact hh

theorem keepU_plain (J : Set (Handle P U)) (x : Move P I) {d : Desk P I U} {pu : Option ℕ} (hx : HostOff u pu d.s.2 x)
    (hg : (d.s.2.runs u).map (·.p) = pu) : Leaves (fun y => y.2.s.2.runs u = d.s.2.runs u) (plain P I J x d) :=
  Leaves.map _ ((leaves_boxed (keepU_boxHost x hx hg) J d.b).mono fun y hy => by
    show (d.after y.1.2 y.2).s.2.runs u = _
    rw [(holds_after d y.1.2 y.2).2]; exact hy)
theorem keepU_revealTarget {d : Desk P I U} {ℓ : ℕ} (ne : ℓ ≠ u) (r : Run I.PK P.b) (n salt ds sum ctx M) : Leaves (fun y => y.2.s.2.runs u = d.s.2.runs u) (revealTarget P I ℓ n salt ds sum ctx M r d) := by
  unfold revealTarget
  refine Leaves.bind (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _) fun y _ => ?_
  split
  · refine leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_pure ?_
    rw [raise_s, (holds_after ..).2]; exact put_runs_u ne _ _
  · refine leaves_pure ?_
    rw [(holds_after ..).2]; exact put_runs_u ne _ _
/-- The parties of run `u` in either record. -/
theorem party_of {d : Desk P I U} (hw : (dR.s.2.runs u).map wipe = (d.s.2.runs u).map wipe) :
    (dR.s.2.runs u).map (·.p) = (d.s.2.runs u).map (·.p) := by
  have := congrArg (Option.map Run.p) hw
  simp only [Option.map_map] at this
  exact this
/-- **The frame.** For a move off run `u`, the right host's program is the left one's with run `u`'s record, key and slots put
back. -/
theorem host_frame (x : Move P I) (d : Desk P I U)
    (hw : (dR.s.2.runs u).map wipe = (d.s.2.runs u).map wipe) (off : Off u x d) :
    host P I ∅ u u x (putBack u dR d) = (fun y => (y.1, putBack u dR y.2)) <$> host P I (ofRun P U u) u (u + 1) x d := by
  have hp := party_of hw
  have pl (J) (x : Move P I) (hx : HostOff u ((d.s.2.runs u).map (·.p)) d.s.2 x) :
      plain P I J x (putBack u dR d) = (fun y => (y.1, putBack u dR y.2)) <$> plain P I J x d :=
    plain_putBack J x hx hp rfl hw
  have eg : ∀ ℓ, (putBack u dR d).InGroup ℓ ↔ d.InGroup ℓ := putBack_inGroup hw
  cases x with
  | point x => simp only [host, Functor.map_map]; rfl
  | offer p L i =>
    have hn : d.s.2.next ≠ u := off
    simp only [host, show (putBack u dR d).grp = d.grp from rfl, show (putBack u dR d).s.2.next = d.s.2.next from rfl]
    have eg' : (if d.grp = none ∧ d.s.2.next = u then some (p, rank L i) else d.grp) = d.grp := if_neg (fun c => hn c.2)
    simp only [eg']
    rw [pl _ (.offer p L i) hn, Functor.map_map, Functor.map_map]
    congr 1
    · funext y
      split_ifs <;> rfl
    · refine plain_J (fun h hh => ?_) _ (show HostOff u ((d.s.2.runs u).map (·.p)) d.s.2 (.offer p L i) from hn)
      by_cases c : u + 1 ≤ d.s.2.next ∧ d.grp = some (p, rank L i)
      · rw [if_pos c, if_pos ⟨by omega, c.2⟩]
      · rw [if_neg c, if_neg (fun c' => c ⟨by omega, c'.2⟩)]
        simp only [Set.mem_empty_iff_false, false_iff]; exact hh
  | «open» ℓ S ds salt sum terms =>
    have ne : ℓ ≠ u := off
    simp only [host, putBack_runs d ne, show (putBack u dR d).s.2.corrupt = d.s.2.corrupt from rfl]
    split
    · rename_i r _
      have ec : (u ≤ ℓ ∧ (putBack u dR d).InGroup ℓ ∧ r.p ∉ d.s.2.corrupt) ↔ (u + 1 ≤ ℓ ∧ d.InGroup ℓ ∧ r.p ∉ d.s.2.corrupt) :=
        ⟨fun c => ⟨by omega, (eg ℓ).1 c.2.1, c.2.2⟩, fun c => ⟨by omega, (eg ℓ).2 c.2.1, c.2.2⟩⟩
      by_cases c : u + 1 ≤ ℓ ∧ d.InGroup ℓ ∧ r.p ∉ d.s.2.corrupt
      · rw [if_pos (ec.2 c), if_pos c, openTarget_putBack ne hw]
      · rw [if_neg (fun c' => c (ec.1 c')), if_neg c, pl _ (.open ℓ S ds salt sum terms) ne, plain_J (J := ∅) (J' := ofRun P U u)
          (fun h hh => by simp only [Set.mem_empty_iff_false, false_iff]; exact hh) _ (show HostOff u ((d.s.2.runs u).map (·.p)) d.s.2 (.open ℓ S ds salt sum terms) from ne)]
    · rw [pl _ (.open ℓ S ds salt sum terms) ne, plain_J (J := ∅) (J' := ofRun P U u)
          (fun h hh => by simp only [Set.mem_empty_iff_false, false_iff]; exact hh) _ (show HostOff u ((d.s.2.runs u).map (·.p)) d.s.2 (.open ℓ S ds salt sum terms) from ne)]
  | commit ℓ =>
    have ne : ℓ ≠ u := off
    simp only [host]
    rw [pl _ (.commit ℓ) ne]
    have ec : (u ≤ ℓ ∧ (putBack u dR d).InGroup ℓ) ↔ (u ≤ ℓ ∧ d.InGroup ℓ) := and_congr_right fun _ => eg ℓ
    simp only [ec]
    congr 1
    refine plain_J (fun h hh => ?_) _ (show HostOff u ((d.s.2.runs u).map (·.p)) d.s.2 (.commit ℓ) from ne)
    by_cases c : u + 1 ≤ ℓ ∧ d.InGroup ℓ
    · rw [if_pos c, if_pos ⟨by omega, c.2⟩]
    · rw [if_neg c, if_neg (fun c' => c ⟨by omega, c'.2⟩)]
      simp only [Set.mem_empty_iff_false, false_iff]; exact hh
  | finish ℓ ops =>
    have ne : ℓ ≠ u := off
    simp only [host]
    rw [pl _ (.finish ℓ ops) ne, Functor.map_map, Functor.map_map,
      plain_J (J := ∅) (J' := ofRun P U u) (fun h hh => by simp only [Set.mem_empty_iff_false, false_iff]; exact hh) _
        (show HostOff u ((d.s.2.runs u).map (·.p)) d.s.2 (.finish ℓ ops) from ne)]
    refine congrArg (· <$> _) (funext fun y => ?_)
    simp only [putBack_raise, putBack_runs _ ne, eg, show (putBack u dR d).keys ℓ = d.keys ℓ from update_of_ne ne ..]
    congr 2
    exact propext ⟨fun c => ⟨by omega, c.2⟩, fun c => ⟨by omega, c.2⟩⟩
  | reveal ℓ n salt ds sum ctx M =>
    have ne : ℓ ≠ u := off
    have hx : HostOff u ((d.s.2.runs u).map (·.p)) d.s.2 (.reveal ℓ n salt ds sum ctx M) := ne
    have jJ : plain P I ∅ (.reveal ℓ n salt ds sum ctx M) d = plain P I (ofRun P U u) (.reveal ℓ n salt ds sum ctx M) d :=
      plain_J (fun h hh => by simp only [Set.mem_empty_iff_false, false_iff]; exact hh) _ hx
    simp only [host, putBack_runs d ne, show (putBack u dR d).s.2.corrupt = d.s.2.corrupt from rfl]
    have er : (u ≤ ℓ ∧ (putBack u dR d).InGroup ℓ) = (u + 1 ≤ ℓ ∧ d.InGroup ℓ) :=
      propext ⟨fun c => ⟨by omega, (eg ℓ).1 c.2⟩, fun c => ⟨by omega, (eg ℓ).2 c.2⟩⟩
    have who_keep : ∀ (q : Low P I (Except Abort Seed × Desk P I U)),
        Leaves (fun y : Except Abort Seed × Desk P I U => y.2.s.2.runs u = d.s.2.runs u) q →
        Leaves (fun y : Except Abort Seed × Desk P I U => (dR.s.2.runs u).map wipe = (y.2.s.2.runs u).map wipe) q :=
      fun q h => h.mono fun y hy => by rw [hy]; exact hw
    split
    · rename_i r hr
      have ec : (u ≤ ℓ ∧ (putBack u dR d).InGroup ℓ ∧ r.p ∉ d.s.2.corrupt) ↔ (u + 1 ≤ ℓ ∧ d.InGroup ℓ ∧ r.p ∉ d.s.2.corrupt) :=
        ⟨fun c => ⟨by omega, (eg ℓ).1 c.2.1, c.2.2⟩, fun c => ⟨by omega, (eg ℓ).2 c.2.1, c.2.2⟩⟩
      rw [er]
      by_cases c : u + 1 ≤ ℓ ∧ d.InGroup ℓ ∧ r.p ∉ d.s.2.corrupt
      · rw [if_pos (ec.2 c), if_pos c, revealTarget_putBack ne hw, Functor.map_map, Functor.map_map]
        refine map_congr_leaves (who_keep _ (keepU_revealTarget ne r _ _ _ _ _ _)) fun y hy => ?_
        split_ifs
        · rw [record_putBack hy _ ne]
        · rfl
      · rw [if_neg (fun c' => c (ec.1 c')), if_neg c, pl _ _ hx, jJ, Functor.map_map, Functor.map_map]
        refine map_congr_leaves (who_keep _ (keepU_plain _ (.reveal ℓ n salt ds sum ctx M) hx rfl)) fun y hy => ?_
        split_ifs
        · rw [record_putBack hy _ ne]
        · rfl
    · rw [pl _ _ hx, jJ]
  | answer ℓ n ops =>
    have ne : ℓ ≠ u := off
    have hx : HostOff u ((d.s.2.runs u).map (·.p)) d.s.2 (.answer ℓ n ops) := ne
    simp only [host]
    rw [pl _ _ hx, plain_J (J := ∅) (J' := ofRun P U u) (fun h hh => by simp only [Set.mem_empty_iff_false, false_iff]; exact hh) _ hx,
      bind_map_left, _root_.map_bind]
    refine congrArg _ (funext fun y => ?_)
    have ea : (u ≤ ℓ ∧ (putBack u dR d).InGroup ℓ ∧ y.1.isOk) = (u + 1 ≤ ℓ ∧ d.InGroup ℓ ∧ y.1.isOk) :=
      propext ⟨fun c => ⟨by omega, (eg ℓ).1 c.2.1, c.2.2⟩, fun c => ⟨by omega, (eg ℓ).2 c.2.1, c.2.2⟩⟩
    simp only [ea]
    split_ifs
    · rw [show (putBack u dR d).slots ℓ = d.slots ℓ from update_of_ne ne ..]
      simp only [_root_.map_bind, map_pure]
    · simp only [map_pure]
  | corrupt p =>
    have hx : HostOff u ((d.s.2.runs u).map (·.p)) d.s.2 (.corrupt p) := by
      intro e
      rcases h : d.s.2.runs u with _ | r
      · rw [h] at e; cases e
      · rw [h] at e; exact off r h (Option.some.inj e)
    simp only [host]
    rw [pl _ _ hx, plain_J (J := ∅) (J' := ofRun P U u) (fun h hh => by simp only [Set.mem_empty_iff_false, false_iff]; exact hh) _ hx,
      Functor.map_map, Functor.map_map]
    refine congrArg (· <$> _) (funext fun y => ?_)
    simp only [putBack_raise]
    rfl
  | other p ctx M =>
    simp only [host]
    rw [pl _ (.other p ctx M) trivial, plain_J (J := ∅) (J' := ofRun P U u)
      (fun h hh => by simp only [Set.mem_empty_iff_false, false_iff]; exact hh) _ (show HostOff u ((d.s.2.runs u).map (·.p)) d.s.2 (.other p ctx M) from trivial)]
end Nilas.U.Hands
