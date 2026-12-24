import LargeTables.Proof.Many.States

/-! # A start, as a change of the three functionalities -/
noncomputable section
namespace LargeTables.Run.Many
open Common Common.KeyOnly Common.Prog Finset Function Classical SeedEngine LargeTables.Setting Frame Over
open MoulinTables (Shares)
open scoped ENNReal
variable {p : Profile} {F : Frame p} {k : ℕ} (C C' : Finset p.Party) (N : ℕ) (X : F.Rules) (ν : Shares → PMF Pair) (i : Fin k) {α β : Type}

variable {X i} {s : F.Homes k} {f t w : F.setting.Func} {j : p.Party} {y : F.Order × (p.Party → F.Dg)} {rid : F.Dg} {r : Fin k}
/-- The homes after a start that was admitted. -/
def spent (s : F.Homes k) (j : p.Party) : F.Homes k := { s with ready := s.ready \ {j} }
def taken (s : F.Homes k) (j : p.Party) (y : F.Order × (p.Party → F.Dg)) (r : Fin k) : F.Homes k := { s with ready := s.ready \ {j}, owner := update s.owner y (some r) }
theorem taken_owner : (taken s j y r).owner y = some r := by simp only [taken, update_self]
def spend (f : F.setting.Func) (j : p.Party) : F.setting.Func := { f with salts := f.salts.spend j }
theorem newest_spend {a} (h : a ∈ s.ready \ {j}) (f : F.setting.Func) : (spend f j).salts.newest a = f.salts.newest a := update_of_ne h.2 ..
theorem Inv.spent (I : Inv X s f) : Inv X (spent s j) f := { I with joined := fun a n d e => ⟨(I.joined a n d e).1, (I.joined a n d e).2.1, fun h => (I.joined a n d e).2.2 h.1⟩ }
theorem Inv.spend (I : Inv X s f) : Inv X s (spend f j) := { I with }
/-- A salt may be spent in any of the three. -/
def Near (j : p.Party) (f f' : F.setting.Func) : Prop := f' = f ∨ f' = spend f j
theorem Near.newest {f'} (c : Near j f f') {a} (h : a ∈ s.ready \ {j}) : f'.salts.newest a = f.salts.newest a := by
  rcases c with rfl | rfl
  exacts [rfl, newest_spend h _]
theorem Rel.refused {l : F.Homes k × F.setting.Func} {u : Right F k} (R : Rel X i l u) {f t w} (a : Near j l.2 f) (b : Near j u.1.2 t) (c : Near j u.2.2 w) :
    Rel X i (spent l.1 j, f) ((spent u.1.1 j, t), u.2.1, w) := by
  have n₁ (x) (h : x ∈ l.1.ready \ {j}) : t.salts.newest x = f.salts.newest x := by rw [a.newest h, b.newest h, R.copy.newest x h.1]
  have n₂ (x) (h : x ∈ l.1.ready \ {j}) : w.salts.newest x = f.salts.newest x := by rw [a.newest h, c.newest h, R.part.newest x h.1]
  refine ⟨?_, R.homes, R.salts, by simp only [spent, R.ready], R.owner, R.home, ?_, ?_⟩
  · rcases a with rfl | rfl
    exacts [R.inv.spent, R.inv.spent.spend]
  · rcases a with rfl | rfl <;> rcases b with rfl | rfl <;> exact { R.copy with newest := n₁ }
  · rcases a with rfl | rfl <;> rcases c with rfl | rfl <;> exact { R.part with newest := n₂ }

section Join
variable {B : F.setting.Record} {a : F.setting.Priv}
/-- The functionality after j has joined. -/
def join (f : F.setting.Func) (j : p.Party) (rid : F.Dg) (B : F.setting.Record) (a : F.setting.Priv) : F.setting.Func :=
  { spend f j with
    joined := Setting.put (G := F.setting) f.joined j (f.salts.count j) (some rid)
    records := update f.records rid (some { B with priv := update B.priv j (some a) }) }
/-- The facts at a join. -/
structure Joins (X : F.Rules) (s : F.Homes k) (f : F.setting.Func) (j : p.Party) (y : F.Order × (p.Party → F.Dg)) (r : Fin k) (rid : F.Dg)
    (B : F.setting.Record) : Prop where
  inv : Inv X s f
  ready : j ∈ s.ready
  owner : ∀ r' ∈ s.owner y, r' = r
  name : B.x = .inl y
  old : f.records rid = some B ∨ (f.records rid = none ∧ B.first = none ∧ X.program y.1 = some B.prog)
  source : ∀ g ∈ source y.1, Owned s f r g
variable (J : Joins X s f j y r rid B)
include J
theorem Joins.free : f.joined j (f.salts.count j) = none := by
  rcases h : f.joined j (f.salts.count j) with _ | d
  · rfl
  · have := (J.inv.joined _ _ _ h).2.2 J.ready
    rw [J.inv.count] at this; omega
theorem Joins.owner_eq {d D z} (h : f.records d = some D) (e : D.x = .inl z) : (taken s j y r).owner z = s.owner z := by
  by_cases hz : z = y
  · subst hz
    obtain ⟨z', r', a₁, a₂, -⟩ := J.inv.record d D h
    cases e.symm.trans a₁
    rw [a₂, J.owner r' a₂]; exact update_self ..
  · exact update_of_ne hz ..
theorem Joins.record {d D} (e : (join f j rid B a).records d = some D) :
    (d = rid ∧ D = { B with priv := update B.priv j (some a) }) ∨ (d ≠ rid ∧ f.records d = some D) := by
  by_cases h : d = rid
  · subst h; simp only [join, update_self] at e; exact .inl ⟨rfl, (Option.some.inj e).symm⟩
  · simp only [join, update_of_ne h] at e; exact .inr ⟨h, e⟩
theorem Joins.keep {d D} (e : f.records d = some D) : ∃ D', (join f j rid B a).records d = some D' ∧ D'.x = D.x ∧ D'.first = D.first := by
  by_cases h : d = rid
  · subst h
    rcases J.old with o | o
    · cases o.symm.trans e; exact ⟨_, update_self d _ f.records, rfl, rfl⟩
    · cases o.1.symm.trans e
  · exact ⟨D, (update_of_ne h ..).trans e, rfl, rfl⟩
theorem Joins.owned {c g} : Owned (taken s j y r) (join f j rid B a) c g ↔ Owned s f c g := by
  constructor
  · rintro ⟨d, D, z, e₁, e₂, e₃, e₄⟩
    rcases J.record e₁ with ⟨rfl, rfl⟩ | ⟨-, e⟩
    · rcases J.old with o | o
      exacts [⟨d, B, z, o, e₂, J.owner_eq o e₂ ▸ e₃, e₄⟩, nomatch o.2.1.symm.trans e₄]
    · exact ⟨d, D, z, e, e₂, J.owner_eq e e₂ ▸ e₃, e₄⟩
  · rintro ⟨d, D, z, e₁, e₂, e₃, e₄⟩
    obtain ⟨D', c₁, c₂, c₃⟩ := J.keep (a := a) e₁
    exact ⟨d, D', z, c₁, c₂.trans e₂, (J.owner_eq e₁ e₂).trans e₃, c₃.trans e₄⟩
theorem Joins.runs {c b m} : Runs (taken s j y r) (join f j rid B a) c b m ↔ if b = j ∧ m = f.salts.count j then c = r else Runs s f c b m := by
  have jn : (join f j rid B a).joined b m = if b = j ∧ m = f.salts.count j then some rid else f.joined b m := put_apply ..
  unfold Runs
  rw [jn]
  split
  · constructor
    · rintro ⟨d, D, z, e₀, e₁, e₂, e₃⟩
      cases e₀
      rcases J.record e₁ with ⟨-, rfl⟩ | ⟨e, -⟩
      · cases J.name.symm.trans e₂; exact (Option.some.inj (taken_owner.symm.trans e₃)).symm
      · exact (e rfl).elim
    · rintro rfl; exact ⟨rid, _, y, rfl, update_self rid _ f.records, J.name, update_self ..⟩
  · constructor
    · rintro ⟨d, D, z, e₀, e₁, e₂, e₃⟩
      obtain ⟨D₀, h⟩ := Option.ne_none_iff_exists'.1 (J.inv.joined _ _ _ e₀).1
      obtain ⟨D', c₁, c₂, -⟩ := J.keep (a := a) h
      cases c₁.symm.trans e₁
      exact ⟨d, D₀, z, e₀, h, c₂ ▸ e₂, J.owner_eq h (c₂ ▸ e₂) ▸ e₃⟩
    · rintro ⟨d, D, z, e₀, e₁, e₂, e₃⟩
      obtain ⟨D', c₁, c₂, -⟩ := J.keep (a := a) e₁
      exact ⟨d, D', z, e₀, c₁, c₂.trans e₂, (J.owner_eq e₁ e₂).trans e₃⟩
theorem Joins.runs_of {c b m} (h : Runs s f c b m) : Runs (taken s j y r) (join f j rid B a) c b m := by
  rw [J.runs, if_neg]; · exact h
  rintro ⟨rfl, rfl⟩
  obtain ⟨_, _, _, e, -⟩ := h
  cases J.free.symm.trans e
theorem Joins.ours_iff {d D} (h : f.records d = some D) : Ours i (taken s j y r) D.x ↔ Ours i s D.x :=
  exists_congr fun _ => and_congr_right fun e => by rw [J.owner_eq h e]
theorem Joins.ours_new : Ours i (taken s j y r) B.x ↔ r = i := by
  rw [J.name]
  exact ⟨fun ⟨z, e₁, e₂⟩ => by cases e₁; exact Option.some.inj (taken_owner.symm.trans e₂), fun e => ⟨y, rfl, e ▸ update_self ..⟩⟩
theorem Joins.inv' : Inv X (taken s j y r) (join f j rid B a) := by
  have I := J.inv
  refine { I with
    record := fun d D e => ?_, made := fun g e => ?_, joined := fun b m d e => ?_, passed := fun b m g e => ?_,
    runs := fun c b m e => J.runs_of (I.runs c b m e), stage := fun c b g e => J.owned.2 (I.stage c b g e) }
  · have uq {d D} (h : f.records d = some D) : ∀ g ∈ D.first, f.made g ≠ none ∧ ∀ d' D', (join f j rid B a).records d' = some D' → D'.first = some g → d' = d := by
      intro g hg
      obtain ⟨-, -, -, -, -, -, n⟩ := I.record d D h
      refine ⟨(n g hg).1, fun d' D' e₁ e₂ => ?_⟩
      rcases J.record e₁ with ⟨rfl, rfl⟩ | ⟨-, c⟩
      · rcases J.old with o | o
        exacts [(n g hg).2 _ _ o e₂, nomatch o.2.1.symm.trans e₂]
      · exact (n g hg).2 _ _ c e₂
    rcases J.record e with ⟨rfl, rfl⟩ | ⟨-, c⟩
    · refine ⟨y, r, J.name, update_self .., ?_, fun g hg => J.owned.2 (J.source g hg), ?_⟩
      · rcases J.old with o | o
        · obtain ⟨z, -, a₁, -, a₃, -⟩ := I.record d B o
          cases J.name.symm.trans a₁; exact a₃
        · exact o.2.2
      · rcases J.old with o | o
        exacts [uq (D := B) o, fun g hg => nomatch o.2.1.symm.trans hg]
    · obtain ⟨z, c', a₁, a₂, a₃, a₄, -⟩ := I.record d D c
      exact ⟨z, c', a₁, (J.owner_eq c a₁).trans a₂, a₃, fun g hg => J.owned.2 (a₄ g hg), uq c⟩
  · obtain ⟨d, D, e₁, e₂⟩ := I.made g e
    obtain ⟨D', c₁, -, c₃⟩ := J.keep (a := a) e₁
    exact ⟨d, D', c₁, c₃.trans e₂⟩
  · replace e : (if b = j ∧ m = f.salts.count j then some rid else f.joined b m) = some d := (put_apply ..).symm.trans e
    split at e
    · next c =>
      obtain ⟨rfl, rfl⟩ := c; cases e
      exact ⟨by simp only [join, update_self]; nofun, by rw [I.count]; exact le_rfl, fun h => (h.2 rfl).elim⟩
    · obtain ⟨e₁, e₂, e₃⟩ := I.joined b m d e
      obtain ⟨D, h⟩ := Option.ne_none_iff_exists'.1 e₁
      obtain ⟨D', c₁, -⟩ := J.keep (a := a) h
      exact ⟨by rw [c₁]; nofun, e₂, fun h => e₃ h.1⟩
  · obtain ⟨d, D, e₁, e₂, e₃⟩ := I.passed b m g e
    obtain ⟨D', c₁, -, c₃⟩ := J.keep (a := a) e₂
    refine ⟨d, D', (put_apply ..).trans ((if_neg ?_).trans e₁), c₁, c₃.trans e₃⟩
    rintro ⟨rfl, rfl⟩; cases J.free.symm.trans e₁
theorem Joins.copy (c : Copy i s f t) {B' a'} (al : Alike B' B) (eq : r ≠ i → B' = B ∧ a' = a) :
    Copy i (taken s j y r) (join f j rid B a) (join t j rid B' a') := by
  refine { c with newest := fun b h => ?_, joined := ?_, records := fun d => ?_, made := fun g => ?_ }
  · exact (newest_spend h t).trans ((c.newest b h.1).trans (newest_spend h f).symm)
  · simp only [join, c.joined, c.count]
  · simp only [join, update_apply]
    split
    · refine .some ⟨⟨al.1, al.2.1, al.2.2.1, fun b => ?_⟩, fun h => ?_⟩
      · simp only [update_apply]; split
        exacts [rfl, al.2.2.2 b]
      · obtain ⟨rfl, rfl⟩ := eq fun e => h (J.ours_new.2 e |> (al.1 ▸ ·)); rfl
    · have := c.records d
      generalize hb : f.records d = b, t.records d = b' at this
      cases this with
      | none => exact .none
      | some h => exact .some ⟨h.1, fun o => h.2 fun o' => o (h.1.1 ▸ (J.ours_iff hb).2 (h.1.1 ▸ o'))⟩
  · rw [J.owned]; exact c.made g
theorem Joins.filter_eq (d) : ((f.records d).filter fun D => Ours i (taken s j y r) D.x) = (f.records d).filter fun D => Ours i s D.x := by
  rcases h : f.records d with _ | D
  · rfl
  · simp only [Option.filter_some, J.ours_iff h]
theorem Joins.passed_free : f.passed j (f.salts.count j) = none := by
  rcases h : f.passed j (f.salts.count j) with _ | g
  · rfl
  · obtain ⟨_, _, e, -⟩ := J.inv.passed _ _ _ h; cases J.free.symm.trans e
theorem Joins.part_passed (c : Part i s f w) (b m) : w.passed b m = if Runs (taken s j y r) (join f j rid B a) i b m then f.passed b m else none := by
  rw [c.passed, J.runs]
  by_cases h : b = j ∧ m = f.salts.count j
  · obtain ⟨rfl, rfl⟩ := h; simp only [J.passed_free, ite_self]
  · simp only [h, if_false]
theorem Joins.skip (c : Part i s f w) (hr : r ≠ i) : Part i (taken s j y r) (join f j rid B a) w := by
  refine { c with newest := fun b h => ?_, joined := fun b m => ?_, passed := J.part_passed c, records := fun d => ?_, made := fun g => ?_ }
  · exact (c.newest b h.1).trans (newest_spend h f).symm
  · rw [c.joined, J.runs]
    simp only [join, put_apply]
    by_cases h : b = j ∧ m = f.salts.count j
    · obtain ⟨rfl, rfl⟩ := h; simp only [J.free, ite_self, and_self, if_true, hr.symm, if_false]
    · simp only [h, if_false]
  · rw [c.records]
    simp only [join, update_apply]
    split
    · next e =>
      subst e
      rw [Option.filter_some, if_neg (by simpa using fun h => hr (J.ours_new.1 h))]
      rcases J.old with o | o
      · rw [o, Option.filter_some, if_neg (by simpa using fun h => hr (J.ours_new.1 ((J.ours_iff o).2 h)))]
      · rw [o.1]; rfl
    · exact (J.filter_eq d).symm
  · rw [J.owned]; exact c.made g
end Join
theorem Joins.part {B a} (J : Joins X s f j y i rid B) (c : Part i s f w) : Part i (taken s j y i) (join f j rid B a) (join w j rid B a) := by
  refine { c with newest := fun b h => ?_, joined := fun b m => ?_, passed := J.part_passed (w := w) c, records := fun d => ?_, made := fun g => ?_ }
  · exact (newest_spend h w).trans ((c.newest b h.1).trans (newest_spend h f).symm)
  · rw [J.runs]
    simp only [join, put_apply, c.count, c.joined]
    by_cases h : b = j ∧ m = f.salts.count j <;> simp only [h, if_true, if_false, and_self]
  · simp only [join, update_apply]
    split
    · rw [Option.filter_some, if_pos (by simpa using J.ours_new.2 rfl)]
    · exact (c.records d).trans (J.filter_eq d).symm
  · rw [J.owned]; exact c.made g

end LargeTables.Run.Many
