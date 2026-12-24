import LargeTables.Proof.Engine.Shift.Full
import LargeTables.Proof.Engine.Tests.Kept

/-! A run reads the table on its own labels only. -/
noncomputable section
namespace LargeTables.Engine
open Finset Function Classical Common SeedEngine Setting Program
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile} {z : Pub G} {τ : Log G} {rid : G.Dg}
/-- Two tables agree on the name and the newest digest. -/
structure Near (T T' : G.Table) (rid now : G.Dg) : Prop where
  deal : T.deal rid = T'.deal rid
  mac : T.mac = T'.mac
  list : T.list = T'.list
  pad : T.pad rid = T'.pad rid
  level : T.level now = T'.level now
  blind : T.blind now = T'.blind now
theorem drafts_near {T T' : G.Table} {L : G.Live} (h : T.deal L.rid = T'.deal L.rid) (j : G.H) : L.drafts T j = L.drafts T' j := by simp only [Live.drafts, h]
theorem points_near {T T' : G.Table} {L : G.Live} (h : T.deal L.rid = T'.deal L.rid) (j : G.H) : L.points T j = L.points T' j := by
  simp only [Live.points, drafts_near h]
theorem listed_near {T T' : G.Table} {L : G.Live} (h : T.deal L.rid = T'.deal L.rid) (j : G.H) : L.listed T j = L.listed T' j := by
  funext b; simp only [Live.listed, points_near h]
theorem Near.message {T T' : G.Table} {L : G.Live} (h : Near T T' L.rid L.now) (j : G.H) : L.message T j = L.message T' j := by
  simp only [LargeTables.Setting.Live.message, drafts_near h.deal, points_near h.deal, listed_near h.deal, h.deal, h.mac, h.list, h.pad, h.level, h.blind]
theorem Near.tests {T T' : G.Table} {L : G.Live} (h : Near T T' L.rid L.now) (j : G.H) (e : G.Reply) : Tests L T j e = Tests L T' j e := by
  cases e <;> simp only [Tests, Live.Holds, listed_near h.deal, h.mac, h.list]
theorem as_rid (p : Past G) (a : Bool) (j : G.H) : (p.as C' a j).rid = p.L.rid := by cases a <;> rfl
theorem as_now (p : Past G) (a : Bool) (j : G.H) : (p.as C' a j).now = p.L.now := by cases a <;> rfl
theorem as_prog (p : Past G) (a : Bool) (j : G.H) : (p.as C' a j).prog = p.L.prog := by cases a <;> rfl
theorem as_slices (p : Past G) (a : Bool) (j : G.H) : (p.as C' a j).slices = p.L.slices := by cases a <;> rfl
theorem mix_deal {t s : G.Table} (h : s.deal rid = 0) (k : G.Table) : (Table.mix C C' (t + s) k).deal rid = (Table.mix C C' t k).deal rid := by
  funext x; simp [LargeTables.Setting.Table.mix, h]
theorem Meets.near {s : G.Table} (F : Facts C X z τ) (m : Meets z rid s 0) {j p} (hp : z.past rid j = some p) {k : ℕ} (hk : k ≤ p.L.taken) (t kn : G.Table) :
    Near (Table.mix C C' (t + s) kn) (Table.mix C C' t kn) rid (p.upto k).L.now := by
  obtain ⟨n, a, -, -, ok, -⟩ := Tests.past_ok F hp
  have l := m.late j p hp (pubs p.L.prog k) (by rw [ok.shape.2.2.1, ok.shape.2.1]; exact Tests.pubs_mono _ hk)
  refine ⟨mix_deal m.deal kn, ?_, ?_, ?_, ?_, ?_⟩
  · funext u g i l; simp [LargeTables.Setting.Table.mix, m.mac.1]
  · funext u g i l; simp [LargeTables.Setting.Table.mix, m.mac.2]
  · funext x; simp [LargeTables.Setting.Table.mix, m.pad]
  · funext x; simp [LargeTables.Setting.Table.mix, Past.upto, l.1]
  · funext x; simp [LargeTables.Setting.Table.mix, Past.upto, l.2]
theorem Snap.Before.rid_eq {S : Snap G} (F : Facts C X z τ) (B : S.Before z rid) {l p} (h : S.runs l = some p) : p.L.rid = rid := by
  obtain ⟨p', hp', -, e, -⟩ := B l p h
  obtain ⟨-, -, -, -, -, r⟩ := Tests.past_ok F hp'
  rw [e]; exact r
theorem Snap.Before.points {S : Snap G} (F : Facts C X z τ) (B : S.Before z rid) {s : G.Table} (h : s.deal rid = 0) (a : Bool) (t : G.Table) :
    S.points C C' a (t + s) = S.points C C' a t := by
  funext l; simp only [Snap.points]
  rcases e : S.runs l with _ | p
  · rfl
  · exact points_near (by rw [as_rid, Snap.Before.rid_eq F B e]; exact mix_deal h _) l
theorem digest_cases (p : Past G) (i : ℕ) : i ≤ p.trail.length ∨ p.digest i = p.digest 0 := by
  refine (le_or_gt i p.trail.length).imp_right fun h => ?_
  simp only [Past.digest, if_true]; split_ifs
  exacts [rfl, List.getD_eq_default _ _ (by omega)]
/-- A digest belongs to one name. -/
theorem Facts.digest_rid (F : Facts C X z τ) {rid rid' j l p p' i i'} (hp : z.past rid j = some p) (hp' : z.past rid' l = some p')
    (e : p.digest i = p'.digest i') : rid = rid' := by
  obtain ⟨n, a, -, h, -, r⟩ := Tests.past_ok F hp
  obtain ⟨n', a', -, h', -, r'⟩ := Tests.past_ok F hp'
  rw [← r, ← r']
  rcases digest_cases p i with c | c <;> rcases digest_cases p' i' with c' | c'
  exacts [(F.views _ _ _ _ _ _ _ _ _ _ h h' c c' e).2.1, (F.views _ _ _ _ _ _ _ _ _ _ h h' c (Nat.zero_le _) (e.trans c')).2.1,
    (F.views _ _ _ _ _ _ _ _ _ _ h h' (Nat.zero_le _) c' (c.symm.trans e)).2.1,
    (F.views _ _ _ _ _ _ _ _ _ _ h h' (Nat.zero_le _) (Nat.zero_le _) (c.symm.trans (e.trans c'))).2.1]
theorem spare_honest {l₁ : G.H} (h : l₁ ∉ C) (k i : ℕ) (g : G.Dg) : spare C z rid k i g l₁ ∉ C := by
  unfold spare; split_ifs with c; exacts [c.choose_spec.1, h]
end LargeTables.Engine
