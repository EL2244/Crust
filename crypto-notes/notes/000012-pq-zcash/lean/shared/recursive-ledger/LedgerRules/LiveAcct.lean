import LedgerRules.LiveBuild
import LedgerRules.Press
import LedgerRules.QuorumRowsSound
/-! Accounts: the card is a function of the seed and the roster; enrolled devices press built plans; t presses meet the policy. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits
open List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {KL : W → W × W} {r d : Nat} {sd : W} {Au : Auth}
  {ks nk x q ck} {p : Plan W} {all f rg}
/-- a device that gets the card with its tag signs a built plan of the account, with no memory -/
theorem press_ok (hP : P.Ok) (b : Built o P Au ks nk x q ck p all f rg) {c : Card W} (au : (ks (0, 0)).au = c.avk o d sd)
    (ne : q.ins ≠ []) {chk ls ln} (k : chk (c.avk o d sd) (c.view o sd) p.q = some ls) (n : ls.length = (p.q.paid o P).length) :
    p.au = c.avk o d sd ∧ press o P d sd chk c (c.tag o d sd) ln p.q =
      some (p.q.display o P, ls.map fun y => { y with kept := c.own o P ln p.q && y.kept }, [(c.key, p.q.msg o P)]) := by
  have a := b.au.resolve_right fun h => ne h.1
  have b' : Built o P byWord ks nk x q ck p all f rg := { b with au := .inl a }
  exact ⟨a.2.2.trans au, by simp [press, Card.ok, k, n, guard, b'.sign hP (sd := c.avk o d sd) (chk := fun _ _ => true) au fun _ => rfl, a.2.1]⟩
/-- the press answers once the lane section opens -/
theorem pressN_ok (hP : P.Ok) (b : Built o P Au ks nk x q ck p all f rg) {c : Card W} (au : (ks (0, 0)).au = c.avk o d sd)
    (ne : q.ins ≠ []) {chk ls ln} (k : chk (c.avk o d sd) (c.view o sd) p.q = some ls) (n : ls.length = (p.q.paid o P).length)
    {R : Reads W} {y s} (e : R.surplus o P p.q.hd y = some s) :
    ∃ r, pressN o P d sd R chk c (c.tag o d sd) ln p.q y = some (r, some (y, s)) ∧ r.2.2 = [(c.key, p.q.msg o P)] := by
  simp [pressN, hP.on, b.ok.fee hP, e, (press_ok hP b au ne k n).2, Option.filter, (b.disp hP).2.1]
/-- a deposit is shown and needs no pool signature of the account -/
theorem press_deposit (hP : P.Ok) (b : Built o P Au ks nk x q ck p all f rg) {c : Card W} (ne : q.ins = []) {chk ls ln}
    (k : chk (c.avk o d sd) (c.view o sd) p.q = some ls) (n : ls.length = (p.q.paid o P).length) {R : Reads W} {y s}
    (e : R.surplus o P p.q.hd y = some s) : ∃ r, pressN o P d sd R chk c (c.tag o d sd) ln p.q y = some (r, some (y, s)) ∧ r.2.2 = [] := by
  have t := (b.au.resolve_left fun h => h.1 ne).2.1
  have g := b.ok.sign hP (Au := byWord) (sd := c.avk o d sd) (chk := fun _ _ => true) (fun u => by rw [t] at u; cases u)
    (Int.le_of_eq ((b.disp hP).2.2.2.2.1.trans b.hd.1.symm)) fun _ => rfl
  simp [pressN, press, Card.ok, guard, hP.on, b.ok.fee hP, e, k, n, g, t, Option.filter, (b.disp hP).2.1]
/-- the signature premise of version and live_end -/
def Met (o : Ops W) (P : Par) (r d : Nat) (au msg : W) (keys : List W) : Prop := ∃ sig,
  (sig.map Row.shape = (quorum r d).shape ∧ P.ok ((quorum r d).met (val o) au msg sig) = true) ∧
  ∀ y ∈ (quorum r d).ports (val o) au msg sig, y.1 ∈ keys ∧ y.2 = msg
theorem met_of (Q : Quo W) (s : List Nat) (msg) (rl : r < 2 ^ 64) (dl : d ≤ 64) (n : Q.ks.length ≤ 2 ^ d) (ne : s ≠ [])
    (a : ∀ i ∈ s, i < Q.ks.length) (t : Q.t.toNat ≤ s.length) (b : s.length ≤ r) (up : s.Pairwise (· < ·)) :
    Met o P r d (Q.au o d) msg (s.map fun i => (Q.ks.getD i (zero o, zero o)).1) :=
  let ⟨e, m, k⟩ := Safe.quorum_full (o := o) Q s msg rl dl n ne a t b up
  ⟨_, ⟨e, all_eq_true.2 fun c g => by rw [m c g, Bool.or_true]⟩, fun y g => let ⟨i, u, v⟩ := k y g; v ▸ ⟨mem_map.2 ⟨i, u, rfl⟩, rfl⟩⟩
/-- single account i: Enrol always answers, from the seed alone, and its one press meets the policy -/
theorem single_live {i} (h : i < 256) (LZ) (msg) (r0 : 0 < r) (rl : r < 2 ^ 64) (dl : d ≤ 64) : ∃ c,
    enrol1 o P KL d sd i LZ = some (c, c.tag o d sd) ∧ Met o P r d (c.avk o d sd) msg [c.key] :=
  ⟨_, if_pos (by simp [h]), met_of ⟨1, [KL _], _⟩ [0] msg rl dl Nat.one_le_two_pow nofun (by simp) (Nat.le_refl 1) r0 (by simp)⟩
/-- shared account: any t members, at rising places s, meet the policy of an enrolled roster -/
theorem shared_live (hP : P.Ok) {R c en} (h : enrol o P KL r d sd R = some (c, en)) (msg) (rl : r < 2 ^ 64) (dl : d ≤ 64) {s : List Nat}
    (a : ∀ i ∈ s, i < R.ks.length) (t : s.length = R.t.toNat) (up : s.Pairwise (· < ·)) :
    en = c.tag o d sd ∧ Met o P r d (c.avk o d sd) msg (s.map fun i => (R.ks.getD i (zero o, zero o)).1) := by
  simp only [enrol, Roster.cks, hP.on, all_cons, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, Option.ite_none_right_eq_some] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨t0, _⟩, t1⟩, _⟩, n⟩, _⟩, _⟩, e⟩ := h
  cases e
  exact ⟨rfl, met_of (R.quo o) s msg rl dl n (fun z => by subst z; exact absurd (UInt64.lt_iff_toNat_lt.1 t0) (t ▸ by decide)) a
    (Nat.le_of_eq t.symm) (t ▸ t1) up⟩
end LedgerRules.ChainCircuits
