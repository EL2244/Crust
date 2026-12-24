import Coordinator.LRerun
import Coordinator.LFormB
/-! A line of calls from the start, on the specification. -/
namespace Threshold.Moulin.Out.L
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Lang Classical
noncomputable section
variable (o : Ops) (c : Lot) (P : SP) (y x : Nat → Bytes)
/-- The process after n replies, and message n + 1. -/
def stAt : Nat → SP
  | 0 => P
  | n + 1 => (call o c.U (stAt n) (entryAt n) (y n) []).2.1
def ansAt : Nat → Bytes
  | 0 => bytesOf P.nonce
  | n + 1 => outOf (call o c.U (stAt o c P y n) (entryAt n) (y n) []).1
def bindsAt : Bytes := (ansAt o c P y 1).drop ((ansAt o c P y 1).length - boundOf c P.i)
/-- The first n replies are in the record, and each followed a message. -/
structure Lined (n : Nat) : Prop where
  start : Follows o c {} P ∧ Keeps o c P c.x
  noted : ∀ u, u < n → Noted c u (y u) (x u) ∧ IsBytes (x u) ∧ 1 < (ansAt o c P y u).length
/-- The state after n replies, with the record B. -/
structure Far (n : Nat) (B : Ledger) : Prop where
  ledger : ledgerAt o c (tab n x) = some B ∧ B.round = n + 1
  fol : Follows o c B (stAt o c P y n) ∧ Keeps o c (stAt o c P y n) c.x ∧ (stAt o c P y n).i = P.i
  keys : 1 ≤ n → (stAt o c P y n).seeds = (stAt o c P y 1).seeds ∧ (stAt o c P y n).rk = (stAt o c P y 1).rk ∧
    bindsAt o c P y = bindsOf o c B P.i (stAt o c P y 1).seeds (stAt o c P y 1).rk
def Lot.plan (i : Place) (m : Nat) : Plan := if m ≤ 18 then runPlan c.R i (m - 2) c.R.places.length else c.spread i
/-- No false sum, tag or reply meets a true one on the hashes of the record F. -/
structure Quiet (F : Ledger) (z sum : Nat → Bytes) (tags shut : Bytes) : Prop where
  sums : ∀ m, m < 22 → CalmT o P (F.ths m) false (peers c.U c.hd P.i m) tags ∧ CalmS o P (F.ths m) false (peers c.U c.hd P.i m) (sum m)
  shut : CalmT o P F.rid true (c.R.places.filter (· ≠ P.i)) shut
  tied : ∀ u g g', 1 ≤ u → u ≤ 18 → (c.plan P.i (u + 1)).read (y u) = some g → (c.plan P.i (u + 1)).read (z u) = some g' →
    Bound o c F P.i (u + 1) g → Bound o c F P.i (u + 1) g' → z u = y u
end
variable {o : Ops} {c : Lot} {P Q : SP} {y x z sum : Nat → Bytes} {n u : Nat} {B F : Ledger} {tags shut : Bytes}
theorem ledger_succ : ledgerAt o c (tab (n + 1) x) = (ledgerAt o c (tab n x)).bind (note o c · (x n)) := by
  rw [ledgerAt, tab, List.range_succ, List.map_append, List.foldl_append]; rfl
theorem Lined.mono (h : Lined o c P y x n) (l : u ≤ n) : Lined o c P y x u := ⟨h.start, fun v a => h.noted v (by omega)⟩
theorem binds_same (e : F.rid = B.rid ∧ F.ns = B.ns) (i s r) : bindsOf o c F i s r = bindsOf o c B i s r := by
  unfold bindsOf Lot.nonce; rw [e.1, e.2]
theorem far_of : ∀ n, Lined o c P y x n → 1 < (ansAt o c P y n).length → ∃ B, Far o c P y x n B
  | 0, h, _ => ⟨{}, ⟨rfl, rfl⟩, ⟨h.start.1, h.start.2, rfl⟩, nofun⟩
  | n + 1, h, l => by
    obtain ⟨a1, a2, a3⟩ := h.noted n (by omega)
    obtain ⟨B, ⟨b1, b2⟩, ⟨f1, f2, f3⟩, k⟩ := far_of n (h.mono (by omega)) a3
    have e : B.round - 1 = n := by omega
    have q := follows_call f1 (y := y n) (e ▸ a1) a2
    have r := keeps_call f1 f2 (y := y n)
    rw [e] at q r
    obtain ⟨B', n1, n2⟩ := q.2.2 (.inl l)
    obtain ⟨r1, r2, r3⟩ := r l
    have fr := note_frame n1
    refine ⟨B', ⟨by rw [ledger_succ, b1]; exact n1, by omega⟩, ⟨n2, r1, r2.trans f3⟩, fun _ => ?_⟩
    cases n with
    | zero =>
      have : x 0 = y 0 := a1
      exact ⟨rfl, rfl, binds_true f1 b2 (this ▸ a2) (this ▸ n1) l⟩
    | succ n =>
      obtain ⟨k1, k2, k3⟩ := k (by omega)
      exact ⟨(r3 (by omega)).1.trans k1, (r3 (by omega)).2.trans k2, k3.trans (binds_same (fr.2.2.2 (by omega)) ..).symm⟩
/-- A later record keeps the hashes. -/
theorem ledger_keeps (hB : ledgerAt o c (tab u x) = some B) (r : B.round = u + 1) : ∀ n F, u ≤ n → ledgerAt o c (tab n x) = some F →
    F.round = n + 1 ∧ (∀ m, m ≤ u + 1 → F.ths m = B.ths m) ∧ (1 ≤ u → F.rid = B.rid)
  | 0, F, l, h => by
    obtain rfl : u = 0 := by omega
    cases hB.symm.trans h; exact ⟨r, fun _ _ => rfl, fun _ => rfl⟩
  | n + 1, F, l, h => by
    by_cases e : u = n + 1
    · subst e; cases hB.symm.trans h; exact ⟨r, fun _ _ => rfl, fun _ => rfl⟩
    rw [ledger_succ] at h
    obtain ⟨G, g1, g2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨a1, a2, a3⟩ := ledger_keeps hB r n G (by omega) g1
    obtain ⟨f1, -, f3, f4⟩ := note_frame g2
    exact ⟨by omega, fun m a => (f3 m (by omega)).trans (a2 m a), fun a => (f4 (by omega)).1.trans (a3 a)⟩
theorem CalmS.to {t w G s} (h : CalmS o P t w G s) (e : Q.i = P.i ∧ Q.pk = P.pk) : CalmS o Q t w G s := by
  unfold CalmS sumKey at *; rw [e.1, e.2]; exact h
theorem CalmT.to {t w G s} (h : CalmT o P t w G s) (e : Q.i = P.i ∧ Q.pk = P.pk) : CalmT o Q t w G s :=
  ⟨h.1.to e, by rw [e.1, e.2]; exact h.2⟩
theorem Far.same (s : Lined o c P y x u) (h : Far o c P y x n B) : (stAt o c P y n).i = P.i ∧ (stAt o c P y n).pk = P.pk :=
  ⟨h.fol.2.2, h.fol.2.1.pk.1.trans s.start.2.pk.1.symm⟩
theorem last_form (h : Lined o c P y x n) (hF : ledgerAt o c (tab n x) = some F) (q : Quiet o c P y F z sum tags shut) {binds : Bytes}
    (hb : 1 ≤ n → binds = bindsAt o c P y) : ¬ Unformed o c F P.i false (ansAt o c P y n) tags binds := by
  cases n with
  | zero =>
    cases hF
    have l : (ansAt o c P y 0).length = 64 := length_bytesOf _
    intro k
    have k := k.2.2
    rw [if_neg Bool.false_ne_true, if_neg (by omega), if_pos rfl] at k
    exact k l
  | succ n =>
    obtain ⟨a1, a2, a3⟩ := h.noted n (by omega)
    obtain ⟨B, f⟩ := far_of n (h.mono (by omega)) a3
    rw [ledger_succ, f.ledger.1] at hF
    have e : B.round - 1 = n := by have := f.ledger.2; omega
    have fr := note_frame (show note o c B (x n) = some F from hF)
    have k := form_true f.fol.1 f.fol.2.1 (y := y n) (e ▸ a1) a2 hF (tags := tags) (binds := binds) (fun a => by
      obtain ⟨k1, k2, k3⟩ := f.keys (by omega)
      rw [hb (by omega), k1, k2, k3, f.fol.2.2]) (by rw [f.fol.2.2]; exact (q.sums _ (by omega)).1.to (f.same h))
    rwa [e, f.fol.2.2] at k
/-- The true reply to round u + 1 is tied to the record. -/
theorem true_bound (h : Lined o c P y x n) (l : 1 < (ansAt o c P y n).length) (hF : Far o c P y x n F) (h1 : 1 ≤ u) (h2 : u < n) (h3 : u ≤ 18) :
    ∃ B, Far o c P y x u B ∧ 1 < (ansAt o c P y (u + 1)).length ∧ F.rid = B.rid ∧ F.ths (u + 1) = (stAt o c P y u).th ∧
      F.ths (u + 2) = (stAt o c P y (u + 1)).th ∧ ∃ g, (c.plan P.i (u + 1)).read (y u) = some g ∧ Bound o c F P.i (u + 1) g := by
  have l1 : 1 < (ansAt o c P y (u + 1)).length := if e : u + 1 = n then e ▸ l else (h.noted _ (by omega)).2.2
  obtain ⟨B, f⟩ := far_of u (h.mono (by omega)) (h.noted u h2).2.2
  obtain ⟨B', f'⟩ := far_of (u + 1) (h.mono h2) l1
  obtain ⟨-, k1, k2⟩ := ledger_keeps f.ledger.1 f.ledger.2 n F (by omega) hF.ledger.1
  obtain ⟨-, k3, -⟩ := ledger_keeps f'.ledger.1 f'.ledger.2 n F h2 hF.ledger.1
  have r := f.ledger.2; have r' := f'.ledger.2
  have t1 : F.ths (u + 1) = (stAt o c P y u).th := by rw [k1 _ (Nat.le_refl _), (f.fol.1.ids (by omega)).2.1, r]
  have t2 : F.ths (u + 2) = (stAt o c P y (u + 1)).th := by rw [k3 _ (Nat.le_refl _), (f'.fol.1.ids (by omega)).2.1, r']
  have en : entryAt u = .step := if_neg (by omega)
  obtain ⟨-, g, g1, -, g2⟩ := reply_bound f.fol.1 f.fol.2.1 (y := y u) (by omega) (F := F) (r ▸ t1) (by rw [r, t2, stAt, en]) (by rw [← en]; exact l1)
  rw [r, f.fol.2.2] at g1 g2
  exact ⟨B, f, l1, k2 h1, t1, t2, g, g2, g1⟩
theorem last_load (h : Lined o c P y x n) (l : 1 < (ansAt o c P y n).length) (hF : Far o c P y x n F) (q : Quiet o c P y F z sum tags shut) {sym : Bytes} :
    ¬ Unloaded o c F P.i (z 18) (sum 20) (ansAt o c P y n) sym := fun k => by
  obtain rfl : n = 19 := by have := k.1; have := hF.ledger.2; omega
  obtain ⟨B, f, -, -, -, -, g, g1, g2⟩ := true_bound (u := 18) h l hF (by omega) (by omega) (by omega)
  have ⟨_, _, _, _, _, g', _, k1, k2, _⟩ := k
  rw [q.tied 18 g g' (by omega) (by omega) g1 k1 g2 k2] at k
  obtain ⟨a1, a2, -⟩ := h.noted 18 (by omega)
  have e : B.round - 1 = 18 := by have := f.ledger.2; omega
  have b := hF.ledger.1
  rw [ledger_succ, f.ledger.1] at b
  have t := load_true f.fol.1 (y := y 18) (e ▸ a1) a2 b (sum := sum 20) (sym := sym) (by rw [f.fol.2.2]; exact (q.sums 20 (by omega)).2.to (f.same h))
  rw [e, f.fol.2.2] at t
  exact t k
/-- The replay stands at message u + 2, and a sum that opens gives the true bytes. -/
def At (o : Ops) (c : Lot) (P : SP) (y sum : Nat → Bytes) (F : Ledger) (u : Nat) (Y : Rerun) : Prop :=
  let a := coreOf c P.i (u + 2) (ansAt o c P y (u + 1))
  Twin (stAt o c P y (u + 1)) Y ∧ Y.i = P.i ∧ Y.tr.length = u ∧ (∀ t, Y.sealedBy o c F (sum (u + 2)) (a.take 64) = some t → t = a) ∧
    (u = 0 → ∀ hd, hd ≠ [] → Y.sealedBy o c F (sum 2) hd = some a) ∧ ((sum (u + 2)).length = 64 →
      (o.ro (.key (sum (u + 2)) (.stream (F.ths (u + 2)) P.i false))).take 64 = a.take 64 → Y.sealedBy o c F (sum (u + 2)) (a.take 64) = some a)
theorem at_first (h : Lined o c P y x n) (l : 1 < (ansAt o c P y n).length) (hF : Far o c P y x n F) (h1 : 1 ≤ n) :
    At o c P y sum F 0 ⟨P.i, (stAt o c P y 1).seeds, (stAt o c P y 1).rk, zeroOm, []⟩ := by
  have l1 : 1 < (ansAt o c P y 1).length := if e : 1 = n then e ▸ l else (h.noted _ (by omega)).2.2
  obtain ⟨B, f⟩ := far_of 1 (h.mono h1) l1
  obtain ⟨-, -, k⟩ := ledger_keeps f.ledger.1 f.ledger.2 n F h1 hF.ledger.1
  obtain ⟨t1, t2⟩ := rerun_first h.start.1 h.start.2 rfl (y := y 0) (F := F) l1 (by
    rw [k (Nat.le_refl _)]; exact (f.fol.1.ids (Nat.le_of_eq f.ledger.2.symm)).1)
  have s : ∀ hd, hd ≠ [] → Rerun.sealedBy o c F ⟨P.i, (stAt o c P y 1).seeds, (stAt o c P y 1).rk, zeroOm, []⟩ (sum 2) hd =
      some (coreOf c P.i 2 (ansAt o c P y 1)) := fun hd a => (if_neg a).trans ((if_pos rfl).trans (congrArg some t2))
  refine ⟨t1, rfl, rfl, fun t a => ?_, fun _ => s, fun _ a => s _ fun e => ?_⟩
  · by_cases e : (coreOf c P.i 2 (ansAt o c P y 1)).take 64 = []
    · rw [Rerun.sealedBy, if_pos e] at a; cases a
    · exact Option.some.inj (a.symm.trans (s _ e))
  · have := congrArg List.length (a.trans e); rw [JPf.length_take'] at this; cases this
theorem at_step (h : Lined o c P y x n) (l : 1 < (ansAt o c P y n).length) (hF : Far o c P y x n F) (q : Quiet o c P y F z sum tags shut)
    (h2 : u + 1 < n) (h3 : u < 15) {Y : Rerun} (a : At o c P y sum F u Y) : ∃ aux ok,
      (∀ Y', Y.step o c F (z (u + 1)) aux ok = some Y' → At o c P y sum F (u + 1) Y') ∧ (z (u + 1) = y (u + 1) → (Y.step o c F (z (u + 1)) aux ok).isSome) := by
  obtain ⟨B, f, l1, e1, e2, e3, g, g1, g2⟩ := true_bound (u := u + 1) h l hF (by omega) h2 (by omega)
  have r := f.ledger.2
  by_cases e : z (u + 1) = y (u + 1)
  case neg =>
    refine ⟨[], fun _ => false, fun Y' k => absurd ?_ e, fun k => absurd k e⟩
    rw [Rerun.step, if_neg (by have := a.2.2.1; omega)] at k
    obtain ⟨g', k1, k2⟩ := Option.bind_eq_some_iff.1 k
    have b : Bound o c F Y.i (Y.tr.length + 2) g' := Classical.byContradiction fun b => nomatch (if_pos fun v => b v.1).symm.trans k2
    rw [a.2.1, a.2.2.1] at k1 b
    exact q.tied (u + 1) g g' (by omega) (by omega) g1 (by rw [Lot.plan, if_pos (by omega)]; exact k1) g2 b
  obtain ⟨aux, ok, Y', s1, s2, s3, s4⟩ := rerun_step f.fol.1 f.fol.2.1 (y := y (u + 1)) (by omega) e1 (r ▸ e2) a.1 (r ▸ e3) l1
  have s5 : Y'.tr.length = u + 1 := by omega
  have s6 : Y'.i = P.i := by
    obtain ⟨B', f'⟩ := far_of (u + 2) (h.mono h2) l1
    exact s2.1.trans f'.fol.2.2
  refine ⟨aux, ok, fun Y₁ k => ?_, fun _ => by rw [e, s1]; rfl⟩
  cases (e ▸ k).symm.trans s1
  have t := sealed_true (B := F) (Y := Y') (G := peers c.U c.hd P.i (u + 3)) (sum := sum (u + 3)) (a := coreOf c P.i (u + 3) (ansAt o c P y (u + 2)))
    ⟨s6.trans f.fol.2.2.symm, fun v => by rw [v] at s5; cases s5⟩ (by rw [s5]; exact (q.sums _ (by omega)).2.to (f.same h))
    (by rw [r, f.fol.2.2] at s4; rw [s5, e3, f.fol.2.2]; exact s4)
  rw [s5, f.fol.2.2] at t
  exact ⟨s2, s6, s5, t.1, nofun, t.2⟩
end Threshold.Moulin.Out.L
