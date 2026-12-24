import DevicePrivacy.LedgerRules.WireOrderDefs
import DevicePrivacy.LedgerRules.FourPrivacyNotions
import DevicePrivacy.LedgerRules.PassiveMatching
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! Alike views carry over between the games' core and the wire-order core. -/
namespace DevicePrivacy.LedgerRules.Criterion.UnseenMerges
open LedgerRules.ChainCircuits LedgerRules.Priv.TallyMatch
variable {α β : Type} {S : Term → Term → Prop} {lt lt' : Term → Term → Bool} {P : Par}
abbrev eS (lt : Term → Term → Bool) (P : Par) (y : Body Term × Nat × Term) : Doc Term := .cons (.w (y.1.m (symOps lt) P)) (dEnt y)
theorem flat_eS (y) : Flat (eS lt P y) := ⟨trivial, flat_dEnt y⟩
theorem pr_eS {a b} : PR (C2 S) (eS lt P a) (eS lt' P b) ↔ ER (C2 S) a b :=
  ⟨fun h => pr_ent.1 (pr_cons.1 h).2, fun h => .cons (.w h.hd.m) (pr_ent.2 h)⟩
theorem pr_pS {a b} : PR (C2 S) (pS lt P a) (pS lt' P b) ↔ LR (ER (C2 S)) a b := pr_set.trans (pr_dl.trans (by simp only [pr_eS]))
theorem pr_bS {a b} : PR (C2 S) (bS lt P a) (bS lt' P b) ↔ LR (LR (ER (C2 S))) a b := pr_set.trans (pr_dl.trans (by simp only [pr_pS]))
theorem ti_iff {a s a' s'} (x : TI lt P a s) (y : TI lt' P a' s') : PR (C2 S) a a' ↔ PR (C2 S) s s' := by
  have l : ∀ {d k r}, PR (C2 S) d (.cons (.n k) r) → ∃ r', d = .cons (.n k) r' := fun h => by cases h with | cons u => cases u; exact ⟨_, rfl⟩
  have r : ∀ {d k r}, PR (C2 S) (.cons (.n k) r) d → ∃ r', d = .cons (.n k) r' := fun h => by cases h with | cons u => cases u; exact ⟨_, rfl⟩
  cases x <;> cases y
  · rfl
  · next n _ _ _ => exact ⟨fun h => (l h).elim fun r e => ((n r).1 e).elim, fun h => (l h).elim fun r e => ((n r).1 e).elim⟩
  · next n _ _ _ => exact ⟨fun h => (l h).elim fun r e => ((n r).2 e).elim, fun h => (l h).elim fun r e => ((n r).2 e).elim⟩
  · next n => exact ⟨fun h => (r h).elim fun r e => ((n r).1 e).elim, fun h => (r h).elim fun r e => ((n r).1 e).elim⟩
  · simp only [Doc.tup, Doc.list, pr_cons, pr_dBlk, pr_bS]
  · simp [Doc.tup, pr_cons, pr_n]
  · next n => exact ⟨fun h => (r h).elim fun r e => ((n r).2 e).elim, fun h => (r h).elim fun r e => ((n r).2 e).elim⟩
  · simp [Doc.tup, pr_cons, pr_n]
  · simp only [Doc.tup, Doc.list, pr_cons, pr_pack, pr_pS]
variable (t : StrictTotal lt') (o : OrdPair lt lt' (C2 S))
include t o
def PKr (S : Term → Term → Prop) (k k' : Pack Term) : Prop := ∃ m, LR (ER (C2 S)) k m ∧ m.Perm k'
omit t o in
theorem PKr.dp {k k'} (h : PKr S k k') : DP (C2 S) (dPack k) (dPack k') ∧ DP (C2 S) (pS lt P k) (pS lt' P k') :=
  let ⟨_, u, v⟩ := h; ⟨.set (dp_dl (u.mono fun _ _ _ _ e => (pr_ent.2 e).dp (flat_dEnt _))) (v.map _),
    .set (dp_dl (u.mono fun _ _ _ _ e => (pr_eS.2 e).dp (flat_eS _))) (v.map _)⟩
theorem wK {k k'} : PR (C2 S) ((dPack k).wire lt) ((dPack k').wire lt') ↔ PKr S k k' :=
  ⟨fun h => let ⟨m, u, v⟩ := unwireL h; ⟨m, u.mono fun a _ b _ e => pr_ent.1 ((flat_dEnt a).wire (lt := lt) ▸ (flat_dEnt b).wire (lt := lt') ▸ e), v⟩,
   fun h => wire_pr t o (h.dp (lt := lt) (lt' := lt') (P := {})).1⟩
theorem wS {k k'} : PR (C2 S) ((pS lt P k).wire lt) ((pS lt' P k').wire lt') ↔ PKr S k k' :=
  ⟨fun h => let ⟨m, u, v⟩ := unwireL h; ⟨m, u.mono fun a _ b _ e => pr_eS.1 ((flat_eS a).wire (lt := lt) ▸ (flat_eS b).wire (lt := lt') ▸ e), v⟩,
   fun h => wire_pr t o h.dp.2⟩
theorem wB {b m b' : Blk Term} (h : LR (PKr S) b m) (p : m.Perm b') : PR (C2 S) ((dBlk b).wire lt) ((dBlk b').wire lt') ∧
    PR (C2 S) ((bS lt P b).wire lt) ((bS lt' P b').wire lt') :=
  ⟨wire_pr t o (.set (dp_dl (h.mono fun _ _ _ _ e => (e.dp (lt := lt) (lt' := lt') (P := P)).1)) (p.map _)),
    wire_pr t o (.set (dp_dl (h.mono fun _ _ _ _ e => e.dp.2)) (p.map _))⟩
theorem wAll {b b' : Blk Term} : PR (C2 S) ((dBlk b).wire lt) ((dBlk b').wire lt') ↔ PR (C2 S) ((bS lt P b).wire lt) ((bS lt' P b').wire lt') :=
  ⟨fun h => let ⟨_, u, v⟩ := unwireL h; (wB t o (u.mono fun _ _ _ _ => (wK t o).1) v).2,
   fun h => let ⟨_, u, v⟩ := unwireL h; (wB (P := P) t o (u.mono fun _ _ _ _ => (wS t o).1) v).1⟩
def kd : Ev → Nat | .send .. => 1 | .block _ _ _ _ _ true _ => 2 | .block .. => 3 | .offer .. => 4 | _ => 0
theorem te_iff {i i' e e' d d' s s'} (x : TE lt P i e d s) (y : TE lt' P i' e' d' s') (k : kd e = kd e') (r : PR (C2 S) i i') :
    PR (C2 S) (d.wire lt) (d'.wire lt') ↔ PR (C2 S) (s.wire lt) (s'.wire lt') := by
  have f : ∀ {u b st u' b' st'}, i = .tup 3 [u, dBlk b, st] → i' = .tup 3 [u', dBlk b', st'] → _ := fun {_ b _ _ b' _} a c =>
    wB (P := P) (b := b) (m := b') t o (by subst a c; exact (pr_dBlk.1 (pr_cons.1 (pr_cons.1 (pr_cons.1 r).2).2).1).mono fun _ _ _ _ h => ⟨_, h, .refl _⟩) (.refl _)
  have z : ∀ {e}, (match e with | .send .. | .block .. | .offer .. => False | _ => True) → kd e = 0 := fun {e} h => by cases e <;> first | rfl | exact h.elim
  cases x <;> cases y <;> first | rfl | (rw [z ‹_›] at k; cases k) | (rename_i h; rw [z h] at k; cases k) | cases k | skip
  all_goals simp only [Doc.list, Doc.wire, pr_cons, wK t o, wS t o]
  case mine.mine => rw [wAll t o]
  case forgeNo.forgeNo a _ _ _ _ _ _ _ _ c => simp only [f a c]
  case forge.forge a _ _ _ _ _ _ _ _ _ _ c => simp only [f a c]
  all_goals (constructor <;> intro h <;> first | (cases h; done) | (cases h.2; done) | (cases h.2.2; done))
end DevicePrivacy.LedgerRules.Criterion.UnseenMerges
