import CompactSync.SyncingNode
import CompactSync.CompactSyncSound
import LedgerRules.NodeChains
/-! The syncing node's chains are chains of ChainC, and runs of the lane (twin of AccN.acc, AccN.lane); live chains are Syn chains. -/
namespace CompiledCircuits
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam List
variable {I : Inst} {P : Par} {Hs : Hist} {L : Lim} {Lb : LaneB W4} {Ck : StmTop W4 × LedgerRules.Bytes → Bool}
variable (I P Hs L Lb Ck) in
inductive SynN : List LedgerRules.Bytes → List (Blk W4 × List (Mt W4)) → St W4 (Hs.S W4) × Lb.S → List (StmTop W4 × LedgerRules.Bytes) → Prop
  | nil : SynN [] [] (genesis I.o P Hs, Lb.init) []
  | file {ls ch s A deep g cap G xs r} : SynN ls ch s A → fileN I.o P Hs L Lb Ck deep g cap G s xs = some r →
      SynN ((xs.map (·.2.2)).reverse ++ ls) (r.1.ch ++ ch) (r.1.s.1, r.2) (r.1.asked ++ A)
  | undo {lb ls b ch s s0 A} : SynN (lb :: ls) (b :: ch) s A → (archS I.o P Hs (fun _ => (P, Hs)) (ch.map (mb I.o))).st = s0.1 → LaneRun I.o P Lb ls ch s0.2 → SynN ls ch s0 A
theorem toOpt {ε α} {x : Except ε α} {a} (h : x.toOption = some a) : x = .ok a := by cases x <;> cases h; rfl
theorem fileN_ok {o deep g cap G s xs r} (h : fileN o P Hs L Lb Ck deep g cap G s xs = some r) : file o P Hs L lane_ Ck G (s.1, ()) (xs.map (·.1)) = .ok r.1 ∧
    r.1.ch.length = xs.length ∧ lanes o P Lb s.2 s.1.n ((xs.map (·.2)).zip r.1.ch.reverse) = some r.2 ∧ ∀ x i, xs[i]? = some x → x.1.2.1 = true → s.1.n + i < deep := by
  unfold fileN at h; split at h; swap; cases h
  rename_i c; obtain ⟨t, a, h⟩ := Option.bind_eq_some_iff.1 h
  split at h; swap; cases h
  rename_i d; obtain ⟨l, b, rfl⟩ := Option.map_eq_some_iff.1 h
  refine ⟨toOpt a, of_decide_eq_true (Bool.and_eq_true_iff.1 d).1, b, fun x i e k => ?_⟩
  have := all_eq_true.1 (Bool.and_eq_true_iff.1 c).2 (x, i) (mem_zipIdx_iff_getElem?.2 e); simp [k] at this; exact this.1
theorem lanes_run {o} : ∀ {z l l' ls ch}, LaneRun o P Lb ls ch l → lanes o P Lb l ch.length z = some l' → LaneRun o P Lb ((z.map (·.1.2)).reverse ++ ls) ((z.map (·.2)).reverse ++ ch) l'
  | [], _, _, _, _, a, h => by cases h; exact a
  | x :: z, _, _, _, _, a, h => by
    unfold lanes at h; split at h; swap; cases h
    obtain ⟨t, b, h⟩ := Option.bind_eq_some_iff.1 h
    simpa using lanes_run (.cons a (toOpt b)) h
theorem SynN.syn {ls ch s A} (h : SynN I P Hs L Lb Ck ls ch s A) : Syn I P Hs lane_ L Ck ch s.1 A := by
  induction h with
  | nil => exact .nil
  | file _ f ih => exact .file ih (fileN_ok f).1
  | undo _ e _ ih => exact .undo ih e
theorem SynN.lane (hP : P.Ok) (N : Slot I.o P Hs) {ls ch s A} (h : SynN I P Hs L Lb Ck ls ch s A) : LaneRun I.o P Lb ls ch s.2 := by
  induction h with
  | nil => exact .nil
  | undo _ _ e => exact e
  | @file _ ch s _ _ _ _ _ xs r k f ih =>
    have n : s.1.n = ch.length := by simpa using (NodeO.split (F := .const box N hP) (k.syn.cov hP N).2.toO).1.n (const_ok hP N.toSound)
    obtain ⟨-, l, b, -⟩ := fileN_ok f
    have := lanes_run ih (n ▸ b)
    rwa [map_snd_zip (by simp [l]), reverse_reverse, show (fun x : (W4 × LedgerRules.Bytes) × Blk W4 × List Mint => x.1.2) = (·.2) ∘ Prod.fst from rfl, ← map_map, map_fst_zip (by simp [l]), map_map] at this
/-- AccTop chains are Syn chains -/
theorem AccTop.syn {Ln ch s A} (h : AccTop I P Hs Ln L Ck ch s A) : Syn I P Hs Ln L Ck ch s A := by
  induction h with
  | nil => exact .nil
  | @cons ch s A l hd x b s' _ a ih =>
    have := Syn.file (l := l) (G := []) (xs := [(hd, false, x)]) (r := ⟨s', [b], [], askedTop I.o P s b.1 x⟩) ih (by
      simp [LedgerRules.ChainCircuits.file, entry, a, Except.map, Except.bind, askedC, bind, pure, Except.pure])
    simpa using this
#print axioms SynN.syn
#print axioms SynN.lane
#print axioms AccTop.syn
end CompiledCircuits
