import LedgerRules.SafeEndStatement
import LedgerRules.LanePort
/-! The node (checkNode) under a schedule; what it asked of the lane; total supply. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam
section
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Lb : LaneB W)
/-- the lane accepted these blocks, with these lane bytes (newest first) -/
inductive LaneRun : List Bytes → List (Blk W × List (Mt W)) → Lb.S → Prop
  | nil : LaneRun [] [] Lb.init
  | cons {ls ch l lb b l'} : LaneRun ls ch l → Lb.block l ch.length lb (b.1.heads o P) b.2 = .ok l' → LaneRun (lb :: ls) (b :: ch) l'
/-- Funding, step by step. out l: value held outside the pool, fees taken included; iss n: issuance at height n;
    I: the lane's invariant; ok: lane bytes off collisions and forgeries. -/
def LaneFunds (I : Lb.S → Prop) (ok : Bytes → Prop) (out : Lb.S → Int) (iss : Nat → Nat) : Prop :=
  I Lb.init ∧ ∀ l n lb hs (ms : List (Mt W)) l', I l → ok lb → Lb.block l n lb hs ms = .ok l' → I l' ∧
    out l' + ((ms.map (·.2.2.toNat)).sum : Nat) ≤ out l + (hs.map fun h => h.vbal + (h.fee : Int)).sum + (iss n : Nat)
variable {o P Lb}
/-- outside value + the pool's counter never pass what was issued -/
theorem LaneRun.total {ls ch l I ok out iss} (h : LaneRun o P Lb ls ch l) (f : LaneFunds Lb I ok out iss) (k : ∀ x ∈ ls, ok x) :
    I l ∧ out l + counter ch ≤ out Lb.init + (((range ch.length).map iss).sum : Nat) := by
  induction h with
  | nil => exact ⟨f.1, by simp [counter, mints, bodies]⟩
  | cons _ a ih =>
    obtain ⟨i, ih⟩ := ih fun x m => k x (.tail _ m)
    refine (f.2 _ _ _ _ _ _ i (k _ (.head _)) a).imp_right fun this => ?_
    simp only [counter, mints, bodies, Blk.heads, map_cons, reverse_cons, flatMap_append, flatMap_singleton, map_append, sum_append, length_cons,
      range_succ, map_map, Function.comp_def, map_nil, sum_cons, sum_nil] at ih this ⊢
    omega
/-- Total supply on words: outside value + live honest notes never pass what was issued -/
theorem Words.total {Hs Sg J ch Hn Lg} {out all : Int} (w : Words o P Hs Sg J ch Hn Lg) (f : out + counter ch ≤ all)
    {u} (s : u ⊆ Hn) (n : (u.map (·.2)).Nodup) (g : ∀ x ∈ u, x.2.cm o ∈ leafs o ch ∧ ∀ g ∈ pairsOf ch, x.hit o P Hs J g = false) :
    out + ((u.map (·.2.v.toNat)).sum : Nat) ≤ all := by
  have := w.short u s n g; omega
end
/-- blocks (header, lane bytes, pool bytes) accepted in turn by checkNode, newest first -/
inductive AcceptedN (o : Ops W4) (P : Par) (Hs : Hist) (sch : Sched) (L : Nat → Lim) (Lb : LaneB W4) (Check : Nat → List W4 → Bytes → Bool) :
    List (((W4 × W4) × W4) × Bytes × Bytes) → List (Blk W4 × List (Mt W4)) → St W4 (Hs.S W4) × Lb.S → Prop
  | nil : AcceptedN o P Hs sch L Lb Check [] [] (genesis o P Hs, Lb.init)
  | cons {xs ch s x b s'} : AcceptedN o P Hs sch L Lb Check xs ch s →
      checkNode (P.re (sch s.1.n).1) o (Hs.re (sch s.1.n).2) (L s.1.n) Lb (Check s.1.n) s x.1 x.2.1 x.2.2 = .ok (s', b) →
      AcceptedN o P Hs sch L Lb Check (x :: xs) (b :: ch) s'
theorem AcceptedN.split {o P Hs L Lb Check xs ch s} {F : Fam o P Hs} (h : AcceptedN o P Hs F.sch L Lb Check xs ch s) :
    AcceptedO o P Hs F.sch L lane_ Check (xs.map (·.2.2)) ch s.1 ∧ LaneRun o P Lb (xs.map (·.2.1)) ch s.2 := by
  induction h with
  | nil => exact ⟨.nil, .nil⟩
  | @cons _ ch s _ _ _ _ a ih =>
    obtain ⟨a, c⟩ := checkNode_inv _ _ _ _ _ a
    have n : s.1.n = ch.length := by simpa using ih.1.toNode.split.1.n F.sch_ok
    exact ⟨.cons ih.1 a, .cons ih.2 (n ▸ c)⟩
variable {net chid pk Kp P a} {v : Nat → Dial} (k : DialOk P v) {Ver : W4 × W4 → Prop} {X : List (Ub W4)} (tr : AllTrue (famQ net chid pk Kp a k) Ver X)
  {Lb : LaneB W4} {ch : List (Blk W4 × List (Mt W4))} {s : St W4 (Win W4 × Ch W4) × Lb.S} {B : List (Call W4)} (hB : Tg B)
  {hon : Hon W4} (ho : hon.Ok a (famQ net chid pk Kp a k))
include tr hB ho
/-- The end, for the node. The lane owes Fresh on its own run, off collisions among its calls. -/
theorem whole_N {L Check xs} (h : AcceptedN (opsQuadK net chid pk Kp) P ((v 0).h P) (famQ net chid pk Kp a k).sch L Lb Check xs ch s) :
    let o := opsQuadK net chid pk Kp; let F := famQ net chid pk Kp a k; let J := P.x ch.length + 2
    let C := clear1 F ch ++ (stmtC (o := o) F.at' L ch ++ B ++ hon.calls a F J)
    (NC o.H (zero o) B → LaneRun o P Lb (xs.map (·.2.1)) ch s.2 → Fresh ch) →
    (NC o.H (zero o) (C ++ X.flatMap (cl1 a F)) → Knows o F.at' L Check (xs.map (·.2.2)) ch (Ans o X L)) →
    OrBreak Kp (fun c => lanesQuad pk c.1 c.2) o.H (zero o) (clear2 F ch) X (cl2 F) (OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) C X (cl1 a F)
      (hon.Safe o P ((v 0).h P) a Ver J ch ∧ LaneRun o P Lb (xs.map (·.2.1)) ch s.2)) := fun f g =>
  (whole_bytes k tr hB ho h.split.1 fun nc => ⟨f (nc.mono fun _ q => mem_append_left _ (mem_append_right _ (mem_append_left _ (mem_append_right _ q))))
    h.split.2, g nc⟩).imp (·.imp (⟨·, h.split.2⟩))
end LedgerRules.Safe
#print axioms LedgerRules.Safe.whole_N
#print axioms LedgerRules.Safe.LaneRun.total
