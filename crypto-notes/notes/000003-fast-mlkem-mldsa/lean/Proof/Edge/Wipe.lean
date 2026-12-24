import Proof.Edge.WipeLoop
import Proof.Code.EdgeX86
import Proof.Code.EdgeA64
/-! # The functions that clear memory -/
namespace PQ.Edge
open Isa Isa.Sym PQ.Code
open Isa.Core
open Isa.X86

def loop (p : Program) (name : String) (a64 : Bool) : Loop :=
  ⟨a64, (p.labels.lookup name).getD 0, (p.labels.lookup ("L" ++ name ++ "_more")).getD 0, vectors [0] (if a64 then 4 else 8),
    [Loc.cf, Loc.zf, Loc.sf, Loc.of]⟩

def jobOf (c : Contract) (outs : List Place) (path : List Bool) : Job :=
  { entry := c.entry, regions := c.regions, aligns := c.aligns, pre := c.pre, pub := c.pub, outs, nArg := c.pub.length, steps := 0,
    uses := [], path }

theorem valid_of {env p c' f P} {j : Job} {c : Contract} {fn : Fn} (hl : Loaded env p) (ok : check p j = some (c, fn)) (uses : j.uses = [])
    (same : c' = { c with post := c'.post }) (loose : c.coarser c'.post = true)
    (h : ∀ x, P x → fn.Pre noCalls x ∧ f x = fn.eval noCalls x) : Valid env p c' f P :=
  same ▸ ((check_sound hl ok (uses ▸ uses_nil)).mono (fun x hx => (h x hx).1) fun x hx => (h x hx).2).weaken loose

def l2 := loop edge_x86 "fastpq_edge_wipe_avx2" false
def l5 := loop edge_avx512 "fastpq_edge_wipe_avx512" false
def ln := loop edge_a64 "fastpq_edge_wipe_neon" true
segment head2 edge_x86 (jobOf l2.head [] []) until "Lfastpq_edge_wipe_avx2_more"
segment body2 edge_x86 (jobOf l2.body [.reg l2.count] [true]) until "Lfastpq_edge_wipe_avx2_more"
segment last2 edge_x86 (jobOf l2.last [] []) until ret
segment head5 edge_avx512 (jobOf l5.head [] []) until "Lfastpq_edge_wipe_avx512_more"
segment body5 edge_avx512 (jobOf l5.body [.reg l5.count] [true]) until "Lfastpq_edge_wipe_avx512_more"
segment last5 edge_avx512 (jobOf l5.last [] []) until ret
segment headN edge_a64 (jobOf ln.head [] []) until "Lfastpq_edge_wipe_neon_more"
segment bodyN edge_a64 (jobOf ln.body [.reg ln.count] [true]) until "Lfastpq_edge_wipe_neon_more"
segment lastN edge_a64 (jobOf ln.last [] []) until ret

macro "piece " N:ident : tactic =>
  `(tactic| refine valid_of ‹_› $(Lean.mkIdent (N.getId ++ `ok)) rfl (by kernel_rfl) (by decide +kernel) fun x hx => ?_)

theorem nothing {fn : Fn} (h : fn = ⟨0, [], []⟩) (x : List W) : fn.Pre noCalls x ∧ [] = fn.eval noCalls x := by
  subst h; exact ⟨fun _ h => (nomatch h), rfl⟩

def countX86 : Fn :=
  ⟨1, [.op .sub (.n 0) (.c 64) (.c 0), .op .eqz (.n 1) (.c 0) (.c 0), .op .eqz (.n 2) (.c 0) (.c 0), .assert (.n 3)], [.n 1]⟩
def countA64 : Fn :=
  ⟨1, [.op .sub (.n 0) (.c 64) (.c 0), .op (.borrow 64) (.n 0) (.c 64) (.c 0), .op .eqz (.n 1) (.c 0) (.c 0),
    .op .ltu (.n 3) (.c 1) (.c 0), .assert (.n 4)], [.n 1]⟩

theorem counts {fn : Fn} (h : fn = countX86 ∨ fn = countA64) (x : List W) (hx : x.getD 0 0 ≠ 64) :
    fn.Pre noCalls x ∧ [x.getD 0 0 - 64] = fn.eval noCalls x := by
  have : ¬ x[0]?.getD 0#64 - 64#64 = 0#64 := fun e => hx (by
    rw [List.getD_eq_getElem?_getD, ← BitVec.sub_add_cancel (x[0]?.getD 0) 64]; exact e ▸ rfl)
  rcases h with rfl | rfl <;>
    simp [countX86, countA64, Fn.Pre, Ok, Stmt.Ok, Fn.eval, Fn.nodes, Stmt.exec, Atom.eval, Op.eval, W.ofBool, List.range_succ, this]

macro "wipes " L:ident p:ident a:ident b:ident c:ident : tactic => `(tactic| (
  refine Loop.wipes $L rfl (by decide +kernel) (by decide +kernel)
    (fun env hl => ⟨?_, ?_, ?_⟩) (by decide +kernel)
  · piece $a; exact nothing (by kernel_rfl) _
  · piece $b; exact counts (by decide +kernel) _ ‹_›
  · piece $c; exact nothing (by kernel_rfl) _))

theorem wipe_avx2 : Wipes edge_x86 "fastpq_edge_wipe_avx2" false := by wipes l2 edge_x86 head2 body2 last2
theorem wipe_avx512 : Wipes edge_avx512 "fastpq_edge_wipe_avx512" false := by wipes l5 edge_avx512 head5 body5 last5
theorem wipe_neon : Wipes edge_a64 "fastpq_edge_wipe_neon" true := by wipes ln edge_a64 headN bodyN lastN

end PQ.Edge
