import NistP.Small.Rust.AnyWatch
/-! # The text that BASE loads is not read around the machine -/
namespace NistP.Small.Watch
open NistP.Edge NistP.Small.Text NistP.Small.Rust

/-- As texted, with a number that marks the words -/
def stained (n : ℕ) (lowered : String) : String :=
  ["384", "521"].foldl (fun t c => t.replace s!"text{c} = internal constant [{n} x i64] zeroinitializer" s!"text{c} = internal constant [{n} x i64] [{", ".intercalate (.replicate n "i64 81985529216486895")}]") (texted n lowered)
/-- These words hold nothing, so that a call that computes with one is stuck. -/
def emptied (P : Program) : Program := { P with data := P.data.map fun d => (d.1, d.2.map fun | .val 8 (.int 81985529216486895) => .pad 8 | x => x) }
/-- The watcher does not show the text. -/
def blind (field : String) (D : Dump) (a : ℕ) (lowered : String) (tested : Bool) : String :=
  watcher s!"fastp_run_{field}" ((if a = 2 then (List.range (D.form.size + 1)).map (fun i => (100 + i, D.runOf (100 + i))) else []) ++ [(a, { D.run a with tables := 0 })]) .kept false (!arm lowered) tested
def whole (b : Build) (cpu a : ℕ) (P : Program) : Bool := P.data != (emptied P).data && Step.accepts (emptied P) (anyLook b cpu a (32 * a) .kept (emptied P))
/-- For all values of cpu no call is stuck. -/
def unreadC (heads : List (String × String)) (head : List ℕ) (lowered field : String) (D : Dump) (cpu a : ℕ) : Bool :=
  let t := stained D.ahead lowered
  whole (inC field (fun _ => D) []) cpu a (watched s!"fastp_run_{field}" (opening a (marked (clearing t) (program t field (heads ++ C.system) fun o => anyCaller D head 0 a (32 * a) .kept o (arm t) ++ blind field D a t true))) true)
def unreadRust (b : Build) (lowered : String) (cpu a : ℕ) : Bool :=
  let (D, t, head) := (b.D cpu, stained (b.D cpu).ahead lowered, b.head cpu)
  whole b cpu a (watched s!"fastp_run_{b.field}" (marked (clearing t) (b.crate (fun o => anyCrate D head.1 a (32 * a) (crate D head.1 head.2 b.pad 0 a (32 * a) .kept o (arm t)) ++ blind b.field D a t false) (Llvm.carried t))))
def peeking (t : String) : String := t.replace "  %call6 = call i32 @run(ptr noundef %call, i32 noundef 18" "  %f1 = load i64, ptr %call5, align 8\n  %f2 = icmp eq i64 %f1, 5\n  %call6 = call i32 @run(ptr noundef %call, i32 noundef 18"

end NistP.Small.Watch
