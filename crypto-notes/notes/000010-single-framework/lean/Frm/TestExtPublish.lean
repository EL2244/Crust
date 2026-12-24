import Frm.TestProg
import Frm.PubPreDef
/-! Tests of openings that are published before the input: the source that shows them, the parties' code, views and their premises. -/
namespace Frm.Test.Publish
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Pub

/-- Every record but 0 and 4 is published: its opening reads the key and the record. -/
def Z : Par Nat Nat := ⟨fun g => [0, g], fun g => if g = 0 ∨ g = 4 then none else some fun v => v 0 + 100 * v g⟩

/-- A published record is held only after a look that succeeded and a take by the party, and it then carries the opened value. -/
theorem shown_run : Says ((shown Z 77).on drift)
    [hon (0, 0) none, hon (1, 0) (some ((1, none), 1)), hon (3, 2) none, adv (.inl (.take 3 2)) (.inl none), hon (3, 2) none,
     adv (.inl (.look 2 2)) (.inl none), adv (.inl (.take 3 2)) (.inl none), hon (3, 2) none, adv (.inl (.look 3 2)) (.inl (some 2501)),
     hon (3, 2) none, adv (.inl (.look 3 0)) (.inl none), adv (.inl (.take 3 2)) (.inl none), hon (4, 2) none,
     hon (3, 2) (some ((7, some 2501), 25)), adv (.inl (.take 1 2)) (.inl none), hon (1, 2) none, adv (.inl (.take 3 1)) (.inl none),
     hon (3, 1) none, adv (.inl (.look 3 1)) (.inl (some 1901)), adv (.inl (.take 4 2)) (.inl none), hon (4, 2) (some ((7, some 2501), 25)),
     hon (3, 2) (some ((7, some 2501), 25)), adv (.inr ()) (.inr 12)] := by
  steps [shown, Z, drift, read1, readAll, Cache.keep, Cache.val]

abbrev Low := Req Nat (Nat ⊕ Nat) Nat Nat
abbrev Line := (BH Nat Nat Nat Nat ⊕ (Nat × Pub.Act Nat) ⊕ BN Nat (Nat ⊕ Nat) Nat Nat ⊕ Unit) ×
  Option (BB (Nat × Option Nat) Nat ⊕ Unit ⊕ BD Nat (Nat ⊕ Nat) Nat Nat ⊕ Nat)
abbrev act (i : Nat) (a : Pub.Act Nat) : Line := adv (.inl (i, a)) (.inl ())
abbrev lets (i : Nat) (r : Low) (b : Bool) : Line := adv (.inr (.inl (.allow i r))) (.inr (.inl (.bit b)))
abbrev logs (l : List (Nat × Low × Nat)) : Line := adv (.inr (.inl .log)) (.inr (.inl (.log l)))
abbrev reads (t : Nat) : Line := adv (.inr (.inr ())) (.inr (.inr t))
/-- The request that publishes record g among the parties 3, 4 and 9, a request for the sum of the records G, and this request as it is made below. -/
def pub (g : Nat) : Low := ⟨.inr g, [3, 4, 9], [0, g], fun v => v 0 + 100 * v g⟩
def sum (W G : List Nat) : Req Nat Nat Nat Nat := ⟨0, W, G, fun v => (G.map v).sum⟩
def own (G : List Nat) : Low := ⟨.inl 0, [3, 4, 9], G, fun v => (G.map v).sum⟩

def publishes : List Line :=
  [hon (.info 0 0) (.pub none), hon (.info 3 0) (.pub (some (1, none))), hon (.info 3 2) (.pub none), act 3 (.take 2 [3, 4, 9]),
   act 3 (.ask 0 [3, 4, 9]), act 3 (.ask 2 [3, 4, 9]), lets 3 (pub 2) false, act 3 (.take 2 [3, 4, 9]), hon (.info 3 2) (.pub none),
   hon (.opn 3 (sum [3, 4, 9] [0])) (.bit true), act 4 (.ask 2 [3, 4, 9]), hon (.opn 4 (sum [3, 4, 9] [0])) (.bit true),
   logs [(4, own [0], 1), (4, pub 2, 2301), (3, own [0], 1), (3, pub 2, 2301)], lets 9 (pub 2) false, lets 3 (pub 2) true,
   hon (.info 3 2) (.pub none), act 3 (.take 2 [3, 4, 9]), act 4 (.take 2 [3, 4, 9]), act 3 (.take 0 [3, 4, 9]),
   hon (.info 3 2) (.pub (some (5, some 2301))), hon (.info 4 2) (.pub none), hon (.info 3 1) (.pub none), reads 9,
   hon (.opn 3 (sum [3, 4, 9] [0, 2])) (.bit true), hon (.opn 4 (sum [3, 4, 9] [0, 2])) (.bit false), reads 12,
   hon (.get 4 (sum [3, 4, 9] [0])) (.val none), lets 3 (own [0, 2]) false, lets 4 (own [0]) true, lets 4 (pub 2) true,
   act 3 (.take 2 [3, 4, 9])]
def refusals : List Line :=
  [hon (.opn 9 (sum [3, 4, 9] [0, 2])) (.bit false), hon (.opn 5 (sum [3, 4, 9] [0, 2])) (.bit false),
   hon (.opn 4 (sum [3, 4] [0, 2])) (.bit false), hon (.opn 4 (sum [3, 4, 9] [0, 0, 2])) (.bit false),
   hon (.opn 4 (sum [3, 4, 9] [2, 0])) (.bit false), act 9 (.ask 2 [3, 4, 9]), act 5 (.ask 2 [3, 4, 9]), act 4 (.ask 2 [3, 4]), reads 0,
   hon (.opn 4 (sum [3, 4, 9] [0, 2])) (.bit false), reads 1, act 2 (.ask 2 [2, 4, 9]), reads 3, logs []]

/-- A party uses a published record only after all honest members asked for the opening and the party took the value. Requests that the
box would refuse read nothing, and a request that waits for a value loads the records before it. -/
theorem publish_run : Says ((publish Z par).on ((box par).on drift)) publishes ∧ Says ((publish Z par).on ((box par).on drift)) refusals := by
  constructor <;> steps [publishes, refusals, publish, clear, up, tr, rq, loadAll, pub, sum, own, Z, box, drift, par, req, read1, readAll, Cache.keep,
    Cache.val, BSt.Asked]

/-- A request on records that are not published is logged at once, and its value reaches the caller when it is allowed. The simulator
answers alike. -/
theorem publish_get :
    let r : Low := ⟨.inl 0, [3, 9, 9], [0], fun v => ([0].map v).sum⟩
    let l := [hon (.opn 3 (sum [3, 9, 9] [0])) (.bit true), logs [(3, r, 3)], hon (.get 3 (sum [3, 9, 9] [0])) (.val none), lets 3 r true,
      hon (.get 3 (sum [3, 9, 9] [0])) (.val (some 3))]
    Says ((publish Z par).on ((box par).on still)) l ∧ Says ((sim Z par Unit Nat).on ((box par).on ((shown Z 77).on still))) l := by
  constructor <;> steps [publish, clear, up, tr, sim, step, withLog, SS.cur, Simu.on, shown, sum, Z, box, still, par, read1, readAll, Cache.keep, Cache.val,
    BSt.Asked]

/-- Public data gain 1000, values are doubled, and targets are written with 5 added. -/
def V : View Nat Nat Nat Nat Nat Nat := ⟨(· + 1000), (2 * ·), (· + 5), (· - 5), fun _ => rfl⟩

/-- A source read through two maps keeps its state and its other interface, and no view writes two targets alike. -/
theorem mapSrc_run : Says (mapSrc V.f V.pr drift) [hon (1, 1) none, hon (2, 1) (some (1002, 22)), adv () 2] ∧
    ¬ ∃ U : View Nat Nat Nat Nat Nat Bool, U.enc true = U.enc false := by
  refine ⟨by steps [mapSrc, V, drift], fun ⟨U, h⟩ => ?_⟩
  cases (U.dec_enc true).symm.trans ((congrArg U.dec h).trans (U.dec_enc false))

abbrev Mid := Req Nat Nat Nat Nat
abbrev Line' := (BH Nat Nat Nat Nat ⊕ Empty ⊕ BN Nat Mid Nat Nat ⊕ Unit) × Option (BB Nat Nat ⊕ Empty ⊕ BD Nat Mid Nat Nat ⊕ Nat)
def narrows : List Line' :=
  let r := req 0 [3, 4, 9] [1]
  [hon (.info 3 1) (.pub (some 1002)), hon (.opn 3 (req 0 [3, 4, 9] [1, 2])) (.bit false), hon (.opn 3 r) (.bit true),
   adv (.inr (.inl (.allow 3 (V.low r)))) (.inr (.inl (.bit false))), hon (.opn 4 r) (.bit true),
   adv (.inr (.inl .log)) (.inr (.inl (.log [(4, V.low r, 15431), (3, V.low r, 15431)]))),
   adv (.inr (.inl (.allow 3 ⟨r, [3], [1], V.fn r.fn⟩))) (.inr (.inl (.bit false))), hon (.get 3 r) (.val none),
   adv (.inr (.inl (.allow 3 (V.low r)))) (.inr (.inl (.bit true))), hon (.get 3 r) (.val (some 15426)), hon (.get 4 r) (.val none),
   adv (.inr (.inr ())) (.inr (.inr 0))]

/-- Through a view only maps that are admissible above are asked for below. The simulator over the box on the mapped source gives the
same answers. -/
theorem narrow_run : Says ((narrow V fun G _ => G.length ≤ 1).on ((box par).on still)) narrows ∧
    Says ((simNarrow V Unit Nat).on ((box { par with adm := fun G _ => G.length ≤ 1, x0 := 154 }).on (mapSrc V.f V.pr still))) narrows := by
  constructor <;> steps [narrows, narrow, simNarrow, Simu.on, mapSrc, V, View.up, View.low, View.fn, box, still, par, req, read1, readAll,
    Cache.keep, Cache.val, BSt.Asked]

/-- A view fits two boxes only if corrupt parties, sets and default value agree and every map admitted above is admitted below. -/
theorem fits_sides : V.Fits par { par with x0 := 154 } ∧ ¬ V.Fits par { par with x0 := 154, cor := fun _ => false } ∧
    ¬ V.Fits par { par with x0 := 154, Q := fun _ => True } ∧ ¬ V.Fits par par ∧ ¬ V.Fits par { par with x0 := 154, adm := fun _ _ => True } := by
  refine ⟨⟨rfl, rfl, rfl, fun _ _ h => h⟩, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · cases congrFun h.cor 9
  · exact absurd (congrFun h.Q []) (by simp [par])
  · cases h.x0
  · exact absurd (h.adm [0, 0, 0] (fun _ => 0) trivial) (by simp [par])

/-- The key is 5 and each record 7. Only the opening of record 2 reads the key. Each argument changes one part. -/
def shows (z : Option ((Nat → Nat) → Nat) := none) (D : Nat → List Nat := fun g => if g = 2 then [0, 2] else if g = 0 then [] else [g])
    (e : Nat := 0) (k : Nat := 10) (leaf : Nat := 1) (f : Nat → Nat := (2 * · + 1)) (key : Nat → Nat := (· / 2))
    (mk : Nat → Nat := (10 * · + 10)) : Prop :=
  Shows (Pt := Nat) (In := Nat) (Out := Nat) (HX := Nat) (HY := Nat)
    ⟨D, fun g => match g with | 0 => z | g + 1 => some fun v => (if g = 1 then v 0 + e else 0) + v (g + 1) + 1⟩
    (fun p => match p.2 with | none => f p.1 | some o => p.1 + 10 * o) (2 * ·) (.pure 5) id (fun k => .pure (k + 2)) List.length
    ⟨.pure k, (· + 1), fun l => .pure (l / 2 + 7, 14), fun _ _ _ _ => .ret 0, fun g k => if g = leaf then k else 0⟩
    (fun W p => W.length + mk p) (fun g k x => (if g = 1 then k else 0) + x) (· + 1) key

/-- The premise that published openings show a source with presignatures holds of a small system, and each clause refuses a variant. -/
theorem shows_sides : shows ∧ ¬ shows (z := some fun _ => 0) ∧ ¬ shows (D := fun g => if g = 2 then [0, 2] else [1]) ∧
    ¬ shows (D := fun g => [g]) ∧ ¬ shows (e := 1) ∧ ¬ shows (k := 12) ∧ ¬ shows (leaf := 2) ∧
    ¬ shows (f := fun p => if p = 3 then 0 else 2 * p + 1) ∧ ¬ shows (key := fun p => if p = 7 then 0 else p / 2) ∧
    ¬ shows (mk := fun p => if p = 3 then 0 else 10 * p + 10) := by
  have s : (Dist.pure 5).Supp 5 := ⟨1, List.mem_singleton.2 rfl, by decide +kernel⟩
  refine ⟨⟨rfl, fun g => ?_, fun g => ⟨_, rfl, fun k v h => ?_⟩, fun G => by simp, fun g k ⟨_, m, _⟩ G => ?_, fun k => ⟨rfl, ?_⟩, fun W p => ?_⟩,
    fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · by_cases h : g = 1 <;> simp [h]
  · by_cases e : g = 1 <;> simp_all
  · cases List.mem_singleton.1 m; by_cases h : g = 1 <;> simp [h]
  · show (2 * k + 1) / 2 = k; omega
  · show W.length + 10 * (p + 1) = W.length + (10 * p + 10); omega
  · cases h.zero
  · exact absurd (h.mem 2) (by decide)
  · obtain ⟨_, e, h⟩ := h.val 1; cases e; cases h 1 (fun _ => 0) (by decide)
  · obtain ⟨_, e, h⟩ := h.val 1; cases e; cases h 0 (fun _ => 0) (by decide)
  · exact absurd (h.keys fun x => ind (x == 12)) (by decide +kernel)
  · exact absurd (h.slots 1 5 s fun x => ind (x.1 == 7)) (by decide +kernel)
  · cases (h.pk 3).1
  · cases (h.pk 3).2
  · cases h.pp [] 3

/-- The simulator over the box on the source that shows openings gives the answers of the parties' code. -/
theorem publish_sim : Says ((sim Z par Unit Nat).on ((box par).on ((shown Z 77).on drift))) publishes ∧
    Says ((sim Z par Unit Nat).on ((box par).on ((shown Z 77).on drift))) refusals := by
  constructor <;> steps [publishes, refusals, sim, step, withLog, SS.cur, Simu.on, shown, tr, rq, pub, sum, own, Z, box, drift, par, req, read1, readAll,
    Cache.keep, Cache.val, BSt.Asked]

end Frm.Test.Publish
