import LedgerRules.LiveFairRuns
/-! All premises of the liveness theorems at once, the floors too: long epochs (E = 2^24, outside Params), so the run stays in epoch 0. -/
namespace LedgerRules.Safe.Demo.LiveFloors
open LedgerRules.ChainCircuits List
set_option maxRecDepth 100000
set_option Elab.async false
def PLive : Par := { C := 2, lgE := 24, L := 1, dI := 8, room := 129, dH := 26, MAX := 2100000000000000, maxN := 64 }
theorem PLive_ok : PLive.Ok := by constructor <;> first | exact fun _ => rfl | decide
instance : Flo PLive (hGap PLive true 2) := ⟨by decide, by decide, by decide⟩
variable {c : Core Nat}
def busy (E : Env Nat) (t : Nat) (w : World c) : Bool := fair .fresh w && (w.nodes[t]?).any fun n => tagEpoch c n == 0 &&
  ((held w n).any fun y => y.2.2 == 1 && sweep E w y.1 y.2.1 t 0 && (inboxAt w 0 n).contains (y.1, y.2.1)) &&
  ([1, 2].all fun v => (tryMine E w t [v]).isSome && (w.pack? v).any fun k => k.hon && (k.anchor :: k.was).all fun i =>
    n.path.contains i && (w.nodes[i]?).any fun a => n.chain.length + c.early < (tagEpoch c a + 2) * c.E) &&
  (w.plan? 1).any fun r => r.alone && r.txid.isSome && due E w r n && [0, 1].all fun f =>
    ((step E w (.prove 1 0 t f 0 [])).bind fun w' => tryMine E w' t [w.packs.length]).isSome
section
variable (P : Par) (two : Bool) (R n : Nat) (t : BT Nat)
def Lived : Prop := ∃ w, run EK (World.start (X.coreX (XN P two R kG.o))) (wait n) = some w ∧
  busy EK (n + 2) w = true ∧ Variants.Tmp EK w (LN P two R kG.o) ∧ NC kG.o.H (kG.o.num 0) (allL P two R n) ∧ ∀ mde, ∀ g ∈ lively, win mde EK w g = false
def okStart : Bool := (run EK (World.start (X.coreX (XN P two R kG.o))) (wait n)).any fun w : World (X.coreX (XN P two R kG.o)) => busy EK (n + 2) w &&
  (w.planL.all fun x => EK.accts.all fun a => !x.1.req.ins.isEmpty || vkOf (X.coreX (XN P two R kG.o)) EK a != Plan.au x.1.plan) &&
  t.ok kG (X.runB (X := XN P two R kG.o) (hGapsc kG.o P two R) EK w (ghost EK (wait n)) ++ (wits w).flatMap ((XN P two R kG.o).wit (hGapsc kG.o P two R)))
variable {P two R n t}
theorem lived [Flo P (hGap P two R)] (hP : P.Ok) (nv : P.vt.on = false) (hl : two = true → P.lag = 0) (hN : 0 < P.maxN) (hw : P.win.toNat < 2 ^ 63)
    (r : okStart P two R n t = true) (k : okAt P two R n t 0 (n + 3) = true) : Lived P two R n := by
  obtain ⟨w, r, s⟩ := (Option.any_eq_true ..).1 r
  simp only [Bool.and_eq_true] at s
  have k := Bool.and_eq_true_iff.1 ((Option.all_eq_true ..).1 k w r)
  rw [← beq_iff_eq.1 k.1, drop_zero, take_length] at k
  have nc : NC kG.o.H (kG.o.num 0) (allL P two R n) := BT.nc (t := t) (all_eq_true.2 fun y m => by
    obtain ⟨g, mg, m⟩ := mem_flatMap.1 m
    simp only [callsN, r] at m
    exact (mem_append.1 m).elim (all_eq_true.1 s.2 y) fun m => let ⟨u, mu, m⟩ := mem_flatMap.1 m
      all_eq_true.1 (all_eq_true.1 (all_eq_true.1 k.2 u mu) g mg) y m)
  have tm : Variants.Tmp EK w (LN P two R kG.o) := fun i x h a m => ⟨fun q => bne_iff_ne.1 ((Bool.or_eq_true_iff.1
    (all_eq_true.1 (all_eq_true.1 s.1.2 (x, i) (mem_planL.2 h)) a m)).resolve_left (by rw [q]; nofun)), nofun⟩
  have ev := EH_ok mix 1
  refine ⟨w, r, s.1.1, tm, nc, fun mde g m => Variants.live_X (LN P two R kG.o) (N := .plain (hGap_sound _ two hP R (ord_of ev.ord) ev.num hl) nv) _
    ((decl_hGap hP hl (ho := ord_of ev.ord) (hn := ev.num)).any _) hN hw ev ⟨nc, ev.num, hP⟩ r m (fun _ => tm) fun y q => ?_⟩
  have : ∀ g' ∈ four, y ∈ Variants.liveC EK w (ghost EK (wait n)) (LN P two R kG.o) (hGapsc kG.o P two R) g' → y ∈ allL P two R n :=
    fun g' m q => mem_flatMap.2 ⟨g', m, by simp only [callsN, r]; exact q⟩
  simp only [lively, mem_cons, not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [this .spend (by decide) q, this .spend (by decide) q, this .receive (by decide) q, this .survive (by decide) q,
    this .survive (by decide) q, this .bump (by decide) q, this .bump (by decide) q, this .bump (by decide) q]
end
def lF : BT Nat := eval% BT.of kG (allL PLive true 2 1)
theorem f1 : okAt PLive true 2 1 lF 0 2 = true := by decide +kernel
theorem f2 : okAt PLive true 2 1 lF 2 1 = true := by decide +kernel
theorem f3 : okAt PLive true 2 1 lF 3 1 = true := by decide +kernel
theorem live_floors : Lived PLive true 2 1 := lived (t := lF) PLive_ok rfl (fun _ => rfl) (by decide) (by decide) (by decide +kernel) (okAt_add (k := 3) (l := 1) (okAt_add (k := 2) (l := 1) f1 f2) f3)
end LedgerRules.Safe.Demo.LiveFloors
#print axioms LedgerRules.Safe.Demo.LiveFloors.live_floors
