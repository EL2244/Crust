import LedgerRules.UpgradeSchedule
import LedgerRules.HiddenChildStep
/-! Upgrades with the hidden child: one event covers every file and every schedule on one chain id. -/
namespace CompiledCircuits.Cfg
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam TowerProofs TowerProofs.SliceQuantum TowerProofs.HiddenFolds CompiledCircuits.MaskedVerifierText
section
variable {c : Cfg} {c0 ex : ByteArray} {p : Prog} {L : Lay} {gh g : Prog × Lay} {x : Adv} {m : HiddenVerifierText.Map} {D : Lg} (h : c.ts = 1)
attribute [local irreducible] HiddenChild.text HiddenChild.checkAsk HiddenChild.okAll OmPolyForm.omOk CompiledPolyTest.omOk checkP
/-- the event of HiddenChild.child_all -/
def AllC (pk : W4) (D : Lg) : Prop := ∀ {T cap find pv m p L}, HiddenChild.checkAsk (HiddenChild.SP pk) T cap find pv m p L = true → HiddenChild.DownC pk T cap m pv D
theorem kid_of (k : c.checkC c0 ex p L gh x m g = true) (d : AllC c.chid D) : DownC ex L gh D h := fun y w z => by
  simp only [checkC, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at k
  obtain ⟨⟨⟨⟨k, k3⟩, sv⟩, -⟩, -⟩ := k
  replace d := d k3
  obtain ⟨-, tr, a, x, f, ac, -, ab, ca, H⟩ := d.2 w z.1
  obtain ⟨f', r1, r2⟩ := hy_fun d.1
  have o := okP k; obtain ⟨n, k, -⟩ := partsP (fitInst h o c.chid QuadByteHash.p12) k
  simp only [List.cons.injEq, and_true] at n
  have ec : cmpC realC = cmpC f' := by funext a b d e g; exact congrArg Prod.fst (real_graph _ _ _ _ _ _ _ (r2 _ _ _ _ _ fun s => absurd s.2 (by decide)))
  have r := (c.instQ h c.chid QuadByteHash.p12).real
  obtain ⟨_, ⟨b1, b2, rfl⟩, b3, b4⟩ := relL_sound (cutQuad_ok (o := (c.instQ h c.chid QuadByteHash.p12).o) c.vt_nat).natural r1 ⟨r.de, r.ed, ec ▸ r.H, ec ▸ r.M, r.num, r.lt⟩ k z.1.1 z.1.2.1 z.1.2.2
  rw [List.take_of_length_le (List.drop_eq_nil_iff.1 b4)] at b3
  have px : ∀ i < 55, ChildWeights.port x i = ⟨ev w (gh.2.var (193 + i))⟩ := fun i l => by rw [sv i l, ev_vr, ab i l]; rfl
  replace H := fun b : ∀ j < 8, ev w (gh.2.var (204 + 6 * j)) = 0 ∨ ev w (gh.2.var (204 + 6 * j)) = 1 => holds_congr (fun i l => px i (by omega)) (H fun j l => by
    rw [px _ (by omega), show 193 + (11 + 6 * j) = 204 + 6 * j by omega]; exact (b j l).imp (congrArg _) (congrArg _))
  refine ⟨_, ⟨tr, a, f, ac, by rwa [MaskedVerifierText.L0, UInt64.ofBitVec.inj (px 54 (by omega))] at ca, rfl⟩, H, _, _, rfl, b2.trans (congrArg decW z.2), ?_⟩
  rw [show c.Hs = _ from if_neg (by omega)]
  exact (cutQuad_ok c.vt_nat).join _ _ _ ((VIn.shape_iff c.P _ _).2 (Tr.vin.unit_ofVars _ _)) ((live_ok c.P).1 b1) (inn_of h n o b3 H)
end
/-- the files of one height (true = V) and untrusted advice -/
structure Fl where
  (v e : Bool → ByteArray)
  a : Bool → AdF
  (p p' : Prog)
  (L L' : Lay)
  (gh g : Prog × Lay)
  gs : List (Prog × Lay)
  (x x' : Adv)
  m : HiddenVerifierText.Map
def Fl.okV (f : Fl) (c : Cfg) : Bool := c.checkC (f.e true) (f.a true).ex f.p f.L f.gh f.x f.m f.g
def Fl.okS (f : Fl) (c : Cfg) : Bool := c.check .s (f.e false) (f.a false).ex f.p' f.L' f.gs f.x'
/-- V assignments pass on logged calls, S assignments fill their file -/
def Fl.Ev (f : Fl) (D : Lg) (w : Bool × Asg) (y : W4) : Prop := if w.1 then Fill (TowerProofs.ChildLayoutSteps.prim (· ∈ D)) (f.a true).ex (encW y) w.2 else (leafOf (f.v false) (f.e false) (f.a false)).Cell (encW y) w.2
abbrev Rs := List (Row W4 UInt64 Bool)
/-- r = the rows of a table decoded from D -/
def Fl.Dec (f : Fl) (c : Cfg) (D : Lg) (w : Asg) (r : Rs) : Prop := let σ := fun i => ev w (f.gh.2.var i); ∃ T, c.DecC D (σ 247) T ∧ r = (c.tab QuadByteHash.p12 σ T).rows
variable {cs : ℕ → Cfg} (h : ∀ t, (cs 0).next (cs t) = true) (fs : ℕ → Fl) (D : Lg) (Dec : ℕ → Asg → Rs → Prop)
/-- assignments W by height; some X of them, with decoded rows, give the conclusion of sched -/
def EndS : Prop := ∀ W : List (ℕ × Bool × Asg), ∃ X ⊆ W, ∃ rs : ℕ → Asg → Rs, (∀ t w, (t, true, w) ∈ X → Dec t w (rs t w)) ∧
  ∀ (L : ℕ → Lim) Lb B Check xs ch s (hon : Hon W4), (∀ t, (L t).two = true) → Tg B → hon.Ok (cs 0).d (fam h QuadByteHash.p12) →
    let b := cs 0; let o := opsQuadK b.nt b.chid b.chid QuadByteHash.p12; let F := fam h QuadByteHash.p12; let J := b.P.x ch.length + 2
    let Y : List (Ub W4) := X.map fun w => .inl (w.1, .inr (unit2 (cs w.1).P (cs w.1).Au (fs w.1).L' (unitP (cs w.1).cut (fs w.1).L (rs w.1)) w.2))
    AcceptedN o b.P (b.dial.h b.P) F.sch L Lb Check xs ch s → (NC o.H (zero o) B → LaneRun o b.P Lb (xs.map (·.2.1)) ch s.2 → Fresh ch) →
    (Knows o F.at' L Check (xs.map (·.2.2)) ch fun t y => ∃ w, (t, w) ∈ W ∧ (fs t).Ev D w y) →
    OrBreak QuadByteHash.p12 (fun c => lanesQuad b.chid c.1 c.2) o.H (zero o) (clear2 F ch) Y (cl2 F) (OrBreak LedgerRules.ChainCircuits.ByteBridge.hash (b3in b.nt b.chid) o.H (zero o) (clear1 F ch ++ (stmtC (o := o) F.at' L ch ++ B ++ hon.calls b.d F J)) Y (cl1 b.d F)
      (hon.Safe o b.P (b.dial.h b.P) b.d (fun y => ∃ w ∈ X, ∃ σ ∈ sigs (fs w.1).gs w.2.2, (cs w.1).Ver σ y) J ch ∧ LaneRun o b.P Lb (xs.map (·.2.1)) ch s.2))
variable {fs D Dec}
attribute [local irreducible] check leafOf in
theorem endS (ks : ∀ t, (fs t).okS (cs t) = true) (d : ∀ t y w, Fill (TowerProofs.ChildLayoutSteps.prim (· ∈ D)) ((fs t).a true).ex (encW y) w →
    ∃ r, Dec t w r ∧ VOk ((cs t).instQ (next_el h t).2.1 (cs t).chid QuadByteHash.p12) (cs t).P (cs t).Hs (cs t).Au y (unitP (cs t).cut (fs t).L (fun _ => r) w)) : EndS h fs D Dec := fun W => by
  classical
  choose! r u using fun t w (z : Fill _ _ (Leaf.d4 w 169) w) => d t (decW (Leaf.d4 w 169)) w z
  have e : ∀ w, w ∈ W.filter (fun w => ∃ y, (fs w.1).Ev D w.2 y) ↔ w ∈ W ∧ _ := fun _ => List.mem_filter.trans (and_congr_right fun _ => decide_eq_true_iff)
  generalize W.filter _ = X at e
  refine ⟨X, fun w m => ((e w).1 m).1, r, fun t w m => ((e _).1 m).2.elim fun y z => (u t w ⟨z.1, rfl⟩).1, fun L Lb B Check xs ch s hon two hB ho => ?_⟩
  have q : ∀ w y, (fs w.1).Ev D w.2 y → At h QuadByteHash.p12 (·.1) (fun w : ℕ × Bool × Asg => .inr (unit2 (cs w.1).P (cs w.1).Au (fs w.1).L' (unitP (cs w.1).cut (fs w.1).L (r w.1)) w.2)) (fun w => sigs (fs w.1).gs w.2.2) L w y := by
    rintro ⟨t, _ | _, w⟩ y z <;> simp only [At, two]
    · have o := (next_el h t).1; exact unit2_ok (v := (fs t).v) (c := (fs t).e) ((cs t).ok_P o) (cs t).au_nat (parts (fitInst (next_el h t).2.1 o _ _) (ks t)).2.2.1 z nofun
    · obtain ⟨_, _, b, i, f⟩ := (u t w ⟨z.1, rfl⟩).2
      show UOk _ _ _ _ _ _ _ (.inr (unitP (cs t).cut (fs t).L (fun _ => r t w) w)) _
      rw [b]; exact ⟨rfl, i.trans (congrArg decW z.2), ⟨Option.isSome_of_eq_some f, nofun⟩, nofun⟩
  exact fun a f k => sched h (fun w m => ((e w).1 m).2.imp (q w)) hB ho a f (k.imp fun t y ⟨w, m, z⟩ => ⟨(t, w), (e _).2 ⟨m, y, z⟩, rfl, q (t, w) y z⟩)
omit h
/-- End: one bound for all schedules on the chain id pk whose files pass their tests -/
theorem sched_kid {pk} (k : HiddenChild.okAll (HiddenChild.chid pk) = true) (o : CompiledPolyTest.omOk (HiddenChild.SP pk) = true) {γ : Type} {Q : ℕ} (q : Q ≤ 2 ^ 131) (A : OP _ (Rows.In × TowerProofs.ChildLayoutSteps.Cell) γ) (hQ : ∀ ω, (A.calls (TowerProofs.ChildLayoutSteps.bun.ideal.ans ω)).length ≤ Q) :
    TowerProofs.ChildLayoutSteps.bun.ideal.Pr (fun ω => let D := TowerProofs.ChildLayoutSteps.bun.ideal.log ω A ∅; ¬ ∀ (cs : ℕ → Cfg) h (fs : ℕ → Fl), (cs 0).chid = pk → (∀ t, (fs t).okV (cs t) = true ∧ (fs t).okS (cs t) = true) →
      EndS (cs := cs) h fs D fun t => (fs t).Dec (cs t) D) ≤ BlakeCipher.ρ * (Q * (1 / 2 ^ 160) + 1 / 2 * Q ^ 2 / 2 ^ 256) :=
  (Ideal.Pr_mono _ fun _ => mt fun d _ h _ e t => endS h (fun n => (t n).2) fun n y w z =>
    have ⟨T, a, _, b⟩ := kid_of (next_el h n).2.1 (t n).1 (((next_el h n).2.2.2.2.2.2.1.trans e).symm ▸ d) y w z; ⟨_, ⟨T, a, rfl⟩, b⟩).trans (HiddenChild.child_all k ((CompiledPolyTest.omOk_eq _).symm.trans o) mca_hcChild q A hQ)
#print axioms sched_kid
end CompiledCircuits.Cfg
