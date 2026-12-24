import ShortChild.AnyRunExtractor
import ShortChild.ShortChildDecodedTables
import LedgerRules.ExtractorAnyRun
import LedgerRules.DialInvariance
/-! Both sizes on one chain: any family of circuit files for V at each height. A child of 4,096 rows also serves where the table is larger, padded with idle rows. -/
namespace LedgerRules.ChainCircuits.Pad
open Safe PrunedWindows
variable {W : Type} [DecidableEq W] (o : Ops W) {P : Par} {two cv : Bool} {d m K : Nat}
variable (hP : P.Ok)
include hP
theorem runsQuad_app {hr tl} (f : Free o cv d P hr tl) : ∀ rs lv pv k, P.ok (runsQuad (val o) P cv d hr lv pv k rs) = true →
    P.ok (runsQuad (val o) P cv d hr lv pv k (rs ++ tl)) = true
  | [], _, _, _, _ => f ..
  | _ :: rs, _, _, _, h => have h := (runsQuad_cons o cv d hP ..).1 h; (runsQuad_cons o cv d hP ..).2 ⟨h.1, h.2.1, runsQuad_app f rs _ _ _ h.2.2⟩
/-- evidence at K reads is evidence at K + j reads; the new calls are those of one idle row -/
theorem padIdle {s x} {ps : Ps W} {rows} (j) (l : ps.length = P.C) (h : HistOk o P (hQuad P two cv d m K) s x ps rows) :
    let rows' := rows ++ .replicate j (idleQuad o d m)
    HistOk o P (hQuad P two cv d m (K + j)) s x ps rows' ∧
      rowsC o d (rows'.drop (m + P.C)) ⊆ rowsC o d (rows.drop (m + P.C)) ++ rowCQuad o d (idleQuad o d m) := by
  obtain ⟨sh, ok⟩ := h
  have n : m + P.C ≤ rows.length := by have := congrArg List.length sh; simp [hQuad] at this; omega
  refine ⟨⟨by rw [List.map_append, sh]; simp [hQuad, idleQuad, Row.shape], ?_⟩, fun c q => ?_⟩
  · simp only [hQuad] at ok ⊢
    rw [chkQuad, ok_appQ, Bool.and_eq_true, innerQuad_iff o cv d hP] at ok ⊢
    rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length n, List.drop_append_of_le_length (by omega)]
    have z : ∀ (a : Ps W) (b c : Rows W), a.length ≤ b.length → a.zip (b ++ c) = a.zip b := fun a => by
      induction a with
      | nil => simp
      | cons y a ih => intro b c h; cases b with | nil => simp at h | cons u b => simpa using ih b c (by simpa using h)
    rw [z _ _ _ (by simp; omega)]
    refine ⟨ok.1, ⟨List.forall_mem_append.2 ⟨ok.2.1.1, fun _ q => List.eq_of_mem_replicate q ▸ idleQuad_wid o d m⟩,
      runsQuad_app o hP (idleQuad_free o cv d m hP _ j) _ _ _ _ ok.2.1.2⟩, fun y my => ⟨fun t => ((ok.2.2 y my).1 t).imp fun _ u =>
      ⟨List.mem_append_left _ u.1, u.2⟩, List.forall_mem_append.2 ⟨(ok.2.2 y my).2, fun r q e => ?_⟩⟩⟩
    rw [List.eq_of_mem_replicate q, Row.ex, idleQuad_b] at e; cases e
  · rw [List.drop_append_of_le_length n, rowsC, List.flatMap_append] at q
    refine (List.mem_append.1 q).elim (List.mem_append_left _) fun q => List.mem_append_right _ ?_
    obtain ⟨r, a, b⟩ := List.mem_flatMap.1 q; exact List.eq_of_mem_replicate a ▸ b
end LedgerRules.ChainCircuits.Pad
namespace CompiledCircuits
open LedgerRules.ChainCircuits LedgerRules.Safe
/-- a V fact true at K reads is true at K + j reads -/
theorem v_pad {o : LedgerRules.Ops W4} {P : Par} (hP : P.Ok) {two cv d m N Au x w} (j) (h : LedgerRules.ChainCircuits.R o P (hQuad P two cv d m N) Au (.v x) (.v [] w) = some []) :
    LedgerRules.ChainCircuits.R o P (hQuad P two cv d m (N + j)) Au (.v x) (.v [] (fill w (.replicate j (idleQuad o d m)))) = some [] := by
  rw [R_v] at h ⊢; split at h; swap; cases h
  rename_i k; rw [V, ok_app] at k ⊢
  simp only [VIn.shape, VWit.shape, Bool.and_eq_true, beq_iff_eq] at k ⊢
  have := (Pad.padIdle o hP (two := two) (cv := cv) (d := d) (m := m) (K := N) (s := ((hQuad P two cv d m N).init.1, ⟨none, none, some w.hr⟩)) (x := w.e.toNat) (rows := w.hist) j ?_ ⟨k.1.2.2, by rw [UInt64.ofNat_toNat]; exact k.2.2⟩).1
  · exact if_pos ⟨⟨k.1.1, k.1.2.1, this.1⟩, k.2.1, by have := this.2; rw [UInt64.ofNat_toNat] at this; exact this⟩
  · simp [VPub.on, k.1.1, k.1.2.1.1]
namespace Cfg
open TowerField LedgerRules.Safe.Fam TowerProofs TowerProofs.SliceQuantum TowerProofs.HiddenFolds CompiledCircuits.MaskedVerifierText
def Fl.okVShort (f : Fl) (c : Cfg) : Bool := c.checkCShort (f.e true) (f.a true).ex f.p f.L f.gh f.x f.m f.g
/-- a configuration at 4,096 rows may be followed by one at 16,384 under a new branch -/
theorem follow : let b := {stdFour with K := 4096}; b.next b = true ∧ b.next {stdFour with branch := 2} = true := by decide
open List in
/-- sched, with the witnessed chain in its conclusion -/
theorem schedW {cs : ℕ → Cfg} (h : ∀ t, (cs 0).next (cs t) = true) {Kp} {U : Type} {W : List U} {ht : U → ℕ} {un sg L} (g : ∀ w ∈ W, ∃ y, At h Kp ht un sg L w y) {Lb B Check xs ch s} {hon : Hon W4} (hB : Tg B) (ho : hon.Ok (cs 0).d (fam h Kp)) :
    let b := cs 0; let o := opsQuadK b.nt b.chid b.chid Kp; let F := fam h Kp; let J := b.P.x ch.length + 2; let X : List (Ub W4) := W.map fun w => .inl (ht w, un w)
    let C := clear1 F ch ++ (stmtC (o := o) F.at' L ch ++ B ++ hon.calls b.d F J); let D := C ++ X.flatMap (cl1 b.d F); let V := fun y => ∃ w ∈ W, ∃ σ ∈ sg w, (cs (ht w)).Ver σ y
    AcceptedN o b.P (b.dial.h b.P) F.sch L Lb Check xs ch s → (NC o.H (zero o) B → LaneRun o b.P Lb (xs.map (·.2.1)) ch s.2 → Fresh ch) →
    (Knows o F.at' L Check (xs.map (·.2.2)) ch fun t y => ∃ w ∈ W, ht w = t ∧ At h Kp ht un sg L w y) →
    OrBreak Kp (fun c => lanesQuad b.chid c.1 c.2) o.H (zero o) (clear2 F ch) X (cl2 F) (OrBreak ByteBridge.hash (b3in b.nt b.chid) o.H (zero o) C X (cl1 b.d F)
      (WitClean F (SgQ o b.d 1 V D) ch D (clear2 F ch ++ X.flatMap (cl2 F)) ∧ hon.Safe o b.P (b.dial.h b.P) b.d V J ch ∧ LaneRun o b.P Lb (xs.map (·.2.1)) ch s.2)) := fun a f k =>
  (nodeQuad (dials h) (units h g).1 (Tg_app.2 ⟨Tg_app.2 ⟨stmtC_tg _ _ _, hB⟩, Hon.tg (scQuad (dials h)) _ _⟩) a.split.1.toNode fun nc =>
    ⟨f (nc.mono fun _ q => mem_append_left _ (mem_append_right _ (mem_append_left _ (mem_append_right _ q)))) a.split.2,
      a.split.1.cover ⟨nc, opsQuad_num _ _ _ _, (dials h).base.1⟩ (fun _ q => mem_append_left _ (mem_append_right _ (mem_append_left _ (mem_append_left _ q))))
        (k.imp fun _ y ⟨w, m, e, z⟩ => have ⟨u, mu, i⟩ := e ▸ (units h g).2 w m y z; hasQuad (dials h) (units h g).1 nc mu (by cases u <;> exact i))⟩).imp
    (·.imp fun w => ⟨w, Hon.safe ho (Hon.words ho (fun _ q => mem_append_left _ (mem_append_right _ (mem_append_right _ q))) (by omega) w), a.split.2⟩)
/-- the same dials at K = 4,096 -/
abbrev low (c : Cfg) : Cfg := {c with K := 4096}
def idle (c : Cfg) : Rs := .replicate (c.K - 4096) (idleQuad (opsQuadK c.nt c.chid c.chid QuadByteHash.p12) c.dQuad c.m)
theorem vok_pad {c : Cfg} (h : c.ts = 1) (o : c.ok = true) (l : 4096 ≤ c.K) {y L r w} (v : VOk (c.low.instQ h c.chid QuadByteHash.p12) c.low.P c.low.Hs c.low.Au y (unitP c.low.cut L (fun _ => r) w)) :
    VOk (c.instQ h c.chid QuadByteHash.p12) c.P c.Hs c.Au y (unitP c.cut L (fun _ => r ++ c.idle) w) := by
  have n : c.dQuad ≠ 0 := by simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at o; exact (o.1.2.2.1.1.2.2 h).1
  obtain ⟨_, _, ⟨⟩, a, b⟩ := v
  rw [show c.low.Hs = _ from if_neg n] at b; have := v_pad (c.ok_P o) (c.K - 4096) b
  rw [show c.low.K + _ = c.K from Nat.add_sub_cancel' l] at this
  refine ⟨_, _, rfl, a, ?_⟩; rw [show c.Hs = _ from if_neg n]; simp only [fill, List.append_assoc] at this ⊢; exact this
variable {cs : ℕ → Cfg} (h : ∀ t, (cs 0).next (cs t) = true) {ι : Type} (fs : ℕ × ι → Fl) (D : Lg) (Dec : ℕ × ι → Asg → Rs → Prop)
/-- assignments W by height and file; some X of them, with decoded rows, witness the chain (WitClean: balance, no note spent twice, supply) and give Hon.Safe -/
def EndE : Prop := ∀ W : List ((ℕ × ι) × Bool × Asg), ∃ X ⊆ W, ∃ rs : ℕ × ι → Asg → Rs, (∀ t w, (t, true, w) ∈ X → Dec t w (rs t w)) ∧
  ∀ (L : ℕ → Lim) Lb B Check xs ch s (hon : Hon W4), (∀ t, (L t).two = true) → Tg B → hon.Ok (cs 0).d (fam h QuadByteHash.p12) →
    let b := cs 0; let o := opsQuadK b.nt b.chid b.chid QuadByteHash.p12; let F := fam h QuadByteHash.p12; let J := b.P.x ch.length + 2
    let Y : List (Ub W4) := X.map fun w => .inl (w.1.1, .inr (unit2 (cs w.1.1).P (cs w.1.1).Au (fs w.1).L' (unitP (cs w.1.1).cut (fs w.1).L (rs w.1)) w.2))
    let C := clear1 F ch ++ (stmtC (o := o) F.at' L ch ++ B ++ hon.calls b.d F J); let E := C ++ Y.flatMap (cl1 b.d F)
    let V := fun y => ∃ w ∈ X, ∃ σ ∈ sigs (fs w.1).gs w.2.2, (cs w.1.1).Ver σ y
    AcceptedN o b.P (b.dial.h b.P) F.sch L Lb Check xs ch s → (NC o.H (zero o) B → LaneRun o b.P Lb (xs.map (·.2.1)) ch s.2 → Fresh ch) →
    (Knows o F.at' L Check (xs.map (·.2.2)) ch fun t y => ∃ j w, ((t, j), w) ∈ W ∧ (fs (t, j)).Ev D w y) →
    OrBreak QuadByteHash.p12 (fun c => lanesQuad b.chid c.1 c.2) o.H (zero o) (clear2 F ch) Y (cl2 F) (OrBreak LedgerRules.ChainCircuits.ByteBridge.hash (b3in b.nt b.chid) o.H (zero o) C Y (cl1 b.d F)
      (WitClean F (SgQ o b.d 1 V E) ch E (clear2 F ch ++ Y.flatMap (cl2 F)) ∧ hon.Safe o b.P (b.dial.h b.P) b.d V J ch ∧ LaneRun o b.P Lb (xs.map (·.2.1)) ch s.2))
variable {fs D Dec}
attribute [local irreducible] check leafOf in
theorem endE (ks : ∀ t, (fs t).okS (cs t.1) = true) (d : ∀ t y w, Fill (TowerProofs.ChildLayoutSteps.prim (· ∈ D)) ((fs t).a true).ex (encW y) w →
    ∃ r, Dec t w r ∧ VOk ((cs t.1).instQ (next_el h t.1).2.1 (cs t.1).chid QuadByteHash.p12) (cs t.1).P (cs t.1).Hs (cs t.1).Au y (unitP (cs t.1).cut (fs t).L (fun _ => r) w)) : EndE h fs D Dec := fun W => by
  classical
  choose! r u using fun t w (z : Fill _ _ (Leaf.d4 w 169) w) => d t (decW (Leaf.d4 w 169)) w z
  have e : ∀ w, w ∈ W.filter (fun w => ∃ y, (fs w.1).Ev D w.2 y) ↔ w ∈ W ∧ _ := fun _ => List.mem_filter.trans (and_congr_right fun _ => decide_eq_true_iff)
  generalize W.filter _ = X at e
  refine ⟨X, fun w m => ((e w).1 m).1, r, fun t w m => ((e _).1 m).2.elim fun y z => (u t w ⟨z.1, rfl⟩).1, fun L Lb B Check xs ch s hon two hB ho => ?_⟩
  have q : ∀ w y, (fs w.1).Ev D w.2 y → At h QuadByteHash.p12 (·.1.1) (fun w : (ℕ × ι) × Bool × Asg => .inr (unit2 (cs w.1.1).P (cs w.1.1).Au (fs w.1).L' (unitP (cs w.1.1).cut (fs w.1).L (r w.1)) w.2)) (fun w => sigs (fs w.1).gs w.2.2) L w y := by
    rintro ⟨t, _ | _, w⟩ y z <;> simp only [At, two]
    · have o := (next_el h t.1).1; exact unit2_ok (v := (fs t).v) (c := (fs t).e) ((cs t.1).ok_P o) (cs t.1).au_nat (parts (fitInst (next_el h t.1).2.1 o _ _) (ks t)).2.2.1 z nofun
    · obtain ⟨_, _, b, i, f⟩ := (u t w ⟨z.1, rfl⟩).2
      show UOk _ _ _ _ _ _ _ (.inr (unitP (cs t.1).cut (fs t).L (fun _ => r t w) w)) _
      rw [b]; exact ⟨rfl, i.trans (congrArg decW z.2), ⟨Option.isSome_of_eq_some f, nofun⟩, nofun⟩
  exact fun a f k => schedW h (fun w m => ((e w).1 m).2.imp (q w)) hB ho a f (k.imp fun t y ⟨j, w, m, z⟩ => ⟨((t, j), w), (e _).2 ⟨m, y, z⟩, rfl, q ((t, j), w) y z⟩)
omit h
/-- Main statement. Circuit file (t, j) of height t holds the narrow child (tested at K = 4,096 <= the height's K) or the wide one; any rule may pick j -/
theorem epoch_know {pk} (k : HiddenChild.okAll (HiddenChild.chid pk) = true ∧ CompiledPolyTest.omOk (HiddenChild.SP pk) = true) (o : ShortChildVerifier.okAll (ShortChildVerifier.chid pk) = true ∧ ShortPolyTest.omOk (ShortChildVerifier.SP pk) = true)
    {γ : Type} {Q : ℕ} (q : Q ≤ 2 ^ 131) (A : OP _ (Rows.In × TowerProofs.ChildLayoutSteps.Cell) γ) (hQ : ∀ ω, (A.calls (TowerProofs.ChildLayoutSteps.bun.ideal.ans ω)).length ≤ Q) :
    TowerProofs.ChildLayoutSteps.bun.ideal.Pr (fun ω => let D := TowerProofs.ChildLayoutSteps.bun.ideal.log ω A ∅; ¬ ∀ (cs : ℕ → Cfg) h (fs : ℕ × ι → Fl) (isShort : ℕ × ι → Bool), (cs 0).chid = pk →
      (∀ t, (if isShort t then 4096 ≤ (cs t.1).K ∧ (fs t).okVShort (cs t.1).low = true else (fs t).okV (cs t.1) = true) ∧ (fs t).okS (cs t.1) = true) →
      EndE (cs := cs) h fs D fun t w r => let c := cs t.1; let σ := fun i => ev w ((fs t).gh.2.var i)
        if isShort t then ∃ T, c.DecKShort D (w ∘ (fs t).m.c) T ∧ r = (c.tabShort QuadByteHash.p12 σ T).rows ++ c.idle else ∃ T, c.DecK D (w ∘ (fs t).m.c) T ∧ r = (c.tab QuadByteHash.p12 σ T).rows) ≤
      BlakeCipher.ρ * (Q * (1 / 2 ^ 140 + 1 / 2 ^ 160) + Q ^ 2 / 2 ^ 256) := by
  refine (Ideal.Pr_mono _ fun ω z => not_and_or.1 fun d => z fun cs h fs isShort e t => endE h (fun n => (t n).2) fun n y w z => ?_).trans ((Ideal.Pr_or ..).trans ((add_le_add
    (ShortChildVerifier.child_know o.1 ((ShortPolyTest.omOk_eq _).symm.trans o.2) q A hQ) (HiddenChild.child_know k.1 ((CompiledPolyTest.omOk_eq _).symm.trans k.2) q A hQ)).trans (le_of_eq (by ring))))
  have g := next_el h n.1; have p := g.2.2.2.2.2.2.1.trans e; have u := (t n).1
  dsimp only; split_ifs at u ⊢
  · have ⟨T, a, b⟩ := kid_knowShort (c := (cs n.1).low) g.2.1 u.2 (show AllKShort (cs n.1).chid _ from p.symm ▸ d.1) y w z; exact ⟨_, ⟨T, a, rfl⟩, vok_pad g.2.1 g.1 u.1 b⟩
  · have ⟨T, a, b⟩ := kid_know g.2.1 u (p.symm ▸ d.2) y w z; exact ⟨_, ⟨T, a, rfl⟩, b⟩
/-- V's tests do not read the branch: a V file of the old branch passes at the new one -/
theorem okV_branch (c : Cfg) (n) (f : Fl) : f.okVShort {c with branch := n} = f.okVShort c ∧ f.okV {c with branch := n} = f.okV c := by cases c; exact ⟨rfl, rfl⟩
#print axioms v_pad
#print axioms epoch_know
#print axioms okV_branch
end Cfg
end CompiledCircuits
