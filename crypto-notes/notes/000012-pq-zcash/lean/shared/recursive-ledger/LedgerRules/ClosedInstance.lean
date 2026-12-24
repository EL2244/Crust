import LedgerRules.SafeBytes
import LedgerRules.QuorumAuthority
import LedgerRules.QuadCallCollisions
import LedgerRules.QuadSlotDuties
import LedgerRules.DesignLaws
import LedgerRules.VirtualSlotDuties
/-! The closed instance: a window with lag, the hQuad circuits, t of n rows, the virtual slot (virtLock) or none, BLAKE3 and the lane permutation Kp (QuadByteHash.p12 = TurboSHAKE128's). -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam
/-- what may change at a height: dials, file depth d, ports m, rows R, signature rows r, virtual slot (age, depth) or none -/
structure Dial where
  p : Par
  (d m R r : Nat)
  u : Option (U × Nat) := none
def Dial.par (x : Dial) : Par := { x.p with vt := (x.u.map fun y => virtLock y.1 y.2).getD .empty }
abbrev Dial.h (x : Dial) (P : Par) : Hist := hQuad P false true x.d x.m x.R
variable (net : UInt64) (chid pk : W4) (Kp : List U → W4) {P : Par} (a : Nat) {v : Nat → Dial}
structure DialOk (P : Par) (v : Nat → Dial) : Prop where
  base : P.Ok ∧ P.dH - P.lgE ≤ 24
  each : ∀ t, (upP P (v t).par).Ok ∧ (v t).r < 2 ^ 64
theorem runQuad {o : Ops W4} {Q} {x y : Dial} {vs s} (r : Run o (upP P Q) (upH (x.h P) (y.h (upP P Q))) vs s) : Run o (upP P Q) (y.h (upP P Q)) vs s := by
  induction r with
  | nil => exact .nil
  | snoc _ f e ih => exact .snoc ih f e
def Dial.slot {o : Ops W4} {Hs} (x : Dial) (N : Sound o (upP P x.par) Hs) : Slot o (upP P x.par) Hs :=
  have e : (upP P x.par).vt.on = true → ∃ y : U × Nat, (upP P x.par).vt = virtLock y.1 y.2 := by
    show x.par.vt.on = true → ∃ y : U × Nat, x.par.vt = _
    unfold Dial.par; cases x.u; exact nofun; exact fun _ => ⟨_, rfl⟩
  ⟨N, fun q r => VirtSlotLock.aC o r q, fun q e r => VirtSlotLock.vC o r q e, fun h => (e h).elim fun _ g => (Slot.u N g).va h, fun h => (e h).elim fun _ g => (Slot.u N g).vg h⟩
def famQ (k : DialOk P v) : Fam (opsQuadK net chid pk Kp) P ((v 0).h P) where
  p t := (v t).par
  h t := (v t).h (upP P (v t).par)
  Au t := quorum (v t).r a
  N t :=
    let N := hQuad_sound (two := false) _ (k.each t).1 nofun (v t).d (v t).m (v t).R (opsQuad_ord net chid pk Kp) (opsQuad_num net chid pk Kp)
      (opsQuad_split net chid pk Kp (k.each t).1)
    (v t).slot ⟨N.cut, N.nfC, N.chkC, N.fileC, N.exp, N.nf_tag, N.nf_inj, fun r nc f z => (N.once (runQuad r) nc f z).imp
      fun R mk b n sn ps rows a1 a2 a3 a4 a5 a6 => R mk b n sn ps rows a1 a2 a3 a4 a5 (runQuad a6)⟩
  nf _ := rfl
  ok t := (k.each t).1
theorem readsQuad : Reads (opsQuadK net chid pk Kp) net chid Kp (fun c => lanesQuad pk c.1 c.2) fun c => WfQuad c.1 c.2 where
  num := opsQuad_num net chid pk Kp
  b3 t xs h := opsQuad_other net chid pk Kp (by unfold ledgerTag at h; omega) xs
  g := fun ⟨_, _⟩ h => by cases h <;> simp [opsQuadK]
  inj _ _ x y e := have := lanesQuad_inj pk x y e; Prod.ext this.1 this.2

section
variable {W : Type} [DecidableEq W] {o : Ops W} {Hs : Hist} (F : Fam o P Hs)
def Un.tab (o : Ops W) (P : Par) : Un W → List (Fact W × Wit W) := Sum.elim (·.tab o P) ([·])
def authC (o : Ops W) : Fact W × Wit W → List (Call W) | (_, .s w) => rowsQ o a 1 w.auth | _ => []
/-- extracted units: a leaf or lane fact with the height whose rules it meets, or a lift row -/
abbrev Ub (W : Type) := Nat × Un W ⊕ LWit W U Bool
def cl1 : Ub W → List (Call W) :=
  Sum.elim (fun x => x.2.calls (F.N x.1).sc.core ++ (x.2.tab o (F.at' x.1)).flatMap (authC a o)) fun l => liftC o [l]
def cl2 : Ub W → List (Call W) := Sum.elim (fun x => x.2.slotC (F.N x.1).sc) fun _ => []
/-- R holds on each unit, and the signatures that it reports verify -/
def AllTrue (Ver : W × W → Prop) (X : List (Ub W)) : Prop := ∀ t e, .inl (t, e) ∈ X → ∀ y ∈ e.tab o (F.at' t),
  ∃ l, R o (F.at' t) (upH Hs (F.h t)) (F.Au t) y.1 y.2 = some l ∧ ∀ s ∈ l, Ver s
theorem slot_ok {Au} {N : SC o P Hs} {y : Fact W × Wit W} {l c} (hP : P.Ok) (r : R o P Hs Au y.1 y.2 = some l) (q : c ∈ slotC N y) :
    ∃ hr x ps rs, P.ok (Hs.chk (val o) hr x ps rs) = true ∧ c ∈ N.chkC hr x ps rs := by
  unfold slotC at q; split at q; swap; cases q
  simp only [R, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Bool.and_eq_true] at r
  obtain ⟨_, _, ⟨_, ok⟩, _⟩ := r
  exact ⟨_, _, _, _, (V_ok hP.on ok).2.hist, q⟩
theorem cl2_ok {Ver X x c} (tr : AllTrue F Ver X) (m : x ∈ X) (q : c ∈ cl2 F x) :
    ∃ t hr x ps rs, (F.at' t).ok ((F.h t).chk (val o) hr x ps rs) = true ∧ c ∈ (F.N t).chkC hr x ps rs := by
  obtain ⟨t, e⟩ | _ := x; swap; cases q
  obtain ⟨y, my, q⟩ : ∃ y ∈ e.tab o (F.at' t), c ∈ slotC (F.N t).sc y := by
    cases e; exact mem_flatMap.1 q; exact ⟨_, .head _, q⟩
  obtain ⟨_, r, _⟩ := tr t e m y my
  exact ⟨t, slot_ok (F.ok t) r q⟩
theorem aC_tg (r q) : Tg (VirtSlotLock.aC o r q) := by unfold VirtSlotLock.aC VirtSlotLock.lockC; tg
theorem authC_tg (y) : Tg (authC a o y) := by
  unfold authC; split
  · unfold rowsQ; split
    · unfold rowC; tg
    · tg
  · tg
end
variable {net chid pk Kp a} (k : DialOk P v) {Ver : W4 × W4 → Prop} {X : List (Ub W4)} (tr : AllTrue (famQ net chid pk Kp a k) Ver X)
  {Ln : Lane W4} {ch : List (Blk W4 × List (Mt W4))} {s : St W4 (Win W4 × Ch W4)}
theorem rows_wf {d m hr x ps rs} (hP : P.Ok) (ok : P.ok (chkQuad (val (opsQuadK net chid pk Kp)) P false true d m hr x ps rs) = true) :
    ∀ c ∈ rowsC (opsQuadK net chid pk Kp) d (rs.drop (m + P.C)), WfQuad c.1 c.2 := fun c q => by
  rw [chkQuad, ok_app, Bool.and_eq_true] at ok
  exact calls_wf net chid pk Kp (two := false) (files := fun _ => []) (n := 0) hP (Nat.zero_le _) ok.2 c (mem_append_right _ q)
theorem scQuad (t) : ((famQ net chid pk Kp a k).N t).sc.core.Tg :=
  ⟨fun _ _ => Tg_pair (t := DomainTagNumber.nf) Tg_nil, fun _ _ => aC_tg _ _, fun _ _ _ => Tg_app.2 ⟨aC_tg _ _, by unfold VirtSlotLock.lfC VirtSlotLock.wC; tg⟩, fun _ _ _ _ => Tg_nil⟩
theorem tgCl (x) : Tg (cl1 a (famQ net chid pk Kp a k) x) := by
  cases x
  · exact Tg_app.2 ⟨Un.tg (scQuad k _) _, Tg_flat (authC_tg a)⟩
  · show Tg (liftC _ _); unfold liftC ChainCircuits.ancC; tg
theorem filesQuad (h : NodeO (opsQuadK net chid pk Kp) P ((v 0).h P) (famQ net chid pk Kp a k).sch Ln ch s) : ∀ c ∈ clear2 (famQ net chid pk Kp a k) ch, WfQuad c.1 c.2 := fun c m => by
  obtain ⟨t, _, m⟩ := mem_flatMap.1 (mem_eraseDups.1 m)
  have sp := h.split.1.spec (Fam.sch_ok _) P ((v 0).h P)
  have rm : _ < 2 ^ P.dH := sp.n ▸ sp.room
  refine calls_wf net chid pk Kp (cv := true) (d := 0) (hr := .z) (ports := []) (rs := []) k.base.1 ?_ ?_ c (mem_append_left _ m)
  · refine Nat.div_le_of_le_mul (Nat.le_trans (Nat.le_of_lt (Nat.lt_of_le_of_lt (by omega) rm)) ?_)
    show _ ≤ 2 ^ P.lgE * 2 ^ 24
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by have := k.base.2; omega)
  · simp [innerQuad, runsQuad, Par.ok, Chk.ok, val]
include tr
theorem rowsWf : ∀ x ∈ X, ∀ c ∈ cl2 (famQ net chid pk Kp a k) x, WfQuad c.1 c.2 := by
  intro x m c q
  obtain ⟨t, hr, e, ps, rs, ok, q⟩ := cl2_ok _ tr m q
  exact rows_wf (P := upP P (v t).par) (d := (v t).d) (m := (v t).m) (hr := hr) (x := e) (ps := ps) (rs := rs) (k.each t).1 ok c q
theorem trueCalls {C t e} (nc : NC (opsQuadK net chid pk Kp).H (zero (opsQuadK net chid pk Kp)) (C ++ X.flatMap (cl1 a (famQ net chid pk Kp a k))))
    (m : .inl (t, e) ∈ X) : let o := opsQuadK net chid pk Kp; let F := famQ net chid pk Kp a k
    ∀ x ∈ e.tab o (F.at' t), True1 o (F.at' t) (upH ((v 0).h P) (F.h t)) (F.Au t) (SgQ o a 1 Ver (C ++ X.flatMap (cl1 a F))) x := by
  intro o F x mx
  obtain ⟨l, r, u⟩ := tr t e m x mx
  refine ⟨Option.isSome_of_eq_some r, fun p w e1 e2 => ?_⟩
  obtain ⟨_, _⟩ := x; cases e1; cases e2
  exact (true_quorum ⟨nc, opsQuad_num _ _ _ _, F.ok t⟩ (k.each t).2 r u fun _ q =>
    mem_append_right _ (mem_flatMap.2 ⟨_, m, mem_append_right _ (mem_flatMap.2 ⟨_, mx, q⟩)⟩)).2 _ _ rfl rfl
/-- a unit answers its own item -/
theorem hasQuad {L : Nat → Lim} {C C2 t e y} (nc : NC (opsQuadK net chid pk Kp).H (zero (opsQuadK net chid pk Kp)) (C ++ X.flatMap (cl1 a (famQ net chid pk Kp a k))))
    (m : .inl (t, e) ∈ X) (it : match e with
      | .inl e => (L t).two = false ∧ e.item (opsQuadK net chid pk Kp) = y
      | .inr x => (L t).two = true ∧ x.1.item (opsQuadK net chid pk Kp) = y ∧ ∀ i l, x.1 ≠ .d i l) :
    let F := famQ net chid pk Kp a k; let D := C ++ X.flatMap (cl1 a F)
    Has F (SgQ (opsQuadK net chid pk Kp) a 1 Ver D) L D (C2 ++ X.flatMap (cl2 F)) t y := by
  intro F D
  have s : cl1 a F (.inl (t, e)) ⊆ D := fun _ q => mem_append_right _ (mem_flatMap.2 ⟨_, m, q⟩)
  have g := trueCalls k tr nc m
  refine ⟨e, ?_, (append_subset.1 s).1, fun _ q => mem_append_right _ (mem_flatMap.2 ⟨_, m, q⟩)⟩
  cases e; exact ⟨it.1, it.2, g⟩; exact ⟨it.1, it.2.1, g _ (.head _), it.2.2⟩
variable {B : List (Call W4)} (hB : Tg B)
include hB
/-- CLOSED, at the node. Free: dials, lane, Ver, the units, further clear calls B (devices, keys, notes, policies, the lane's). -/
theorem nodeQuad {Sg} (h : NodeO (opsQuadK net chid pk Kp) P ((v 0).h P) (famQ net chid pk Kp a k).sch Ln ch s) :
    let o := opsQuadK net chid pk Kp; let F := famQ net chid pk Kp a k
    let D := clear1 F ch ++ B ++ X.flatMap (cl1 a F); let D2 := clear2 F ch ++ X.flatMap (cl2 F)
    (NC o.H (zero o) D → Fresh ch ∧ Cover2 F Sg ch D D2) → OrBreak Kp (fun c => lanesQuad pk c.1 c.2) o.H (zero o) (clear2 F ch) X (cl2 F)
      (OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) (clear1 F ch ++ B) X (cl1 a F) (WitClean F Sg ch D D2)) :=
  node_break k.base.1 (readsQuad ..) hB (fun x _ => tgCl k x) (filesQuad k h) (rowsWf k tr) h
/-- CLOSED, on bytes. -/
theorem bytesQuad {L Check xs} (h : AcceptedO (opsQuadK net chid pk Kp) P ((v 0).h P) (famQ net chid pk Kp a k).sch L Ln Check xs ch s) :
    let o := opsQuadK net chid pk Kp; let F := famQ net chid pk Kp a k; let B' := stmtC (o := o) F.at' L ch ++ B
    let D := clear1 F ch ++ B' ++ X.flatMap (cl1 a F); let D2 := clear2 F ch ++ X.flatMap (cl2 F); let Sg := SgQ o a 1 Ver D
    (NC o.H (zero o) D → Fresh ch ∧ Knows o F.at' L Check xs ch (Has F Sg L D D2)) →
    OrBreak Kp (fun c => lanesQuad pk c.1 c.2) o.H (zero o) (clear2 F ch) X (cl2 F)
      (OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) (clear1 F ch ++ B') X (cl1 a F) (WitClean F Sg ch D D2)) :=
  bytes_break k.base.1 (readsQuad ..) hB (fun x _ => tgCl k x) (filesQuad k h.toNode) (rowsWf k tr) h
omit tr hB k in
/-- the default dials; from height T on, C = 4 with the virtual slot; any schedule of depths and rows -/
theorem std_dials (T : Nat) (u : U × Nat) (d m R : Nat → Nat) (r : Fin 64) : DialOk Par.stdLag fun t =>
    if t < T then ⟨Par.stdLag, d t, m t, R t, r, none⟩ else ⟨{ Par.stdLag with C := 4 }, d t, m t, R t, r, some u⟩ :=
  ⟨⟨stdLag_ok, by decide⟩, fun t => by
    split <;> exact ⟨{ stdLag_ok with C := by show 0 < _ ∧ _ ≤ 60; dsimp only [upP, Dial.par, Par.stdLag]; decide }, Nat.lt_trans r.2 (by decide)⟩⟩
omit tr hB k in
/-- the standard dials (C = 4, empty slot); the virtual slot from height T on -/
theorem stdFour_dials (T : Nat) (u : U × Nat) (d m R : Nat → Nat) (r : Fin 64) : DialOk Par.stdFour fun t =>
    ⟨Par.stdFour, d t, m t, R t, r, if t < T then none else some u⟩ :=
  ⟨⟨stdFour_ok, by decide⟩, fun _ => ⟨{ stdFour_ok with }, Nat.lt_trans r.2 (by decide)⟩⟩
end LedgerRules.Safe
#print axioms LedgerRules.Safe.nodeQuad
#print axioms LedgerRules.Safe.bytesQuad
#print axioms LedgerRules.Safe.hasQuad
