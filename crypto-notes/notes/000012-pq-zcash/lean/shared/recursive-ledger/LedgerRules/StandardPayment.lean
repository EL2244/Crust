import LedgerRules.PaymentExample
import LedgerRules.QuietSlotMachine
import LedgerRules.StandardPrivacy
import LedgerRules.FirstEpochKernelForm
/-! The byte bound for observers that write nothing, at the standard settings, and an observer that meets its hypotheses on either form of history:
    one deposit shown to the mempool, paying 4 to one address or 7 to another, then any hash calls. -/
set_option maxRecDepth 100000
set_option exponentiation.threshold 300
set_option linter.unusedVariables false
namespace LedgerRules.Law.StandardPayment
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TypedClosure LedgerRules.Criterion LedgerRules.Criterion.UnseenMerges LedgerRules.Sort List
open NonVoidWitness (accts ord0 rd sz sz_eq adv tape)
/-- quiet_K for the code on 256-bit words, from a count of the terms under what the observer sees -/
theorem quiet_words (s : SortingForm.Sw) (mde a C) : let g := dialOf s.par s.two s.rows
    Both s.par s.two true s.rows C (fun D B => ∀ (A : Type) (b : BAdv W256 A) lw w w' n M N,
      let X : Exp W256 A := ⟨D, a, C, mde, B, fun _ _ => False, lw, codeK.strat b, w, SmK s.par⟩
      StrictTotal lw → (∀ x ∈ a, x.2 < 2 ^ 64) → (∀ o g ws, b o = .inl (g, ws) → g < 256 ∧ ws.length ≤ aK) → X.Quiet (leakK g) (fun _ => w') →
      (∀ v, v = w ∨ v = w' → ({ X with w := v, Sm := fun _ => False } : Exp W256 A).Size codeK.c n M N) →
      X.Adv w' (leakK g) codeK n M (N + (2 ^ 64 + 1)) fun _ => 0) (inPool g) := by
  intro g
  have d := s.ok.sort; have k := quiet_K true s.rows a C mde d
  have nd : ∀ x, cook true (inPool g) x = true → noDisk x = true := fun x h => calm_disk ((twins_Q s.rows d.ok d.vt d.lag d.win mde).cls x (Bool.and_eq_true_iff.1 h).1).1
  exact ⟨fun A b lw w w' n M N o ac hb q z => k.1 _ _ _ _ codeK lw _ _ _ _ n _ _ o smK_cst (byte_K d ac nd (.inl ⟨_, rfl⟩) b hb (z _ (.inl rfl))) (byte_K d ac nd (.inl ⟨_, rfl⟩) b hb (z _ (.inr rfl))) q,
    fun A b lw w w' n M N o ac hb q z => have nd := fun x h => nd x (Bool.and_eq_true_iff.1 h).1
      k.2 _ _ _ _ codeK lw _ _ _ _ n _ _ o smK_cst (byte_K d ac nd (.inr (.inr (.inr ⟨_, _, rfl⟩))) b hb (z _ (.inl rfl))) (byte_K d ac nd (.inr (.inr (.inr ⟨_, _, rfl⟩))) b hb (z _ (.inr rfl))) q⟩
/-- the bound is below 2^-94 at M = N = 2^80 -/
theorem figure : 2 * (2 ^ 80 * (2 ^ 80 + (2 ^ 64 + 2))) * 2 ^ 94 < 2 ^ 256 := by decide
abbrev P : Par := .stdFour
def mv {c : Core Term} (j v : Nat) : List (Move c) :=
  [.plan 0 0 0 { ins := [], outs := [(.acct (1, j), v, 0), (.acct (0, 0), 9 - v, 0)], pub := -11, cap := 2, chg := .acct (0, 0), ext := { coin := 1 } } 0,
   .join 0 [] [], .press 0 [], .prove 0 0 0 1 0 [], .send 0 [.pool]]
def ok {c : Core Term} (B : List Ev → Bool) (j v k : Nat) (u : World c) : Bool := (fair .fresh u && !taped u && B u.ev.reverse) && u.ev.reverse.map Ev.req == (range k).map (rd j v · |>.1) &&
  ((mv (c := c) j v).take k).map Move.disk == (range k).map (rd j v · |>.2) && ((mv (c := c) j v).take k).all (·.input == .nil) && u.view.tail.all (· == .nil) &&
  ((u.view.flatMap Doc.words).map sz).sum ≤ 2 ^ 20 && (k < 5 || 7 ≤ (u.view.flatMap Doc.words).length)
def plays (c : Core Term) (lt : Term → Term → Bool) (B : List Ev → Bool) (L : Leak) : Bool := (range 6).all fun k =>
  (run (symEnv accts [.pool] lt) (World.start c) ((mv 0 4).take k)).any fun u => (run (symEnv accts [.pool] lt) (World.start c) ((mv 1 7).take k)).any fun u' =>
    ok B 0 4 k u && ok B 1 7 k u' && L [.pool] u.ev.reverse == L [.pool] u'.ev.reverse
namespace Games
abbrev s : SortingForm.Sw := ⟨false, false, true, true⟩
abbrev V := designV P false 16400 true
abbrev cl := cook true (inPool (dialOf P false 16400))
abbrev lk := leakK (dialOf P false 16400)
theorem dials : Dials P false := s.ok.sort
instance : Lives P false 16400 := std_floors.1
theorem met : plays (V Term symOps) Term.lt cl lk = true := by
  rw [show V Term symOps = _ from Fast.quickV_eq symOps P true _ (hGap_law symOps false dials.ok _ (Safe.ord_of ord0) (numInj_sym _) nofun)]; simp only [plays, Doc.beq_sameBy]; decide +kernel
variable {lw : W256 → W256 → Bool} {q : List Nat × Doc W256 → Nat × List W256} (o : StrictTotal lw)
variable (lw q) in
abbrev X (j v : Nat) : Exp W256 Nat := ⟨V, accts, [.pool], .fresh, cl, fun _ _ => False, lw, codeK.strat (adv q), rd j v, SmK P⟩
theorem side {j v k u} (r : run (symEnv accts [.pool]) (World.start _) ((mv j v).take k) = some u) (h : ok cl j v k u = true) : let p : Play V accts [.pool] := ⟨_, ord0, _, u, r⟩
    (X lw q 0 4).Side (rd j v) (range k) p ∧ (p.seen 1).words = [] ∧ ((u.view.flatMap Doc.words).map sz).sum ≤ 2 ^ 20 := by
  unfold ok at h; rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, _⟩ := h
  have d := fun m h => beq_iff_eq.1 (all_eq_true.1 d m h)
  refine ⟨⟨Prod.ext (beq_iff_eq.1 b) (beq_iff_eq.1 c), Bool.and_eq_true_iff.2 ((Bool.and_eq_true_iff.1 a).imp_left fun a => Bool.and_eq_true_iff.2 ⟨a, Bool.and_eq_true_iff.2 ⟨rfl, all_eq_true.2 fun m h => by
    split; (rw [d _ h]; rfl); rfl⟩⟩), d⟩, eq_nil_iff_forall_not_mem.2 fun x m => ?_, of_decide_eq_true f⟩
  rcases mem_append.1 m with m | m <;> obtain ⟨y, z, m⟩ := wl.1 m
  · rw [append_nil] at z; obtain ⟨_, z', rfl⟩ := mem_map.1 z; rw [d _ z'] at m; cases m
  · obtain ⟨y, z', rfl⟩ := mem_map.1 z; rw [beq_iff_eq.1 (all_eq_true.1 e y (drop_one ▸ z'))] at m; cases m
theorem both (k) (l : k < 6) : ∃ p p' : Play V accts [.pool], (∀ j v r, (j, v, r) = (0, 4, p) ∨ (j, v, r) = (1, 7, p') → (X lw q 0 4).Side (rd j v) (range k) r ∧ (r.seen 1).words = [] ∧
    ((r.w.view.flatMap Doc.words).map sz).sum ≤ 2 ^ 20) ∧ lk [.pool] p.x = lk [.pool] p'.x := by
  obtain ⟨u, a, h⟩ := (Option.any_eq_true ..).1 (all_eq_true.1 met k (mem_range.2 l)); obtain ⟨u', b, h⟩ := (Option.any_eq_true ..).1 h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact ⟨⟨_, ord0, _, u, a⟩, ⟨_, ord0, _, u', b⟩, fun j v r e => by rcases e with e | e <;> cases e; exact side a h.1.1; exact side b h.1.2, beq_iff_eq.1 h.2⟩
theorem check (k) (l : k < 6) : (X lw q 0 4).Check lk (fun _ => rd 1 7) (range k) :=
  let ⟨p, p', h, e⟩ := both (lw := lw) (q := q) k l; ⟨p, p', (h _ _ _ (.inl rfl)).1, (h _ _ _ (.inr rfl)).1, by show LeakEq (lk [.pool] p.x) (lk [.pool] p'.x); rw [e]; exact Obs.Iso.refl _⟩
theorem quiet : (X lw q 0 4).Quiet lk fun _ => rd 1 7 := ⟨check 0 (by decide), fun y _ => by
  by_cases c : y.1.length < 5 ∧ y.1 = range y.1.length
  · rw [show (X lw q 0 4).s y = .inr (y.1.length, .nil) by simp only [Code.strat, adv, if_pos c]; rfl]; exact ⟨rfl, by have := check (lw := lw) (q := q) _ (Nat.succ_lt_succ c.1); rwa [range_succ, ← c.2] at this⟩
  · rw [show (X lw q 0 4).s y = .inl (.h (q y).1 (.ofList (codeK.call y.2.words (q y).1 (q y).2))) by simp only [Code.strat, adv, if_neg c]]
    show Term.wf _ = true; rw [Term.wf, Term.built, Code.call]
    refine Bool.or_eq_true_iff.2 (.inr (Code.built_list (forall_mem_map.2 fun z _ => ?_)))
    unfold Code.prs; (repeat' split) <;> rfl⟩
theorem shows (j v) (e : (j, v) = (0, 4) ∨ (j, v) = (1, 7)) (n) : (X lw q j v).Shows n (2 ^ 20) := fun l _ _ t p r => by
  obtain ⟨k, lt, x, y⟩ := tape r.1.2.1; obtain ⟨a, b, h, _⟩ := both (lw := lw) (q := q) k lt
  obtain ⟨z, s, w, c⟩ : ∃ z : Play V accts [.pool], (X lw q 0 4).Side (rd j v) (range k) z ∧ (z.seen 1).words = [] ∧ ((z.w.view.flatMap Doc.words).map sz).sum ≤ 2 ^ 20 :=
    e.elim (fun e => by cases e; exact ⟨a, h 0 4 a (.inl rfl)⟩) fun e => by cases e; exact ⟨b, h 1 7 b (.inr rfl)⟩
  obtain ⟨u, u1, u2, _, _, u3, u4⟩ := (loc_calm true 16400 accts [.pool] .fresh dials (twins_Q 16400 dials.ok rfl dials.lag dials.win .fresh)).1 z p.lt s.2.1 p.ord fun a b m _ => by
    rw [w] at m; exact m.elim nofun False.elim
  have vw := (det (fun _ => wire_V ..) u p u1 (by rw [u2, s.1, r.1.2.2.1, x]) (by
    rw [r.1.2.2.2.1, y, show u.ms.map Move.input = z.ms.map Move.input by simpa using dlist_inj (Doc.cons.inj u3).1, Exp.nils s, length_range])).2.1
  refine ⟨(z.w.view.flatMap Doc.words).flatMap subl, by rw [length_flatMap]; simpa only [sz_eq] using c, fun x m => ?_⟩
  obtain ⟨y, ⟨d, m, i⟩, g⟩ := m.subl
  obtain ⟨d', m', e⟩ := mem_map.1 (u4 _ p.ord ▸ vw ▸ mem_map_of_mem (f := Doc.wire p.lt) m)
  exact mem_flatMap.2 ⟨y, mem_flatMap.2 ⟨d', m', mem_wire.1 (e ▸ mem_wire.2 i)⟩, g⟩
include o
/-- n steps, calls of at most c words, any order of words -/
theorem live (c n) (hc : c ≤ aK) (hq : ∀ y, (q y).1 < 256 ∧ (q y).2.length ≤ c) : rd 0 4 ≠ rd 1 7 ∧
    (X lw q 0 4).Adv (rd 1 7) lk codeK n (2 ^ 20 + n) (2 ^ 20 + n + n * c + (2 ^ 64 + 1)) fun _ => 0 :=
  have br : Brief (adv q) c := fun y => by unfold adv; by_cases z : y.1.length < 5 ∧ y.1 = range y.1.length; simp only [if_pos z]; exact Nat.zero_le _; simp only [if_neg z]; exact (hq y).2
  ⟨fun e => absurd (congrFun e 0) (by decide), (quiet_words s .fresh accts [.pool]).1 _ (adv q) lw _ _ n _ _ o (by decide)
    (fun y g ws e => by unfold adv at e; split at e; cases e; have := hq y; rw [Sum.inl.inj e] at this; exact ⟨this.1, this.2.trans hc⟩) quiet
    fun v e => size_of (e := codeK) rfl (fun _ => id) br (by rcases e with rfl | rfl; exact shows 0 4 (.inl rfl) n; exact shows 1 7 (.inr rfl) n)⟩
end Games
namespace Trees
open LedgerRules.PassiveSlot LedgerRules.Priv LedgerRules.Priv.DeliverySim MachineLibrary EndedOrderLaw
abbrev H := hQuad P false false 13 8 16384
abbrev V := dQuadV P false false 13 8 16384 true
abbrev cl := cook true (inPool (dialOf P false 16384))
abbrev lk := leakK (dialOf P false 16384)
def le : Term → Term → Bool := ended Term.lt (zero (symOps Term.lt)) (oneQuad (val (symOps Term.lt)))
theorem le_ok : StrictTotal le ∧ ends le := ended_ok ord0
theorem fit : P.QuadOk false false 13 8 16384 := Games.s.quadOk false 16384
instance fl : Flo P H := Games.s.floQuad false
theorem met : plays (V Term (symOps le)) le cl lk = true := by
  rw [show V Term (symOps le) = _ from Fast.quickV_eq (symOps le) P true _
    (hQuad_law (two := false) (symOps le) fit.ok nofun 13 8 16384 (Safe.ord_of le_ok.1) (numInj_sym _) (split_plain _ _) (by decide) (by decide))]; simp only [plays, Doc.beq_sameBy]; decide +kernel
theorem wire (W) [DecidableEq W] (o) : Wire (V W o) := Safe.X.wireV (Safe.X.wireS (designQuad_wire (W := W) (o := o) (P := P) (two := false) (cv := false) (d := 13) (m := 8) (R := 16384)))
theorem loc : EndedOrderLaw.Loc V accts [.pool] .fresh cl fun _ _ => False :=
  (EndedOrderLaw.loc_V true accts [.pool] ⟨fit.ok, rfl, hQuad_plaw fit.ok fit.start, TwoOrders.BlindTight.TagSlotCore.llQuad ..⟩ fun x b => by
    simp only [inPool, inPas, pasv, Bool.and_eq_true] at b
    exact all_eq_true.2 fun e m => by have := all_eq_true.1 b.1.1.1.1 e m; revert this; split <;> simp_all).loc .fresh
def Shows (X : EndedOrderLaw.Exp W256 Nat) (n m : Nat) : Prop := ∀ l, ∀ k ≤ n, ∀ t p, X.grun l k t p → ∃ L : List Term, L.length ≤ m ∧ ∀ x, Sub (X.outs p) x → x ∈ L
theorem size_of {X : EndedOrderLaw.Exp W256 Nat} {b c n m} (s : X.s = codeK.strat b) (z : ∀ x, ¬ X.Sm x) (h : Brief b c) (o : Shows X n m) : X.Size codeK.c n (m + n) (m + n + n * c) := fun l _ k le t p r F f => by
  obtain ⟨L, l1, l2⟩ := o l k le t p r; obtain ⟨i, K, k1, k2, k3⟩ := fol_size h (s ▸ r.1.2.1)
  have g : ∀ x ∈ F, x ∈ L ++ t.asks ∨ x ∈ K := fun x m => or_assoc.2 ((k3 x ((f x m).mono fun y u => u.resolve_right (z y))).imp_left fun u => l2 x (u.mono fun y ⟨d, v, w⟩ => by
    rw [← r.1.2.2.2.2] at v; obtain ⟨d, v', rfl⟩ := mem_map.1 v; exact ⟨d, v', mem_wire.1 w⟩)) |>.imp_left mem_append.2
  have cd : ∀ M : List Term, (∀ x ∈ F, x ∈ M) → F.card ≤ M.length := fun M h => (Finset.card_le_card fun x m => mem_toFinset.2 (h x m)).trans (toFinset_card_le _)
  have := Nat.mul_le_mul_right c le
  exact ⟨(cd (L ++ t.asks ++ K) fun x m => mem_append.2 (g x m)).trans (by simp; omega),
    fun nc => (cd (L ++ t.asks) fun x m => (g x m).resolve_right fun u => by have := nc x m; rw [k2 x u] at this; cases this).trans (by simp; omega)⟩
variable {lw : W256 → W256 → Bool} {q : List Nat × Doc W256 → Nat × List W256}
variable (lw q) in
abbrev X (j v : Nat) : EndedOrderLaw.Exp W256 Nat := ⟨V, accts, [.pool], .fresh, cl, fun _ _ => False, lw, codeK.strat (adv q), rd j v, SmQuad P⟩
theorem side {j v k u} (r : run (symEnv accts [.pool] le) (World.start _) ((mv j v).take k) = some u) (h : ok cl j v k u = true) : let p : Play V accts [.pool] := ⟨_, le_ok.1, _, u, r⟩
    (X lw q 0 4).Side (rd j v) (range k) p ∧ (p.seen 1).words = [] ∧ ((u.view.flatMap Doc.words).map sz).sum ≤ 2 ^ 20 := by
  unfold ok at h; rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, _⟩ := h
  have d := fun m h => beq_iff_eq.1 (all_eq_true.1 d m h)
  refine ⟨⟨Prod.ext (beq_iff_eq.1 b) (beq_iff_eq.1 c), gdE_iff.2 ⟨Bool.and_eq_true_iff.2 ((Bool.and_eq_true_iff.1 a).imp_left fun a => Bool.and_eq_true_iff.2 ⟨a, Bool.and_eq_true_iff.2 ⟨rfl, all_eq_true.2 fun m h => by
    split; (rw [d _ h]; rfl); rfl⟩⟩), le_ok.2⟩, d⟩, eq_nil_iff_forall_not_mem.2 fun x m => ?_, of_decide_eq_true f⟩
  rcases mem_append.1 m with m | m <;> obtain ⟨y, z, m⟩ := wl.1 m
  · rw [append_nil] at z; obtain ⟨_, z', rfl⟩ := mem_map.1 z; rw [d _ z'] at m; cases m
  · obtain ⟨y, z', rfl⟩ := mem_map.1 z; rw [beq_iff_eq.1 (all_eq_true.1 e y (drop_one ▸ z'))] at m; cases m
theorem both (k) (l : k < 6) : ∃ p p' : Play V accts [.pool], (∀ j v r, (j, v, r) = (0, 4, p) ∨ (j, v, r) = (1, 7, p') → (X lw q 0 4).Side (rd j v) (range k) r ∧ (r.seen 1).words = [] ∧
    ((r.w.view.flatMap Doc.words).map sz).sum ≤ 2 ^ 20) ∧ lk [.pool] p.x = lk [.pool] p'.x := by
  obtain ⟨u, a, h⟩ := (Option.any_eq_true ..).1 (all_eq_true.1 met k (mem_range.2 l)); obtain ⟨u', b, h⟩ := (Option.any_eq_true ..).1 h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact ⟨⟨_, le_ok.1, _, u, a⟩, ⟨_, le_ok.1, _, u', b⟩, fun j v r e => by rcases e with e | e <;> cases e; exact side a h.1.1; exact side b h.1.2, beq_iff_eq.1 h.2⟩
theorem check (k) (l : k < 6) : (X lw q 0 4).Check lk (fun _ => rd 1 7) (range k) :=
  let ⟨p, p', h, e⟩ := both (lw := lw) (q := q) k l; ⟨p, p', (h _ _ _ (.inl rfl)).1, (h _ _ _ (.inr rfl)).1, by show LeakEq (lk [.pool] p.x) (lk [.pool] p'.x); rw [e]; exact Obs.Iso.refl _⟩
theorem quiet : (X lw q 0 4).Quiet lk fun _ => rd 1 7 := ⟨check 0 (by decide), fun y _ => by
  by_cases c : y.1.length < 5 ∧ y.1 = range y.1.length
  · rw [show (X lw q 0 4).s y = .inr (y.1.length, .nil) by simp only [Code.strat, adv, if_pos c]; rfl]; exact ⟨rfl, by have := check (lw := lw) (q := q) _ (Nat.succ_lt_succ c.1); rwa [range_succ, ← c.2] at this⟩
  · rw [show (X lw q 0 4).s y = .inl (.h (q y).1 (.ofList (codeK.call y.2.words (q y).1 (q y).2))) by simp only [Code.strat, adv, if_neg c]]
    show Term.wf _ = true; rw [Term.wf, Term.built, Code.call]
    refine Bool.or_eq_true_iff.2 (.inr (Code.built_list (forall_mem_map.2 fun z _ => ?_)))
    unfold Code.prs; (repeat' split) <;> rfl⟩
theorem shows (j v) (e : (j, v) = (0, 4) ∨ (j, v) = (1, 7)) (n) : Shows (X lw q j v) n (2 ^ 20) := fun l _ _ t p r => by
  obtain ⟨k, lt, x, y⟩ := tape r.1.2.1; obtain ⟨a, b, h, _⟩ := both (lw := lw) (q := q) k lt
  obtain ⟨z, s, w, c⟩ : ∃ z : Play V accts [.pool], (X lw q 0 4).Side (rd j v) (range k) z ∧ (z.seen 1).words = [] ∧ ((z.w.view.flatMap Doc.words).map sz).sum ≤ 2 ^ 20 :=
    e.elim (fun e => by cases e; exact ⟨a, h 0 4 a (.inl rfl)⟩) fun e => by cases e; exact ⟨b, h 1 7 b (.inr rfl)⟩
  obtain ⟨u, u1, u2, _, _, u3, u4⟩ := loc z p.lt s.2.1 p.ord (gdE_iff.1 r.2).2 fun a b m _ => by
    rw [w] at m; exact m.elim nofun False.elim
  have vw := (det (fun _ => wire ..) u p u1 (by rw [u2, s.1, r.1.2.2.1, x]) (by
    rw [r.1.2.2.2.1, y, show u.ms.map Move.input = z.ms.map Move.input by simpa using dlist_inj (Doc.cons.inj u3).1, EndedOrderLaw.Exp.nils s, length_range])).2.1
  refine ⟨(z.w.view.flatMap Doc.words).flatMap subl, by rw [length_flatMap]; simpa only [sz_eq] using c, fun x m => ?_⟩
  obtain ⟨y, ⟨d, m, i⟩, g⟩ := m.subl
  obtain ⟨d', m', e⟩ := mem_map.1 (u4 _ p.ord ▸ vw ▸ mem_map_of_mem (f := Doc.wire p.lt) m)
  exact mem_flatMap.2 ⟨y, mem_flatMap.2 ⟨d', m', mem_wire.1 (e ▸ mem_wire.2 i)⟩, g⟩
/-- n steps, calls of at most c words, the order of numbers -/
theorem live (c n) (hc : c ≤ aK) (hq : ∀ y, (q y).1 < 256 ∧ (q y).2.length ≤ c) :
    (X lwK q 0 4).Adv (rd 1 7) lk codeK n (2 ^ 20 + n) (2 ^ 20 + n + n * c + (2 ^ 64 + 2)) fun _ => 0 :=
  have br : Brief (adv q) c := fun y => by unfold adv; by_cases z : y.1.length < 5 ∧ y.1 = range y.1.length; simp only [if_pos z]; exact Nat.zero_le _; simp only [if_neg z]; exact (hq y).2
  ((quiet_Q true accts [.pool] .fresh fit {}).1.1 _ (adv q) _ _ n _ _ (by decide)
    (fun y g ws e => by unfold adv at e; split at e; cases e; have := hq y; rw [Sum.inl.inj e] at this; exact ⟨this.1, this.2.trans hc⟩) quiet
    fun v e => size_of rfl (fun _ => id) br (by rcases e with rfl | rfl; exact shows 0 4 (.inl rfl) n; exact shows 1 7 (.inr rfl) n)).1
end Trees
end LedgerRules.Law.StandardPayment
#print axioms LedgerRules.Law.StandardPayment.quiet_words
#print axioms LedgerRules.Law.StandardPayment.Games.live
#print axioms LedgerRules.Law.StandardPayment.Trees.live
