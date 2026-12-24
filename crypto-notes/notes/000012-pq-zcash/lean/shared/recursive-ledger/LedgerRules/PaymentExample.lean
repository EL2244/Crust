import LedgerRules.MachineSize
import LedgerRules.DesignEndTheorems
import LedgerRules.TermOrder
/-! Not void: one payment shown to the pool, two payees and values, then any calls. Every premise of quiet_K holds. -/
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules
/-- equality of documents as a plain test, node by node -/
def Doc.sameBy {W} (e : W → W → Bool) : Doc W → Doc W → Bool
  | .w x, .w y => e x y | .n j, .n k => j == k | .nil, .nil => true
  | .cons a b, .cons c d => a.sameBy e c && b.sameBy e d | .set a, .set b => a.sameBy e b | _, _ => false
theorem Doc.beq_sameBy {W} [DecidableEq W] (a b : Doc W) : (a == b) = a.sameBy (· == ·) b := by
  induction a generalizing b <;> cases b <;> simp_all [sameBy, Bool.beq_eq_decide_eq]
end LedgerRules
namespace LedgerRules.Law.NonVoidWitness
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TypedClosure LedgerRules.Criterion LedgerRules.Criterion.UnseenMerges LedgerRules.Sort List
def P0 : Par := { C := 2, lgE := 22, L := 0, lag := 1, dI := 3, dH := 26, room := 8, MAX := 1000, maxN := 2, own := false }
instance : Lives P0 false 8 := ⟨by decide⟩
def accts : List Acct := [(0, 0), (0, 1), (1, 0), (1, 1)]
theorem ord0 : StrictTotal Term.lt := ⟨Term.slt_irrefl, Term.slt_trans, fun a b => by
  cases h : a.slt b; cases g : b.slt a
  · exact .inl (Term.slt_total a b h g)
  · exact .inr (.inr g)
  · exact .inr (.inl h)⟩
abbrev V := designV P0 false 8 false
def mv (j v : Nat) : List (Move (V Term symOps)) :=
  [.plan 0 0 0 { ins := [], outs := [(.acct (1, j), v, 0), (.acct (0, 0), 9 - v, 0)], pub := -11, cap := 2, chg := .acct (0, 0), ext := { coin := 1 } } 0,
   .join 0 [] [], .press 0 [], .prove 0 0 0 1 0 [], .send 0 [.pool]]
/-- request i in the world that pays v to address j -/
def rd (j v i : Nat) : Ev × Nat := ([.plan 0 0 0 [] [(some (1, j), v, 0), (some (0, 0), 9 - v, 0)] (-11) 2 (some (0, 0)) 0 0 { coin := 1 } [0, 0, 0] 0 false,
  .join 0 [] 0 [0, 1] false, .press 0 [] false, .prove 0 0 1 0 0 0 [] false, .send 0 [.pool]].getD i .nop, 0)
abbrev cl := cook false (inPool (dialOf P0 false 8))
abbrev lk := leakK (dialOf P0 false 8)
def sz : Term → Nat | .cons x r => sz x + sz r + 1 | .h _ x => sz x + 1 | _ => 1
theorem sz_eq (x) : (subl x).length = sz x := by induction x <;> simp_all [subl, sz]
def ok (j v k : Nat) (u : World (V Term symOps)) : Bool := (fair .fresh u && !taped u && cl u.ev.reverse) && u.ev.reverse.map Ev.req == (range k).map (rd j v · |>.1) &&
  ((mv j v).take k).map Move.disk == (range k).map (rd j v · |>.2) && ((mv j v).take k).all (·.input == .nil) && u.view.tail.all (· == .nil) &&
  ((u.view.flatMap Doc.words).map sz).sum ≤ 2 ^ 60 && (k < 5 || 7 ≤ (u.view.flatMap Doc.words).length)
theorem met : ∀ k < 6, ((run (symEnv accts [.pool]) (World.start _) ((mv 0 4).take k)).any fun u => (run (symEnv accts [.pool]) (World.start _) ((mv 1 7).take k)).any fun u' =>
    ok 0 4 k u && ok 1 7 k u' && lk [.pool] u.ev.reverse == lk [.pool] u'.ev.reverse) = true := by simp only [Doc.beq_sameBy]; decide +kernel
theorem dials : Dials P0 false := ⟨rfl, by decide, by constructor <;> first | exact fun _ => rfl | decide, nofun⟩
/-- five requests, then the calls q -/
def adv (q : List Nat × Doc W256 → Nat × List W256) : BAdv W256 Nat := fun o => if o.1.length < 5 ∧ o.1 = range o.1.length then .inr (o.1.length, .nil) else .inl (q o)
variable {lw : W256 → W256 → Bool} {q : List Nat × Doc W256 → Nat × List W256} (o : StrictTotal lw)
variable (lw q) in
abbrev X (j v : Nat) : Exp W256 Nat := ⟨V, accts, [.pool], .fresh, cl, fun _ _ => False, lw, codeK.strat (adv q), rd j v, SmK P0⟩
theorem side {j v k u} (r : run (symEnv accts [.pool]) (World.start _) ((mv j v).take k) = some u) (h : ok j v k u = true) : let p : Play V accts [.pool] := ⟨_, ord0, _, u, r⟩
    (X lw q 0 4).Side (rd j v) (range k) p ∧ (p.seen 1).words = [] ∧ ((u.view.flatMap Doc.words).map sz).sum ≤ 2 ^ 60 := by
  unfold ok at h; rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, _⟩ := h
  have d := fun m h => beq_iff_eq.1 (all_eq_true.1 d m h)
  refine ⟨⟨Prod.ext (beq_iff_eq.1 b) (beq_iff_eq.1 c), Bool.and_eq_true_iff.2 ((Bool.and_eq_true_iff.1 a).imp_left fun a => Bool.and_eq_true_iff.2 ⟨a, Bool.and_eq_true_iff.2 ⟨rfl, all_eq_true.2 fun m h => by
    split; (rw [d _ h]; rfl); rfl⟩⟩), d⟩, eq_nil_iff_forall_not_mem.2 fun x m => ?_, of_decide_eq_true f⟩
  rcases mem_append.1 m with m | m <;> obtain ⟨y, z, m⟩ := wl.1 m
  · rw [append_nil] at z; obtain ⟨_, z', rfl⟩ := mem_map.1 z; rw [d _ z'] at m; cases m
  · obtain ⟨y, z', rfl⟩ := mem_map.1 z; rw [beq_iff_eq.1 (all_eq_true.1 e y (drop_one ▸ z'))] at m; cases m
theorem both (k) (l : k < 6) : ∃ p p' : Play V accts [.pool], (∀ j v r, (j, v, r) = (0, 4, p) ∨ (j, v, r) = (1, 7, p') → (X lw q 0 4).Side (rd j v) (range k) r ∧ (r.seen 1).words = [] ∧
    ((r.w.view.flatMap Doc.words).map sz).sum ≤ 2 ^ 60) ∧ lk [.pool] p.x = lk [.pool] p'.x := by
  obtain ⟨u, a, h⟩ := (Option.any_eq_true ..).1 (met k l); obtain ⟨u', b, h⟩ := (Option.any_eq_true ..).1 h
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
theorem tape {l n t} (f : Fol (fun _ _ => False) (codeK.strat (adv q)) l n t) : ∃ k < 6, t.rq = range k ∧ t.inp = replicate k .nil := by
  induction f with
  | nil => exact ⟨0, by decide, rfl, rfl⟩
  | ask _ _ _ ih => exact ih
  | @mv n t a i v _ s _ _ ih =>
    obtain ⟨k, _, x, y⟩ := ih; unfold Code.strat adv at s
    by_cases c : (t.obs l).1.length < 5 ∧ (t.obs l).1 = range (t.obs l).1.length
    · simp only [if_pos c] at s; cases s
      have e : (t.obs l).1.length = k := by simp [Tape.obs, x]
      exact ⟨k + 1, by omega, by rw [e, x, range_succ], by rw [y, replicate_succ']; rfl⟩
    · simp only [if_neg c] at s; cases s
theorem shows (j v) (e : (j, v) = (0, 4) ∨ (j, v) = (1, 7)) (n) : (X lw q j v).Shows n (2 ^ 60) := fun l _ _ t p r => by
  obtain ⟨k, lt, x, y⟩ := tape r.1.2.1; obtain ⟨a, b, h, _⟩ := both (lw := lw) (q := q) k lt
  obtain ⟨z, s, w, c⟩ : ∃ z : Play V accts [.pool], (X lw q 0 4).Side (rd j v) (range k) z ∧ (z.seen 1).words = [] ∧ ((z.w.view.flatMap Doc.words).map sz).sum ≤ 2 ^ 60 :=
    e.elim (fun e => by cases e; exact ⟨a, h 0 4 a (.inl rfl)⟩) fun e => by cases e; exact ⟨b, h 1 7 b (.inr rfl)⟩
  obtain ⟨u, u1, u2, _, _, u3, u4⟩ := (loc_calm false 8 accts [.pool] .fresh dials (twins_Q 8 dials.ok rfl dials.lag dials.win .fresh)).1 z p.lt s.2.1 p.ord fun a b m _ => by
    rw [w] at m; exact m.elim nofun False.elim
  have vw := (det (fun _ => wire_V ..) u p u1 (by rw [u2, s.1, r.1.2.2.1, x]) (by
    rw [r.1.2.2.2.1, y, show u.ms.map Move.input = z.ms.map Move.input by simpa using dlist_inj (Doc.cons.inj u3).1, Exp.nils s, length_range])).2.1
  refine ⟨(z.w.view.flatMap Doc.words).flatMap subl, by rw [length_flatMap]; simpa only [sz_eq] using c, fun x m => ?_⟩
  obtain ⟨y, ⟨d, m, i⟩, g⟩ := m.subl
  obtain ⟨d', m', e⟩ := mem_map.1 (u4 _ p.ord ▸ vw ▸ mem_map_of_mem (f := Doc.wire p.lt) m)
  exact mem_flatMap.2 ⟨y, mem_flatMap.2 ⟨d', m', mem_wire.1 (e ▸ mem_wire.2 i)⟩, g⟩
include o
/-- paying 4 to one address against 7 to another: n steps, calls of at most c words, any byte order -/
theorem live (c n) (hc : c ≤ aK) (hq : ∀ y, (q y).1 < 256 ∧ (q y).2.length ≤ c) : rd 0 4 ≠ rd 1 7 ∧
    (X lw q 0 4).Adv (rd 1 7) lk codeK n (2 ^ 60 + n) (2 ^ 60 + n + n * c + (2 ^ 64 + 1)) fun _ => 0 := by
  have b := fun j v e => byte_shows (c := c) (w := rd j v) (B := cl) dials (by decide)
    (fun x h => calm_disk ((twins_Q 8 dials.ok rfl dials.lag dials.win .fresh).cls x (Bool.and_eq_true_iff.1 h).1).1) (.inl ⟨_, rfl⟩) (adv q)
    (fun y g ws e => by unfold adv at e; split at e; cases e; have := hq y; rw [Sum.inl.inj e] at this; exact ⟨this.1, this.2.trans hc⟩)
    (fun y => by unfold adv; by_cases z : y.1.length < 5 ∧ y.1 = range y.1.length; simp only [if_pos z]; exact Nat.zero_le _; simp only [if_neg z]; exact (hq y).2)
    (shows (lw := lw) j v e n)
  exact ⟨fun e => absurd (congrFun e 0) (by decide), (quiet_K false 8 accts [.pool] .fresh dials).1 _ _ _ _ codeK lw _ _ _ _ n _ _ o smK_cst (b _ _ (.inl rfl)) (b _ _ (.inr rfl)) quiet⟩
end LedgerRules.Law.NonVoidWitness
#print axioms LedgerRules.Law.NonVoidWitness.live
