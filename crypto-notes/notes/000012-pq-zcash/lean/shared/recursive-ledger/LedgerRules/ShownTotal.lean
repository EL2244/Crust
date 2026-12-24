import LedgerRules.UngroundedRequest
import LedgerRules.CountPerCoalition
import LedgerRules.OrderTransport
/-! A broken variant of any core: each stamp and each block also shows the total that its payments pay out. It fails the clauses (A) and (C)
    wherever two runs with one leak differ in that total. -/
namespace LedgerRules.Shows
open LedgerRules.Criterion LedgerRules.Criterion.TwoOrders LedgerRules.TakenNotions List
@[reducible] def shows {W : Type} (c : Core W) : Core W := let f (ch : List (c.Blk × Nat)) := ch.map (·.1)
  { c with
    Plan := c.Plan × Nat, Pack := c.Pack × Nat, Blk := c.Blk × Nat
    docPlan := fun p => .cons (.n p.2) (c.docPlan p.1), docPack := fun k => .cons (.n k.2) (c.docPack k.1), docBlk := fun b => .cons (.n b.2) (c.docBlk b.1)
    part := fun k d ch q co => (c.part k d (f ch) q co).map fun r => ((r.1, (q.outs.map (·.2.1)).sum), r.2)
    join := fun p l od => (c.join p.1 l od).map (·, p.2)
    prove := fun k d ch p ss hs fee dp co => (c.prove k d (f ch) p.1 ss (hs.map (·.1)) fee dp co).map fun r => ((r.1, p.2), r.2)
    agg := fun ch op ks co => (c.agg (f ch) op (ks.map (·.1)) co).map fun r => ((r.1, (ks.map (·.2)).sum), r.2)
    mkBlk := fun ch ks => (c.mkBlk (f ch) (ks.map (·.1)), (ks.map (·.2)).sum)
    apply := fun s b => c.apply s b.1, txs := fun b => c.txs b.1, tagOf := fun ch b => c.tagOf (f ch) b.1, moves := fun b => c.moves b.1
    accept := fun k d ch => c.accept k d (f ch), closeOut := fun p => c.closeOut p.1, sreq := fun p => c.sreq p.1, made := fun p => c.made p.1
    job := fun k ch p => c.job k (f ch) p.1, ask := fun k d ch => c.ask k d (f ch), absorb := fun k d ch => c.absorb k d (f ch)
    serve := fun ch q co => ((c.serve (f ch) q co).1, (c.serve (f ch) q co).2.map (·, 0)), store := fun ch => c.store (f ch)
    packTxs := fun k => c.packTxs k.1, claims := fun k => c.claims k.1 }
def Shows (D : Design) : Design := fun W _ o => shows (D W o)
/-- the number shown in the newest answer, a block or a stamp -/
def newest : Doc Unit → Option Int
  | .cons (.cons (.n _) (.cons _ (.cons (.cons (.n k) _) _))) _ => some k
  | .cons (.cons (.cons _ _) (.cons _ (.cons _ (.cons (.cons (.n k) _) _)))) _ => some k
  | _ => none
def number : Doc Unit → Option Int | .cons _ v => newest v | _ => none
/-- the run ends with a payment, planned, approved, proved and then mined alone or sent to C; its total -/
def total (C : List Role) : List Ev → Option Nat
  | e :: .prove k r _ _ _ _ [] false :: .press a _ false :: .join b [] 0 _ false :: .plan d _ _ _ o _ _ _ _ _ _ _ _ false :: _ =>
    if a = r ∧ b = r ∧ d = r ∧ (match e with | .block _ _ _ vs _ true _ => vs == [k] | .send u l => u == k && l.any C.contains | _ => false) = true then some (o.map (·.2.1)).sum else none
  | _ => none
section
variable {c : Core Term} {E : Env Term} {u v : World (shows c)}
theorem fold_plans {α} {f : World (shows c) → α → World (shows c)} (h : ∀ w a, (f w a).plans = w.plans) : ∀ (l : List α) w, (l.foldl f w).plans = w.plans
  | [], _ => rfl | a :: l, w => (fold_plans h l _).trans (h w a)
theorem values {α β} {f : α → Option β} {g : α → Nat} {k : β → Nat} (h : ∀ a b, f a = some b → k b = g a) : ∀ {l : List α} {r : List β}, l.mapM f = some r → r.map k = l.map g
  | [], _, e => by cases e; rfl
  | _ :: _, _, e => by obtain ⟨_, _, p, q, rfl⟩ := mapM_cons_some e; rw [map_cons, map_cons, h _ _ p, values h q]
def Tot (w : World (shows c)) (r n : Nat) : Prop := ∀ x, w.plan? r = some x → x.plan.2 = n
def TotK (w : World (shows c)) (k n : Nat) : Prop := ∀ x, w.pack? k = some x → x.pack.2 = n
theorem at_plan {r p t i o pub cap chg mm len ex hk tp l} (h : Re E v (.plan r p t i o pub cap chg mm len ex hk tp false :: l)) : Tot v r (o.map (·.2.1)).sum := by
  obtain ⟨w, m, _, s, t⟩ := back h
  cases m <;> simp only [Tells, reduceCtorEq, and_false, exists_false, exists_const] at t
  obtain ⟨_, t⟩ := t; injection t with a _ _ _ b; subst a b
  nx s; nx s
  replace s := bind_some s; obtain ⟨outs, ho, s⟩ := s
  nx s
  intro x e
  dsimp only at s
  split at s
  · cases s; simp [World.plan?, World.emit] at e
  · split at s
    · cases s; simp [World.plan?, World.emit] at e
    · rename_i pl pt dk hp
      cases s
      obtain ⟨⟨_, _⟩, -, hy⟩ := Option.map_eq_some_iff.1 hp; cases hy
      simp only [World.plan?, World.emit] at e
      rw [fold_plans (by intros; rfl)] at e; erw [getElem?_concat_length] at e
      cases e
      show (outs.map (·.2.1)).sum = _
      rw [values (g := fun y => y.1.2.1) (fun a b e => by obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e; rfl) ho, map_map]
      exact congrArg sum ((map_map (f := Prod.fst) (g := fun y : Payee Term × Nat × Nat => y.2.1)).symm.trans (congrArg _ (zipIdx_map_fst ..)))
theorem set_get {α} {l : List (Option α)} {r y x} (e : ((l.set r y)[r]?).join = some x) : y = some x := by
  rw [getElem?_set_self'] at e; cases h : l[r]? <;> rw [h] at e <;> first | exact e | cases e
theorem at_join {r od n l} (h : Re E v (.join r [] 0 od false :: l)) (k : ∀ u : World (shows c), Re E u l → Tot u r n) : Tot v r n := by
  obtain ⟨w, m, g, s, t⟩ := back h; clear h
  cases m <;> simp only [Tells, reduceCtorEq, and_false, exists_false, exists_const] at t
  injection t with a; subst a
  nx s; cases s
  intro x e
  have e := set_get e
  obtain ⟨y, a, e⟩ := bind_some e; nx e; obtain ⟨_, b, e⟩ := bind_some e; cases e
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 b
  exact k w g y a
theorem at_press {r rs n l} (h : Re E v (.press r rs false :: l)) (k : ∀ u : World (shows c), Re E u l → Tot u r n) : Tot v r n := by
  obtain ⟨w, m, g, s, t⟩ := back h; clear h
  cases m <;> simp only [Tells, reduceCtorEq, and_false, exists_false, exists_const] at t
  cases t; have s := (ite_none s).2; cases s
  split
  · exact k w g
  · rename_i x a; dsimp only; split
    · exact k w g
    · intro y e; cases set_get e; exact k w g x (Option.filter_eq_some_iff.1 a).1
theorem at_prove {j r f t a e n l} (h : Re E v (.prove j r f t a e [] false :: l)) (k : ∀ u : World (shows c), Re E u l → Tot u r n) : TotK v j n := by
  obtain ⟨w, m, g, s, t⟩ := back h; clear h
  cases m <;> simp only [Tells, reduceCtorEq, and_false, exists_false, exists_const] at t
  obtain ⟨_, _, _, _, _, t⟩ := t; cases t; nx s; nx s; nx s; nx s; cases s
  intro x z
  simp only [World.pack?, World.emit, getElem?_concat_length, Option.join_some] at z
  obtain ⟨_, z, e⟩ := Option.map_eq_some_iff.1 z
  obtain ⟨y, a, z⟩ := bind_some z; nx z
  obtain ⟨_, b, z⟩ := bind_some z; nx z; nx z; cases z; cases e
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 b
  exact k w g y (Option.filter_eq_some_iff.1 a).1
theorem last {l n lt i} (h : Re E v l) (e : total E.roles l = some n) : ∀ k ∈ number (Doc.cons i (.list (v.view.map (·.wire lt)))).skel, k = n := by
  unfold total at e; split at e; rotate_left; cases e
  obtain ⟨⟨rfl, rfl, rfl, z⟩, d⟩ := Option.ite_none_right_eq_some.1 e; clear e; cases d
  obtain ⟨u, m, g, s, t⟩ := back h; clear h
  have k := at_prove g fun _ h => at_press h fun _ h => at_join h fun _ h => at_plan h
  split at z
  · cases beq_iff_eq.1 z
    cases m <;> simp only [Tells, reduceCtorEq, and_false, exists_false, exists_const] at t
    · cases t; nx s; nx s; split at s
      · cases s; exact nofun
      · rename_i ks a; cases s; obtain ⟨x, _, b, d, rfl⟩ := mapM_cons_some a; cases d
        unfold addBlock; split
        · exact nofun
        · intro y m; cases m; exact congrArg _ (k x b)
    · cases t
  · obtain ⟨a, y⟩ := Bool.and_eq_true_iff.1 z; cases beq_iff_eq.1 a
    cases m <;> simp only [Tells, reduceCtorEq, and_false, exists_false, exists_const] at t
    cases t; cases ite_none' s
    have y : sees E _ = true := y
    split
    · simp only [World.emit, shown, y, if_true]; intro _ m; generalize filter _ _ = rs at m; cases rs <;> cases m
    · rename_i x b; simp only [World.emit, shown, y, if_true]; intro _ m; generalize filter E.roles.contains _ = rs at m
      cases rs <;> cases m; exact congrArg _ (k x b)
  · cases z
end
/-- clause (A) of PrivAt alone -/
def ClauseA (D : Design) (mde : Mode) (P : List Ev → Bool) (L : Leak) (a : List Acct) (C : List Role) : Prop := ∀ (p q : Play D a C),
  p.good mde P = true → q.good mde P = true → LeakEq (L C p.x) (L C q.x) → OEq p.lt q.lt (p.seen 1) (q.seen 1) →
  ∃ q' : Play D a C, q'.act = q.act ∧ q'.good mde P = true ∧ LeakEq (L C p.x) (L C q'.x) ∧ OEq p.lt q'.lt (p.seen 0) (q'.seen 0)
theorem ClauseA.of {D mde P L a C} (h : PrivAt D mde P L a C) : ClauseA D mde P L a C := fun p q x y l => (h p q x y l).1
/-- Two good runs with one leak and one view up to the last answer, which shows another total than the second run asks for -/
theorem lost {D : Design} {mde B L a C} (p q : Play (Shows D) a C) (lt : p.lt = q.lt) (gp : p.good mde B = true) (gq : q.good mde B = true) (l : L C p.x = L C q.x)
    (s : p.seen 1 = q.seen 1) {n k} (t : total C (q.w.ev.map Ev.req) = some n) (h : number (p.seen 0).skel = some k) (ne : k ≠ n) :
    ¬ ClauseA (Shows D) mde B L a C ∧ ¬ CountAt (Shows D) mde B L a C := by
  have no : ∀ r : Play (Shows D) a C, r.act = q.act → ¬ OEq p.lt r.lt (p.seen 0) (r.seen 0) := fun r act o =>
    ne (last (c := D Term (symOps r.lt)) (E := symEnv a C r.lt) (lt := r.lt) (i := .list (r.ms.map Move.input ++ []))
      ⟨⟨_, r.ok⟩, reverse_inj.1 (map_reverse.symm.trans ((congrArg Prod.fst act).trans map_reverse))⟩ t k (h.symm ▸ (congrArg number o.1).symm :))
  have e : LeakEq (L C p.x) (L C q.x) := l ▸ Obs.Iso.refl _
  have o : OEq p.lt q.lt (p.seen 1) (q.seen 1) := s ▸ lt ▸ oeq_refl
  exact ⟨fun h => let ⟨r, act, _, _, v⟩ := h p q gp gq e o; no r act v,
    fun h => let ⟨_, f, _⟩ := h p q gp gq e o; let ⟨r, act, _, _, v, _⟩ := f _ ⟨p, rfl, gp, rfl, oeq_refl, rfl⟩; no r act v⟩
end LedgerRules.Shows
#print axioms LedgerRules.Shows.lost
