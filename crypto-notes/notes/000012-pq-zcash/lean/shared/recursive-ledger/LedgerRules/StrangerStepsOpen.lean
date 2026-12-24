import LedgerRules.PlaysOnBytes
import LedgerRules.TxidOrderCore
import LedgerRules.NoPackSimulation
/-! Open holds when every step of a stranger succeeds. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Law.MachineLibrary
open LedgerRules.Criterion List
def Le {α} (a b : Option α) : Prop := ∀ v, a = some v → b = some v
theorem Le.rfl {α} {a : Option α} : Le a a := fun _ => id
theorem Le.bind {α β} {a b : Option α} {f g : α → Option β} (h : Le a b) (k : ∀ x, a = some x → Le (f x) (g x)) : Le (a >>= f) (b >>= g) := fun v e => by
  obtain ⟨x, p, q⟩ := bind_some e; rw [h x p]; exact k x p v q
theorem Le.guard {p q : Prop} [Decidable p] [Decidable q] (h : p → q) : Le (guard p) (guard q) := fun _ e => guard_some.2 (h (guard_some.1 e))
theorem Le.mapM {α β} {f g : α → Option β} (h : ∀ x, Le (f x) (g x)) : ∀ l : List α, Le (l.mapM f) (l.mapM g)
  | [] => .rfl | a :: l => by simp only [mapM_cons]; exact (h a).bind fun _ _ => (Le.mapM h l).bind fun _ _ => .rfl
theorem Le.eq {α} {a b : Option α} (h : Le a b) (s : a.isSome = true) : b = a := by cases a; cases s; exact h _ (Eq.refl _)
variable {W : Type} [DecidableEq W] {c : Core W} {E : Env W} {w : World c}
theorem can_opn (k d) : can (opn E) k d = true := all_eq_true.2 fun _ _ => rfl
theorem rs_le {k held} : ∀ {st tab}, Le (runSteps E w k held tab st) (runSteps (opn E) w k held tab st)
  | [], _ => .rfl
  | .own .. :: _, _ => (Le.guard fun _ => by cases k <;> simp [can_opn]).bind fun _ _ => Le.rfl.bind fun _ _ => Le.rfl.bind fun _ _ => rs_le
  | .via .. :: _, _ => (Le.guard fun _ => by cases k <;> simp [can_opn]).bind fun _ _ => Le.rfl.bind fun _ _ => Le.rfl.bind fun _ _ => Le.rfl.bind fun _ _ => Le.rfl.bind fun _ _ => rs_le
theorem rs_none {held} : ∀ {st tab}, runSteps (opn E) w none held tab st = runSteps E w none held tab st
  | [], _ => rfl
  | .own .. :: r, _ => by simp only [runSteps, rs_none (st := r)]; rfl
  | .via .. :: r, _ => by simp only [runSteps, rs_none (st := r)]; rfl
theorem pay_le (x) : Le (payee E w x) (payee (opn E) w x) := by
  cases x; exact .rfl; intro v e; simp only [payee] at e ⊢; split at e; exact e; cases e
def aggE : Ev → Bool | .agg _ _ _ _ _ ok => ok | _ => true
/-- the service proves nothing of its own, and the store is written from the chain -/
def Serv (E : Env W) (w : World c) : Prop := (∀ ch q co, (c.serve ch q co).1 = []) ∧ ∀ n ∈ w.nodes, ∀ r,
  (runSteps E w (some (n.chain.flatMap (fun b => (c.docBlk b).words) ++ r)) [] [] (c.store n.chain)).isSome = true
theorem step_opn (s : Serv E w) {m v} (h : step E w m = some v) (a : v.ev.all aggE = true) : step (opn E) w m = some v := by
  have g : ∀ {p q : Prop} [Decidable p] [Decidable q], (p → q) → Le (guard p) (guard q) := Le.guard
  cases m with
  | plan => exact (Le.rfl.bind fun _ _ => Le.rfl.bind fun _ _ => (Le.mapM (fun x v e => by
      obtain ⟨y, p, q⟩ := Option.map_eq_some_iff.1 e; exact Option.map_eq_some_iff.2 ⟨y, pay_le _ _ p, q⟩) _).bind fun _ _ => (pay_le _).bind fun _ _ => .rfl) v h
  | join => refine Le.bind (g fun k => ?_) (fun _ _ => .rfl) v h; simp only [Bool.and_eq_true] at k ⊢; exact ⟨⟨k.1.1, all_eq_true.2 fun _ _ => can_opn _ _⟩, k.2⟩
  | pressX => refine Le.bind (g fun k => ?_) (fun _ _ => .rfl) v h; simp only [Bool.and_eq_true] at k ⊢; exact ⟨can_opn _ _, k.2⟩
  | prove => simp only [step, rs_none]; exact h
  | agg b tip op args =>
    obtain ⟨n, hn, h⟩ := bind_some h; obtain ⟨_, k, h⟩ := bind_some h; cases h
    refine Option.bind_eq_some_iff.2 ⟨n, hn, Option.bind_eq_some_iff.2 ⟨_, k, congrArg (fun res : Option (PackRec c) => some (World.emit { w with
      taint := (if args.any w.taint.contains then [w.packs.length] else []) ++ w.taint, packs := w.packs ++ [res] } (.agg w.packs.length b tip op args res.isSome)))
      (Le.eq ?_ (Bool.and_eq_true_iff.1 a).1)⟩⟩
    refine Le.rfl.bind fun _ _ => ?_
    cases op <;> exact Le.rfl.bind fun _ _ => Le.rfl.bind fun _ _ => (g fun _ => can_opn _ _).bind fun _ _ => (rs_le.bind fun _ _ => .rfl).bind fun _ _ => .rfl
  | serve =>
    refine Le.bind .rfl (fun ⟨p, q⟩ _ => Le.bind .rfl fun n hn => ?_) v h
    simp only [append_assoc]; rw [rs_le.eq (s.2 n (mem_of_getElem? hn) _)]
    cases q; exact .rfl
    simp only [Option.map_some, Option.getD_some, s.1]; exact .rfl
  | answer => exact (Le.rfl.bind fun _ _ => (g fun _ => all_eq_true.2 fun _ _ => can_opn _ _).bind fun _ _ => Le.rfl.bind fun _ _ => Le.rfl.bind fun _ _ =>
      (rs_le.bind fun _ _ => .rfl).bind fun _ _ => .rfl) v h
  | forge => exact ((g fun _ => can_opn _ _).bind fun _ _ => rs_le.bind fun _ _ => .rfl) v h
  | offer =>
    refine Le.bind (g fun k => ?_) (fun _ _ => (rs_le.bind fun _ _ => .rfl).bind fun _ _ => .rfl) v h
    simp only [Bool.and_eq_true] at k ⊢; exact ⟨can_opn _ _, k.2⟩
  | deliver => refine Le.bind (g fun k => ?_) (fun _ _ => .rfl) v h; simp only [Bool.and_eq_true] at k ⊢; exact ⟨⟨can_opn _ _, k.1.2⟩, k.2⟩
  | _ => exact h
theorem run_opn (s : ∀ ms w, run E (World.start c) ms = some w → Serv E w) : ∀ (ms : List (Move c)) {v}, run E (World.start c) ms.reverse = some v → v.ev.all aggE = true →
    run (opn E) (World.start c) ms.reverse = some v
  | [], _, h, _ => h
  | m :: ms, v, h, a => by
    rw [TwoOrders.run_snoc] at h ⊢; obtain ⟨u, r, z⟩ := bind_some h; obtain ⟨_, _, p, _⟩ := TwoOrders.step_said z
    rw [run_opn s ms r (Bool.and_eq_true_iff.1 (p ▸ a : (_ :: _).all aggE = true)).2]; exact step_opn (s _ _ r) z a
theorem rs_own {k} : ∀ {st : Steps c} {tab}, (∀ s ∈ st, ∃ f x, s = .own f x ∧ can E k (c.docWit x) = true ∧ can E k (c.docFact f) = true ∧ c.R f x = some []) →
    (runSteps E w (some k) [] tab st).isSome = true
  | [], _, _ => rfl
  | s :: r, _, h => by
    obtain ⟨f, x, rfl, a, b, d⟩ := h s (.head _)
    simpa [runSteps, a, b, d, guard] using rs_own fun s m => h s (.tail _ m)
open LedgerRules.ChainCircuits
variable {o : Ops W} {Z : Par} {two : Bool} {Kc : Nat} {Q : W → Prop}
theorem clS (z : Closed o Q) {k : Pack W} : (dPackS o Z k).Cl Q ↔ (dPack k).Cl Q := by
  simp only [dPackS, dPack, Doc.bag, cl_set, cl_map, cl_cons, cl_w]
  exact forall₂_congr fun y _ => and_iff_right_of_imp fun h => z.m (cl_cons.1 (cl_cons.1 h).1).1
theorem chS (z : Closed o Q) {ch} : ClChain (c := designS Z two Kc W o) Q ch ↔ ClChain (c := design Z two Kc W o) Q ch :=
  forall₂_congr fun _ _ => cl_map.trans ((forall₂_congr fun _ _ => clS z).trans cl_map.symm)
theorem dutyS (z : Closed o Q) (D : Duty (design Z two Kc W o) E Q) : Duty (designS Z two Kc W o) E Q :=
  have pk : ∀ {l}, ClPacks (c := designS Z two Kc W o) Q l → ClPacks (c := design Z two Kc W o) Q l := fun h k m => (clS z).1 (h k m)
  { D with
    part := fun p dk ch q co y a b => D.part p dk ch q co y a ((chS z).1 b)
    prove := fun p dk ch pl ss hs f d t y a b e g h k => (D.prove p dk ch pl ss hs f d t y a ((chS z).1 b) e g (pk h) k).imp (clS z).2 (.imp_left fun h s m => by have := h s m; cases s <;> exact this)
    claims := fun k a => D.claims k ((clS z).1 a)
    job := fun p ch pl ss f d a => D.job p ch pl ss f d ((chS z).1 a)
    agg := fun ch op ks t y a b e => (clS z).2 (D.agg ch op ks t y ((chS z).1 a) (pk b) e)
    mkBlk := fun _ _ _ b => cl_map.2 fun k m => b k (mem_mergeSort.1 m)
    ask := fun p dk ch y pol q t x a b => D.ask p dk ch y pol q t x a ((chS z).1 b)
    serve := fun _ _ _ _ _ _ => nofun
    absorb := fun _ _ _ _ _ _ _ => cl_nil
    accept := fun _ _ _ _ _ _ _ _ _ => cl_nil }
theorem dutyV {em} (z : Q (zero o)) (D : Duty (designS Z two Kc W o) E Q) : Duty (designV Z two Kc em W o) E Q :=
  { D with
    claims := fun k a f m => by
      change f ∈ ite _ _ _ at m; generalize Pack.door o Z em k = b at m; cases b; rotate_left; exact D.claims k a f m
      cases mem_singleton.1 m; show (dFact (noFact o Z)).Cl Q
      simp only [noFact, dFact, dl, db, dn, cl_tup, cl_map, cl_cons, cl_ws, forall_mem_cons, mem_replicate, not_mem_nil, false_imp_iff, implies_true, z, cl_n, and_self, true_and, and_true]
      rintro _ ⟨_, rfl⟩; exact ⟨z, z⟩
    prove := fun p dk ch pl ss hs f d t y a b e g h k => (D.prove p dk ch pl ss hs f d t y a b e g h k).imp_right (.imp_left fun h s m => by have := h s m; cases s <;> exact this) }
variable {accts roles} (hP : Z.Ok) (hv : Z.vt = .empty) (hl : two = true → Z.lag = 0)
include hP hv hl
theorem store_ok {lt} (t : StrictTotal lt) {ch : List (Blk Term)} (h : ClChain (c := designS Z two Kc Term (symOps lt)) word ch) (r) :
    ∀ s ∈ (arch (symOps lt) Z (hGap Z two Kc) ch).store (symOps lt) Z (hGap Z two Kc), let k := ch.flatMap (fun b => ((designS Z two Kc Term (symOps lt)).docBlk b).words) ++ r
    ∃ f x, s = .own f x ∧ can (symEnv accts roles lt) k (dWit x) = true ∧ can (symEnv accts roles lt) k (dFact f) = true ∧ ChainCircuits.R (symOps lt) Z (hGap Z two Kc) box f x = some [] := by
  intro s m k
  have kn := knows_sym (accts := accts) (roles := roles) (lt := lt)
  have q := archQ (o := symOps lt) (P := Z) (Hs := hGap Z two Kc) ((chS (two := two) (Kc := Kc) (kn.cl k)).1 fun b u x v => kn.mem k x (mem_append_left _ (mem_flatMap.2 ⟨b, u, v⟩)) (h b u x v))
  obtain ⟨i, l, rfl, a⟩ := (archOk hP (hGap_sound _ two hP Kc (Safe.ord_of t) (numInj_sym _) hl) ch).storeQ (kn.cl k) (hGap_pub two Kc) q.1 q.2 s m
  exact ⟨_, _, rfl, rfl, can_iff.2 (cl_tup.2 (forall_mem_cons.2 ⟨cl_n, all_one (cl_ws.2 a)⟩)), rfl⟩
theorem duty_word {lt} (t : StrictTotal lt) : Duty (designS Z two Kc Term (symOps lt)) (symEnv accts roles lt) word :=
  have k := knows_sym (accts := accts) (roles := roles) (lt := lt)
  dutyS k.good (k.duty (hGap_pub two Kc) (virtPub_empty hv) hP (hGap_sound _ two hP Kc (Safe.ord_of t) (numInj_sym _) hl))
theorem open_S (p : Play (designS Z two Kc) accts roles) (a : p.x.all aggE = true) : Open p := by
  rw [Open, ← reverse_reverse p.ms]; exact run_opn (fun _ _ r => ⟨fun _ _ _ => rfl, fun n m x => rs_own (store_ok hP hv hl p.ord
    ((run_clean (duty_word hP hv hl p.ord) r fun _ _ => trivial).nodes n m) x)⟩) p.ms.reverse (by rw [reverse_reverse]; exact p.ok) (all_reverse ▸ a)
theorem open_V {em} (p : Play (designV Z two Kc em) accts roles) (a : p.x.all aggE = true) : Open p := by
  rw [Open, ← reverse_reverse p.ms]; exact run_opn (fun _ _ r => ⟨fun _ _ _ => rfl, fun n m x => rs_own (store_ok hP hv hl p.ord
    ((run_clean (dutyV ((knows_sym (accts := accts) (roles := roles) (lt := p.lt)).good.num _) (duty_word hP hv hl p.ord)) r fun _ _ => trivial).nodes n m) x)⟩) p.ms.reverse (by rw [reverse_reverse]; exact p.ok) (all_reverse ▸ a)
#print axioms open_V
end LedgerRules.Law.MachineLibrary
