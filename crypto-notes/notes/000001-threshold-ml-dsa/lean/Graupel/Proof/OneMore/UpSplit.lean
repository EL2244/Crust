import Graupel.Proof.Games.Sg.TwoCore
import Graupel.Proof.OneMore.UpPack
import Graupel.Proof.Top.KeyChain
import Graupel.Proof.Top.OutHash
open Common.Hop Graupel.Proof Graupel.Proof.Hops
/-! # Graupel: two signatures with one commitment solve MSIS, and otherwise the list is packed -/
noncomputable section
namespace Graupel.OneMore.Up
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool Graupel.Out
open Common (Tab avg avg_pure lazy_map)
open Common.Hop (play val raise)
open Common (Nothing)
open Graupel.Proof.Hops.Core (muOf highOf)
open Graupel.Proof.Sign (Yields Valid yields_verify yields_recompute)
open Graupel.Proof.Sign.Table (fromTable lazy_fromTable)
open Common (via_call via_sample via_ite via_self)
open Graupel.Proof.Text (via_twice serve_via serve_kept serve_map serve_then map_twice map_done map_then then_map then_assoc pure_then)
open scoped ENNReal
variable {Q α β δ X σ : Type} {R : Q → Type}

/-! ## The marks at a fixed function -/
def Fine (v : Bytes → Out) (pk : PK) (m : Bytes) (s : Sig) : Prop := Valid v pk (m, s) ∧ weight s.h ≤ 55
def marks (v : Bytes → Out) (pk : PK) (m : Bytes) (l : List Sig) : List (Prop × High × Sig) :=
  l.map fun s => (Fine v pk m s, highOf v pk s, s)
theorem yields_mapM {ev : Prog Q R δ → X} {f : α → Prog Q R β} {w : α → β} (h : ∀ a, Yields ev (f a) (w a)) (l : List α) :
    Yields ev (l.mapM f) (l.map w) := by
  induction l with
  | nil => exact .pure _
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind (ih.bind (.pure _))
variable {ev : Prog Q R δ → X} {hash : Bytes → Prog Q R Out} {v : Bytes → Out}
theorem yields_accepts (h : ∀ y, Yields ev (hash y) (v y)) (pk m s) : Yields ev (accepts hash 55 pk m s) (Fine v pk m s) :=
  (yields_verify h pk m s).bind (.pure _)
theorem yields_marked (h : ∀ y, Yields ev (hash y) (v y)) (n pk) (a : Many) :
    Yields ev (marked n hash pk a) (marks v pk a.2.1 (a.2.2.take n)) :=
  yields_mapM (fun s => (yields_accepts h pk a.2.1 s).bind ((yields_recompute h pk a.2.1 s).bind
    (f := fun r => pure (Fine v pk a.2.1 s, r.2.1, s)) (.pure _))) _
/-- What the reduction to MSIS outputs, and what the layer packing outputs. -/
def gap (m : List (Prop × High × Sig)) : Vec 5 Fq :=
  ((m ×ˢ m).find? fun e => e.1.2.1 = e.2.2.1 ∧ e.1.2.2.z ≠ e.2.2.2.z).elim 0 fun e => e.1.2.2.z - e.2.2.2.z
def boxed (a : Many) (m : List (Prop × High × Sig)) : Forgery types :=
  ⟨a.1, a.2.1, ⟨if (∀ e ∈ m, e.1) ∧ (m.map (·.2.1)).Nodup then pack (m.map (·.2)) else [], 0, fun _ => false⟩⟩
def Solves (A : Mat) (x : Vec 5 Fq) : Prop :=
  (x, -A.app x) ≠ 0 ∧ A.app x + -A.app x = 0 ∧ size (centred x) ≤ 1048182 ∧ size (centred (-A.app x)) ≤ 1047554
theorem either {pk : PK} {a : Many} (ok : ∀ s ∈ a.2.2, Fine v pk a.2.1 s) (nd : a.2.2.Nodup) :
    (unpack (boxed a (marks v pk a.2.1 a.2.2)).sig.ct).length = a.2.2.length ∨ Solves pk.A (gap (marks v pk a.2.1 a.2.2)) := by
  obtain ⟨hd, m, l⟩ := a
  dsimp only at ok nd ⊢
  have same {s s'} (h : s ∈ l) (h' : s' ∈ l) (e : highOf v pk s = highOf v pk s') : s.ct = s'.ct :=
    (ok s h).1.2.trans ((congrArg (fun w => take 48 (v (muOf v pk m ++ w1Encode w))) e).trans (ok s' h').1.2.symm)
  unfold gap
  cases h' : (marks v pk m l ×ˢ marks v pk m l).find? fun e => e.1.2.1 = e.2.2.1 ∧ e.1.2.2.z ≠ e.2.2.2.z with
  | some e =>
    obtain ⟨e, e'⟩ := e
    obtain ⟨h1, h2⟩ := List.mem_product.1 (List.mem_of_find?_eq_some h')
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h1
    obtain ⟨s', hs', rfl⟩ := List.mem_map.1 h2
    have found := List.find?_some h'
    obtain ⟨w, z⟩ := of_decide_eq_true found
    exact .inr (Games.Strong.Two.solution (k := pk) rfl (o := v s.ct) (w.trans (by rw [same hs hs' w]; rfl))
      (ok s hs).1.1 (ok s' hs').1.1 z)
  | none =>
    left
    have apart : ((marks v pk m l).map (·.2.1)).Nodup := by
      rw [marks, List.map_map]
      refine nd.map_on fun s hs s' hs' w => ?_
      have c := same hs hs' w
      have z : s.z = s'.z := by
        by_contra z
        exact List.find?_eq_none.1 h' (_, _) (List.mem_product.2 ⟨List.mem_map_of_mem hs, List.mem_map_of_mem hs'⟩)
          (decide_eq_true ⟨w, z⟩)
      have hint : s.h = s'.h := hints_eq (k := pk) (o := v s.ct) z (w.trans (by rw [c]; rfl))
      obtain ⟨_, _, _⟩ := s; obtain ⟨_, _, _⟩ := s'
      cases c; cases z; cases hint; rfl
    have all : ∀ e ∈ marks v pk m l, e.1 := fun e he => by obtain ⟨s, hs, rfl⟩ := List.mem_map.1 he; exact ok s hs
    show (unpack (ite _ _ _)).length = _
    rw [if_pos ⟨all, apart⟩, length_unpack, List.length_map, marks, List.length_map]

/-! ## The three programs -/
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (n : ℕ) (A : ManyAdversary F T N)
/-- The first state, from the dealer's output. -/
def begun (d : Table × (Party → State E)) : Given E × Conf F T N :=
  ((d.1, fun i => if i ∈ C then some (d.2 i) else none), ⟨⟨d.1, C.toList.map .corrupt⟩, d.2, ()⟩)
/-- The real game up to the adversary's output, for a dealer d. -/
def played (d : Prog Oracle Oracle.Ans (Table × (Party → State E))) : Prog Oracle Oracle.Ans (Many × Conf F T N × Unit) :=
  d >>= fun d => (A (begun F T N C d).1).serve (hosting F T N call (direct F)) ((begun F T N C d).2, ())
def ask (y : Bytes) : Prog Oracle Oracle.Ans Out := call (Oracle.H y)
def solving (r : Many × Conf F T N × Unit) (M : Mat) : Prog Oracle Oracle.Ans Bool :=
  (fun m => decide (Solves M (gap m))) <$> marked n ask r.2.1.log.pub.pk r.1
theorem deal_at : deal F T N = sample (unif Key) >>= dealAt F T N := by
  simp only [deal, keyGen, then_assoc, pure_then]; rfl
theorem serve_answer (g) (p : Prog (Move (scheme F T N)) (Moves F T N) α) (s : Conf F T N) :
    fixed g (p.serve (hosting F T N call (direct F)) (s, ())) =
      (fixed g (p.serve (model F T N).answer s)).map fun r => (r.1, r.2, ()) := by
  induction p generalizing s with
  | ret a => exact (PMF.pure_map (fun r : α × Conf F T N => (r.1, r.2, ())) (a, s)).symm
  | draw q k ih => exact (congrArg q.bind (funext fun b => ih b s)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    refine (fixed_bind g (hosting F T N call (direct F) x (s, ())) _).trans (Eq.trans ?_
      (congrArg (PMF.map _) (fixed_bind g ((model F T N).answer x s) _)).symm)
    rw [answer_eq, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)
/-- The log keeps the table, and its notes are those of the outputs. -/
def Kept (t : Table) (s : Conf F T N × Unit) : Prop :=
  s.1.log.pub = t ∧ ∀ i r x o k, Event.step (S := scheme F T N) i r x o k ∈ s.1.log.events → k = notes o
theorem kept_step (t g) (x : Move (scheme F T N)) (s) (h : Kept F T N t s) :
    ∀ r ∈ (fixed g (hosting F T N call (direct F) x s)).support, Kept F T N t r.2 := by
  refine Core.support_fixed g ?_
  obtain ⟨s, u⟩ := s
  rcases x with z | ⟨i, k, x⟩ | i | ⟨_, x⟩
  · exact fun _ => h
  · rw [hosting_step]; split_ifs
    · refine leaves_map _ fun y => ⟨h.1, fun _ _ _ _ _ m => ?_⟩
      rcases List.mem_cons.1 m with e | m
      exacts [by cases e; rfl, h.2 _ _ _ _ _ m]
    · exact h
  · exact h
  · exact x.elim
theorem Kept.origin {t s} (h : Kept F T N t s) {o} (p : (model F T N).Protects s.1.log true o) : o.key = t.pk := by
  rcases p.1 with e | ⟨_, -, i, -, run, aux, -, x, y, k, ev, m⟩
  · rw [show o = _ from e, ← h.1]
  · have none (o : Output) (k : PK) : Note.key k ∉ notes o := by cases o <;> simp [notes]
    exact (none y _ (h.2 _ _ _ _ _ ev ▸ m)).elim
theorem dealt_matrix (g ρ) : ∀ d ∈ (fixed g (dealAt F T N ρ)).support, d.1.A = g (.expandA ρ) := fun d m => by
  simp only [dealAt, sample, call, bind, pure, Prog.bind, fixed, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at m
  obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, rfl⟩ := m
  rfl

/-! ## The layer packing at a fixed table -/
def under : (x : Move (scheme F T N) ⊕ Empty) → Conf F T N × Unit →
    Prog Oracle Oracle.Ans (Two (Moves F T N) Nothing x × Conf F T N × Unit)
  | .inl x, s => hosting F T N call (direct F) x s
theorem serve_aside (ν U) (p : Prog (Move (scheme F T N) ⊕ Empty) (Two (Moves F T N) Nothing) α) (s) :
    (Prod.fst <$> p.serve (keeps ν) U).serve (hosting F T N call (direct F)) s = p.serve (under F T N) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p f ih => exact congrArg _ (funext fun b => ih b s)
  | ask x f ih =>
    rcases x with x | e
    · exact congrArg (hosting F T N call (direct F) x s >>= ·) (funext fun r => ih r.1 r.2)
    · exact e.elim
theorem serve_pass (pk : PK) (p : Prog (Move (scheme F T N)) (Moves F T N) α) (s) :
    (p.serve (packing F T N n).host pk).serve (under F T N) s =
      (fun r => ((r.1, pk), r.2)) <$> p.serve (hosting F T N call (direct F)) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p f ih => exact congrArg _ (funext fun b => ih b s)
  | ask x f ih =>
    refine Eq.trans ?_ (then_map _ (hosting F T N call (direct F) x s) _).symm
    exact congrArg (hosting F T N call (direct F) x s >>= ·) (funext fun r => ih r.1 r.2)
theorem fixed_packed (g : (z : Oracle) → z.Ans) (i s) : fixed g ((packed F T N n A i).serve (hosting F T N call (direct F)) s) =
    (fixed g ((A i).serve (hosting F T N call (direct F)) s)).map fun r =>
      (boxed r.1 (marks (fun y => g (.H y)) i.1.pk r.1.2.1 (r.1.2.2.take n)), r.2) := by
  refine (congrArg _ (serve_aside ..)).trans ?_
  refine (congrArg _ (Law.serve_bind ((A i).serve (packing F T N n).host i.1.pk) _ _)).trans ?_
  refine (congrArg (fun p => fixed g (p >>= _)) (serve_pass F T N n i.1.pk (A i) s)).trans ((congrArg _ (map_then ..)).trans
    ((fixed_bind ..).trans ?_))
  refine congrArg _ (funext fun r => ?_)
  refine (congrArg (fun p => fixed g (Prog.serve (under F T N) p r.2))
    (bind_pure ((packing F T N n).last r.1 i.1.pk)).symm).trans ?_
  exact ((yields_marked (ev := fun p => fixed g (p.serve (under F T N) r.2)) (v := fun y => g (.H y))
    (hash := fun x => call (R := Two (Moves F T N) Nothing) (Sum.inl (.oracle (.H x)))) (fun _ _ => rfl)
    n i.1.pk r.1).map (boxed r.1)) pure

/-! ## The reduction to MSIS -/
def solver : Prog Oracle Oracle.Ans Bool := sample (unif Key) >>= fun ρ => .ask (Oracle.expandA ρ) fun M =>
  played F T N C A (dealAt F T N ρ) >>= fun r => solving F T N n r M
def cellOf (a : Rho × Mat) : Tab Oracle.Ans := update (fun _ => none) (.expandA a.1) (some a.2)
theorem planted_eq (a : Rho × Mat) : planted a = fun z => (fromTable (cellOf a) z).via fun z => id <$> call (Sum.inr z) := by
  funext z
  cases z
  case expandA ρ =>
    by_cases h : ρ = a.1
    · subst h; simp only [planted, fromTable, cellOf, update_self, if_true]; rfl
    · rw [planted, if_neg h, fromTable, cellOf, update_of_ne (by simpa using h)]; rfl
  all_goals rw [fromTable, cellOf, update_of_ne (by intro h; cases h)]; rfl
theorem via_marked {Q' : Type} {R' : Q' → Type} (r : (x : Q) → Prog Q' R' (R x)) (hash : Bytes → Prog Q R Out) (pk a) :
    (marked n hash pk a).via r = marked n (fun y => (hash y).via r) pk a := by
  unfold marked
  induction a.2.2.take n with
  | nil => rfl
  | cons s l ih =>
    rw [List.mapM_cons, List.mapM_cons, Hop.via_bind, ← ih]
    simp only [Hop.via_bind, Hop.via_pure, accepts, verify, recompute, digest]
theorem msis_body (a : Rho × Mat) : ((toMsis F T N C n).first a >>= fun y => (A y.1).serve (toMsis F T N C n).host y.2 >>= fun r =>
    (toMsis F T N C n).last r.1 r.2) = (played F T N C A (dealAt F T N a.1) >>= fun r =>
      (fun m => (gap m, -a.2.app (gap m))) <$> marked n ask r.2.1.log.pub.pk r.1).via (planted a) := by
  simp only [played, Hop.via_bind, Hop.via_serve, Hop.via_map, via_marked, hosting_via, toMsis, then_assoc]
  refine (map_then ..).trans (congrArg _ (funext fun d => ?_))
  refine (congrArg (· >>= _) (Key.serve_carry (fun a => hosting F T N (planted a)
    fun p y u => (·, u) <$> (primitives F p.keys y).via (planted a)) a _ _)).trans ((map_then ..).trans ?_)
  simp only [direct, Hop.via_map, via_call, ask]
  rfl
theorem pure_out (p : Prog Q R α) (P : α → Prop) :
    (fun b : Prop => decide b) <$> (p >>= fun y => pure (P y)) = (fun y => decide (P y)) <$> p := then_map ..
theorem msis_eq : advMsis F T N C n A = (lazy Oracle.dist (solver F T N C n A) (fun _ => none) true).toReal := by
  have a (p : Common.P Prop) : World.rom.env.Pr p =
      (lazy (fun _ => unif Out) ((fun b : Prop => decide b) <$> p) (fun _ => none) true).toReal := by
    rw [lazy_map, Core.map_decide]
    exact congrArg (fun q : PMF Prop => (q True).toReal) ((PMF.pure_bind ..).trans (Key.random_law ..))
  refine (a _).trans (congrArg (fun p : PMF Bool => (p true).toReal) ?_)
  refine (Reprogram.unif_prod _).trans (congrArg _ (funext fun ρ => ?_))
  refine Eq.trans ?_ (lazy_ask_none _ rfl).symm
  refine congrArg _ (funext fun M => ?_)
  refine (congrArg (lazy _ · _) (pure_out ((toMsis F T N C n).run A (ρ, M)) fun y => (y.1, y.2) ≠ 0 ∧
    M.app y.1 + y.2 = 0 ∧ size (centred y.1) ≤ 1048182 ∧ size (centred y.2) ≤ 1047554)).trans ?_
  refine (lazy_map ..).trans ((congrArg (fun p => (lazy _ (aside Oracle.dist p) _).map _) (msis_body F T N C n A (ρ, M))).trans ?_)
  rw [planted_eq, ← via_twice]
  erw [lazy_side]
  refine (congrArg (PMF.map _) (Moment.tables.1 Oracle (Bytes ⊕ Oracle) _ Oracle.Ans (Two (fun _ => Out) Oracle.Ans) Oracle.dist
    (laws (fun _ => unif Out) Oracle.dist) Sum.inr (fun _ => id) _ Sum.inr_injective fun _ => PMF.map_id _)).trans ?_
  rw [lazy_fromTable, ← lazy_map]
  simp only [Option.or_none, then_map, map_twice]
  rfl
theorem adv_eq {α : Type} (win : Goal (scheme F T N) α) (B : Threshold.Adversary (scheme F T N) α) :
    (model F T N).adv (.random Oracle.dist) C win B =
      (lazy Oracle.dist ((fun b : Prop => decide b) <$> (model F T N).game C win B) (fun _ => none) true).toReal := by
  rw [lazy_map, Core.map_decide, ← law_random]; rfl
theorem fixed_game {α : Type} (g) (win : Goal (scheme F T N) α) (B : Threshold.Adversary (scheme F T N) α) :
    fixed g ((fun b : Prop => decide b) <$> (model F T N).game C win B) true = avg (unif Key) fun ρ =>
      avg (fixed g (dealAt F T N ρ)) fun d => avg (fixed g ((B (begun F T N C d).1).serve (hosting F T N call (direct F))
        ((begun F T N C d).2, ()))) fun r => fixed g ((fun b : Prop => decide b) <$> win r.1 r.2.1) true := by
  have e : (fun b : Prop => decide b) <$> (model F T N).game C win B = deal F T N >>= fun d =>
      (B (begun F T N C d).1).serve (model F T N).answer (begun F T N C d).2 >>= fun r => (fun b : Prop => decide b) <$> win r.1 r.2 := by
    simp only [Model.game, Model.play, scheme, then_map, map_then, then_assoc]; rfl
  rw [e, deal_at, then_assoc]
  refine (bind_true ..).trans (congrArg _ (funext fun ρ => ?_))
  refine (congrArg (· true) (fixed_bind g (dealAt F T N ρ) _)).trans ((bind_true ..).trans (congrArg _ (funext fun d => ?_)))
  refine (congrArg (· true) (fixed_bind ..)).trans ((bind_true ..).trans (Eq.symm ?_))
  exact (congrArg (avg · _) (serve_answer F T N g _ _)).trans (avg_map ..)
end Graupel.OneMore.Up
namespace Graupel.OneMore
open Classical Common Common.Threshold Graupel.Proof.Hops.Tool Graupel.Out Graupel.OneMore.Up
theorem split : Split := fun E F T N C n A short => by
  rw [forgeMore, longer, adv_eq, adv_eq, msis_eq, add_comm, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  refine (lazy_le Oracle.dist _ _ _ 1 0 fun g => ?_).trans_eq (by rw [one_mul, add_zero])
  rw [one_mul, add_zero, fixed_game, fixed_game]
  refine le_trans ?_ (add_le_add_right (bind_true ..).ge _)
  rw [← Hyb.avg_add]
  refine avg_le_avg fun ρ _ => ?_
  show _ ≤ _ + fixed g (played F T N C A (dealAt F T N ρ) >>= fun r => solving F T N n r (g (.expandA ρ))) true
  rw [played, Text.then_assoc, fixed_bind, bind_true, ← Hyb.avg_add]
  refine avg_le_avg fun d hd => ?_
  erw [fixed_packed, avg_map, fixed_bind, bind_true, ← Hyb.avg_add]
  refine avg_le_avg fun r hr => ?_
  obtain ⟨len, kept⟩ := Key.serve_keeps g (kept_step F T N d.1 g) (short _) _ ⟨rfl, fun _ _ _ _ _ m => by
    obtain ⟨_, -, e⟩ := List.mem_map.1 m; cases e⟩ r hr
  have ora {δ : Type} (y) : Sign.Yields (fixed g : Prog _ _ δ → _) (ask y) (g (.H y)) := fun _ => rfl
  obtain ⟨⟨o, m, l⟩, s⟩ := r
  have one := ((yields_mapM (yields_accepts (δ := Bool) ora o.key m) l).bind (f := fun ok => pure ((∀ v ∈ ok, v) ∧ l.Nodup ∧
    (model F T N).Protects s.1.log true o ∧ answered F T N s.1.log o m < l.length)) (Sign.Yields.pure (ev := fixed g)
    ((∀ v ∈ l.map (Fine (fun y => g (.H y)) o.key m), v) ∧ l.Nodup ∧ (model F T N).Protects s.1.log true o ∧
      answered F T N s.1.log o m < l.length))).map (fun b : Prop => decide b)
  have two := ((yields_marked (δ := Bool) ora n s.1.log.pub.pk (o, m, l)).map fun x => decide (OneMore.Up.Solves (g (.expandA ρ)) (OneMore.Up.gap x))).fixed
  refine (congrArg (· true) one.fixed).trans_le (le_of_le_of_eq ?_ (congrArg (_ + · true) two).symm)
  by_cases win : (∀ v ∈ l.map (Fine (fun y => g (.H y)) o.key m), v) ∧ l.Nodup ∧ (model F T N).Protects s.1.log true o ∧
      answered F T N s.1.log o m < l.length
  swap; · simp only [win, decide_false]; exact le_of_eq_of_le (PMF.pure_apply_of_ne _ _ (by decide)) zero_le
  obtain ⟨ok, nd, prot, more⟩ := win
  rw [kept.origin F T N prot] at ok
  dsimp only at len ⊢
  rw [List.take_of_length_le len, show s.1.log.pub = d.1 from kept.1, ← dealt_matrix F T N g ρ d hd]
  refine (PMF.coe_le_one ..).trans ?_
  rcases either (pk := d.1.pk) (a := (o, m, l)) (fun x hx => ok _ (List.mem_map_of_mem hx)) nd with e | e
  · rw [← List.take_of_length_le len] at e
    have e' := e.trans (congrArg _ (List.take_of_length_le len))
    exact le_add_right ((congrArg (PMF.pure · true) (decide_eq_true ⟨prot, more.trans_eq e'.symm⟩)).trans (PMF.pure_apply_self _)).ge
  · exact le_add_left ((congrArg (PMF.pure · true) (decide_eq_true e)).trans (PMF.pure_apply_self _)).ge
/-- The packed record holds no hint. -/
theorem packed_light {E : Evaluator} (F : Primitives E) (T N n : ℕ) (A : ManyAdversary F T N) (x) :
    Leaves (fun f : Forgery types => weight f.sig.h ≤ 55) (packed F T N n A x) :=
  Key.leaves_run (P := fun _ => True) _ (fun _ => leaves_true _) (fun _ _ _ => leaves_map _ fun _ => by simp [weight]) x
end Graupel.OneMore
