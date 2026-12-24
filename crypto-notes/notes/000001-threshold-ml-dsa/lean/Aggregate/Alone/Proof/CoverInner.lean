import Aggregate.Alone.Proof.Cover
import Aggregate.Circuit.Proof.Fidelity.Bool
import Aggregate.Circuit.Proof.Fidelity.ModDigest
import Aggregate.Circuit.Proof.Fidelity.ModRows
import Aggregate.Circuit.Proof.Fidelity.ModVerifier
import Aggregate.Circuit.Proof.Fidelity.OpenLaw
import Aggregate.Outer.Proof.Opening.Local
open Aggregate.Iop.Fidelity.BoolHalf Aggregate.Iop.Fidelity.Follow Aggregate.Iop.Fidelity.Opening Aggregate.Iop.Fidelity.Top Aggregate.Iop.Mod.Fidelity Aggregate.Iop.Mod.InnerGame

/-! # Words reach each message of the inner proof, and it reads few rows -/

noncomputable section
namespace Aggregate.Alone.Cover
open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Tree Aggregate.Iop.Inner Aggregate.Iop.InnerGame
open Aggregate.Iop.Fidelity.Top (Tied)
open Aggregate.Iop.Fields (K E4)
variable {R : Type} [Field R] [Algebra K R] {X : Model K R} {φ : R →ₐ[K] E4} {lb : R → ℕ → R}

/-! ## Steps -/

theorem e4_eq (T : Tied X φ lb) (v : ℕ → K) (w : List K) (h : ∀ p < 4, w.getD p 0 = v p) :
    φ (elem X w) = Ran.e4 fun p => v p := by
  rw [elem, map_sum, Ran.e4, ← Fin.sum_univ_eq_sum_range (fun p => φ (algebraMap K R (w.getD p 0) * X.O.y p))]
  exact sum_congr rfl fun p _ => by rw [map_mul, AlgHom.commutes, T.limb p p.2, h p p.2]
theorem limbs_of (T : Tied X φ lb) : ∃ g : E4 → ℕ → K, ∀ e, (Ran.e4 fun p => g e p) = e := by
  choose g hg using T.named.four.2
  exact ⟨fun e => point (g e), fun e => (e4_eq T _ (List.ofFn (g e)) fun p hp => by
    rw [List.getD_eq_getElem _ _ (by simpa using hp), List.getElem_ofFn, point, dif_pos hp]).symm.trans (hg e)⟩
theorem getD_range (n : ℕ) (f : ℕ → K) {i : ℕ} (h : i < n) : ((List.range n).map f).getD i 0 = f i := by
  simp [List.getD_eq_getElem?_getD, h]

/-- The message depends on the first `n` elements alone, and each message is reached. -/
def Parses {M : Type} (n : ℕ) (parse : (ℕ → E4) → M) : Prop := ∀ a, ∃ v : ℕ → E4, ∀ u, (∀ i < n, u i = v i) → parse u = a
theorem p_first : Parses 1 first := fun a => ⟨fun _ => a, fun _ h => h 0 one_pos⟩
theorem p_vec (n : ℕ) : Parses n (vec n) := fun a => ⟨point a, fun _ h => funext fun i => by simp [vec, h i i.2, point]⟩
theorem p_pair : Parses 2 pair := fun a => ⟨fun i => if i = 0 then a.1 else a.2, fun _ h => by simp [pair, h]⟩
theorem p_triple : Parses 3 fun v => (v 0, v 1, v 2) := fun a =>
  ⟨fun i => if i = 0 then a.1 else if i = 1 then a.2.1 else a.2.2, fun _ h => by simp [h]⟩
theorem p_pairs : Parses 4 BoolHalf.pairs := fun a => ⟨fun i => if i = 0 then a.1.1 else if i = 1 then a.1.2 else
  if i = 2 then a.2.1 else a.2.2, fun _ h => by simp [BoolHalf.pairs, h]⟩
theorem p_head (n : ℕ) : Parses (n + 1) fun v => (v 0, vec n fun i => v (i + 1)) := fun a =>
  ⟨fun i => if i = 0 then a.1 else point a.2 (i - 1), fun u h => Prod.ext (by simp [h]) (funext fun i => by
    simp [vec, h (i + 1) (by omega), point])⟩

variable (T : Tied X φ lb)
include T
theorem elems_onto (n : ℕ) (v : ℕ → E4) : ∃ ws : List K, ws.length = 4 * n ∧ ∀ i < n, elems X φ ws i = v i := by
  obtain ⟨g, hg⟩ := limbs_of T
  refine ⟨(List.range (4 * n)).map fun j => g (v (j / 4)) (j % 4), by simp, fun i hi => (e4_eq T _ _ fun p hp => ?_).trans (hg _)⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hp, List.getElem?_drop, ← List.getD_eq_getElem?_getD,
    getD_range _ _ (by omega), show (4 * i + p) / 4 = i by omega, show (4 * i + p) % 4 = p by omega]
theorem list_onto (n : ℕ) (v : ℕ → E4) : ∃ ws : List K, ws.length = 4 * n ∧
    ∀ i < n, (Ran.e4 fun l => ws.getD (n * l + i) 0) = v i := by
  obtain ⟨g, hg⟩ := limbs_of T
  refine ⟨(List.range (4 * n)).map fun j => g (v (j % n)) (j / n), by simp, fun i hi => .trans (congrArg _ (funext fun l => ?_)) (hg _)⟩
  rw [getD_range _ _ (by have := l.2; nlinarith), Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt hi, add_zero]
theorem o_msg {M : Type} {n : ℕ} {c : Bool} {parse : (ℕ → E4) → M} (h : Parses n parse) : Onto [msgE X φ n c parse] := by
  rintro _ ⟨⟩
  · intro a
    obtain ⟨v, hv⟩ := h a
    obtain ⟨ws, l, e⟩ := elems_onto T n v
    exact ⟨ws, by cases c <;> simpa [lens, Op.len] using l, hv _ e⟩
  · contradiction
theorem o_listed (n : ℕ) : Onto [Opening.listed n (vec n)] := by
  rintro _ ⟨⟩
  · intro a
    obtain ⟨ws, l, e⟩ := list_onto T n (point a)
    exact ⟨ws, by simpa [lens, Op.len] using l, funext fun i => (e i i.2).trans (by simp [point])⟩
  · contradiction
omit T in
theorem o_free {s : Step K} (h : ∀ M ops (dec : List K → M), s ≠ .msg ops dec := by rintro _ _ _ ⟨⟩) : Onto [s] := by
  rintro _ ⟨⟩
  · cases s <;> first | trivial | exact (h _ _ _ rfl).elim
  · contradiction
theorem o_round {M : Type} {n : ℕ} {parse : (ℕ → E4) → M} (h : Parses n parse) : Onto (Tree.roundS X φ n parse) :=
  onto_cons.2 ⟨o_msg T h, o_free⟩
theorem o_times {M : Type} {n : ℕ} {parse : (ℕ → E4) → M} (h : Parses n parse) (m : ℕ) :
    Onto (times m (Tree.roundS X φ n parse)) := onto_flatMap fun _ => o_round T h
theorem o_four : Onto (fourS X φ) := onto_cons.2 ⟨o_msg T (p_vec 4), o_free⟩
theorem o_layers (nr : ℕ) : ∀ (l : List ℕ) np, Onto (layersS X φ nr l np)
  | [], _ => onto_nil
  | a :: l, np => onto_append.2 ⟨onto_append.2 ⟨o_times T (p_vec _) _, by
      split; exacts [o_round T p_pair, o_four T]⟩, o_layers nr l _⟩
theorem o_bot (nr w : ℕ) : Onto (botS X φ nr w) := onto_append.2 ⟨o_times T p_pair _, onto_cons.2 ⟨o_msg T p_pair,
  onto_append.2 ⟨o_times T p_pair _, onto_append.2 ⟨o_round T p_pair, onto_append.2 ⟨o_times T p_pair _, o_four T⟩⟩⟩⟩⟩
theorem o_plain (n : ℕ) : Onto (Rows.plainSteps X φ n) := onto_append.2 ⟨o_times T p_pair _, o_msg T p_pair⟩
omit T in
theorem o_ground {C : Type} (g now) (dec : List K → C) : Onto (groundSteps X g now dec) := by
  unfold groundSteps; split
  exacts [o_free, onto_cons.2 ⟨o_free, o_free⟩]
theorem o_xlink (n : ℕ) : Onto (Link.xlinkS X φ n) :=
  onto_cons.2 ⟨o_free, onto_append.2 ⟨o_layers T _ _ _, onto_cons.2 ⟨o_msg T (p_vec _), onto_cons.2 ⟨o_free,
    onto_append.2 ⟨o_times T p_pair _, onto_cons.2 ⟨o_msg T p_pair, onto_append.2 ⟨o_layers T _ _ _,
    onto_append.2 ⟨o_bot T _ _, onto_cons.2 ⟨o_msg T p_pair, onto_append.2 ⟨o_times T (p_vec _) _,
    onto_cons.2 ⟨o_msg T (p_vec _), onto_cons.2 ⟨o_free, o_msg T p_pair⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem o_half (n : ℕ) : Onto (BoolHalf.steps X φ n) := by
  have r {M : Type} {w : ℕ} {parse : (ℕ → E4) → M} (h : Parses w parse) (m : ℕ) : Onto (BoolHalf.roundSteps X φ w parse m) :=
    o_times T h m
  refine onto_cons.2 ⟨o_free, onto_cons.2 ⟨o_free, onto_cons.2 ⟨?_, onto_cons.2 ⟨o_free, onto_append.2 ⟨r p_pairs _,
    onto_cons.2 ⟨o_msg T (p_head 3), onto_append.2 ⟨r p_pair _, onto_append.2 ⟨r p_triple _, onto_cons.2 ⟨o_msg T (p_vec _),
    onto_cons.2 ⟨o_free, onto_append.2 ⟨r p_pair _, onto_cons.2 ⟨o_msg T p_first, onto_append.2 ⟨r p_pair _,
    onto_cons.2 ⟨o_msg T p_pair, o_free⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  rintro _ ⟨⟩
  · intro a
    obtain ⟨ws, l, e⟩ := list_onto T 63 (point a)
    exact ⟨ws, by simpa [lens, Op.len] using l, funext fun i => ((e4_eq T (fun l => ws.getD (63 * l + i) 0) _ fun p hp =>
      getD_range _ _ hp).trans (e i i.2)).trans (by simp [point])⟩
  · contradiction
omit T in
theorem o_read (a b : ℕ) : Onto [Top.readS a b] := by
  rintro _ ⟨⟩
  · intro m
    refine ⟨(List.range (5 * a + 5 * b)).map fun i => if i < 5 * a then point (point m.1 (i / 5)) (i % 5)
      else point (point m.2 ((i - 5 * a) / 5)) ((i - 5 * a) % 5), by simp [lens, Op.len],
      Prod.ext (funext₂ fun j w => ?_) (funext₂ fun j w => ?_)⟩ <;> have := j.2 <;> have := w.2 <;> dsimp only
    · rw [getD_range _ _ (by omega), if_pos (by omega), show (5 * j.val + w.val) / 5 = j.val by omega,
        show (5 * j.val + w.val) % 5 = w.val by omega]; simp [point]
    · rw [getD_range _ _ (by omega), if_neg (by omega), show (5 * a + 5 * j.val + w.val - 5 * a) / 5 = j.val by omega,
        show (5 * a + 5 * j.val + w.val - 5 * a) % 5 = w.val by omega]; simp [point]
  · contradiction
omit T in
theorem o_ring (g a b : ℕ) : Onto (Top.roundS X g a b) := onto_cons.2 ⟨o_read a b, o_ground _ _ _⟩

/-! ## The machine -/

omit T in
theorem CovP.msg {A M : Type} {k : M → Prot A} {ss ops} {dec : List K → M}
    (h : ∀ a, ∃ ws, ws.length = lens ops ∧ k (dec ws) = k a) (hk : ∀ a, CovP (k a) ss) :
    CovP (.send M k) (.msg ops dec :: ss) := ⟨fun hf =>
  .msg _ _ (fun a => let ⟨ws, l, e⟩ := h a; ⟨ws, l, by rw [e]⟩) fun a => (hk a).go hf⟩

theorem cells (M : Rm K) (pc : ℕ → E4) (u : E4) : CovP (M.r3 pc u) (Rows.r3Steps X φ M) := by
  have N := T.named
  have c (nr np la st) : CovP (cellLayer nr np la st) (Rows.cellSteps X φ nr np la) := .of (Rows.cellLayer_follows N _ _ _ _)
    (onto_append.2 ⟨o_times T (p_vec _) _, onto_cons.2 ⟨o_msg T (p_vec _), o_free⟩⟩)
  rw [Rows.r3Steps_eq]
  refine (c _ _ _ _).bind fun _ => (c _ _ _ _).bind fun _ => (c _ _ _ _).bind fun _ => (c _ _ _ _).bind fun _ =>
    (c _ _ _ _).bind fun _ => (CovP.of (Rows.overCoords_follows _ (Rows.eqRound_follows N 2) _ _) (o_times T (p_vec _) _)).bind
    fun o => CovP.msg (fun a => ?_) fun _ => .of (Rows.fchk <| Follows.drawE N.lawU_first fun _ =>
      (Rows.machRounds_follows _ (Rows.plainRound_follows N) _ _).bind fun _ =>
      Follows.msgE fun _ => Rows.fchk <| Follows.drawE N.lawU_first fun _ =>
      (Rows.machRounds_follows _ (Rows.plainRound_follows N) _ _).bind fun _ => Follows.msgE fun _ => Rows.fchk <| .ret _)
      (onto_cons.2 ⟨o_free, onto_append.2 ⟨o_times T p_pair _, onto_cons.2 ⟨o_msg T p_first, onto_cons.2 ⟨o_free,
        onto_append.2 ⟨o_times T p_pair _, o_msg T (p_head 64)⟩⟩⟩⟩⟩)
  obtain ⟨ws, l, e⟩ := elems_onto T 46 fun i => if i < 23 then a.1 i else a.2 (i - 23)
  have e1 : ∀ k < 23, (if k < 23 then elems X φ ws k else 0) = a.1 k := fun k h => by rw [if_pos h, e k (by omega), if_pos h]
  have e2 : ∀ k < 23, (if k < 23 then elems X φ ws (23 + k) else 0) = a.2 k := fun k h => by
    rw [if_pos h, e _ (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
  refine ⟨ws, by simpa [lens, Op.len] using l, ?_⟩
  dsimp only
  rw [sum_congr rfl fun k hk => by rw [e1 k (mem_range.1 hk), e2 k (mem_range.1 hk)],
    List.map_congr_left fun i _ => e2 (22 - i) (by omega)]
  simp only [show ∀ ml : E4, ∑ k ∈ range 23, ml ^ k * (if k < 23 then elems X φ ws k else 0) = ∑ k ∈ range 23, ml ^ k * a.1 k
    from fun ml => sum_congr rfl fun k hk => by rw [e1 k (mem_range.1 hk)]]

theorem machine (sp : ℕ) {M : Rm K} (hM : M.Ok) (g : Inner.Group) (t : Items K) :
    CovP (Mod.Mach.machine (E := E4) sp M (XLink.xlink M.n g) t) (Rows.machineSteps X φ M) := by
  have N := T.named
  have L := T.laws
  have B := Rows.bij φ N
  have h3 := hM.sizes.2.2.2.2.1
  have plain := fo_plainRound X φ lb L B
  have rest (ch b lo) : CovP (Mod.Fidelity.Rows.rest (E := E4) sp M ch b lo t) (Rows.r2Steps X φ M ++ (Rows.r3Steps X φ M ++
      (Rows.r45Steps X φ M ++ (Rows.r6Steps X φ M ++ Rows.r7Steps X φ M)))) :=
    (CovP.of (.msgE fun lm => (fo_denseWith X φ lb L B E4 [4] _ _ _ _ _ (by omega) (N.lawU_first.law rfl)).bind fun _ =>
      .more 4 (Rows.fo_rounds plain _ _ fun _ => .msgE fun _ => fo_check fun _ => .ret _))
      (onto_cons.2 ⟨o_msg T p_first, onto_append.2 ⟨onto_append.2 ⟨onto_append.2 ⟨o_layers T _ _ _, o_times T (p_vec _) _⟩,
        onto_cons.2 ⟨o_msg T (p_vec _), o_free⟩⟩, onto_cons.2 ⟨o_free, o_plain T _⟩⟩⟩)).bind fun g => (cells T M _ _).bind fun c =>
      .of (Follows.bind (Follows.drawE (N.lawU_vec _) fun _ => Rows.fo_rounds plain _ _ fun _ => .msgE fun _ =>
        fo_check fun _ => .ret _) fun f => Follows.bind ((fo_tree4 X φ lb L B _ _ _ _ hM.sizes.2.2.2.1).bind fun _ =>
        fo_check fun _ => .msgE fun _ => Follows.drawE N.lawU_first fun _ => fo_check fun _ => .ret _) fun x =>
        Follows.map _ (fo_check fun _ => Rows.fo_rounds (fo_polyRound X φ lb L B 2) _ _ fun _ => .msgE fun _ =>
        fo_check fun _ => .ret _))
      (onto_append.2 ⟨onto_cons.2 ⟨o_free, o_plain T _⟩, onto_append.2 ⟨onto_append.2 ⟨onto_append.2 ⟨o_layers T _ _ _,
        o_bot T _ _⟩, onto_cons.2 ⟨o_msg T p_triple, o_free⟩⟩, onto_append.2 ⟨o_times T (p_head 1) _, o_msg T p_pair⟩⟩⟩)
  have g0 : CovP (ground M.grind (Fin 14 → E4) ret) (groundSteps X M.grind (List.replicate 14 4)
      fun ws => vec 14 (elems X φ ws)) := .of (by
    simpa only [List.append_nil] using Follows.ground N (g := M.grind) (now := List.replicate 14 4) (ss := []) (k := ret)
      (N.lawU_vec 14) fun _ => .ret _) (o_ground _ _ _)
  rw [Mod.Mach.machine, ← Local.ground_bind]
  exact g0.bind fun _ => CovP.check ((CovP.of (Rows.fo_rounds (fo_polyRound X φ lb L B 4) _ _ fun _ => .msgE fun _ =>
    fo_check fun _ => .ret _) (onto_append.2 ⟨o_times T (p_head 3) _, o_msg T (p_vec _)⟩)).bind fun _ =>
    (CovP.of (fo_xlink X φ lb L B _ _ _ _ _) (o_xlink T _)).bind fun _ => rest _ _ _)

/-! ## The opening -/

variable {Row S U : Type} {nm : ℕ → Row → Row} {ss : List (Step K)} {c : ℕ}
omit T in
theorem cq_check (b : Prop) [Decidable b] {p : Prot U} {f : U → Iop Row S} (h : Cov nm (.after p f) ss c) :
    Cov nm (.after (check b p) f) ss c := by
  unfold Prot.check; split_ifs
  exacts [h, .refuse _ _]
theorem cq_msg {M : Type} {n : ℕ} {parse : (ℕ → E4) → M} (h : Parses n parse) {k : M → Iop Row S}
    (hk : ∀ a, Cov nm (k a) ss c) : Cov nm (.send M k) (msgE X φ n false parse :: ss) c :=
  .msg _ _ (fun a => let ⟨ws, l, e⟩ := o_msg T (c := false) h _ List.mem_cons_self a; ⟨ws, l, congrArg k e⟩) hk
theorem cq_rounds (low : ℕ) (f : U → Iop Row S) (k : E4 → (ℕ → E4) → E4 → Prot U)
    (hk : ∀ h pt x, Cov nm (.after (k h pt x) f) ss c) : ∀ (m : ℕ) (h : E4) (pt : ℕ → E4) (x : E4),
    Cov nm (.after (Open.rounds low m h pt x k) f) (Opening.roundSteps X φ m ++ ss) c
  | 0, h, pt, x => hk h pt x
  | m + 1, _, _, _ => cq_msg T p_pair fun _ => .draw _ _ _ (T.named.lawU_pair.law rfl) fun _ => cq_rounds low f k hk m _ _ _
theorem cq_queries (g t n : ℕ) {f : (ℕ → ℕ) × E4 → Iop Row S} (hf : ∀ d, Cov nm (f d) (Opening.roundSteps X φ n ++ ss) c) :
    Cov nm (.after (Open.queries g t fun fld gq => ret (fld, gq)) f) (drawnSteps X φ t n ++ ss) c :=
  .skip _ (.draw _ _ _ ((law_fields T t).law (by simp)) fun _ => cq_check _ (hf _))
theorem cq_commit (i g : ℕ) (lv : Lvl) (tot t : ℕ) {f : E4 × E4 → (ℕ → ℕ) × E4 → Iop Row S}
    (hf : ∀ z d, Cov nm (f z d) (Opening.roundSteps X φ lv.fold ++ ss) c) :
    Cov nm (.commit i Unit fun _ => .after (draw E4 fun zd => send E4 fun vd => ret (zd, vd)) fun z =>
      .after (Open.queries g t fun fld gq => ret (fld, gq)) (f z)) (commitSteps X φ i lv tot t ++ ss) c :=
  .cap _ (.draw _ _ _ (T.named.lawU_first.law rfl) fun _ => cq_msg T p_first fun _ => cq_queries T g t lv.fold (hf _))

/-- The value at a query reads both rows in normal form alone. -/
def Blind (nm : ℕ → Row → Row) (r : RunQ Row) : Prop := ∀ a b, r.y (nm r.a a) b = r.y a b ∧ r.y a (nm r.b b) = r.y a b
theorem cq_switch {d kappa ids a b} {fw : Row → Row → ℕ → K} {pr pc sl} {f : RunQ Row × E4 → Iop Row S}
    (h : ∀ r : Row × Row, ∀ c ∈ ids, fw (nm a r.1) r.2 c = fw r.1 r.2 c ∧ fw r.1 (nm b r.2) c = fw r.1 r.2 c)
    (hf : ∀ s : RunQ Row × E4, s.1.code = d → Blind nm s.1 → Cov nm (f s) ss c) :
    Cov nm (.after (switchQ d kappa ids a b fw pr pc sl) f) (switchSteps X φ kappa ++ ss) c := by
  refine .draw _ _ _ (T.named.lawU_pair.law rfl) fun _ => cq_rounds T d.n f _ (fun _ _ _ => ?_) kappa _ _ _
  exact hf _ rfl fun x y => ⟨sum_congr rfl fun c hc => by rw [(h (x, y) c hc).1],
    sum_congr rfl fun c hc => by rw [(h (x, y) c hc).2]⟩
variable [Inhabited Row]
omit T in
theorem cq_opened {r : RunQ Row} (h : Blind nm r) (q₀ : ℕ) (fld : ℕ → ℕ) {k : Open.Run E4 → Iop Row S}
    (hk : ∀ x, Cov nm (k x) ss c) : Cov nm (r.opened q₀ fld k) ss (2 * r.code.queries + c) := by
  refine .read (fun ra => ?_) (fun _ => .read (fun rb => ?_) (fun _ => hk _) le_rfl) (by omega)
  · refine congrArg _ (funext fun rb => congrArg k (congrArg (Open.Run.mk _ _ · _) (funext fun x => ?_)))
    dsimp only; split_ifs
    exacts [(h _ _).1, rfl]
  · refine congrArg k (congrArg (Open.Run.mk _ _ · _) (funext fun x => ?_))
    dsimp only; split_ifs
    exacts [(h _ _).2, rfl]

theorem cq_last {wd : Row → ℕ → K} {pow} {out : S} {l zj} {r : RunQ Row} (h : Blind nm r) :
    Cov nm (boundariesQ wd Ran.e4 pow out l [] r none zj) (Opening.listed (2 ^ r.code.n) id ::
      (drawnSteps X φ r.code.queries r.code.n ++ [.skip [.boundary]])) (2 * r.code.queries + 0) := by
  rw [boundary_last]
  refine .msg _ _ (fun a => ?_) fun _ => cq_queries T _ _ _ fun d => cq_opened h _ _ fun _ =>
    cq_rounds T _ _ _ (fun _ _ _ => cq_check _ (.skip _ (.ret _ _))) _ _ _ _
  obtain ⟨ws, l, h⟩ := list_onto T (2 ^ r.code.n) a
  refine ⟨ws, by simpa [lens, Op.len] using l, ?_⟩
  simp only [id, show ∀ pt, Open.ext r.code.n (fun i => Ran.e4 fun l => ws.getD (2 ^ r.code.n * l + i) 0) pt =
    Open.ext r.code.n a pt from fun pt => sum_congr rfl fun i hi => congrArg _ (h i (mem_range.1 hi))]

variable {wd : Row → ℕ → K} {len : ℕ → ℕ} (hn : ∀ j r i, i < len j → wd (nm j r) i = wd r i)
include hn
omit T [Inhabited Row] in
theorem column_blind {j : ℕ} {ids : Finset ℕ} (h : len j = #ids) (r : Row) {c : ℕ} (hc : c ∈ ids) :
    column wd ids (nm j r) c = column wd ids r c :=
  hn _ _ _ (h ▸ card_lt_card (filter_ssubset.2 ⟨c, hc, by simp⟩))
omit T [Inhabited Row] in
theorem level_blind {j f : ℕ} (h : len j = 4 * 2 ^ f) (e4) (pt : ℕ → E4) (r : Row) :
    Open.ext f (element wd e4 (nm j r)) pt = Open.ext f (element wd e4 r) pt :=
  sum_congr rfl fun i hi => congrArg _ (congrArg e4 (funext fun l => hn _ _ _ (by
    have := mem_range.1 hi; have := l.2; omega)))

theorem opening {D : Sched} {P : Open.Pins} {ids₂ ids₃ : Finset ℕ} (F : Fits X D P ids₂ ids₃)
    (hl : len 1 = #P.ids₀ ∧ len 2 = #ids₂ ∧ len 3 = #ids₃ ∧ len 4 = 4 * 2 ^ D.a.fold ∧ len 5 = 4 * 2 ^ D.b.fold)
    (out : S) (pc cl) : Cov nm (openingQ wd Ran.e4 P ids₂ ids₃ pc cl out) (Opening.steps X φ D ++ [.skip [.boundary]])
      (2 * D.g0.queries + (2 * D.a.queries + (2 * D.g1.queries + (2 * D.b.queries + 0)))) := by
  obtain ⟨aa, ma, ab, mb, lv⟩ := F.two_levels
  obtain ⟨k0, m0, -, q0⟩ := F.g0
  obtain ⟨k1, m1, -, q1⟩ := F.g1
  obtain ⟨_, _, _, -, -, -, -, -, -, un⟩ := F.columns
  obtain ⟨h1, -, h3, -, -⟩ := Sched.ok_facts F.ok
  have lst {k : (Fin 64 → E4) → Iop Row S} {ss c} (hk : ∀ a, Cov nm (k a) ss c) :
      Cov nm (.send _ k) (Opening.listed 64 (vec 64) :: ss) c :=
    .msg _ _ (fun a => let ⟨ws, l, e⟩ := o_listed T 64 _ List.mem_cons_self a; ⟨ws, l, congrArg k e⟩) hk
  suffices H : ∀ (r g : RunQ Row) zj, Blind nm r → Blind nm g → r.code.n = D.g0.logMsg → r.code.queries = D.g0.queries →
      g.code.n = D.g1.logMsg → g.code.queries = D.g1.queries → Cov nm (boundariesQ wd Ran.e4 P.pow out 0
      [⟨D.a.fold, D.a.rate, D.a.queries, aa, ma⟩, ⟨D.b.fold, D.b.rate, D.b.queries, ab, mb⟩] r (some g) zj)
      (commitSteps X φ 4 D.a D.g0.logMsg D.g0.queries ++ (.more 4 :: (commitSteps X φ 5 D.b (D.g1.logMsg + 1)
        (D.a.queries + D.g1.queries) ++ Opening.listed (2 ^ D.last) id :: (drawnSteps X φ D.b.queries D.last ++
        [.skip [.boundary]])))) (2 * D.g0.queries + (2 * D.a.queries + (2 * D.g1.queries + (2 * D.b.queries + 0)))) by
    simp only [Opening.steps, List.append_assoc, List.cons_append]
    rw [openingQ, lv, ← k0, ← k1, ← show 6 + P.g₁.kappa + P.g₁.logMsg = 6 + P.g₁.kappa + D.g1.logMsg by rw [m1]]
    refine .more _ (lst fun _ => cq_check _ (cq_switch T (fun _ c hc => ⟨column_blind hn hl.1 _ hc, rfl⟩) fun r hr br =>
      .more _ (cq_rounds T 0 _ _ (fun _ _ _ => lst fun _ => cq_check _ (cq_switch T (fun r c hc => ?_) fun g hg bg =>
        H _ _ _ br bg (by rw [hr]; exact m0) (by rw [hr]; exact q0) (by rw [hg]; exact m1) (by rw [hg]; exact q1))) _ _ _ _)))
    constructor <;> split_ifs with h
    · exact column_blind hn hl.2.1 _ h
    · rfl
    · rfl
    · exact column_blind hn hl.2.2.1 _ ((mem_union.1 (un ▸ hc)).resolve_left h)
  intro r g zj br bg r1 r2 g1 g2
  rw [boundary_waits _ _ _ _ _ _ _ _ (by omega), r2]
  refine cq_commit T 4 _ D.a _ _ fun z d => r2 ▸ cq_opened br _ _ fun _ =>
    cq_rounds T _ _ _ (fun _ _ _ => cq_check _ ?_) _ _ _ _
  show Cov nm (boundariesQ _ _ _ _ _ _ _ _ _) _ _
  rw [boundary_joins _ _ _ _ _ _ _ _ (by show g.code.n = r.code.n - D.a.fold; omega), g2]
  refine .more _ (cq_commit T 5 _ D.b _ _ fun z d => cq_opened (fun a b => ⟨level_blind hn hl.2.2.2.1 _ _ _, rfl⟩) _ _ fun _ =>
    g2 ▸ cq_opened bg _ _ fun _ => cq_rounds T _ _ _ (fun _ _ _ => cq_check _ ?_) _ _ _ _)
  show Cov nm (boundariesQ _ _ _ _ _ _ _ _ _) _ _
  rw [show D.last = r.code.n - D.a.fold + 1 - D.b.fold by rw [Sched.last]; omega]
  exact cq_last T (fun a b => ⟨level_blind hn hl.2.2.2.2 _ _ _, rfl⟩)

/-! ## The whole check -/

theorem leaf {p : Top.Pins} {y : Ran.Class} {Z : Mod.Statement} (F : Z.Fits) (A : Joint.Agree p y Z) {so}
    (h0 : len 0 = 218 + np Z.pins.n ∧ np Z.pins.n % 2 = 0) (ho : ∀ a cs (out : List (Leaving E4)), Cov nm (openingQ wd Ran.e4
      (Z.pins.toOpen Z.ids₁ (Z.M.ids₂ ∪ Z.M.ids₃)) Z.M.ids₂ Z.M.ids₃ a cs out) (so ++ [.skip [.boundary]]) c) :
    Cov nm (Mod.InnerGame.innerQ wd Ran.e4 Z) (innerSteps X φ p (Rows.machineSteps X φ Z.M) [drawE X φ 1 first]
      (BoolHalf.steps X φ Z.pins.n) so) (Z.pins.t + c) := by
  have N := T.named
  have oS (n) : Onto (Top.stepsS X φ n) := onto_cons.2 ⟨o_free, o_msg T p_first⟩
  have hs (o : E4) : CovP (InnerGame.sampled Z.pins.g₁ o) (Top.stepsS X φ (p.logMsg + 6 + (p.kappa - 1))) := .of (by
    rw [A.oracles.2.1, A.oracles.2.2.1]
    exact .drawE (N.lawU_vec _) fun _ => .msgE fun _ => .ret _) (oS _)
  have hq := Top.follows_queries (p := p) N
  have hr := Top.follows_registry (p := p) N
  rw [A.front.2.1, A.front.2.2.1, A.nonces.2.2.2.2.1] at hq
  rw [A.front.1, A.nonces.2.2.2.2.2] at hr
  have hm (t) : CovP (Z.parts.machine t) (Rows.machineSteps X φ Z.M) := by
    change CovP (Mod.Mach.machine 6 Z.M (XLink.xlink Z.pins.n Z.pins.g₁) t) _
    rw [← F.2.2.2.1]
    exact machine T 6 F.2.1 _ t
  rw [show innerSteps X φ p (Rows.machineSteps X φ Z.M) [drawE X φ 1 first] (BoolHalf.steps X φ Z.pins.n) so =
    (Top.stepsS X φ (Z.pins.n + 13) ++ Top.stepsA X p) ++ (.cap 2 p.cap2 :: (Top.stepsS X φ (p.logMsg + 6 + (p.kappa - 1)) ++
      (Top.stepsQ X p ++ (Top.stepsR X p ++ (.cap 3 p.cap3 :: (Top.stepsS X φ (p.logMsg + 6 + (p.kappa - 1)) ++
      ((Rows.machineSteps X φ Z.M ++ ([drawE X φ 1 first] ++ BoolHalf.steps X φ Z.pins.n)) ++ (so ++ [.skip [.boundary]]))))))))
    by simp [innerSteps, A.front.1]]
  have oQ : Onto (Top.stepsQ X p) := by unfold Top.stepsQ; exact o_ground _ _ _
  refine (CovP.of (.drawE (N.lawU_vec _) fun _ => .msgE fun _ => (Mod.follows_frontA N A).map _)
    (onto_append.2 ⟨oS _, onto_append.2 ⟨onto_append.2 ⟨onto_append.2 ⟨o_ground _ _ _, o_ring _ _ _⟩,
      onto_flatMap fun _ => o_ring _ _ _⟩, o_ring _ _ _⟩⟩)).go fun _ => .cap _ ((hs 0).go fun _ => (CovP.of hq oQ).go fun _ =>
    .read (fun rows => ?_) (fun _ => (CovP.of (hr _) (onto_append.2 ⟨onto_flatMap fun _ => o_ring _ _ _, o_read _ _⟩)).go fun _ =>
      .cap _ ((hs 1).go fun _ => ((hm _).bind fun _ => (CovP.of (Joint.links_all R X φ lb Z T).1 o_free).bind fun _ =>
        (CovP.of (half_steps K R E4 X φ N _ _ _ _ _ _ _) (o_half T _)).map _).go fun _ => ho _ _ _)) le_rfl)
  have : ∀ π r, Mod.InnerGame.half wd Z.pins.n π (nm 0 r) = Mod.InnerGame.half wd Z.pins.n π r := fun π r => funext fun w => by
    unfold Mod.InnerGame.half
    split_ifs <;> first | rfl | exact hn _ _ _ (by omega)
  simp only [this]

end Aggregate.Alone.Cover
