import Graupel.Proof.OneMore.EndAll
import Graupel.Proof.Release.EndAll
import Graupel.Proof.Strong.Release.Counts
import Graupel.Proof.Strong.Release.EndTwin
open Common Common.Hop Graupel.Proof Graupel.Proof.Hops Graupel.Proof.Sign
/-! # Graupel: a valid signature at a point that no released attempt picked gives a key-only forgery -/
noncomputable section
namespace Graupel.Release.Marks
namespace End
open Classical Function Graupel.Proof.Hops.Tool Graupel.Proof.Games Graupel.LastMessage Graupel.LastMessage.End
open Common.Hop (val)
open Graupel.Proof.Hops.Core (avg_mul avg_add avg_bind' length_muOf pure_le)
open Graupel.Proof.Hops.Core.Anew (fixed_sample)
open Graupel.Key (bothLaw Tidy keys accepting)
open Graupel.Lock (with_map)
open Graupel.Proof.Sign.SetAt (asking isAsk merged back place place_injective back_law fixed_under fixed_route on_live down_of)
open scoped ENNReal
attribute [local irreducible] Signer.least offsetPoint firstGood
variable (C : Caps) (E : Engine)

/-! ## The game with two tables, and the box that draws points anew -/
/-- The test of the chosen signature. -/
def trial {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (k : Sign.Plain) (mus : List Bytes) (T : Cover) (n : Points)
    (o : Sign.Output) : Prog Q R Bool :=
  (· && decide (SetAt.Good k.pk.A)) <$> (n.choose hash k.pk o >>= tested hash k.pk mus (T · = none))
theorem yields_trial {Q δ X : Type} {R : Q → Type} {ev : Prog Q R δ → X} {hash : Bytes → Prog Q R Out} {v : Bytes → Out}
    (h : ∀ y, Yields ev (hash y) (v y)) (k : Sign.Plain) (mus) (T : Cover) (n : Points) (o) : Yields ev
      (n.choose hash k.pk o >>= tested hash k.pk mus (T · = none)) (decide (Won v k.pk mus (T · = none) (n.chosen v k.pk o))) :=
  (yields_choose n k.pk h o).bind (yields_tested h _ _ _ _)
def paired (new : Bool) : Game Sign.Given InReply Sign.Output := .on Inner.dist
  ((fun k => (k.given, (k, Tries.start, fun _ => none, fun _ => none), Points.start)) <$> sample (keys C))
  (noting C (Once.twin C E new) (·.pk)) fun o s => trial (Sign.read call (vis s.1.2.2)) s.1.1 s.1.2.1.mus s.1.2.2.1 s.2 o
def toBox := pointed (Once.toBox C E) id (·.pk) fun o s n => trial (Sign.read asking s.2.2) s.1 s.2.1.mus s.2.2 n o
theorem chance_eq (new : Bool) (T : Tools) (B) :
    (Redraw.game Out new C.tries eCell).chance ((toBox C E).run B) = (paired C E new).chance B := by
  rw [Core.Anew.game_eq, comp_on, paired, ← on_via (ν := Inner.dist) (ν' := laws Inner.dist fun _ : Bytes => unif Out)
    (fun z => back z <$> call (place z)) fun p => T.tables.1 _ _ _ _ SetAt.Both.Ans _ _ place back p place_injective back_law]
  have host (g : SetAt.Table) (x s) : fixed g (Law.nest (toBox C E).host (Hop.under Inner.Ans (SetAt.box C new)) x s) =
      (SetAt.down C g new s.2 ((Once.boxing C E s.1.1.1).serve C s.1.1.1.pk x s.1.1.2)).map fun r =>
        (r.1.1, ((s.1.1.1, r.1.2), s.1.2.next s.1.1.1.pk.A s.1.1.2.1 r.1.2.1 x r.1.1), r.2) :=
    (fixed_map ..).trans ((congrArg _ ((fixed_under ..).trans ((congrArg (SetAt.down C g new s.2)
      (noting_eq C (Once.boxing C E) (·.pk) x s.1)).trans (with_map ..)))).trans (PMF.map_comp ..))
  have host' (g : SetAt.Table) (x s) : fixed g ((noting C (Once.twin C E new) (·.pk) x s).via fun z => back z <$> call (place z)) =
      (fixed (merged g) ((Once.twin C E new s.1.1).serve C s.1.1.pk x s.1.2)).map fun r =>
        (r.1, (s.1.1, r.2), s.2.next s.1.1.pk.A s.1.2.1 r.2.1 x r.1) := by rw [fixed_route, noting_eq, fixed_map]
  have last (g : SetAt.Table) (o) (s : (toBox C E).σ × ℕ × Cover) :
      fixed g (((toBox C E).last o s.1).serve (Hop.under Inner.Ans (SetAt.box C new)) s.2 >>= fun r => second (pure r.1)) =
        (SetAt.down C g new s.2 (s.1.2.choose (Sign.read asking s.1.1.2.2) s.1.1.1.pk o >>=
          tested (Sign.read asking s.1.1.2.2) s.1.1.1.pk s.1.1.2.1.mus (s.1.1.2.2 · = none))).map
          fun r => r.1 && decide (SetAt.Good s.1.1.1.pk.A) :=
    (fixed_bind ..).trans ((congrArg (PMF.bind · _) ((fixed_under ..).trans (with_map ..))).trans (PMF.bind_map ..))
  refine on_live (Z := SetAt.Both) (V := SetAt.Both.Ans) _ (fun s => (((End.proj E s.1).1, s.2), (End.proj E s.1).2))
    (fun s => SetAt.Good s.1.1.1.pk.A) (fun g => ?_) (fun g x t good => ?_)
    (fun g o t => ?_) (fun g x s bad r hr => ?_) (fun g x t bad r hr => ?_) (fun g o s bad => ?_) B
  · rw [fixed_route, fixed_map, fixed_sample, PMF.map_comp]; rfl
  · refine (host g x _).trans ((congrArg _ (Once.serve_eq C E g new good x t.1.2.1 t.1.2.2)).trans ?_)
    rw [host', PMF.map_comp, PMF.map_comp]; rfl
  · refine (last g o _).trans ((congrArg _ (down_of C g new (yields_trial (yields_read' C g new _ t.1.2.2) _ _ _ _ _))).trans ?_)
    rw [fixed_route, trial, ((yields_trial (yields_vis _ _) _ _ _ _ _).map _).fixed, PMF.pure_map]; rfl
  · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (host g x s ▸ hr :); exact bad
  · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (host' g x t ▸ hr :); exact bad
  · refine (congrArg (· true) (last g o s)).trans ((map_true ..).trans ?_)
    simp only [bad, decide_false, Bool.and_false, indB, Bool.false_eq_true, if_false, avg_const]
theorem spends_shift {Q α : Type} {R : Q → Type} {c : Q → Bool} {p : Prog Q R α} {n : ℕ} {f : α → ℕ} (j : ℕ)
    (h : Law.Spends c p n fun a m => f a ≤ m) : Law.Spends c p (n + j) fun a m => f a + j ≤ m := by
  induction p generalizing n with
  | ret a => exact Nat.add_le_add_right h j
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1.trans (Nat.le_add_right ..), fun r => Nat.sub_add_comm h.1 ▸ ih r (h.2 r)⟩
theorem owned (B) : (toBox C E).Own Sign.Call.isOra SetAt.asks B (OneMore.own C + 2) := by
  refine recorded_own (L := Once.toBox C E) (fun s => Once.left C E s.2.1 + 2) (fun _ k _ => ?_) (fun x s n hx h => ?_)
    (fun o s n => Law.calls_map.2 (calls_le (calls_choose (d := 1) n _ (calls_read _) o) (fun _ => calls_tested ..)
      (by unfold Once.left; omega))) B
  · show (C.tries - 0) * 66 + 6 + 2 ≤ OneMore.own C + 2 - 0
    unfold OneMore.own; omega
  · obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact Law.spends_map.2 (spends_shift 2 (Once.serve_spends C E x s.2 n hx (by omega)))
theorem near (B) (v : Gains) (bounds : v.Bounds Sign.Call.isOra B) :
    Near ((paired C E true).chance B) ((paired C E false).chance B)
      (v.freshX 1 (OneMore.own C + 2) C.tries eCell) (v.freshE 1 (OneMore.own C + 2) C.tries eCell) := by
  have T := Hops.tools
  have pass := (T.passes _ _ _ _ _ _ _ _ (toBox C E) Sign.Call.isOra isAsk _ (pointed_profile (Once.profile C E))).1
    ⟨(((keys C).support_nonempty.some, .start, fun _ => none), .start)⟩ B v _ (owned C E B) bounds
  have := T.redraws Bytes Pair Out ((toBox C E).run B) (v.under (max · 1) (OneMore.own C + 2)) C.tries eCell true
    (by unfold eCell; positivity) (by convert pass using 2 with x; cases x <;> rfl)
  rw [chance_eq C E true T, chance_eq C E (!true) T] at this
  simp only [Gains.under, max_self, one_mul, zero_add] at this; exact this

/-! ## From the simulated game to the game with two tables -/
variable (g : (z : Bytes ⊕ Sign.Inner) → Both z) (k : Sign.Plain)
abbrev Noted := (Tries E.Block × Cover) × Points
def simulating (x : Sign.Call Sign.Inner (Fin 8)) (s : Noted E) := fixed (inside g) (serving (Sign.simulated C E call k) C k.pk x s)
def listing (o : Sign.Output) (s : Noted E) : ℝ≥0∞ :=
  if Won (seen (inside g) s.1.2) k.pk s.1.1.mus (¬ s.2.Spent ·) (s.2.chosen (seen (inside g) s.1.2) k.pk o) then 1 else 0
theorem beaten_le (o) (s : Noted E) : fixed (inside g) (s.2.beaten ((Sign.simulated C E call k).hash s.1.2) k.pk o) true ≤
    listing E g k o s + Release.End.looping E g k s.1 := by
  rw [(yields_beaten s.2 k.pk (hash := (Sign.simulated C E call k).hash s.1.2) (yields_vis (inside g) s.1.2) o).fixed, Release.End.looping]
  split_ifs with n
  · exact le_add_left (PMF.coe_le_one ..)
  rw [add_zero, listing, ← pure_decide]
  refine pure_le fun ok => decide_eq_true ?_
  obtain ⟨f, e, a, b⟩ := of_decide_eq_true ok
  exact ⟨f, e, a, n, b⟩
theorem looping_le (p : Prog (Sign.Call Sign.Inner (Fin 8)) InReply Sign.Output) :
    val (simulating C E g k) (fun _ s => Release.End.looping E g k s.1) p ((.start, fun _ => none), .start) ≤
      fixed g (p.serve (Key.noting C E k) (Key.begin E) >>= fun r => Key.loops k.pk r.2.2) true := by
  have a := val_proj (h := LastMessage.End.simulating C E g k) (h' := simulating C E g k) Prod.fst (fun x s => by
    rw [simulating, fixed_serving, PMF.map_comp]; exact (PMF.map_id _).symm) (fun _ s => Release.End.looping E g k s) p
    ((.start, fun _ => none), .start)
  have b := val_proj (h := LastMessage.End.simulating C E g k) (h' := Release.End.simulating C E g k) Prod.fst (fun x s => by
    rw [Release.End.simulating, Release.fixed_serving, PMF.map_comp]; exact (PMF.map_id _).symm)
    (fun _ s => Release.End.looping E g k s) p ((.start, fun _ => none), .start)
  exact (a.symm.trans b).trans_le (Release.End.looping_le C E g k p)
/-- The answers of the game with two tables, with the record. -/
def answering (G : (z : Sign.Inner) → z.Ans) (new : Bool) (x : Sign.Call Sign.Inner (Fin 8)) (s : Board E × Points) :=
  fixed G (serving (Once.twin C E new k) C k.pk x s)
/-- The value of its last step. -/
def spot (G : (z : Sign.Inner) → z.Ans) (o : Sign.Output) (s : Board E × Points) : ℝ≥0∞ :=
  if Won (seen G (vis s.1.2)) k.pk s.1.1.mus (s.1.2.1 · = none) (s.2.chosen (seen G (vis s.1.2)) k.pk o) ∧ SetAt.Good k.pk.A
  then 1 else 0
theorem fixed_trial (G : (z : Sign.Inner) → z.Ans) (o) (s : Board E × Points) :
    fixed G (trial (Sign.read call (vis s.1.2)) k s.1.1.mus s.1.2.1 s.2 o) true = spot E k G o s := by
  rw [trial, ((yields_trial (yields_vis _ _) _ _ _ _ _).map _).fixed, spot, ← pure_decide, Bool.decide_and]
theorem listing_le (cap : ∀ l, 0 ≤ E.g l ∧ E.g l ≤ 0.5675) (fine : End.Fine k) (luck : Once.Lucky (inside g))
    (p : Prog (Sign.Call Sign.Inner (Fin 8)) InReply Sign.Output) :
    val (simulating C E g k) (listing E g k) p ((.start, fun _ => none), .start) ≤ .ofReal unseen *
      val (answering C E k (inside g) true) (spot E k (inside g)) p ((.start, fun _ => none, fun _ => none), .start) := by
  have a := val_proj (h := simulating C E g k) (h' := tracked C E (inside g) k) (fun s => ((s.1.1.1, vis s.1.1.2), s.2))
    (fun x s => by
      rw [simulating, fixed_serving, Once.serve_split' C E _ cap fine x s.1.1, tracked, Once.watched, PMF.map_comp, PMF.map_comp,
        PMF.map_comp]; rfl) (listing E g k) p (Once.outset E, .start)
  have b := val_proj (h := answering C E k (inside g) true) (h' := tracked C E (inside g) k) (fun s => (s.1.1, s.2))
    (fun x s => by rw [answering, fixed_serving, tracked, Once.watched, PMF.map_comp, PMF.map_comp]; rfl)
    (spot E k (inside g)) p (Once.outset E, .start)
  refine a.trans_le ((tracked_le C E _ k fine.1 luck p).trans_eq (congrArg _ (Eq.trans ?_ b.symm)))
  refine congrArg (val _ · _ _) (funext fun o => funext fun s => ?_)
  simp only [spot, fine.1, and_true]; rfl
theorem fixed_paired (G : (z : Sign.Inner) → z.Ans) (new p) : fixed G (Prog.serve (noting C (Once.twin C E new) (·.pk)) p
      ((k, Tries.start, fun _ => none, fun _ => none), Points.start) >>= fun r =>
      trial (Sign.read call (vis r.2.1.2.2)) r.2.1.1 r.2.1.2.1.mus r.2.1.2.2.1 r.2.2 r.1) true =
    val (answering C E k G new) (spot E k G) p ((.start, fun _ => none, fun _ => none), .start) :=
  (fixed_noted C (Once.twin C E new) (·.pk) G (fun o s => trial (Sign.read call (vis s.1.2.2)) s.1.1 s.1.2.1.mus s.1.2.2.1 s.2 o)
    k p ((.start, fun _ => none, fun _ => none), .start)).trans
      (congrArg (val _ · _ _) (funext fun o => funext fun s => fixed_trial E k G o s))
theorem plain_le (fair : 0.035 ≤ filterRate) (bits : C.bits = 400) (cap : ∀ l, 0 ≤ E.g l ∧ E.g l ≤ 0.5675) (B) :
    (plain C E fun A => Stock.key.map (image A)).chance B ≤
      unseen * (paired C E true).chance B + (Key.looped C E).chance B + (1 / 2 ^ 198 + 1 / 2 ^ 300) := by
  have u : 0 ≤ unseen := by
    have := most_pos; have := most_lt; have := phi_nonneg
    exact add_nonneg zero_le_one (div_nonneg (by positivity) (by linarith))
  rw [plain, paired, chance_on, chance_on, Key.looped_eq, ← lazy_outer, ← lazy_outer]
  refine real_le ((Once.lazy_luck fair _ _ _ _ (.ofReal (1 / 2 ^ 198)) fun g luck => ?_).trans_eq (congrArg _
    (ENNReal.ofReal_add (by positivity) (by positivity)).symm)) (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) u (by positivity)
  rw [fixed_outer, fixed_outer]
  refine le_trans ?_ (add_le_add (add_le_add (mul_le_mul_right (bind_true ..).ge _) (bind_true ..).ge) (fine_few C bits))
  rw [← avg_mul, ← avg_add, ← avg_add, keys, avg_bind']
  refine (bind_true ..).trans_le (avg_le_avg fun A _ => ?_)
  rw [avg_bind']
  refine (bind_true ..).trans_le (avg_le_avg fun T _ => (bind_true ..).trans_le (avg_le_avg fun k _ => ?_))
  by_cases fine : End.Fine k
  swap; · rw [if_neg fine]; exact le_add_left (PMF.coe_le_one ..)
  refine le_add_right ((fixed_noted C (Sign.simulated C E call) (·.pk) _ (ending (Sign.simulated C E call) (·.pk)) k _
    ((.start, fun _ => none), .start)).trans_le ((avg_le_avg fun r _ => beaten_le C E g k r.1 r.2).trans ((avg_add ..).trans_le
      (add_le_add ((listing_le C E g k cap fine luck _).trans_eq (congrArg _ ?_)) (looping_le C E g k _)))))
  exact (fixed_paired C E k _ true _).symm

/-! ## From the game that reads the true hash to the forger -/
/-- The forger's last step, with the verifier's test. -/
def closing (o : Sign.Output) (s : Noted E) : Key.Mixed Bool := s.2.choose (Sign.read outer s.1.2) k.pk o >>= accepting k.pk
theorem spot_le (p : Prog (Sign.Call Sign.Inner (Fin 8)) InReply Sign.Output) :
    val (answering C E k (inside g) false) (spot E k (inside g)) p ((.start, fun _ => none, fun _ => none), .start) ≤
      fixed g (running (OneMore.single C E outer k) C k.pk (closing E k) p (.start, fun _ => none)) true := by
  have step (x s) : fixed g (serving (OneMore.single C E outer k) C k.pk x s) = fixed (inside g) (serving (OneMore.single C E call k) C k.pk x s) := by
    have e := Table.via_code outer C (OneMore.single C E call k) k.pk x s.1
    rw [Once.routed_single, call_via] at e
    rw [fixed_serving, fixed_serving, ← e, fixed_outer]
  let f (o : Sign.Output) (s : Board E × Points) : ℝ≥0∞ :=
    if ∃ y ∈ s.2.chosen (seen (inside g) (vis s.1.2)) k.pk o, Valid (Key.hashOf g) k.pk y then 1 else 0
  refine le_trans (val_le_rel (h' := answering C E k (inside g) false) (fin' := f)
    (fun s s' => s = s' ∧ s.1.2.2 = (fun _ => none) ∧ Solving E (s.1.1, vis s.1.2))
    (fun o s _ e => ?_) (fun x s _ F F' e i => ?_) p _ _ ⟨rfl, rfl, fun _ h => (h rfl).elim⟩) ?_
  · obtain ⟨rfl, e⟩ := e
    rw [spot]
    split_ifs with w
    swap; · exact zero_le
    obtain ⟨⟨y, c, a, b, d⟩, -⟩ := w
    exact (if_pos ⟨y, c, valid_true (inside g) e.2 k.pk a b (by simp only [vis, d, e.1, Option.or_none])⟩).ge
  · obtain ⟨rfl, e, e'⟩ := e
    rw [answering, fixed_serving, Core.avg_map, Core.avg_map]
    refine avg_le_avg fun r hr => i _ _ _ ⟨rfl, ?_⟩
    obtain ⟨-, -, ⟨a, b, -⟩ | ⟨y, m, w, l, -, -, -, -, a, c⟩⟩ := Once.answers_moves C E _ k false x s.1 r hr
    · exact ⟨b ▸ e, fun z u => a ▸ e' z (b ▸ u)⟩
    · refine ⟨(c.2 rfl).trans e, solving_put (x := y) (A := k.pk.A) (w := w) e' (length_muOf ..) (congrArg (·.mus) a)
        fun z u => or_iff_not_imp_right.2 fun n => ?_⟩
      rwa [vis, (c.1 z n).1, (c.1 z n).2] at u
  refine le_of_le_of_eq ?_ (fixed_run g _ (closing E k) p _).symm
  simp only [step]
  refine (val_proj (h := answering C E k (inside g) false) (fun s : Noted E => ((s.1.1, s.1.2, fun _ => none), s.2))
    (fun x s => ?_) f p ((.start, fun _ => none), .start)).trans_le (avg_le_avg fun r _ => ?_)
  · rw [answering, fixed_serving, fixed_serving, show fixed (inside g) _ = _ from Once.serve_single C E k (inside g) x s.1,
      PMF.map_comp, PMF.map_comp]; rfl
  have v : vis (r.2.1.2, fun _ => none) = r.2.1.2 := funext fun _ => Option.or_none
  simp only [f, v]
  split_ifs with w
  swap; · exact zero_le
  obtain ⟨y, c, a⟩ := w
  have light : weight y.2.h ≤ 55 := by
    obtain ⟨z, -, c⟩ := Option.bind_eq_some_iff.1 c
    obtain ⟨e, d, rfl⟩ := Option.map_eq_some_iff.1 c
    have := List.find?_some d
    exact (of_decide_eq_true this).2
  rw [closing, yields_choose r.2.2 k.pk (yields_read (yields_outer g) r.2.1.2) r.1, show r.2.2.chosen _ _ _ = some y from c,
    Key.fixed_accepting, decide_eq_true ⟨a, light⟩]
  exact (PMF.pure_apply_self _).ge
def forging (B : Key.Caller) : Key.Mixed Bool := sample (keys C) >>= fun k =>
  running (OneMore.single C E outer k) C k.pk (closing E k) (B k.given) (.start, fun _ => none)
theorem hosted {α β : Type} (p : Prog (Sign.Call Sign.Inner (Fin 8)) InReply α)
    (l : α × (Sign.Plain × Tries E.Block × Cover) × Points → Key.Mixed β) (K : β → Key.Mixed Bool) :
    (p.serve (noting C (OneMore.single C E outer) (·.pk)) ((k, .start, fun _ => none), .start) >>= l) >>= K =
      p.serve (serving (OneMore.single C E outer k) C k.pk) ((.start, fun _ => none), .start) >>= fun r =>
        l (r.1, (k, r.2.1), r.2.2) >>= K :=
  (LawfulMonad.bind_assoc (m := Key.Mixed) ..).trans ((congrArg (· >>= _) (serve_noting C (OneMore.single C E outer) (·.pk) k p
    ((.start, fun _ => none), .start))).trans (bind_map_left ..))
theorem nma_eq (B) : World.rom.nma65 true ((toForger C E).run B) = (lazy bothLaw (forging C E B) (fun _ => none) true).toReal := by
  have a (p : Common.P Prop) : World.rom.env.Pr p =
      (lazy (fun _ => unif Out) ((fun b : Prop => decide b) <$> p) (fun _ => none) true).toReal := by
    rw [lazy_map, Core.map_decide]
    exact congrArg (fun q : PMF Prop => (q True).toReal) ((PMF.pure_bind ..).trans (Key.random_law ..))
  refine (a _).trans (congrArg (fun p : PMF Bool => (p true).toReal) ?_)
  rw [forging, Core.lazy_sample, Key.keys_eq, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  rw [PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun s => ?_)
  rw [PMF.bind_map]
  refine (congrArg (lazy _ · _) ((_root_.map_bind (m := Common.P) ..).trans (aside_bind ..))).trans ((Common.moved ..).trans ?_)
  have same (ν ν' : (z : Bytes ⊕ Sign.Inner) → PMF (Both z)) (p p' : Key.Mixed Bool) (U : Tab Both) (e : ∀ z, ν z = ν' z)
      (e' : p = p') (u : ∀ z, U z = none) : lazy ν p U = lazy ν' p' fun _ => none := by
    rw [funext u, funext e, e']
  refine (same _ bothLaw _ (sample (Rejection.gridGaussian C.bits) >>= fun r => _) _ (fun z => ?_)
    (congrArg (Prog.draw _) (funext fun r => ?_)) fun z => ?_).trans rfl
  · cases z <;> rfl
  · exact (hosted C E ⟨Common.PK.of a (image a.2 s), image a.2 s, r⟩ _ _ _).trans (congrArg _ (funext fun _ => bind_map_left ..))
  · cases z <;> rfl
theorem paired_le (B) : (paired C E false).chance B ≤ World.rom.nma65 true ((toForger C E).run B) := by
  have : ∀ z, Countable (Both z) := by rintro (_ | z) <;> infer_instance
  rw [paired, chance_on, nma_eq, ← lazy_outer]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_mono _ fun g => ?_)
  rw [fixed_outer]
  refine (bind_true ..).trans_le (le_of_le_of_eq (avg_le_avg fun k _ => ?_) (bind_true ..).symm)
  exact (fixed_paired C E k _ false _).trans_le (spot_le C E g k _)
end End
set_option exponentiation.threshold 400 in
open Graupel.LastMessage in
theorem ends : Ending := fun fair C E B v bits cap b => by
  have u : 0 ≤ unseen := by
    have := End.most_pos; have := End.most_lt; have := Sign.phi_nonneg
    exact add_nonneg zero_le_one (div_nonneg (by positivity) (by linarith))
  have a := chains.2.2.2 _ _ _ _ (Sign.chance_nonneg ..)
    (chains.2.2.1 _ _ _ _ _ _ _ (add_le_add_left (End.paired_le C E B) _) le_rfl (End.near C E B v b))
  have c := End.plain_le C E fair bits cap B
  have d := Key.looped_le C E B v b
  have e := mul_le_mul_of_nonneg_left a u
  linarith
end Graupel.Release.Marks
