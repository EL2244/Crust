import Graupel.Proof.Gauss.Core.Key
import Graupel.Proof.LastMessage.EndRoute
import Graupel.Proof.SignSetStep
open Common.Hop Graupel.Proof Graupel.Proof.Hops Graupel.Proof.Sign Graupel.Proof.Sign.SetAt
/-! # Graupel: the two games are the two worlds of the box that draws points and sets them anew -/
noncomputable section
namespace Graupel.LastMessage.End
open Classical Function Common Graupel.Proof.Hops.Tool Graupel.Proof.Sign
open Graupel.Proof.Games
open Common (Layer Gains)
open Graupel.Proof.Figures (coin)
open Graupel.Proof.Hops.Core.Anew (fixed_sample)
open Graupel.Lock (with_bind with_map with_pure with_sample)
open Graupel.Proof.Sign.SetAt hiding boxed kept after left listed room serve_eq proj calls_opens serve_spends worth
attribute [local irreducible] Signer.least offsetPoint firstGood
variable {α δ : Type} (C : Caps) (E : Engine)

/-! ## The layer -/
def raised (w : Vec 6 Fq) : Pair := (0, fun i => ((w i).val : ℤ))
theorem modq_raised (w : Vec 6 Fq) : modq (raised w).2 = w := funext fun i => by simp [modq, raised]
def listed (x : Open) (A : Mat) (mu : Bytes) : PMF (List Bytes × Pair) :=
  (unif (Vec 6 Fq)).map fun w => (listOf x A mu w, raised w)
def counted : Prog SetAt.Below Below.Ans Pair := SetAt.drawn ((PMF.pure 0).map ([], ·))
def boxing (k : Sign.Plain) : Code Below.Ans Inner.Ans E.Block (Fin 8) Unit Cover where
  ora := reading asking
  hash := Sign.read asking
  more := fresh C E
  split _ _ := counted >>= fun _ => sample (unif _)
  opens x mu b set := sample (coin most) >>= fun d =>
    if d then counted >>= fun _ => (writing C E asking k).opens x mu b set
    else SetAt.drawn (listed x k.pk.A mu) >>= fun y => unwritten E asking k x mu set (modq y.2)
  closes := unlocked C asking true
def toBox : Layer Given InReply Output Unit (Redraw.Call.Reply (X := Bytes) (S := Pair) Out) Bool where
  σ := Sign.Plain × Tries E.Block × Cover
  Z := Sign.Inner
  V := Inner.Ans
  ν := Inner.dist
  first _ := (fun k => (k.given, k, .start, fun _ => none)) <$> sample (Key.keys C)
  host := hosting C (boxing C E) (·.pk)
  last o s := (· && decide (Good s.1.pk.A)) <$> tested (Sign.read asking s.2.2) s.1.pk s.2.1.mus (s.2.2 · = none) o

/-! ## Steps -/
variable (g : Table) (new : Bool)
theorem down_via (t) (p : Prog Sign.Inner Inner.Ans α) :
    SetAt.down C g new t (p.via asking) = (fixed (look (merged g) t.2) p).map (·, t) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, t) a).symm
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z k ih => exact (yields_ask C g new t z _).trans (ih _)
theorem room (x A mu y) : ((listed x A mu).map fun z => y ∈ z.1) True ≤ .ofReal eCell := by
  refine le_trans (le_of_eq ?_) ((cells_unif x A mu y).trans (ENNReal.ofReal_le_ofReal
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num)))))
  rw [listed, PMF.map_comp, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply, chance]
  refine congrArg _ (Set.ext fun w => ?_)
  simp only [listOf, Set.mem_preimage, comp, Set.mem_singleton_iff, eq_iff_iff, iff_true, List.mem_map, List.mem_finRange,
    true_and, Set.mem_ofPred_eq]
theorem down_listed' (x A mu) {n : ℕ} (h : n < C.tries) (T : Cover) :
    SetAt.down C g new (n, T) (SetAt.drawn (listed x A mu)) = (unif (Vec 6 Fq)).bind fun w => values.map fun o =>
      (raised w, n + 1, if new then T.put (x.cells A mu w) o else T) := by
  rw [down_drawn C g new (room x A mu) h, listed, PMF.bind_map]
  exact congrArg _ (funext fun w => unif_put T _ fun T' => (raised w, n + 1, if new then T' else T))
theorem down_counted {n : ℕ} (h : n < C.tries) (T : Cover) (p : Prog SetAt.Below Below.Ans α) :
    SetAt.down C g new (n, T) (counted >>= fun _ => p) = SetAt.down C g new (n + 1, T) p :=
  (with_bind ..).trans ((congrArg (PMF.bind · _) ((down_split C g new _ h T).trans (PMF.pure_map ..))).trans (PMF.pure_bind ..))
theorem yields_read' (n) (s : Covers) (y) :
    Yields (SetAt.down (α := δ) C g new (n, s.2)) (Sign.read asking s.1 y) (seen (merged g) (vis s) y) := by
  rw [seen_vis]; unfold Sign.read; cases s.1 y
  exacts [yields_hash C g new _ y, .pure _]
variable {k : Sign.Plain}
theorem down_yes (x mu b) (s : Covers) {n : ℕ} (h : n < C.tries) :
    SetAt.down C g new (n, s.2) (counted >>= fun _ => (writing C E asking k).opens x mu b s.1) =
      (fixed (look (merged g) s.2) ((writing C E call k).opens x mu b s.1)).map (·, n + 1, s.2) := by
  have w := via_writing C E call asking k x mu b s.1
  rw [call_via] at w
  rw [down_counted C g new h, ← w, down_via]
theorem down_no (x mu) (s : Covers) {n : ℕ} (h : n < C.tries) :
    SetAt.down C g new (n, s.2) (SetAt.drawn (listed x k.pk.A mu) >>= fun y => unwritten E asking k x mu s.1 (modq y.2)) =
      (unif (Vec 6 Fq)).bind fun w => values.bind fun o => let T := if new then s.2.put (x.cells k.pk.A mu w) o else s.2
        (fixed (look (merged g) T) (unwritten E call k x mu s.1 w)).map (·, n + 1, T) := by
  have u (w) := via_unwritten E call asking k x mu s.1 w
  rw [call_via] at u
  refine (with_bind ..).trans ?_
  rw [show lawWith (SetAt.low C g new) (SetAt.drawn (listed x k.pk.A mu)) (n, s.2) = _ from down_listed' C g new x _ mu h s.2, PMF.bind_bind]
  refine congrArg _ (funext fun w => (PMF.bind_map ..).trans (congrArg _ (funext fun o => ?_)))
  simp only [comp, modq_raised, ← u]
  exact down_via ..
theorem down_opens (x mu b) (s : Covers) (n : ℕ) : SetAt.down C g new (n, s.2) ((boxing C E k).opens x mu b s.1) =
    (coin most).bind fun d => SetAt.down C g new (n, s.2) (if d then counted >>= fun _ => (writing C E asking k).opens x mu b s.1
      else SetAt.drawn (listed x k.pk.A mu) >>= fun y => unwritten E asking k x mu s.1 (modq y.2)) := rfl
theorem fixed_spared (G : (z : Sign.Inner) → z.Ans) (x mu b) (s : Covers) : fixed G ((twin C E false k).opens x mu b s) =
    ((coin most).bind fun d => if d then fixed (look G s.2) ((writing C E call k).opens x mu b s.1) else
      (unif (Vec 6 Fq)).bind fun w => fixed (look G s.2) (unwritten E call k x mu s.1 w)).map fun r => (r.1, r.2.1, r.2.2, s.2) := by
  have e : ((sparing C E call k).opens x mu b s.1).via (reading call s.2) = (sparing C E (reading call s.2) k).opens x mu b s.1 := by
    have := congrArg (fun c => c.opens x mu b s.1) (routed_sparing C E call (reading call s.2) k)
    rwa [call_via] at this
  have e' : (twin C E false k).opens x mu b s =
    (fun r => (r.1, r.2.1, r.2.2, s.2)) <$> (sparing C E (reading call s.2) k).opens x mu b s.1 := rfl
  refine (congrArg (fixed G) e').trans ((fixed_map ..).trans (congrArg (PMF.map _) ((congrArg (fixed G) e).symm.trans
    ((fixed_through _ (fixed_reading G s.2) _).trans ((congrArg (fixed _) (sparing_opens C E call k x mu b s.1)).trans ?_)))))
  refine (Core.fixed_sample ..).trans (congrArg (PMF.bind _) (funext fun d => ?_))
  cases d
  · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]; exact Core.fixed_sample ..
  · rw [if_pos rfl, if_pos rfl]
theorem opens_eq (good : Sign.Apart k.pk.A) (x mu b) (s : Covers) {n : ℕ} (h : n < C.tries) :
    SetAt.down C g new (n, s.2) ((boxing C E k).opens x mu b s.1) = (fixed (merged g) ((twin C E new k).opens x mu b s)).map
      fun r => ((r.1, r.2.1, r.2.2.1), n + 1, r.2.2.2) := by
  rw [down_opens]
  cases new
  · rw [fixed_spared, PMF.map_comp, PMF.map_bind]
    refine congrArg _ (funext fun d => ?_)
    cases d
    · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, down_no C E g _ x mu s h, PMF.map_bind]
      refine congrArg _ (funext fun w => ?_)
      simp only [Bool.false_eq_true, if_false, PMF.bind_const]; rfl
    · rw [if_pos rfl, if_pos rfl, down_yes C E g _ x mu b s h]; rfl
  · rw [fixed_twin, PMF.map_bind]
    refine congrArg _ (funext fun d => ?_)
    cases d
    · rw [if_neg Bool.false_ne_true, down_no C E g _ x mu s h, PMF.bind_comm, opening, PMF.map_bind]
      refine congrArg _ (funext fun o => ?_)
      rw [after_rejecting, PMF.map_comp, PMF.map_bind]
      refine congrArg _ (funext fun w => ?_)
      have e : (fun j => look (merged g) (s.2.put (x.cells k.pk.A mu w) o) (.inl (.h (x.cells k.pk.A mu w j)))) = o :=
        seen_put _ s.2 x mu w o good
      have e' : ballsOf (seen (look (merged g) (s.2.put (x.cells k.pk.A mu w) o)) s.1) o = ballsOf (seen (merged g) (vis s)) o :=
        funext fun j => by
          have := congrFun (balls_put (A := k.pk.A) (merged g) s.2 x mu w o o) j
          unfold ballsOf at this ⊢
          rw [seen_vis, seen]
          cases s.1 (take 48 (o j)); exacts [this, rfl]
      simp only [if_true, fixed_unwritten, e, e', PMF.map_comp]; rfl
    · rw [if_pos rfl, down_yes C E g _ x mu b s h, fixed_writing, seen_look, opening, PMF.map_bind, PMF.map_bind]
      exact congrArg _ (funext fun o => by rw [PMF.map_comp, PMF.map_comp]; rfl)
theorem serve_eq (good : Sign.Apart k.pk.A) (x) (t : Tries E.Block) (s : Covers) :
    SetAt.down C g new (t.used.length, s.2) ((boxing C E k).serve C k.pk x (t, s.1)) =
      (fixed (merged g) ((twin C E new k).serve C k.pk x (t, s))).map
        fun r => ((r.1, r.2.1, r.2.2.1), r.2.1.used.length, r.2.2.2) := by
  rcases x with z | nb | x | x
  · rw [serve_ora, serve_ora]
    rcases z with (y | _) | _
    · rw [show (twin C E new k).ora s (.inl (.h y)) = Sign.read call (vis s) y from rfl, ((yields_vis _ _ y).map _).fixed, PMF.pure_map]
      exact down_of C g new ((yields_read' C g new _ s y).map _)
    all_goals
      refine (down_of C g new ((yields_ask C g new _ _).map _)).trans (Eq.symm ?_)
      exact (congrArg _ ((Yields.call _ _).map _).fixed).trans (PMF.pure_map ..)
  · rw [serve_more, serve_more]
    show SetAt.down C g new _ (_ <$> fresh C E nb _ s.1) = (fixed _ (_ <$> fresh C E nb _ s)).map _
    unfold fresh; split_ifs
    · simp only [with_map, with_sample, fixed_map, fixed_sample, PMF.map_comp]; rfl
    · simp only [fixed_map, fixed_pure, PMF.pure_map]; rfl
  · by_cases h : ∃ b, Ready C x t b
    swap; · rw [serve_refused _ C _ _ (not_exists.1 h), serve_refused _ C _ _ (not_exists.1 h), fixed_pure, PMF.pure_map]; rfl
    obtain ⟨b, h⟩ := h
    cases e : x.m with
    | none =>
      rw [serve_split _ C _ _ h e, serve_split _ C _ _ h e]
      refine (with_map ..).trans ((congrArg _ (down_counted C g new h.2.2.2 s.2 _)).trans ?_)
      simp only [twin, with_sample, fixed_map, fixed_sample, PMF.map_comp]; rfl
    | some m =>
      rw [serve_opens _ C _ _ h e, serve_opens _ C _ _ h e, yields_digest (hash := (twin C E new k).hash s) (yields_vis _ _),
        fixed_bind]
      refine (yields_digest (yields_read' C g new _ s) _ _ _).trans ((with_bind ..).trans ?_)
      rw [show lawWith (SetAt.low C g new) _ (t.used.length, s.2) = _ from opens_eq C E g new good x _ b s h.2.2.2, PMF.bind_map,
        PMF.map_bind]
      exact congrArg _ (funext fun r => by rw [fixed_pure, PMF.pure_map]; rfl)
  · by_cases h : ∃ n a z, t.stage x.τ = .ready n a z
    swap
    · have h' (n a z) : t.stage x.τ ≠ .ready n a z := fun e => h ⟨n, a, z, e⟩
      rw [serve_locked _ C _ _ h', serve_locked _ C _ _ h', fixed_pure, PMF.pure_map]; rfl
    obtain ⟨n, a, z, h⟩ := h
    rw [serve_lock _ C _ _ h, serve_lock _ C _ _ h]
    have e : (boxing C E k).closes x (n, a, z) = (unlocked C call true x (n, a, z)).via asking :=
      ((via_unlocked C call asking x _).trans (congrArg (unlocked C · true x _) (call_via _))).symm
    have e' : fixed (look (merged g) s.2) (unlocked C call true x (n, a, z)) = fixed (merged g) (unlocked C call true x (n, a, z)) := by
      unfold unlocked
      refine congrArg (PMF.bind _) (funext fun sd => congrArg (PMF.bind _) (funext fun y => ?_))
      split_ifs <;> rfl
    refine (with_map ..).trans ?_
    rw [e, show lawWith (SetAt.low C g new) _ (t.used.length, s.2) = _ from down_via C g new _ _, e', fixed_map, PMF.map_comp, PMF.map_comp]
    rfl
def proj (s : Sign.Plain × Tries E.Block × Covers) : (Sign.Plain × Tries E.Block × Cover) × ℕ × Cover :=
  ((s.1, s.2.1, s.2.2.1), s.2.1.used.length, s.2.2.2)
theorem chance_eq (T : Tools) (B) : (Redraw.game Out new C.tries eCell).chance ((toBox C E).run B) =
    (paired C E new).chance B := by
  rw [Core.Anew.game_eq, comp_on, paired, ← on_via (ν := Inner.dist) (ν' := laws Inner.dist fun _ : Bytes => unif Out)
    (fun z => back z <$> call (place z)) fun p => T.tables.1 _ _ _ _ SetAt.Both.Ans _ _ place back p place_injective back_law]
  have host (g : Table) (x s) : fixed g (Law.nest (toBox C E).host (Hop.under Inner.Ans (SetAt.box C new)) x s) =
      (SetAt.down C g new s.2 ((boxing C E s.1.1).serve C s.1.1.pk x s.1.2)).map fun r => (r.1.1, (s.1.1, r.1.2), r.2) :=
    (fixed_map ..).trans ((congrArg _ ((fixed_under ..).trans (with_map ..))).trans (PMF.map_comp ..))
  have host' (g : Table) (x s) : fixed g ((hosting C (twin C E new) (·.pk) x s).via fun z => back z <$> call (place z)) =
      (fixed (merged g) ((twin C E new s.1).serve C s.1.pk x s.2)).map fun r => (r.1, s.1, r.2) :=
    (fixed_route ..).trans (fixed_map ..)
  have last (g : Table) (o) (s : (toBox C E).σ × ℕ × Cover) :
      fixed g (((toBox C E).last o s.1).serve (Hop.under Inner.Ans (SetAt.box C new)) s.2 >>= fun r => second (pure r.1)) =
        (SetAt.down C g new s.2 (tested (Sign.read asking s.1.2.2) s.1.1.pk s.1.2.1.mus (s.1.2.2 · = none) o)).map
          fun r => r.1 && decide (Good s.1.1.pk.A) :=
    (fixed_bind ..).trans ((congrArg (PMF.bind · _) ((fixed_under ..).trans (with_map ..))).trans (PMF.bind_map ..))
  refine on_live (Z := SetAt.Both) (V := SetAt.Both.Ans) _ (proj E) (fun s => Good s.1.1.pk.A) (fun g => ?_) (fun g x t good => ?_)
    (fun g o t => ?_) (fun g x s bad r hr => ?_) (fun g x t bad r hr => ?_) (fun g o s bad => ?_) B
  · rw [fixed_route, fixed_map, fixed_sample, PMF.map_comp]; rfl
  · refine (host g x _).trans ((congrArg _ (serve_eq C E g new good.2 x t.2.1 t.2.2)).trans ?_)
    rw [host', PMF.map_comp, PMF.map_comp]; rfl
  · refine (last g o _).trans ((congrArg _ (down_of C g new (yields_tested (yields_read' C g new _ t.2.2) _ _ _ _))).trans ?_)
    rw [fixed_route, spared, ((yields_tested (yields_vis _ _) _ _ _ _).map _).fixed, PMF.pure_map]; rfl
  · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (host g x s ▸ hr :); exact bad
  · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (host' g x t ▸ hr :); exact bad
  · refine (congrArg (· true) (last g o s)).trans ((map_true ..).trans ?_)
    simp only [bad, decide_false, Bool.and_false, indB, Bool.false_eq_true, if_false, avg_const]

/-! ## Counts -/
theorem calls_read (set y) : Law.Calls asks (Sign.read asking set y) 1 := by
  unfold Sign.read; cases set y; exacts [calls_one _, trivial]
theorem calls_balls (set o) : Law.Calls asks (balls (Sign.read asking set) o) 16 :=
  calls_each (n := 1) fun _ => Law.calls_map.2 (calls_read ..)
theorem calls_opens (x mu b s) : Law.Calls asks ((boxing C E k).opens x mu b s) 32 := by
  rintro (_ | _) _
  · show Law.Calls asks (SetAt.drawn (listed x k.pk.A mu) >>= fun y => unwritten E asking k x mu s (modq y.2)) 32
    refine calls_add (n := 0) (m := 32) (calls_drawn _) fun _ => calls_add (n := 16 * 1) (m := 16)
      (calls_each fun _ => calls_hash _) fun o => calls_add (n := 16) (m := 0) (calls_balls ..) fun c =>
        calls_add (n := 0) (m := 0) ?_ fun _ => trivial
    cases firstGood c
    exacts [trivial, fun _ _ => trivial]
  · show Law.Calls asks (counted >>= fun _ => (writing C E asking k).opens x mu b s) 32
    refine calls_le (n := 0) (m := 16) (calls_drawn _) (fun _ o _ => calls_add (p := balls _ o) (n := 16) (m := 0) (calls_balls ..) fun c =>
      calls_add (n := 0) (m := 0) ?_ fun _ => trivial) (by omega)
    cases firstGood c
    exacts [fun _ _ => trivial, fun _ _ _ _ => trivial]
theorem calls_tested (set pk mus P o) : Law.Calls asks (tested (Sign.read asking set) pk mus P o) 5 := by
  cases o
  · trivial
  · exact calls_add (n := 3) (m := 2) (calls_add (n := 2) (m := 1) (calls_digest (calls_read set) ..) fun _ =>
      calls_add (m := 0) (calls_read ..) fun _ => trivial) fun _ => calls_add (n := 1) (m := 1) (calls_read ..) fun _ =>
        Law.calls_map.2 (calls_read ..)
theorem serve_spends (x) (s : Tries E.Block × Cover) (n : ℕ) (hx : ¬ x.isOra) (h : SetAt.left C E s.1 ≤ n) :
    Law.Spends asks ((boxing C E k).serve C k.pk x s) n fun r m => SetAt.left C E r.2.1 ≤ m := by
  obtain ⟨t, s⟩ := s
  have calm {β ρ : Type} {p : Prog SetAt.Below Below.Ans β} (c : Law.Calls asks p 0) {f : β → ρ × Tries E.Block × Cover}
      (e : ∀ b, SetAt.left C E (f b).2.1 ≤ SetAt.left C E t) : Law.Spends asks (f <$> p) n fun r m => SetAt.left C E r.2.1 ≤ m :=
    Law.spends_map.2 (Law.spends_of_calls c (Nat.zero_le _) fun b _ l => (e b).trans (h.trans l))
  rcases x with z | nb | x | x
  · exact (hx rfl).elim
  · rw [serve_more]
    refine calm ?_ fun b => by cases b <;> exact le_rfl
    show Law.Calls asks (fresh C E nb _ s) 0
    unfold fresh; split_ifs; exacts [fun _ _ => trivial, trivial]
  · by_cases r : ∃ b, Ready C x t b
    swap; · rw [serve_refused _ C _ _ (not_exists.1 r)]; exact h
    obtain ⟨b, r⟩ := r
    have room := r.2.2.2
    cases e : x.m with
    | none =>
      rw [serve_split _ C _ _ r e]
      refine calm (calls_add (n := 0) (m := 0) (calls_drawn _) fun _ => calls_sample _) fun _ => ?_
      simp only [SetAt.left, Tries.shut, List.length_cons]; omega
    | some m =>
      rw [serve_opens _ C _ _ r e]
      dsimp only at h
      refine Law.spends_bind.2 (Law.spends_of_calls (calls_digest (calls_read s) ..) (by unfold SetAt.left at h; omega) fun mu j l => ?_)
      refine Law.spends_bind.2 (Law.spends_of_calls (calls_opens C E x mu b s) (by unfold SetAt.left at h; omega) fun y i l' => ?_)
      show SetAt.left C E (t.opened x mu y.2.1) ≤ i
      simp only [SetAt.left, Tries.opened, List.length_cons] at h ⊢; omega
  · by_cases r : ∃ n a z, t.stage x.τ = .ready n a z
    swap; · rw [serve_locked _ C _ _ fun n a z e => r ⟨n, a, z, e⟩]; exact h
    obtain ⟨_, _, _, r⟩ := r
    rw [serve_lock _ C _ _ r]
    refine calm ?_ fun _ => le_rfl
    exact fun _ _ _ _ => Law.calls_map.2 (calls_ite (calls_sample _) (Law.calls_map.2 (calls_call _ le_rfl)))
theorem profile : (toBox C E).Profile Call.isOra isAsk (max · 1) := fun x s hx => by
  rcases x with z | _ | _ <;> try cases hx
  refine ⟨reading asking s.2.2 z, by simp only [toBox, hosting, serve_ora, Functor.map_map]; rfl, fun _ => ?_⟩
  rcases z with (y | _) | z
  · show Weigh _ _ (Sign.read asking s.2.2 y) _
    unfold Sign.read; cases s.2.2 y; exacts [weigh_below rfl (le_max_left ..), trivial]
  all_goals exact weigh_side _ (le_max_right ..)
theorem owned (B) : (toBox C E).Own Call.isOra asks B (own C) := by
  refine own_of (toBox C E) _ _ (fun s => SetAt.left C E s.2.1) _ (fun _ k _ => ?_)
    (fun x s n hx h => Law.spends_map.2 (serve_spends C E x s.2 n hx h))
    (fun o s => Law.calls_map.2 (Law.calls_mono (calls_tested ..) (by unfold SetAt.left; omega))) B
  show (C.tries - 0) * 35 + 6 ≤ own C - 0
  unfold Sign.own; omega
/-- Reading the true hash in place of fresh values costs one redraw. -/
theorem near (B) (v : Gains) (bounds : v.Bounds Call.isOra B) :
    Near ((paired C E true).chance B) ((paired C E false).chance B)
      (v.freshX 1 (own C) C.tries eCell) (v.freshE 1 (own C) C.tries eCell) := by
  have T := tools
  have pass := (T.passes _ _ _ _ _ _ _ _ (toBox C E) Call.isOra isAsk _ (profile C E)).1
    ⟨((Key.keys C).support_nonempty.some, .start, fun _ => none)⟩ B v (own C) (owned C E B) bounds
  have := T.redraws Bytes Pair Out ((toBox C E).run B) (v.under (max · 1) (own C)) C.tries eCell true
    (by unfold eCell; positivity) (by convert pass using 2 with x; cases x <;> rfl)
  rw [chance_eq C E true T, chance_eq C E (!true) T] at this
  simp only [Gains.under, max_self, one_mul, zero_add] at this; exact this
end Graupel.LastMessage.End
