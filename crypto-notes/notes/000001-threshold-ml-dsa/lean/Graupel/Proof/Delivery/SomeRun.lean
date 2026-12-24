import Graupel.Proof.Delivery.Keeps
import Graupel.Proof.Delivery.SomeMoves
open Common.Hop Graupel.Proof.Sign.Table
/-! # Graupel: a run at a fixed table of answers is a run under a PRF that reads this table -/
noncomputable section
namespace Graupel.Luck.Some
open Classical Function Common Common.Threshold Graupel.Control Graupel.Live Graupel.Out Graupel.Luck.Keep Graupel.Proof.Hops.Tool
open Common (avg avg_pure)
open Common.Hop (play)
open Graupel.Proof.Sign.Table (via_call via_self via_sample via_each)
open Graupel.Proof.Text (via_twice serve_via serve_kept map_twice map_then bind_done lazy_of_fixed pure_then)
open scoped ENNReal
variable {E : Evaluator} (F : Primitives E) (f f' : Key → (x : PrfInput) → x.Ans) (T N : ℕ) (C : Finset Party) (t : Task)
  (I : Finset Attempt) (msg : Bytes) (a : Attempt) (G : (c : PrfCall) → c.Ans)

/-! ## The two logs -/
def sameEvent : Event (scheme (withPrf F f) T N) → Event (scheme (withPrf F f') T N)
  | .step i r x o n => .step i r x o n
  | .corrupt i => .corrupt i
/-- The second log has the events of the first, after the corruptions of C. -/
def Like (w : Log (scheme (withPrf F f) T N)) (w' : Log (scheme (withPrf F f') T N)) : Prop :=
  w'.events = w.events.map (sameEvent F f f' T N) ++ C.toList.map fun i => .corrupt i
variable {F f f' T N C} {w : Log (scheme (withPrf F f) T N)} {w' : Log (scheme (withPrf F f') T N)}
theorem Like.add (h : Like F f f' T N C w w') (i r x o n) : Like F f f' T N C (w.add (.step i r x o n)) (w'.add (.step i r x o n)) :=
  congrArg (List.cons _) h
theorem Like.step (h : Like F f f' T N C w w') (i r x o n) : .step i r x o n ∈ w'.events ↔ .step i r x o n ∈ w.events := by
  rw [h, List.mem_append, List.mem_map, List.mem_map]
  refine ⟨?_, fun m => .inl ⟨_, m, rfl⟩⟩
  rintro (⟨e, m, he⟩ | ⟨_, _, he⟩)
  · cases e <;> cases he; exact m
  · cases he
theorem Like.started (h : Like F f f' T N C w w') (i r c) : w'.Started i r c ↔ w.Started i r c :=
  exists_congr fun _ => exists_congr fun _ => h.step ..
theorem Like.honest (h : Like F f f' T N C w w') {i : Party} (no : ¬ w.Corrupt i) (hi : i ∉ C) : ¬ w'.Corrupt i := by
  rw [Log.Corrupt, h, List.mem_append, List.mem_map, List.mem_map]
  rintro (⟨e, m, he⟩ | ⟨j, m, he⟩)
  · cases e <;> cases he; exact no m
  · cases he; exact hi (Finset.mem_toList.1 m)
theorem Like.blocks (h : Like F f f' T N C w w') : Graupel.blocks (withPrf F f') T N w' = Graupel.blocks (withPrf F f) T N w := by
  rw [Graupel.blocks, Graupel.blocks, h, List.map_append, List.sum_append, List.map_map, List.map_map,
    List.sum_eq_zero (l := C.toList.map _) fun x m => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 m; rfl, add_zero]
  refine congrArg _ (List.map_congr_left fun e _ => ?_)
  rcases e with ⟨_, _, (_ | _ | _ | _ | _ | _) | _, _, _⟩ | _ <;> rfl
theorem Like.attempts (h : Like F f f' T N C w w') : Graupel.attempts (withPrf F f') T N w' = Graupel.attempts (withPrf F f) T N w := by
  simp only [Graupel.attempts, h.started]
theorem allowed_iff {s : Conf (withPrf F f) T N} {u : Conf (withPrf F f') T N} (h : Like F f f' T N C s.log u.log) {i : Party}
    (no : ¬ s.log.Corrupt i) (hi : i ∉ C) (n x) : Allowed (withPrf F f') T N u i n x ↔ Allowed (withPrf F f) T N s i n x := by
  have b := (h.add i n x Output.refused []).blocks
  have c := (h.add i n x Output.refused []).attempts
  refine and_congr (iff_of_true (h.honest no hi) no) (and_congr ?_ (by simp only [h.started]))
  show _ ≤ _ ∧ _ ≤ _ ↔ _ ≤ _ ∧ _ ≤ _
  rw [b, c]

/-! ## The two runs -/
variable (F f f' T N C)
/-- A PRF that ignores its key and reads the table at the pair that the input names. -/
def named : Key → (x : PrfInput) → x.Ans := fun _ x => G (pairOf x, x)
def renamed : (c : PrfCall) → c.Ans := fun c => G (pairOf c.2, c.2)
def routedAt (p : Secrets) (x : Call E) (u : Unit) : Prog Oracle Oracle.Ans (x.Ans × Unit) :=
  (·, u) <$> Out.route F C call (fun c => pure (G c)) p x
theorem host_at (x : Move (scheme F T N)) (s : (Conf F T N × Unit) × Keys) : (hostD F T N C t a x s).via (settle G) =
    (fun y => (y.1, y.2, s.2)) <$> hosting F T N call (routedAt F C G) x s.1 := by
  simp only [hostD, toPrf]
  rw [Hop.via_map, hosting_via]
  congr 2
  all_goals first
    | (funext z; exact Proof.Sign.Table.via_call _ _)
    | (funext p x u; cases x <;> simp only [routedAt, Out.route, Hop.via_map, Hop.via_pure, Proof.Sign.Table.via_call, keyed_via, settle])
theorem route_eq (p : Secrets) (x : Call E) (h : Named p.id x) :
    Out.route (withPrf F f) ∅ (call (R := Oracle.Ans)) (fun c => pure (G c)) p x =
      Out.route (withPrf F (named G)) C call (fun c => pure (renamed G c)) p x := by
  rcases x with _ | _ | ⟨j, y⟩ <;> try rfl
  simp only [Out.route, keyed, Finset.notMem_empty, if_false]
  refine (congrArg (fun c => (pure (G (c, y)) : Prog Oracle Oracle.Ans y.Ans)) h.symm).trans ?_
  split_ifs <;> rfl
def Rel (s : (Conf (withPrf F f) T N × Unit) × Keys) (u : (Conf (withPrf F (named G)) T N × Unit) × Keys) : Prop :=
  s.2 = u.2 ∧ s.1.1.state = u.1.1.state ∧ (∀ i, ¬ s.1.1.log.Corrupt i) ∧ Like F f (named G) T N C s.1.1.log u.1.1.log
theorem serve_call {Q Z σ : Type} {R : Q → Type} {V : Z → Type} (h : (x : Q) → σ → Prog Z V (R x × σ)) (x s) :
    (call x : Prog Q R _).serve h s = h x s := bind_done _
theorem step_at (g) (x : Move (scheme F T N)) (s u) (φ φ' : _ → ℝ≥0∞) (h : Rel F f T N C G s u)
    (le : ∀ r s' u', Rel F f T N C G s' u' → φ (r, s') ≤ φ' (r, u')) :
    avg (fixed g ((carry F f T N C x).serve (fun x s => (hostD (withPrf F f) T N ∅ t a x s).via (settle G)) s)) φ ≤
      avg (fixed g ((carry F (named G) T N C x).serve
        (fun x s => (hostD (withPrf F (named G)) T N C t a x s).via (settle (renamed G))) u)) φ' := by
  have same {r} : avg (.pure (r, s)) φ ≤ avg (.pure (r, u)) φ' := by rw [avg_pure, avg_pure]; exact le _ _ _ h
  rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
  · exact same
  · by_cases hi : i ∈ C
    · erw [show carry F f T N C (.step i n x) = pure none from if_pos hi,
        show carry F (named G) T N C (.step i n x) = pure none from if_pos hi]
      exact same
    erw [show carry F f T N C (.step i n x) = call (Move.step (S := scheme (withPrf F f) T N) i n x) from if_neg hi,
      show carry F (named G) T N C (.step i n x) = call (Move.step (S := scheme (withPrf F (named G)) T N) i n x) from if_neg hi,
      serve_call, serve_call, host_at, host_at]
    obtain ⟨⟨s, _⟩, κ⟩ := s; obtain ⟨⟨u, _⟩, κ'⟩ := u
    obtain ⟨keys, states, clean, like⟩ := id h
    have ok := allowed_iff like (clean i) hi n x
    erw [hosting_step, hosting_step]
    by_cases al : Allowed (withPrf F f) T N s i n x
    swap; rw [if_neg al, if_neg (mt ok.1 al)]; exact same
    rw [if_pos al, if_pos (ok.2 al), ← show s.state = u.state from states]
    erw [serve_kept (r := Out.route (withPrf F f) ∅ call _ (s.state i : State E).secrets) fun _ => rfl,
      serve_kept (r := Out.route (withPrf F (named G)) C call _ (s.state i : State E).secrets) fun _ => rfl,
      (named_moved (s.state i) n x).via_eq (route_eq F f C G _)]
    simp only [map_twice]
    erw [fixed_map, fixed_map, avg_map, avg_map, fixed_map, fixed_map, avg_map, avg_map]
    refine avg_le_avg fun y _ => le _ ((Out.after (withPrf F f) T N s i n x y, _), κ)
      ((Out.after (withPrf F (named G)) T N u i n x y, _), κ') ⟨keys, congrArg (fun st : Party → State E => update st i y.2) states, fun j m => ?_, like.add ..⟩
    rcases List.mem_cons.1 m with m | m
    · cases m
    · exact clean j m
  · exact same
  · exact x.elim
set_option maxRecDepth 20000 in
theorem lucky_eq (got) (κ r) (st : Party → State E) (w w') :
    lucky (withCoins (withPrf F f) got) T N κ t r ⟨w, st, ()⟩ a = lucky (withCoins (withPrf F f') got) T N κ t r ⟨w', st, ()⟩ a := by
  unfold lucky
  rcases r.picks a with _ | ⟨w, k, ct, c⟩ <;> rcases r.values a with _ | v'
  iterate 3 rfl
  dsimp only
  refine congrArg _ (funext fun B => congrArg pure (propext (exists₃_congr fun kept α view =>
    and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ ?_)))))
  · simp only [Scene.Quiet, Scene.coins, withCoins]
  · simp only [Scene.Fits, Scene.narrow, Scene.coins, withCoins]
theorem last_at (r : Record) (s u) (h : Rel F f T N C G s u) : (lastD (withPrf F f) T N ∅ t a r s).via (settle G) =
    (lastD (withPrf F (named G)) T N C t a r u).via (settle (renamed G)) := by
  obtain ⟨⟨⟨w, st, _⟩, _⟩, κ⟩ := s; obtain ⟨⟨⟨w', st', _⟩, _⟩, κ'⟩ := u
  obtain ⟨rfl, rfl, -, -⟩ : κ = κ' ∧ st = st' ∧ _ := h
  show (probe (withPrf F f) T N κ t r ⟨w, st, ()⟩ a).via _ = (probe (withPrf F (named G)) T N κ t r ⟨w', st, ()⟩ a).via _
  unfold probe
  rcases r.picks a with _ | ⟨w, k, ct, c⟩
  · rfl
  · simp only [Hop.via_bind, Hop.via_map, Proof.Sign.Table.via_each, via_twice]
    refine congr (congrArg _ (congrArg _ (funext fun j => ?_))) (funext fun got => congrArg _ ?_)
    · rcases (st j : State E).run 1 with _ | _ | _ | _ | _ | ⟨_, _, view, live⟩ <;> try rfl
      dsimp only
      rcases live a with _ | ⟨kept, _⟩ <;> rfl
    · exact (congrArg (Prog.via _) (lucky_eq F f (named G) T N t a _ κ r st _ _)).trans rfl
theorem first_at (g) (φ φ' : _ → ℝ≥0∞) (le : ∀ i s u, Rel F f T N C G s u → φ (i, s) ≤ φ' (i, u)) :
    avg (fixed g ((fun y => (y.1.1, y.2)) <$> (firstD (withPrf F f) T N ∅ t a).via (settle G))) φ ≤
      avg (fixed g ((fun y => (y.1.1, y.2)) <$> (firstD (withPrf F (named G)) T N C t a).via (settle (renamed G)))) φ' := by
  have key (G : (c : PrfCall) → c.Ans) :
      (keyGen.via fun (z : Oracle) => (call (Sum.inr z) : Prog Calls Calls.Ans (Oracle.Ans z))).via (settle G) = keyGen :=
    (via_twice ..).trans (Proof.Sign.Table.via_self keyGen)
  simp only [firstD, toPrf, Hop.via_bind, Proof.Sign.Table.via_sample, Hop.via_pure, key, fixed_map, avg_map, fixed_bind, Proof.Text.fixed_sample,
    fixed_pure, Hyb.avg_bind', avg_pure, comp_def]
  refine avg_le_avg fun κ _ => avg_le_avg fun co _ => avg_le_avg fun K _ => le _ _ _ ⟨rfl, rfl, fun i m => ?_, ?_⟩
  · simp [Log.Corrupt] at m
  · simp [Like]
theorem play_carry {σ : Type} (honest : ∀ j ∈ t.signers, j ∉ C) (first : Prog Oracle Oracle.Ans (Given E × σ)) (host last) :
    play (β := Bool) first host last (coordinator (withPrf F f) T N t I msg) = play ((fun y => (y.1.1, y.2)) <$> first)
      (fun x s => (carry F f T N C x).serve host s) last fun tb : Table => firstRounds F T N tb.pk t I msg := by
  rw [play, play, map_then]
  refine congrArg _ (funext fun y => ?_)
  rw [coordinator, ← firstRounds_carry F f T N C honest, Proof.Text.serve_via]
/-- Some PRF that ignores its key gives at least the luck of random functions. -/
theorem some_prf (honest : ∀ j ∈ t.signers, j ∉ C) : ∃ f, rfLuck F T N ∅ t I msg a ≤ luck (withPrf F f) T N C t I msg := by
  obtain ⟨G, best⟩ := best_table ((toPrf F T N ∅ t a).run (coordinator F T N t I msg) ())
  refine ⟨named G, le_trans ?_ (keeps_at (withPrf F (named G)) T N C t I msg a honest)⟩
  rw [rfLuck, prf_true, prf, chance_on, play, pure_then, serve_kept (r := call) fun _ => rfl, Proof.Sign.Table.via_self, map_then, bind_pure]
  refine ENNReal.toReal_mono ?_ (best.trans ?_)
  · exact ne_top_of_le_ne_top ENNReal.one_ne_top ((avg_le_avg fun _ _ => PMF.coe_le_one ..).trans_eq (avg_const ..))
  refine le_trans ?_ (avg_const (unif (Party × Party → Key))
    (fixed (renamed G) ((toPrf (withPrf F (named G)) T N C t a).run (coordinator (withPrf F (named G)) T N t I msg) ()) true)).ge
  rw [run_eq, run_eq, fixed_side, fixed_side]
  refine lazy_of_fixed _ fun g => ?_
  rw [via_play, via_play]
  refine le_of_eq_of_le (congrArg (fixed g · true) (play_carry F F.prf T N C t I msg honest ..)) ?_
  rw [play_carry F (named G) T N C t I msg honest]
  exact play_le g (Rel F F.prf T N C G) (first_at F F.prf T N C t a G g) (step_at F F.prf T N C t a G g)
    (fun r s u h => (congrArg (fixed g · true) (last_at F F.prf T N C t a G r s u h)).le) _
end Graupel.Luck.Some
