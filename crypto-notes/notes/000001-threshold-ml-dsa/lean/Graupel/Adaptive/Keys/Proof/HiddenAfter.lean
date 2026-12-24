import Graupel.Adaptive.Keys.Proof.HiddenBelow
import Graupel.Adaptive.Keys.Proof.MirrorStepTop
/-! # Hidden keys: the simulation after the change, at fixed tables -/
noncomputable section
namespace Graupel.Adaptive.After.Hidden
open Classical Function Common Common.Hop Common.Threshold Graupel.Falls Graupel.Proof
open Graupel.Falls.Mirror (Data Floor Low Real World reply go fixed_route leaves_fixed)
open Graupel.Falls.Wide (Setting Memory Dealt Ground names pair)
open Graupel.Adaptive.After.Mirror (move forth back carried hold renamed Holds Shares back_forth)
open Graupel.Proof.Up (Fix beside)
open scoped ENNReal
variable {E : Evaluator} {α : Type} (D : Data) (own : Party × Party → (x : PrfInput) → x.Ans) (K : Picked)
  (S : Source) (F : Primitives E) (T N : ℕ) (rel : Bool) (h : Digest) (κ : Dealt)
attribute [local irreducible] deal Tamper.Short

/-! ## The side below -/
/-- The real game on single attempts over the late keys, its state after the change, and its host there. -/
abbrev floor := (boxed D own).under (keyed S F T N rel) D.ground
def after (b : Bool) (s : Floor E × Shown) : (floor D own S F T N rel).σ := (.inr (b, (h, K), κ, s.1), s.2)
def late (x : Wide.Call E) (s : Floor E × Shown) : PMF (x.Reply × Floor E × Shown) := let P : Setting E := ⟨named F h, T, N, .above κ.1.table⟩
  (lawWith (beside D.ground (boxed D own).host) ((Wide.plain P κ (keyedTools K)).serve P x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2)
theorem floor_after (b x s) : (floor D own S F T N rel).host (.inl (.inl x)) (after D own K S F T N rel h κ b s) =
    (late D own K F T N h κ x s).map fun r => (r.1, after D own K S F T N rel h κ b r.2) := by
  refine (congrArg (PMF.map _) ((lawWith_map ..).trans (congrArg _ ((lawWith_map ..).trans (congrArg _ (lawWith_map ..)))))).trans ?_
  exact (PMF.map_comp ..).trans ((PMF.map_comp ..).trans ((PMF.map_comp ..).trans (Eq.symm (PMF.map_comp ..))))
theorem late_other (k y) (s : Floor E) {l} (u : Listed K s.1.keys l) (n : s.1.keys (pair y) ≠ some k) :
    late D own K F T N h κ (.ora (.inr (k, y))) (s, l) = .pure (D.prf k y, s, l) := by
  simp only [late, Wide.Code.serve, Wide.Code.oracle]
  rw [if_neg n]
  have e : lawWith (beside D.ground (boxed D own).host) ((keyedTools K).other k y) l = .pure (D.prf k y, l) :=
    (lawWith_call ..).trans (boxed_ask D own k y fun p m c => n (c.2.symm ▸ c.1 ▸ (u.1 p m).1))
  refine (congrArg _ ((lawWith_map ..).trans (congrArg _ e))).trans ?_
  exact (PMF.map_comp ..).trans (PMF.pure_map ..)
/-- A call of the PRF that does not hit a key which is still hidden. -/
def Safe : Wide.Call E ⊕ Empty → Floor E → Prop
  | .inl (.ora (.inr (k, y))), s => s.1.keys (pair y) = some k ∨ ¬ (K (pair y) = none ∧ k = D.K (pair y))
  | _, _ => True
abbrev below := reply (named F h) T N rel (merged D own K) κ
theorem leaves_eval {Z : Type} {V : Z → Type} (g : (z : Z) → V z) {P : α → Prop} {p : Prog Z V α} (u : Leaves P p) : P (eval g p) := by
  induction p with
  | ret a => exact u
  | draw q k ih => exact ih _ (u _)
  | ask z k ih => exact ih _ (u _)
theorem below_eq (x s) : below D own K F T N rel h κ (.inl x) s = let P : Setting E := ⟨named F h, T, N, .above κ.1.table⟩
    eval (merged D own K).low ((Wide.plain P κ Falls.Mirror.tools).serve P x s) := Falls.Mirror.reply_eq ..
theorem below_ora (z s) : let m := (below D own K F T N rel h κ (.inl (.ora z)) s).2.1
    m.keys = s.1.keys ∧ m.falling = s.1.falling ∧ m.book.marked = s.1.book.marked := by
  rw [below_eq]
  refine leaves_eval _ (P := fun r : _ × Floor E => r.2.1.keys = s.1.keys ∧ r.2.1.falling = s.1.falling ∧ r.2.1.book.marked = s.1.book.marked) ?_
  rcases z with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | ⟨k, y⟩
  case inr =>
    simp only [Wide.Code.serve, Wide.Code.oracle]; split_ifs
    · rcases y with _ | _ | ⟨_, _, u, _⟩
      any_goals exact leaves_map _ fun _ => ⟨rfl, rfl, rfl⟩
      cases u <;> exact leaves_map _ fun _ => ⟨rfl, rfl, rfl⟩
    · exact leaves_map _ fun _ => ⟨rfl, rfl, rfl⟩
  all_goals exact leaves_map _ fun _ => ⟨rfl, rfl, rfl⟩
variable (C : Finset Party)
/-- The same state below, with a list that fits it. -/
def Tied (s : Floor E) (t : Floor E × Shown) : Prop := s = t.1 ∧ Listed K s.1.keys t.2 ∧ Told C s.1
theorem told_go (p : Lower E α) : ∀ s : Floor E, Told C s.1 → Told C (go (below D own K F T N rel h κ) p s).2.1 := by
  induction p with
  | ret a => exact fun _ u => u
  | draw q k ih => exact fun s u => ih _ s u
  | ask y k ih =>
    rcases y with x | y
    swap; · exact y.elim
    refine fun s u => ih _ _ ?_
    rw [below_eq]; exact u.step (leaves_eval _ (Wide.serve_step _ _ x s.1 s.2))
theorem reply_sim (e : (z : Empty) → Common.Nothing z) (y s t) (r : Tied K C s t) (safe : Safe D K y s) :
    Sim (fun a b => a.1 = b.1 ∧ Tied K C a.2 b.2) (.pure (below D own K F T N rel h κ y s)) (beside e (late D own K F T N h κ) y t) := by
  rcases y with x | y
  swap; · exact y.elim
  obtain ⟨_, l⟩ := t; obtain ⟨rfl, u, v⟩ := r
  let P : Setting E := ⟨named F h, T, N, .above κ.1.table⟩
  by_cases c : ∀ k y, x = .ora (.inr (k, y)) → s.1.keys (pair y) = some k
  · intro G G' le
    have opens : Told C (below D own K F T N rel h κ (.inl x) s).2.1 := by
      rw [below_eq]; exact v.step (leaves_eval _ (Wide.serve_step P _ x s.1 s.2))
    have := (follows D own K P κ).serve (P := P) x s.1 0 s.2 s.2 ((), l) ⟨rfl, u⟩ (fun a => if Told C a.1.2.1 then G a.1 else 0)
      (fun a => G' (a.1.1, a.1.2, a.2)) fun a b r => by
        split_ifs with o; exacts [le _ _ ⟨r.1, Prod.ext r.2.1 r.2.2.1, r.2.2.2, o⟩, zero_le]
    rw [serve_mute P κ _ x s c, serve_mute P κ _ x s c, lawWith_flat, avg_map] at this
    refine le_of_eq_of_le ?_ (this.trans_eq (avg_map ..).symm)
    have quiet : NoDraw ((Wide.plain P κ Falls.Mirror.tools).serve P x s) :=
      (Wide.quiet_plain (t := Falls.Mirror.tools) _ _ (fun _ => noDraw_call _) (fun _ => noDraw_call _) (fun _ => noDraw_call _)
        (fun _ => noDraw_call _) (fun _ _ => noDraw_call _) (fun _ => noDraw_call _) fun x s => by
          dsimp only [Falls.Mirror.tools]; refine Wide.noDraw_gate ?_ ?_ x s <;> exact fun _ _ => trivial).serve _ x _
    rw [below_eq] at opens ⊢
    rw [fixed_eval _ quiet, avg_pure, avg_pure]; exact (if_pos opens).symm
  · obtain ⟨k, y, rfl, n⟩ : ∃ k y, x = .ora (.inr (k, y)) ∧ s.1.keys (pair y) ≠ some k := by simpa only [not_forall, exists_prop] using c
    refine (Sim.pure (a := (D.prf k y, s)) ⟨rfl, rfl, u, v⟩).congr (congrArg _ ?_) (late_other D own K F T N h κ k y s u n)
    rw [below_eq]; simp only [Wide.Code.serve, Wide.Code.oracle]
    rw [if_neg n]; exact Prod.ext (if_neg (safe.resolve_left n)) rfl
theorem end_le (o) (s : Floor E × Shown) : fixed (merged D own K).low ((Wide.keyed (named F h) T N rel).last o (κ, s.1)) true ≤
    (floor D own S F T N rel).fin o (after D own K S F T N rel h κ true s) := by
  let j := judge D own K
  have u (b : Bool) := j.map (Judge.Still.forges (j := j) (T := fun _ _ => True) (c := 0) (up := fun z => call (Sum.inr (Ground.top z)))
    (up' := fun z => call (Sum.inr (Ground.top z))) (fun _ _ _ _ => id)
    (fun z => still_pure (D.ground (.top z)) (fun _ => lawWith_call ..) fun _ => lawWith_call ..) κ.1.table o
    (if rel then s.1.1.freed else s.1.1.mus) 0 ((), s.2) trivial) (f := (· && b)) (f' := (· && b))
    (post := fun a b _ => a = b) (fun _ _ _ e => e.1 ▸ rfl)
    (fun a => indB a.1) (fun a => (boxed D own).fin a.1 a.2) fun _ b e => (congrArg indB e).trans_le
      (le_of_eq (Eq.symm ((Up.fin_on ..).trans ((avg_true _).symm.trans ((avg_pure ..).trans (by simp))))))
  simp only [lawWith_flat (merged D own K).low, avg_map] at u
  exact (avg_true _).symm.trans_le (u _)
theorem runs_history {i : Party} (keys) {p : Code E α} (u : Names i p) : ∀ s : Floor E,
    let q := p.via fun x => (answers F keys x).via fun z => wide (.ora z); let m := (go (below D own K F T N rel h κ) q s).2.1
    (m.keys = s.1.keys ∧ m.falling = s.1.falling ∧ m.book.marked = s.1.book.marked) ∧
    ((∀ j, s.1.keys (min i j, max i j) = some ((merged D own K).K (min i j, max i j))) → Runs (below D own K F T N rel h κ) (Safe D K) q s) := by
  induction p with
  | ret a => exact fun _ => ⟨⟨rfl, rfl, rfl⟩, fun _ => trivial⟩
  | draw q k ih => exact fun s => ⟨(ih _ (u _) s).1, fun v b => (ih b (u b) s).2 v⟩
  | ask x k ih =>
    intro s
    have one (z) (k' : Query.Ans z → Prog _ _ α) (safe : (∀ j, s.1.keys (min i j, max i j) = some ((merged D own K).K (min i j, max i j))) →
        Safe D K (.inl (.ora z)) s) (next : ∀ v (s : Floor E), let m := (go (below D own K F T N rel h κ) (k' v) s).2.1
          (m.keys = s.1.keys ∧ m.falling = s.1.falling ∧ m.book.marked = s.1.book.marked) ∧
          ((∀ j, s.1.keys (min i j, max i j) = some ((merged D own K).K (min i j, max i j))) →
            Runs (below D own K F T N rel h κ) (Safe D K) (k' v) s)) :
        let m := (go (below D own K F T N rel h κ) (.ask (.inl (.ora z)) k') s).2.1
        (m.keys = s.1.keys ∧ m.falling = s.1.falling ∧ m.book.marked = s.1.book.marked) ∧
        ((∀ j, s.1.keys (min i j, max i j) = some ((merged D own K).K (min i j, max i j))) →
          Runs (below D own K F T N rel h κ) (Safe D K) (.ask (.inl (.ora z)) k') s) :=
      have a := below_ora D own K F T N rel h κ z s
      have b := next (below D own K F T N rel h κ (.inl (.ora z)) s).1 (below D own K F T N rel h κ (.inl (.ora z)) s).2
      ⟨⟨b.1.1.trans a.1, b.1.2.1.trans a.2.1, b.1.2.2.trans a.2.2⟩, fun v => ⟨safe v, b.2 (a.1 ▸ v)⟩⟩
    rcases x with z | y | ⟨j, y⟩
    · exact one (.inl z) _ (fun _ => trivial) fun v => ih v (u.2 v)
    · exact ih _ (u.2 _) s
    · refine one (.inr (keys j, y)) _ (fun v => ?_) fun v => ih v (u.2 v)
      refine (Classical.em _).symm.elim .inr fun c => .inl ?_
      have e : pair y = _ := u.1
      rw [c.2, e, v j, merged]; dsimp only; rw [← e, c.1]; rfl
theorem falling_named (n p) : falling (named F h) n p = falling F n p := by
  unfold falling
  exact bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ =>
    (Mirror.Unshared.history ..).via fun x u => by rw [Mirror.free_answers _ x u]
theorem noDraw_left {Q β : Type} {R : Q → Type} {p : Prog Q R α} {f : α → Prog Q R β} (n : NoDraw (p >>= f)) : NoDraw p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact n
  | ask y k ih => exact fun v => ih v (n v)
/-- If the corruption of i ends with all keys of i shown, its calls are safe. -/
theorem runs_falling (n : Notes E) (p : Secrets) (s : Floor E) : let m := (go (below D own K F T N rel h κ) (falling F n p) s).2.1
    (∀ j, m.keys (min p.id j, max p.id j) = some ((merged D own K).K (min p.id j, max p.id j))) →
    Runs (below D own K F T N rel h κ) (Safe D K) (falling F n p) s := by
  let pre : Lower E (RQ × (Party → Key)) := do
    let share ← (·.getD 0) <$> wide (.mark p.id)
    (n.past p.id).forM fun y => wide (.bare p.id y.2.2)
    n.tries.forM fun y => wide (.unseal p.id y.2.1 y.2.2)
    n.views.forM tidy
    n.tries.forM fun y => [Masked.w, .value, .response, .lock].forM fun k => wide (.sync y.1 y.2.1 y.2.2 k)
    let keys ← (·.getD 0) <$> wide .finish
    pure (share, keys)
  have e : falling F n p = pre >>= fun y => (history { p with share := y.1, keys := y.2 } (n.past p.id)).via fun x =>
      (answers F y.2 x).via fun z => wide (.ora z) := by simp only [falling, pre, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  have quiet : NoDraw pre := noDraw_left (e ▸ Falls.Mirror.World.noDraw_falling (G := ⟨F, T, N, rel, D, κ⟩) n p)
  have zero {β : Type} {l : List β} {f : β → Lower E Unit} (u : ∀ y, Falls.Priced 1 0 (f y) 0) : Falls.Priced 1 0 (l.forM f) 0 :=
    (Falls.costs_forM u l).mono (by simp)
  have free : Falls.Priced 1 0 pre 0 := Whole.costs_add (m := 0) (Whole.costs_map (Falls.priced_wide _)) fun _ =>
    Whole.costs_add (m := 0) (zero fun _ => Falls.priced_wide _) fun _ => Whole.costs_add (m := 0) (zero fun _ => Falls.priced_wide _) fun _ =>
    Whole.costs_add (m := 0) (zero fun _ => Falls.priced_tidy _) fun _ => Whole.costs_add (m := 0) (zero fun _ => zero fun _ => Falls.priced_wide _) fun _ =>
    Whole.costs_add (m := 0) (Whole.costs_map (Falls.priced_wide _)) fun _ => trivial
  rw [e, Falls.Mirror.go_bind]
  intro m v
  have run := runs_history D own K F T N rel h κ (go (below D own K F T N rel h κ) pre s).1.2
    (Names.history (E := E) { p with share := (go (below D own K F T N rel h κ) pre s).1.1, keys := (go (below D own K F T N rel h κ) pre s).1.2 }
      (n.past p.id)).1 (go (below D own K F T N rel h κ) pre s).2
  refine Runs.bind quiet (runs_free (w := Falls.wideRate 1 0) ?_ quiet free s) (run.2 (run.1.1 ▸ v))
  rintro ((_ | ⟨_, _⟩) | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) _ w <;> trivial

/-! ## The side above -/
/-- The tables of the game with hidden keys, and the values that a move reads. -/
def table : (z : Cell) → z.Ans | .inl y => own (pair y) y | .inr z => D.query z
def seen (g : Config (scheme F T N)) (x : Move (scheme F T N)) : (z : Query) → z.Ans
  | .inr (k, y) => if Private C y ∧ (x.isOracle → Opened F T N g k y) then own (pair y) y else D.prf k y
  | z => D.query z
/-- The answers after the change, with all lists. -/
def hosts (k : Keys) (x : Move (scheme F T N)) (s : Real F T N) : Prog Cell Cell.Ans (x.Reply × Real F T N) :=
  (Mirror.host F T N k x s).via (reads F T N C s.g x)
theorem fixed_reads (g x) (p : Prog Query Query.Ans α) : fixed (table D own) (p.via (reads F T N C g x)) = fixed (seen D own F T N C g x) p :=
  fixed_route (fun | .inl _ => rfl | .inr (k, y) => by simp only [reads, seen]; split_ifs <;> rfl) p
theorem last_same {g g' : (z : Query) → z.Ans} (e : ∀ z, g (.inl z) = g' (.inl z)) (f s) :
    fixed g (Falls.Mirror.last F T N rel f s) = fixed g' (Falls.Mirror.last F T N rel f s) := by
  have agree {α : Type} {p : Prog Query Query.Ans α} (c : Law.Calls Sum.isRight p 0) : fixed g p = fixed g' p := by
    induction p with
    | ret a => rfl
    | draw q k ih =>
      refine PMF.ext fun b => tsum_congr fun a => ?_
      by_cases m : a ∈ q.support
      · exact congrArg (q a * · b) (ih a (c a m))
      · rw [not_not.1 m, zero_mul, zero_mul]
    | ask z k ih =>
      rcases z with z | z
      · exact (ih _ (c.2 _)).trans (congrArg (fun v => fixed g' (k v)) (e z))
      · exact absurd c.1 (by simp)
  have mu (w m) : Law.Calls Sum.isRight (Falls.Mirror.mu F T N w m) 0 := ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  have all (w) : ∀ L : List Bytes, Law.Calls Sum.isRight (L.mapM (Falls.Mirror.mu F T N w)) 0 := fun L => by
    induction L with
    | nil => trivial
    | cons m L ih => rw [List.mapM_cons]; exact calls_add (n := 0) (m := 0) (mu ..) fun _ => calls_add (n := 0) (m := 0) ih fun _ => trivial
  exact agree (calls_add (n := 0) (m := 0) ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩ fun _ =>
    calls_add (n := 0) (m := 0) (mu ..) fun _ => calls_add (n := 0) (m := 0) (all ..) fun _ => trivial)
theorem carried_twice (F F' : Primitives E) (s : Real F T N) : carried F' F T N (carried F F' T N s) = s := by
  obtain ⟨⟨⟨t, l⟩, st, ⟨⟩⟩, a, b, c⟩ := s
  refine congrArg (fun l => (⟨⟨⟨t, l⟩, st, ()⟩, a, b, c⟩ : Real F T N)) ((List.map_map ..).trans ((List.map_congr_left fun e _ => ?_).trans (List.map_id l)))
  cases e <;> rfl
variable (d : Change)
abbrev world : World E := ⟨named F h, T, N, rel, merged D own (picked d C), κ⟩
/-- The states of both sides after the change. -/
def Both (s : Real F T N) (t : Holding F T N × Floor E × Shown) : Prop := (∀ y ∈ s.hashed, ¬ Shares y) ∧ Holds h t.1 ∧
  (world D own F T N rel h κ C d).Rel (carried F _ T N s) (hold F _ T N t.1) t.2.1.1 t.2.1.2 ∧ Tied (picked d C) C t.2.1 t.2
theorem apart_named {l : List (HashInput E)} (u : ∀ y ∈ l, ¬ Shares y) : Graupel.Apart (named F h) l ↔ Graupel.Apart F l := by
  have same (y) (n : ¬ Shares y) : (named F h).hash y = F.hash y := by cases y <;> first | rfl | exact (n trivial).elim
  exact forall₂_congr fun a x => forall₂_congr fun b y => by rw [same a (u a x), same b (u b y)]
variable {D own F T N rel h κ C d} {s : Real F T N} {g : Holding F T N} {m : Memory E} {γ : Falls.Gate.Record} {l : Shown}
  (r : Both D own F T N rel h κ C d s (g, (m, γ), l))
include r
theorem Both.corrupt (j) : j ∈ m.book.marked ↔ s.g.log.Corrupt j :=
  (r.2.2.1.marked j).trans (by rw [← r.2.2.1.log]; exact iff_of_eq (congrFun (Mirror.corrupt_eq s.g.log) j))
theorem Both.secrets (j) : (s.g.state j : State E × List (State E)).1.secrets = (world D own F T N rel h κ C d).sec j :=
  congrArg (·.secrets) (r.2.2.1.state j)
/-- An oracle call reads the private table exactly at a key that was not picked and that the memory holds. -/
theorem Both.opened (k y) : Private C y ∧ Opened F T N s.g k y ↔ picked d C (pair y) = none ∧ k = D.K (pair y) ∧ m.keys (pair y) = some k := by
  have o := r.2.2.2.2.2
  have key (le : (pair y).1 ≤ (pair y).2) (n : picked d C (pair y) = none) :
      (s.g.state (pair y).1 : State E × List (State E)).1.secrets.keys (pair y).2 = D.K (pair y) := by
    rw [r.secrets]; show (picked d C (min _ _, max _ _)).getD (D.K (min _ _, max _ _)) = _
    rw [min_eq_left le, max_eq_right le, n]; rfl
  constructor
  · rintro ⟨⟨a, b⟩, le, fell, rfl⟩
    have n : picked d C (pair y) = none := if_pos (iff_of_false a b)
    have some : (m.keys (pair y)).isSome := by
      rcases fell with c | c
      · simpa [le] using o.all _ ((r.corrupt _).2 c) a (by rw [r.2.2.1.calm]; nofun) (pair y).2
      · simpa [le] using o.all _ ((r.corrupt _).2 c) b (by rw [r.2.2.1.calm]; nofun) (pair y).1
    obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 some
    refine ⟨n, key le n, e.trans (congrArg _ ((r.2.2.1.low.keys _ v e).trans ?_))⟩
    rw [key le n]; show (picked d C _).getD _ = _; rw [n]; rfl
  · rintro ⟨n, rfl, e⟩
    obtain ⟨le, a, b, c⟩ := o.only _ (by rw [e]; rfl) (by unfold picked at n; split_ifs at n; assumption)
    exact ⟨⟨a, b⟩, le, c.imp (r.corrupt _).1 (r.corrupt _).1, key le n⟩
theorem Both.left (k x) (safe : ∀ z, x = .oracle z → Safe D (picked d C) (.inl (.ora z)) (m, γ)) :
    fixed (seen D own F T N C s.g x) (Mirror.host F T N k x s) = fixed (merged D own (picked d C)).query (Mirror.host F T N k x s) := by
  rw [Mirror.host, fixed_map, fixed_map]
  refine congrArg _ ?_
  rcases x with z | ⟨i, run, x⟩ | i | ⟨_, x⟩
  · refine congrArg (fun v => PMF.pure (v, s.g, s.hashed)) ?_
    rcases z with z | ⟨k, y⟩
    · cases z <;> rfl
    refine if_congr ((and_congr_right' ⟨fun u => u rfl, fun u _ => u⟩).trans ((r.opened k y).trans
      ⟨fun u => ⟨u.1, u.2.1⟩, fun u => ⟨u.1, u.2, (safe _ rfl).resolve_right fun n => n u⟩⟩)) rfl rfl
  · simp only [Falls.hosting]
    split_ifs with c
    swap; · rfl
    rw [fixed_map, fixed_map]
    refine congrArg _ ?_
    cases input (s.g.state i : State E × List (State E)).1.secrets x
    · rfl
    refine (fixed_map ..).trans ((congrArg _ (Names.fixed_eq (fun z u fair => ?_) (Names.step ..) _)).trans (Eq.symm (fixed_map ..)))
    rcases z with z | z | ⟨j, y⟩
    · cases z <;> rfl
    · rfl
    have out : i ∉ C := fun c' => c.1 ((r.corrupt i).1 (r.2.2.2.2.2.sub c'))
    rw [r.secrets] at fair ⊢
    have e : pair y = (min i j, max i j) := fair
    refine congrArg (fun v => PMF.pure (v, u)) (if_congr ?_ rfl rfl)
    have n : picked d C (pair y) = none ↔ Private C y := by
      unfold picked Private; rw [e]; rcases le_total i j with z | z <;> simp [z, out]
    refine ⟨fun a => ⟨n.2 a.1, ?_⟩, fun a => ⟨n.1 a.1, nofun⟩⟩
    show (picked d C (min i j, max i j)).getD (D.K (min i j, max i j)) = _
    rw [← e, n.2 a.1]; rfl
  · simp only [Falls.hosting, Model.answer]; split_ifs <;> rfl
  · exact x.elim
theorem Both.runs (good : Graupel.Apart F s.hashed) (x) (safe : ∀ z, x = .oracle z → Safe D (picked d C) (.inl (.ora z)) (m, γ)) :
    Runs (below D own (picked d C) F T N rel h κ) (Safe D (picked d C)) (fronting F T N x g) (m, γ) := by
  rcases x with z | ⟨i, run, x⟩ | i | ⟨_, x⟩
  · exact ⟨safe z rfl, trivial⟩
  · unfold fronting; dsimp only; split_ifs
    swap; · trivial
    refine Runs.map _ ?_
    cases input (g.state i).secrets x
    · trivial
    refine fun _ => runs_free (w := Falls.wideRate 1 0) ?_ (Falls.Mirror.noDraw_thin ..) (Falls.priced_thin ..) _
    rintro ((_ | ⟨_, _⟩) | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) _ w <;> trivial
  · simp only [fronting, Falls.fronting]; split_ifs with c
    swap; · trivial
    have a := r.2.2.1
    obtain ⟨-, b⟩ := a.fall Falls.Mirror.keeps Falls.Mirror.reads ((apart_named F h r.1).2 good) (i := i)
      (by rw [hold, Mirror.may_eq]; exact c.1) (by rw [hold, Mirror.corrupt_eq]; exact c.2)
    have id : (g.state i).secrets.id = i := congrArg (·.id) (a.open' i)
    have new : i ∉ m.book.marked := fun u => c.2 (by have := (a.marked i).1 u; rwa [hold, Mirror.corrupt_eq] at this)
    refine Runs.map _ (runs_falling D own _ F T N rel h κ _ _ _ fun j => ?_)
    have o := told_go D own (picked d C) F T N rel h κ C (falling F g.notes (g.state i).secrets) (m, γ) r.2.2.2.2.2
    erw [falling_named] at b
    rw [id]
    obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 (o.all i ((b.marked i).2 (List.mem_cons_self ..)) (fun u => new (r.2.2.2.2.2.sub u))
      (fun u => nomatch b.calm.symm.trans u) j)
    exact e.trans (congrArg _ (b.low.keys _ v e))
  · exact x.elim
omit r
variable (D own F T N rel h κ C d)
/-- From related states, the game with hidden keys lies below the last stage of the layer front. -/
theorem after_le (e : (z : Empty) → Common.Nothing z) (p s g t) (r : Both D own F T N rel h κ C d s (g, t)) :
    val (fun x s => fixed (table D own) (hosts F T N C (Tamper.above κ.1) x s)) (fun f s => fixed D.query (Falls.Mirror.last F T N rel f s) true) p s ≤
      rest (beside e (floor D own S F T N rel).host) (floor D own S F T N rel).fin (fun x g => (fronting F T N x g).via widen)
        (fun f _ => pure (if weight f.sig.h ≤ 55 then some (f.msg, f.sig) else none)) p g (after D own (picked d C) S F T N rel h κ true t) := by
  let W := world D own F T N rel h κ C d; let K := picked d C; let W₀ : World E := ⟨F, T, N, rel, D, κ⟩
  refine Falls.Mirror.val_le_spoiled (fun s u => ∃ g t, u = (g, after D own K S F T N rel h κ true t) ∧ Both D own F T N rel h κ C d s (g, t))
    (World.Spoiled (G := W₀)) (fun x s b => ?_) (fun f s b => World.spoiled_lost (G := W₀) _ f b) ?_ ?_ p _ _ ⟨g, t, rfl, r⟩
  · rw [hosts, fixed_reads]; exact World.spoiled_lasts (G := W₀) _ x b
  · rintro f s _ ⟨g, ⟨⟨m, γ⟩, l⟩, rfl, r⟩
    rw [last_same F T N rel (g' := W.D.query) (fun z => by cases z <;> rfl)]
    refine (Mirror.last_moved (h := h) _ rel f s r.1).trans ((r.2.2.1.last f).trans (le_of_le_of_eq ?_ (Eq.symm (val_ret ..))))
    rw [Falls.Mirror.rightEnd]; dsimp only
    generalize (if weight f.sig.h ≤ 55 then some (f.msg, f.sig) else none : Sign.Output) = o
    exact end_le D own K S F T N rel h κ o ((m, γ), l)
  rintro x s _ G G' ⟨g, ⟨⟨m, γ⟩, l⟩, rfl, r⟩ good dead next
  refine le_of_le_of_eq ?_ ((avg_map ..).trans ((congrArg (avg · _) (lawWith_widen _ (floor_after D own K S F T N rel h κ true) e _
    ((m, γ), l))).trans (avg_map ..))).symm
  rw [hosts, fixed_reads]
  by_cases safe : ∀ z, x = .oracle z → Safe D K (.inl (.ora z)) (m, γ)
  swap
  · obtain ⟨z, rfl, n⟩ : ∃ z, x = .oracle z ∧ ¬ Safe D K (.inl (.ora z)) (m, γ) := by simpa only [not_forall, exists_prop] using safe
    rcases z with z | ⟨k, y⟩
    · exact (n trivial).elim
    have n' : m.keys (pair y) ≠ some k := fun u => n (.inl u)
    have a : seen D own F T N C s.g (.oracle (.inr (k, y))) (.inr (k, y)) = D.prf k y := if_neg fun u => n' ((r.opened k y).1 ⟨u.1, u.2 rfl⟩).2.2
    have b : lawWith (beside e (late D own K F T N h κ)) (wide (.ora (.inr (k, y)))) ((m, γ), l) = .pure (D.prf k y, (m, γ), l) :=
      (lawWith_call ..).trans (late_other D own K F T N h κ k y (m, γ) r.2.2.2.2.1 n')
    refine (avg_pure ..).trans_le (le_of_le_of_eq ?_ (congrArg (avg · _) ((lawWith_map ..).trans ((congrArg _ b).trans (PMF.pure_map ..)))).symm)
    rw [avg_pure]
    exact (congrArg (fun v => G (v, s)) a).trans_le (next _ _ _ ⟨g, _, rfl, r⟩)
  rw [r.left _ x safe]
  have good' := not_not.1 good
  let A (a : (move F (named F h) T N x).Reply × Real (named F h) T N) : ℝ≥0∞ :=
    if ∀ y ∈ a.2.hashed, ¬ Shares y then G (back F _ T N x a.1, carried _ F T N a.2) else 0
  let B (b : (move F (named F h) T N x).Reply × Holding (named F h) T N × Floor E) : ℝ≥0∞ := ⨅ (g' : Holding F T N) (l' : Shown)
    (_ : b.2.1 = hold F _ T N g' ∧ Holds h g' ∧ Tied K C b.2.2 (b.2.2, l')), G' (back F _ T N x b.1, g', after D own K S F T N rel h κ true (b.2.2, l'))
  have steps : Falls.Mirror.Followed fun _ _ => True := fun E G s h m γ i run x₀ x z S _ =>
    (Classical.em (Falls.Mirror.Signing ((h.state i).run run) x)).elim
      (Falls.Mirror.sign_steps' E G s h m γ i run x₀ x z S) (Falls.Mirror.batch_steps' E G s h m γ i run x₀ x z S)
  have mid := r.2.2.1.moves Falls.Mirror.keeps Falls.Mirror.reads steps (not_not.2 ⟨(apart_named F h r.1).2 good'.1, good'.2⟩)
    (move F _ T N x) A B (fun y s' b => ?_) fun y s' t' u => ?_
  rotate_left
  · simp only [A]; split_ifs with c
    exacts [dead _ _ fun v => b ⟨(apart_named F h c).2 v.1, v.2⟩, rfl]
  · simp only [A, B]; split_ifs with c
    swap; · exact zero_le
    refine le_iInf fun g' => le_iInf fun l' => le_iInf fun ⟨a, b, c'⟩ => next _ _ _ ⟨g', _, rfl, c, b, ?_, c'⟩
    rw [carried_twice, ← a]; exact u
  refine le_trans ?_ (mid.trans ?_)
  · refine le_of_le_of_eq ?_ ((congrArg (fun q => avg (fixed _ q) A) (Mirror.host_moved _ x s)).trans
      ((congrArg (avg · A) (fixed_map ..)).trans (avg_map ..))).symm
    refine avg_le_avg fun y u => le_of_eq ?_
    simp only [comp_apply, A]
    erw [if_pos (leaves_fixed _ (Mirror.host_free _ x s r.1) y u), back_forth, carried_twice]
  · rw [Falls.Mirror.right, Mirror.fronting_moved x g r.2.1, lawWith_map, avg_map, avg_map]
    refine (sim_runs (Tied K C) (reply_sim D own K F T N rel h κ C e) _ _ _ (r.runs good'.1 x safe) r.2.2.2).supp _ _ ?_
    rintro ⟨a, s'⟩ ⟨_, _, l'⟩ ⟨u, rfl, rfl, v⟩
    refine (iInf_le_of_le a.2 (iInf_le_of_le l' (iInf_le _ ⟨rfl, Mirror.leaves_law (Mirror.fronting_holds x g r.2.1) _ _ u, rfl, v⟩))).trans_eq ?_
    exact congrArg (fun y => G' (y, _)) (back_forth x a.1)
end Graupel.Adaptive.After.Hidden
