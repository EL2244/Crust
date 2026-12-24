import Graupel.Adaptive.Keys.Witness.Claims
import Graupel.Moves.Witness.Single
/-! # The game with one committee inside this game: the chances and the counts -/
noncomputable section
namespace Graupel.Reshare.Moves.Control.Single
open Classical Finset Function Common Common.Threshold
open Graupel.Reshare.AfterKeygen (dealing)
open Graupel.Tamper.Release (Test)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {S : Source} {α : Type}
attribute [local irreducible] Tamper.Short each

theorem pr_lift (p : Prog Adaptive.Query Adaptive.Query.Ans Prop) :
    (Env.random Adaptive.Query.law).Pr p = (Env.random (Query.law (CT := kem.CT))).Pr (p.via lift) := by
  have := Hop.Moment.tables.1 _ _ _ _ _ Adaptive.Query.law (Query.law (CT := kem.CT))
    (fun | .inl z => .inl (.inl z) | .inr z => .inr (z.1, .base z.2)) (fun | .inl _, v | .inr _, v => v) p
    (by rintro (_ | ⟨_, _⟩) (_ | ⟨_, _⟩) e <;> cases e <;> rfl) (by rintro (_ | _) <;> exact PMF.map_id _)
  rw [Env.Pr, Env.Pr, Env.law_random, Env.law_random, ← this]
  exact congrArg (fun r => (lazy _ (p.via r) _ True).toReal) (funext (by rintro (_ | _) <;> rfl))
section
variable {test : Test E} (blind : Blind test) {new : List Graupel.Release.Entry → Log (One F) → Forgery Graupel.types → Prop}
  {new' : List (Release.Entry L) → Log (scheme F) → Bytes → Prop}
  (h : ∀ t l w v f, Logs t w v → (Adaptive.model F.base _ _).Protects w true f.origin → new l w f → Fit v ∧ new' (l.map entry) v f.msg)
include blind h
theorem run_le {k t x s} {u : Seen F × Play F} (near : Near k t x s u) {p : Prog (OneCall F S) _ (Forgery Graupel.types)}
    (no : Law.Calls (picks F S) p 0) : ((p.serve (Adaptive.After.answer S F.base _ _ test) s >>= fun r =>
      (fun forged => r.2.changed ∧ Short r.2.κ ∧ forged) <$> (Adaptive.model F.base _ _).forged 4 (new r.2.record) r.1 r.2.g).via lift).Below
    (((fun r => (r.1.msg, r.1.sig)) <$> p.serve (relaying F S) u.1).serve (answer F S test x) u.2 >>= fun r =>
      (fun valid => r.2.changed ∧ Short r.2.κ ∧ (∀ h ∈ r.2.handle, h ∉ r.2.formed) ∧ Fit r.2.g.log ∧ valid ∧ new' r.2.record r.2.g.log r.1.1) <$>
        (scheme F).verify r.2.g.log.pub t.pk r.1.1 r.1.2) := by
  rw [via_bind, via_serve, serve_map, serve_serve_pair, bind_map_left, bind_map_left]
  refine Lock.run (h' := joint F S test x) (fun y s u n => locked blind y n s u) no near _ _ ?_
  rintro ⟨f, a, b, κ, w, l⟩ ⟨_, _⟩ ⟨rfl, t', v, fm, rfl, -, logs, -⟩
  simp only [Model.forged, Model.valid, bind_pure_comp, Functor.map_map, via_map]
  by_cases fit : (Adaptive.model F.base _ _).Protects w.log true f.origin
  swap
  · exact fun _ g z => ((mean_lawWith_map ..).trans_le (mean_le _ fun _ _ => (ind_neg fun u => fit u.2.2.1.2).le)).trans bot_le
  rw [show (Adaptive.scheme F.base (L.t 0) (L.n 0)).verify w.log.pub f.origin.key f.msg f.sig =
    accepts (fun x => call (R := Adaptive.Query.Ans) (.inl (Oracle.H x))) 55 t.pk f.msg f.sig from by rw [logs.origin fit.1]; rfl, via_accepts']
  exact .map _ fun _ ⟨c, s, ⟨ok, _⟩, n⟩ => ⟨c, s, nofun, (h _ _ _ _ _ logs fit n).1, ok, (h _ _ _ _ _ logs fit n).2⟩
theorem single_le (A : OneAdversary F S) (no : ∀ y, Law.Calls (picks F S) (A y) 0) :
    Adaptive.After.chance S F.base _ _ test new A ≤ chance F S test new' (single F S A) := by
  unfold Adaptive.After.chance chance
  rw [pr_lift (kem := kem)]
  refine Prog.Below.pr ?_ _
  let D := (dealing L).via fun z => call (R := Query.Ans (CT := kem.CT)) (.inl (.inl z))
  have one : (Adaptive.After.opening F.base (L.t 0) (L.n 0)).via lift = D >>= fun y => sample (unif (Party × Party → Key)) >>= fun K =>
      pure ((fill 0 y.1.table, fun _ => none), y.1, ⟨⟨y.1.table, []⟩, fun i => (⟨⟨i, L.t 0, L.n 0, y.1.table,
        F.base.hash (.sharing y.1.table.toPublished (L.t 0) (L.n 0)), y.2 i, fun j => K (min i j, max i j)⟩, fun _ => .idle, fun _ => none⟩, []), ()⟩) := by
    unfold D Adaptive.After.opening Tamper.dealer dealing
    simp only [via_bind, via_map, via_via, via_sample, via_pure, via_call, LawfulMonad.bind_assoc, pure_bind]
    rfl
  rw [via_bind, one, rings, closed, via_bind, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
  refine below_closed _ fun k => below_closed (sample _) fun hk => .trans ?_ (.of_same (.symm (.sample_comm _ D _)))
  refine .right D fun ⟨κ, x⟩ => .right (sample _) fun K => ?_
  let k' : AfterKeygen.Rings L kem := (fun s => (k s.1 s.2).1, fun s => ⟨(k s.1 s.2).2, hk s,
    fun j => if s.1 = 0 then K (min s.2 j, max s.2 j) else hk s, fun _ _ => none, fun _ _ => 0⟩)
  exact run_le blind h (k := k') (x := x) (s := ⟨false, false, κ, ⟨⟨κ.table, []⟩, dealtAt F k' κ.table x, ()⟩, []⟩) (u := (⟨false, false, fill 0 κ.table, []⟩,
    ⟨false, false, κ, none, ⟨⟨(κ.table, k'.1), []⟩, first F k' κ.table 0 x, k'.1, ∅⟩, [], []⟩)) ⟨_, _, _, rfl, ⟨rfl, rfl⟩,
      ⟨rfl, fun _ _ _ _ _ => nofun, (card_eq_zero.2 (eq_empty_of_forall_notMem fun _ m => List.not_mem_nil (Adaptive.Control.mem_fallen.1 m))).trans_lt, rfl, rfl⟩, rfl, rfl⟩ (no _)
end
theorem calls_single {o : OneCall F S → Bool} {o' : Call F S → Bool} (h : ∀ x w, Law.Calls o' (relaying F S x w) (o x).toNat)
    {p : Prog (OneCall F S) _ α} {n w} (c : Law.Calls o p n) : Law.Calls o' (p.serve (relaying F S) w) n := by
  induction p generalizing n w with
  | ret => trivial
  | draw l k ih => exact fun b m => ih b (c b m)
  | ask x k ih => exact Hop.calls_le (h x w) (fun r => ih r.1 (c.2 r.1)) (Nat.add_sub_of_le c.1).le
theorem counts (A : OneAdversary F S) (qH M) (c : Adaptive.After.Bounded F.base _ _ A qH M) : Bounded F (single F S A) qH M 0 := fun y => by
  have none {p : Prog (OneCall F S) (Adaptive.After.Reply S F.base _ _) (Forgery Graupel.types)} : Law.Calls (fun _ => false) p 0 := by
    induction p with
    | ret => trivial
    | draw _ _ ih => exact fun b _ => ih b
    | ask _ _ ih => exact ⟨le_rfl, ih⟩
  refine ⟨Law.calls_map.2 (calls_single ?_ (c _).1), Law.calls_map.2 (calls_single ?_ (c _).2), fun r => Law.calls_map.2 (calls_single ?_ none)⟩
  all_goals
    rintro ((((_ | _) | ⟨i, run, x⟩ | i | ⟨_, x⟩) | d) | c) w
    any_goals first | exact x.elim | exact And.intro le_rfl fun _ => trivial
    all_goals unfold relaying; dsimp only; split_ifs
    all_goals first | exact And.intro le_rfl fun _ => trivial | exact trivial | skip
  refine ⟨?_, fun _ => trivial⟩
  rcases x with (_ | _ | _ | _ | _) | _ <;> exact (congrArg Bool.toNat (decide_eq_false (notMem_empty r))).le
theorem Logs.fit' {t} {w : Log (One F)} {v k} (h : Logs t w v) (fit : (Adaptive.model F.base _ _).Protects w true k) : Fit v :=
  h.fit ((Nat.zero_le _).trans_lt (h.origin fit.1 ▸ fit.2 _ .first :))
theorem _root_.Graupel.Reshare.Moves.Control.covers : Covers := fun E L kem F S A => by
  refine ⟨counts A, fun no => ⟨fun moment => ?_, fun test m => single_le ?_ (fun t l w v f logs fit n => ⟨logs.fit' fit, fun y z =>
    (logs.new fit (fun _ _ ⟨_, run, s, _⟩ => ⟨run, s⟩) (fun j q a ⟨d, run, s, e⟩ => ⟨logs.finished a d, run, logs.signed' a s, ?_⟩)
      (n y z) (logs.origin fit.1)).2⟩) A no⟩⟩
  · cases moment
    · refine single_le (test := fun _ _ _ _ _ => True) (new := fun _ => Adaptive.Unsigned F.base _ _ .opened)
        (new' := fun _ w m => ∀ y, New w (w.Released y) m) (fun _ _ _ => rfl) (fun t l w v f logs fit n => ⟨logs.fit' fit, fun y => ?_⟩) A no
      refine (logs.new fit ?_ ?_ (n y) (logs.origin fit.1)).2
      · rintro _ _ ⟨_, rfl, run, s, -⟩; exact ⟨run, s⟩
      · rintro j q a ⟨_, rfl, run, s, r⟩; exact ⟨j, rfl, run, logs.signed' a s, logs.released r⟩
    · refine single_le (test := fun _ _ _ _ _ => True) (new := fun _ => Adaptive.Unsigned F.base _ _ .answered)
        (new' := fun _ w m => ∀ y, New w (Finished w y) m) (fun _ _ _ => rfl) (fun t l w v f logs fit n => ⟨logs.fit' fit, fun y => ?_⟩) A no
      exact (logs.new fit (fun _ _ ⟨_, run, _, _, s, _⟩ => ⟨run, s⟩) (fun _ _ => logs.finished) (n y) (logs.origin fit.1)).2
  · rcases m with rfl | rfl | rfl <;> exact fun _ _ _ => rfl
  · obtain ⟨⟨_, _⟩, u, ⟨⟩⟩ := List.mem_map.1 e
    exact u
theorem _root_.Graupel.Reshare.Moves.Control.dealt : Dealt := fun E L kem F A => by
  have moves {α : Type} (p : Adaptive.Control.Player F.base (L.t 0) (L.n 0) α) :
      Law.Calls (picks F dealer) (Adaptive.After.Control.moves dealer F.base _ _ p) 0 := by
    induction p with
    | ret => trivial
    | draw _ _ ih => exact fun b _ => ih b
    | ask _ _ ih => exact ⟨le_rfl, ih⟩
  obtain ⟨a, b⟩ := (covers E L kem F dealer (Adaptive.After.Control.plain F.base _ _ A)).2 fun _ =>
    Hop.calls_le (m := 0) (moves _) (fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => moves _⟩⟩) le_rfl
  obtain ⟨c, d, e⟩ := Adaptive.After.Control.covers E F.base _ _ A
  exact ⟨fun m => (c m).2.trans (add_le_add_left (a m) _), d.2.trans (add_le_add_left (b _ (.inr (.inr rfl))) _),
    fun one => (e one).2.trans (add_le_add_left (b _ (.inr (.inl rfl))) _)⟩
end Graupel.Reshare.Moves.Control.Single
