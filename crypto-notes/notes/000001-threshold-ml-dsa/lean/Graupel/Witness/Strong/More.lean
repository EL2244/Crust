import Graupel.Proof.OneMore.UpSplit
import Graupel.Proof.Strong.UpCount
import Graupel.Witness.Strong.MoreCount
open Common.Hop Graupel.Proof.Text
/-! # Graupel: the strong game holds the one-more game -/
noncomputable section
namespace Graupel.Control.More
open Classical Finset Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Graupel.Out (hosting_step moved direct serve_onto opening_via hosting_via)
open Graupel.LastMessage (Stays)
open Graupel.Mirror (lists step_made step_did stays_grown input_sign marksVal)
open Graupel.OneMore.Up (adv_eq serve_answer yields_accepts Fine)
open Graupel.Marked.Up (steps calls_marks)
open Common (avg lazy_map)
open Common (via_call via_self)
open Graupel.Proof.Text (via_twice serve_via serve_kept serve_map serve_then map_twice map_then then_map then_assoc)
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {g : (z : Oracle) → z.Ans} {α : Type}

/-! ## The real game with the list of hashed inputs -/
variable (F) in
def listed (p : Secrets) (x : Call E) (l : Seen E) : Prog Oracle Oracle.Ans (x.Ans × Seen E) :=
  (·, match x with | .hash y => y :: l | _ => l) <$> primitives F p.keys x
theorem sure_listed {q} {P : α → Seen E → Prop} {p : Code E α} {l} (h : Stays (Mirror.answers F g) lists P p l) :
    Sure g (p.serve (listed F q) l) fun y => P y.1 y.2 := by
  induction p generalizing l with
  | ret a => exact h
  | draw _ k ih => exact fun b _ => ih b (h b)
  | ask x k ih => cases x <;> exact ih _ (h _ (by first | exact rfl | trivial))
theorem sure_plain {q : Secrets} {P : α → Prop} {p : Code E α} (l) (h : Sure (answers F g q.keys) p P) :
    Sure g (p.serve (listed F q) l) fun y => P y.1 := by
  induction p generalizing l with
  | ret a => exact h
  | draw _ k ih => exact fun b m => ih b l (h b m)
  | ask x k ih => cases x <;> exact ih _ _ h
def Good (s : Conf F T N × Seen E) : Prop := Tied s.1 s.2 ∧ Filed s.1 ∧ Named s.1
theorem Good.move {s : Conf F T N × Seen E} (h : Good s) (x : Move (scheme F T N)) :
    Sure g (hosting F T N call (listed F) x s) fun r => Good r.2 := by
  obtain ⟨c, l⟩ := s
  obtain ⟨tied, filed, named⟩ := h
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · exact ⟨tied, filed, named⟩
  rotate_left
  · exact ⟨tied, filed, named⟩
  · exact x.elim
  rw [hosting_step]
  split_ifs with ok
  swap; · exact ⟨tied, filed, named⟩
  have me {y : State E} : update c.state i y i = y := update_self ..
  have off {y : State E} (j) (z : j ≠ i) : update c.state i y j = c.state j := update_of_ne z ..
  refine sure_map.2 ?_
  unfold Out.moved
  cases e : input (State.secrets (c.state i)) x with
  | none =>
    exact ⟨tied.after (g := g) (μ := id) (x' := .values fun _ => none) (y := (.refused, c.state i)) filed me off
        (List.Subset.refl _) ok.1 ok.2.2 (.inr rfl) .refuse .refuse (.refuse (tied.hashed i)),
      (filed.after (g := g) (l' := []) (x' := .values fun _ => none) (y := (.refused, c.state i)) me off ok.2.2 (.inr rfl)
        (fun _ _ => rfl) .refuse).1,
      named.after ok.2.2 ((congrArg (fun s : State E => s.secrets.id = i ∧ Inside s) me).mpr (named.inside i)) off nofun⟩
  | some x' =>
    refine ((((sure_listed (step_made g _ r x' l)).and (sure_listed (step_did g _ r x' l))).and
      ((sure_listed (step_went g (tied.hashed i) r x')).and (sure_listed (stays_grown _ l l (List.Subset.refl _))))).and
      (sure_plain l (step_inside (named.inside i).2 x'))).mono ?_
    rintro ⟨y, l'⟩ ⟨⟨⟨made, did⟩, went, sub⟩, a, b, d⟩
    refine ⟨tied.after filed me off sub ok.1 ok.2.2 (.inl e) made did went, (filed.after me off ok.2.2 (.inl e) did.others made).1,
      named.after ok.2.2 ((congrArg (fun s : State E => s.secrets.id = i ∧ Inside s) me).mpr
        ⟨(congrArg _ a).trans (named.inside i).1, b⟩) off fun v m => ?_⟩
    obtain ⟨o, s⟩ := y
    cases o <;> simp only [notes, List.not_mem_nil] at m
    obtain ⟨S, rid, I, msg, rfl, mem⟩ := d _ _ _ rfl
    exact ⟨_, input_sign e, (named.inside i).1 ▸ mem⟩
theorem Good.serve (p : Player F T N α) : ∀ s, Good s → Sure g (p.serve (hosting F T N call (listed F)) s) fun r => Good r.2 := by
  induction p with
  | ret a => exact fun _ => id
  | draw _ k ih => exact fun s u b _ => ih b s u
  | ask x k ih => exact fun s u => (u.move x).bind fun r e => ih _ _ e
variable (C) (A : ManyAdversary F T N)
def stage : Prog Oracle Oracle.Ans (Many × Conf F T N × Seen E) :=
  opening F T N C call >>= fun y => (A y.1).serve (hosting F T N call (listed F)) (y.2, [])
theorem sure_stage : Sure g (stage C A) fun r => Good r.2 := by
  rw [stage, opening, via_self]
  refine sure_bind.2 (sure_map.2 (sure_deal.mono ?_))
  rintro _ ⟨D, rfl, -⟩
  have no {i r x o n} : .step i r x o n ∉ (D.start F C : Conf F T N).log.events := by simp [Dealt.start]
  exact Good.serve _ (D.start F C, []) ⟨⟨fun _ => ⟨fun _ => trivial, fun _ => trivial⟩, fun _ _ _ _ _ m => (no m).elim,
      fun _ _ _ _ _ _ _ m => (no m).elim, fun _ _ _ _ _ _ _ _ _ _ _ ⟨_, _, _, m⟩ => (no m).elim, fun _ _ u => u.elim,
      fun _ _ _ _ _ m => (no m).elim, fun _ _ _ _ _ m => (no m).elim⟩, filed_start D,
    fun _ => ⟨rfl, nofun, nofun, nofun, nofun⟩, fun _ _ _ _ ⟨_, _, m⟩ => (no m).elim, fun _ _ _ ⟨_, _, _, m, _⟩ => (no m).elim⟩
theorem play_stage : fixed g ((model F T N).play C A) = (fixed g (stage C A)).map fun r => (r.1, r.2.1) := by
  have e : (model F T N).play C A = opening F T N C call >>= fun y => (A y.1).serve (model F T N).answer y.2 := by
    simp only [Model.play, opening, scheme, via_self, map_then]
  rw [e, stage, fixed_bind, fixed_bind, PMF.map_bind]
  refine congrArg _ (funext fun y => ?_)
  have onto := serve_onto (H := hosting F T N call (listed F)) (h := hosting F T N call (direct F)) (fun s => (s.1, ())) (by
    rintro (z | ⟨i, n, x⟩ | i | ⟨_, x⟩) ⟨c, l⟩
    · exact map_twice ..
    · rw [hosting_step, hosting_step]
      split_ifs
      · rw [← serve_onto (H := listed F (c.state i : State E).secrets) (fun _ => ()) (fun _ _ => map_twice ..) _ l, map_twice]
        exact map_twice ..
      · rfl
    · rfl
    · exact x.elim) (A y.1) (y.2, [])
  have := congrArg (PMF.map fun r => (r.1, r.2.1)) (serve_answer F T N g (A y.1) y.2)
  rw [← onto, fixed_map, PMF.map_comp, PMF.map_comp] at this
  exact (PMF.map_id _).symm.trans this.symm
theorem collision_eq : collision F ((toCollisionReal F T N C).run A ()) = (lazy Oracle.dist
    ((fun o => decide (∃ x ∈ o, x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2)) <$> (stage C A >>= fun r =>
      pure ((r.2.2 ×ˢ r.2.2).find? fun x => x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2))) (fun _ => none) true).toReal := by
  have e : raise (play ((toCollisionReal F T N C).first ()) (toCollisionReal F T N C).host
      (toCollisionReal F T N C).last A) = stage C A >>= fun r =>
        pure ((r.2.2 ×ˢ r.2.2).find? fun x => x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2) := by
    refine (via_play ..).trans ?_
    dsimp only [toCollisionReal]
    erw [Hop.via_map, opening_via]
    simp only [hosting_via, Hop.via_map, via_twice, via_call, via_self, Hop.via_pure]
    simp only [play, stage, map_then, then_assoc]
    rfl
  rw [collision, odds, fixed_map]
  erw [fixed_aside, e, ← lazy_map]
  rfl

/-! ## The adversary that chooses a pair -/
theorem serve_record (p : Player F T N α) (c : Conf F T N) :
    (p.serve (fun z w => (fun y => (y, record F T N w z y)) <$> call z) c.log).serve (model F T N).answer c =
      (fun r => ((r.1, r.2.log), r.2)) <$> p.serve (model F T N).answer c := by
  induction p generalizing c with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b c)
  | ask x k ih =>
    refine Eq.trans ?_ (then_map _ ((model F T N).answer x c) _).symm
    show ((model F T N).answer x c >>= fun y => ((k y.1).serve _ (record F T N c.log x y.1)).serve _ y.2) = _
    rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
    · exact congrArg (Prog.ask z) (funext fun v => ih v c)
    · rw [Model.answer]
      split_ifs
      · simp only [then_assoc]
        exact congrArg _ (funext fun _ => congrArg _ (funext fun y => ih _ ⟨c.log.add (.step i r x y.1.1.1 y.1.1.2), _, _⟩))
      · exact ih _ c
    · rw [Model.answer, if_neg (show ¬ ((model F T N).corruptible c.log i ∧ _) from fun h => h.1)]
      exact ih _ c
    · exact x.elim
theorem play_choosing : (model F T N).play C (choosing F T N C A) = (model F T N).play C A >>= fun r =>
    (fun m => (pairOf m r.1, r.2)) <$> (marks F T N r.2.log r.1.1 r.1.2.1).via (primitives F fun _ => 0) := by
  rw [Model.play, Model.play, then_assoc]
  refine congrArg _ (funext fun d => ?_)
  refine (serve_then ..).trans ((congrArg (· >>= _) (serve_record _ ⟨⟨d.1, C.toList.map .corrupt⟩, d.2.1, d.2.2⟩)).trans
    ((map_then ..).trans (congrArg _ (funext fun r => ?_))))
  refine (Proof.Text.serve_map ..).trans ?_
  rw [Proof.Text.serve_via, serve_kept (r := call) fun _ => rfl, via_self, map_twice]
theorem sure_fixed {Z : Type} {V : Z → Type} {g : (z : Z) → V z} {p : Prog Z V α} {P : α → Prop} (h : Sure g p P) :
    ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => intro _ m; exact (PMF.mem_support_pure_iff _ _).1 m ▸ h
  | draw q k ih => intro a m; obtain ⟨b, u, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b (h b u) a m
  | ask z k ih => exact ih _ h
theorem fixed_le {p q : Prog Oracle Oracle.Ans Prop} (h : Sure g p fun a => a → Sure g q id) :
    fixed g ((fun b : Prop => decide b) <$> p) true ≤ fixed g ((fun b : Prop => decide b) <$> q) true := by
  rw [fixed_map, map_true, ← avg_const (fixed g p) (fixed g (_ <$> q) true)]
  refine avg_le_avg fun a m => ?_
  by_cases u : a
  swap; · simp [u, indB]
  rw [fixed_map, map_true, ← avg_const (fixed g q) (indB _)]
  exact avg_le_avg fun b m' => by simp [u, show b from sure_fixed (sure_fixed h a m u) b m']
theorem sure_verify (pub : Table) (pk m s) : Sure g ((scheme F T N).verify pub pk m s) (· = Fine (fun y => g (.H y)) pk m s) :=
  sure_bind.1 ((yields_accepts (v := fun y => g (.H y)) (hash := fun x => call (Oracle.H x))
    (ev := fun p => Sure g p (· = Fine (fun y => g (.H y)) pk m s)) (fun _ _ => rfl) pk m s pure).mpr rfl)
theorem wins {c : Conf F T N} {l} (good : Good (c, l)) (apart : Apart F l) (a : Many) :
    Sure g ((model F T N).oneMore (answered F T N) a c) fun b => b → Sure g
      ((marks F T N c.log a.1 a.2.1).via (primitives F fun _ => 0) >>= fun m => unmarked F T N (pairOf m a).1 c >>= fun u =>
        twice F T N (pairOf m a) c >>= fun v => pure (u ∨ v)) id := by
  obtain ⟨h, msg, L⟩ := a
  refine (sure_mapM (sure_verify c.log.pub h.key msg) L).next fun ⟨ok, nd, safe, long⟩ => (sure_marks ..).next ?_
  obtain ⟨m, m', win⟩ := pair_wins (g := g) good.1 good.2.2 apart nd long
  have fine s (u : s ∈ L) := ok _ (List.mem_map_of_mem u)
  have valid {s} : Sure g ((model F T N).valid c.log 4 ⟨h, msg, s⟩) (· = (Fine (fun y => g (.H y)) h.key msg s ∧
    (model F T N).Protects c.log true h)) := (sure_verify ..).next rfl
  refine sure_bind.2 (valid.next ((sure_marks ..).next (sure_bind.2 (valid.next ((sure_verify ..).next ?_)))))
  exact win.imp (fun u => ⟨⟨fine _ m, safe⟩, u⟩) fun u => ⟨⟨fine _ m, safe⟩, fine _ m', u⟩
theorem more_le : forgeMore F T N C A ≤
    forgeStrong F T N C (choosing F T N C A) + collision F ((toCollisionReal F T N C).run A ()) := by
  rw [forgeMore, forgeStrong, adv_eq, adv_eq, collision_eq, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  refine (lazy_le Oracle.dist _ _ _ 1 0 fun g => ?_).trans_eq (by rw [one_mul, add_zero])
  rw [one_mul, add_zero, Model.game, Model.game, play_choosing, then_assoc, then_map, then_map, then_map, fixed_bind, fixed_bind,
    fixed_bind, bind_true, bind_true, bind_true, play_stage, avg_map, avg_map, ← Hyb.avg_add]
  refine avg_le_avg fun r m => ?_
  by_cases apart : Apart F r.2.2
  · refine le_add_right ((fixed_le (wins (sure_fixed (sure_stage C A) r m) apart r.1)).trans_eq ?_)
    rw [comp_apply, map_then]
  refine le_add_left ((PMF.coe_le_one ..).trans (le_of_eq (Eq.symm ?_)))
  simp only [Apart, not_forall] at apart
  obtain ⟨a, ha, b, hb, hit, ne⟩ := apart
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome
    (p := fun x : HashInput E × HashInput E => decide (x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2))).2
    ⟨(a, b), List.mem_product.2 ⟨ha, hb⟩, decide_eq_true ⟨ne, hit⟩⟩)
  exact (congrArg (PMF.pure · true) (decide_eq_true ⟨p, hp, of_decide_eq_true (List.find?_some
    (p := fun x : HashInput E × HashInput E => decide (x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2)) hp)⟩)).trans (PMF.pure_apply_self _)

/-! ## Its calls -/
theorem calls_record {β : Type} {k : α × Log (scheme F T N) → Player F T N β} (p : Player F T N α)
    (one : ∀ r, Law.Calls Move.isOracle (k r) (2 + 8960 * steps F T N r.2)) (two : ∀ r, Law.Calls (!Move.isOracle ·) (k r) 0) :
    ∀ w q M, Law.Calls Move.isOracle p q → Law.Calls (!Move.isOracle ·) p M →
      let p' := p.serve (fun z w => (fun y => (y, record F T N w z y)) <$> call z) w >>= k
      Law.Calls Move.isOracle p' (q + 2 + 8960 * (M + steps F T N w)) ∧ Law.Calls (!Move.isOracle ·) p' M := by
  induction p with
  | ret a => exact fun w q M _ _ => ⟨Law.calls_mono (one (a, w)) (by dsimp only; omega), Law.calls_mono (two _) M.zero_le⟩
  | draw _ f ih => exact fun w q M a b => ⟨fun y m => (ih y w q M (a y m) (b y m)).1, fun y m => (ih y w q M (a y m) (b y m)).2⟩
  | ask x f ih =>
    intro w q M ⟨a, a'⟩ ⟨b, b'⟩
    refine ⟨⟨a.trans (by omega), fun y => Law.calls_mono (ih y _ _ _ (a' y) (b' y)).1 ?_⟩, b, fun y => (ih y _ _ _ (a' y) (b' y)).2⟩
    have grow : steps F T N (record F T N w x y) ≤ steps F T N w + (!x.isOracle).toNat := by
      unfold record
      split
      exacts [(List.countP_cons_of_pos rfl).le, Nat.le_add_right ..]
    dsimp only at b ⊢
    omega
end Graupel.Control.More
namespace Graupel.Control
open Common Common.Threshold Graupel.Proof.Hops.Tool Graupel.Control.More
theorem moreFromStrong : MoreFromStrong := fun E F T N C A => ⟨more_le C A, fun qH M x a b => by
  have start : Marked.Up.steps F T N ⟨x.1, C.toList.map .corrupt⟩ = 0 := List.countP_eq_zero.2 fun e m => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact Bool.false_ne_true
  have cost (w : Log (scheme F T N)) h msg := calls_via (c' := fun _ => true) (k := 1) (r := primitives F fun _ => 0)
    (Marked.Up.calls_marks F T N (c := fun | .oracle _ => true | _ => false) (j := 1) (fun _ _ _ _ => le_rfl) w h msg) (by
      rintro (z | _ | _); exacts [calls_call _ le_rfl, calls_pure _, calls_pure _])
  have := calls_record (k := fun r => (pairOf · r.1) <$>
      ((marks F T N r.2 r.1.1 r.1.2.1).via (primitives F fun _ => 0)).via fun z => call (Move.oracle z)) (A x)
    (fun r => Law.calls_map.2 (Law.calls_mono (calls_via (k := 1) (cost ..) fun _ => calls_call _ le_rfl) (by omega)))
    (fun r => Law.calls_map.2 (Law.calls_mono (calls_via (k := 0) (cost ..) fun _ => calls_call _ le_rfl) (by omega)))
    ⟨x.1, C.toList.map .corrupt⟩ qH M a b
  rwa [start] at this⟩
end Graupel.Control
