import Common.Threshold.Proof.Coordinated
import Common.Hops.Proof.Basic
/-! # A network that hands valid public values to the coordinator reaches a signature -/
noncomputable section
namespace Common.Threshold.Coordinated
open Classical Function
variable {τ : Types} {O X α : Type} {RO : O → Type} {S : Scheme τ O RO} {F : S.Forming X} {M : Model S} {w : Log F.scheme}

theorem clean_eq : w.Clean = w.strip.Clean := by
  funext c; simp only [Log.Clean, Log.Party, corrupt_iff]; rfl
theorem live_iff (h : Tidy w) {b p r} : (M.coordinated F).Live w b p r ↔ M.Live w.strip b p r := by
  simp only [Model.Live, Log.Ready, Log.Serves, Log.Holds, Model.Fitting, Log.Party, corrupt_iff, started_iff, clean_eq, approved_eq,
    echoed_eq h, protects_iff h, line_iff h, fun i n x => noted_iff h (i := i) (n := n) (z := .key x) id,
    fun i n x => noted_iff h (i := i) (n := n) (z := .erased x) id]
  rfl
theorem sort_map {In : Type} (y : Command τ ⊕ In) : sortInput (X := X) (y.map id .inl) = .inl y := by cases y <;> rfl
theorem lift_back (p : Prog (Move S) Move.Reply α) (s) : Prod.fst <$> (p.via F.lift).serve F.answer s = p := by
  induction p generalizing s with
  | ret a => rfl
  | draw q f ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x f ih =>
    show Prod.fst <$> ((F.lift x >>= fun r => (f r).via F.lift).serve F.answer s) = _
    rw [serve_seq, _root_.map_bind]
    simp only [ih]
    cases x with
    | corrupt i =>
      simp only [Scheme.Forming.lift, serve_map, serve_call, Scheme.Forming.answer, bind_map_left, Option.map_map]
      exact congrArg (Prog.ask _) (funext fun r => by cases r <;> rfl)
    | step i n y => simp only [Scheme.Forming.lift, serve_call, Scheme.Forming.answer, sort_map, bind_map_left]; rfl
    | _ => rfl
/-- No last step has run, and each machine knows the public output of the set-up. -/
def Early (c : Config F.scheme) : Prop :=
  (∀ i n x o l, .step i n x o l ∈ c.log.events → ∃ y, sortInput x = .inl y) ∧ ∀ i, (c.state i).2.1 = c.log.pub
theorem Early.tidy {c : Config F.scheme} (h : Early c) : Tidy c.log := fun _ _ _ _ _ _ m e => by
  obtain ⟨_, u⟩ := h.1 _ _ _ _ _ m; cases u.symm.trans e
theorem lift_early (x : Move S) (c : Config F.scheme) (h : Early c) :
    Leaves (fun r => Early r.2) ((F.lift x).serve (M.coordinated F).answer c) := by
  have any {β : Type} (p : Prog O RO β) : Leaves (fun _ => True) p := Leaves.of_forall (fun _ => trivial) p
  cases x with
  | oracle z => exact fun _ => h
  | ideal who z =>
    rw [Scheme.Forming.lift, serve_call, Model.answer]; split_ifs; exacts [Leaves.map _ ((any _).mono fun _ _ => h), h]
  | corrupt i =>
    rw [Scheme.Forming.lift, serve_map, serve_call, Model.answer]; split_ifs
    exacts [⟨fun _ _ _ _ _ m => h.1 _ _ _ _ _ ((List.mem_cons.1 m).resolve_left nofun), h.2⟩, h]
  | step i n y =>
    rw [Scheme.Forming.lift, serve_call, Model.answer]; split_ifs
    swap; · exact h
    intro k
    show Leaves _ (((F.scheme.step i n _ k (c.state i)).serve (F.scheme.link c.log.Corrupt i) c.shared).bind _)
    simp only [sort_map, serve_map]
    refine Leaves.bind (P := fun r => r.1.2.2.1 = c.log.pub) (Leaves.map _ ((any _).mono fun r _ => ?_)) fun r v =>
      ⟨fun i' n' x' o l m => (List.mem_cons.1 m).elim (fun v => by cases v; exact ⟨_, sort_map y⟩) (h.1 _ _ _ _ _), fun j => ?_⟩
    · rcases y with (_ | _ | _ | _ | _) | _ <;> exact h.2 i
    · by_cases u : j = i
      exacts [by subst u; simpa [Log.add] using v, by simpa [u, Log.add] using h.2 j]
theorem le_draw {Q β : Type} {R : Q → Type} {p q : Prog Q R Prop} (d : PMF β) (h : p.Le q) : p.Le (.draw d fun _ => q) := fun σ k s => by
  simp only [lawWith, PMF.bind_const]; exact h σ k s

theorem le_seq {Q β : Type} {R : Q → Type} {P : β → Prop} {p : Prog Q R β} {k k' : β → Prog Q R Prop} (hp : Leaves P p)
    (hk : ∀ a, P a → (k a).Le (k' a)) : (p >>= k).Le (p >>= k') := Prog.Le.bind_leaves hp hk
theorem answer_start (idle : ∀ i n r c s, S.step i n (.inl (.coordinate r)) c s = pure ((F.quiet, []), s)) {c : Config F.scheme} {i n r}
    (hon : ¬ c.log.Corrupt i) (ok : M.allows c.log.strip i n (.inl (.coordinate r))) (new : ∀ t, ¬ c.log.Started i n t) :
    (M.coordinated F).answer (.step i n (.inl (.coordinate r))) c = .draw S.coins fun _ => .ret (some (F.quiet, []),
      ⟨c.log.add (.step i n (.inl (.coordinate r)) F.quiet []), update c.state i ((c.state i).1, (c.state i).2.1, (n, r) :: (c.state i).2.2), c.shared⟩) := by
  rw [Model.answer, if_pos ⟨hon, fun y e => by cases e; exact ok, fun _ => new⟩]
  refine congrArg (Prog.draw S.coins) (funext fun k => ?_)
  show ((_ <$> S.step i n (.inl (.coordinate r)) k (c.state i).1).serve _ c.shared).bind _ = _
  rw [idle]; rfl
theorem answer_last {c : Config F.scheme} {i n x} (hon : ¬ c.log.Corrupt i) :
    (M.coordinated F).answer (.step i n (.inr (.inr x))) c = .draw S.coins fun _ => (fun l => (some (F.quiet, l),
      ⟨c.log.add (.step i n (.inr (.inr x)) F.quiet l), c.state, c.shared⟩)) <$> F.notes (c.state i).2 n x := by
  rw [Model.answer, if_pos ⟨hon, nofun, nofun⟩]
  refine congrArg (Prog.draw S.coins) (funext fun k => ?_)
  show ((_ <$> onOracles (F.notes (c.state i).2 n x)).serve (F.scheme.link c.log.Corrupt i) c.shared) >>= _ = _
  rw [serve_map, serve_oracles _ _ fun _ _ => rfl]
  simp only [bind_pure_comp, Functor.map_map, update_eq_self]
theorem last_steps (idle : ∀ i n r c s, S.step i n (.inl (.coordinate r)) c s = pure ((F.quiet, []), s)) (d : Delivery τ X)
    (c : Config F.scheme) (h : Early c) : (M.servable F d (split c).2).Le
      ((call (Move.step (S := F.scheme) d.session.i d.session.run (.inl (.coordinate d.request))) >>= fun _ =>
        call (Move.step (S := F.scheme) d.session.i d.session.run (.inr (.inr d.input))) >>= fun _ =>
          pure (d.session, d.request)).serve (M.coordinated F).answer c >>= fun r => (M.coordinated F).delivered r.1 r.2) := by
  obtain ⟨p, r, x⟩ := d
  by_cases u : (∀ y o l, .step p.i p.run y o l ∉ c.log.strip.events) ∧ M.allows c.log.strip p.i p.run (.inl (.coordinate r)) ∧
    M.Live (c.log.strip.add (.step p.i p.run (.inl (.coordinate r)) F.quiet [])) true p r
  swap
  · refine Prog.Never.le (Prog.Never.bind (Leaves.of_forall (fun z => ?_) _)) _
    cases z <;> first | exact Prog.Never.ret id | exact Prog.Never.bind (Leaves.of_forall (fun _ => Prog.Never.ret fun v => u v.2) _)
  have hon : ¬ c.log.Corrupt p.i := fun v => u.2.2.1 (List.mem_cons_of_mem _ (corrupt_iff.2 v))
  have none {y o l} : Event.step p.i p.run y o l ∉ c.log.events := fun m => by
    obtain ⟨z, e⟩ := h.1 _ _ _ _ _ m; exact u.1 z o l (mem_strip.2 (.inr ⟨_, _, _, _, _, _, rfl, e, m⟩))
  have notes : c.log.notes p.i p.run = [] := List.flatMap_eq_nil_iff.2 fun e m => by
    rcases e with ⟨j, n, y, o, l⟩ | _
    · exact if_neg fun ⟨a, b⟩ => by subst a b; exact none m
    · rfl
  simp only [serve_seq, serve_call, serve_pure, LawfulMonad.bind_assoc, pure_bind]
  rw [answer_start idle hon u.2.1 fun t ⟨_, _, m⟩ => none m, Prog.draw_seq]
  refine le_draw _ ?_
  rw [Prog.ret_seq, answer_last fun v => hon (by rcases List.mem_cons.1 v with e | e; exacts [(nomatch e), e]), Prog.draw_seq]
  refine le_draw _ ?_
  simp only [update_self, Scheme.Forming.notes, List.lookup_cons_self, Option.elim, h.2 p.i, bind_map_left, Model.servable, split]
  rw [show c.log.strip.pub = c.log.pub from rfl]
  refine le_seq (notes_final_one c.log.pub r x) fun z f => ?_
  have tidy : Tidy ((c.log.add (.step p.i p.run (.inl (.coordinate r)) F.quiet [])).add (.step p.i p.run (.inr (.inr x)) F.quiet [z])) :=
    fun _ _ _ _ _ _ m e => by
      rcases List.mem_cons.1 m with v | m
      · cases v; exact fun _ m => List.mem_singleton.1 m ▸ f
      rcases List.mem_cons.1 m with v | m
      · cases v; cases e
      · exact h.tidy _ _ _ _ _ _ m e
  cases z with
  | signature σ =>
    have n : ((c.log.add (.step p.i p.run (.inl (.coordinate r)) F.quiet [])).add
        (.step p.i p.run (.inr (.inr x)) F.quiet [.signature σ])).notes p.i p.run = [.signature σ] := by
      unfold Log.notes at notes ⊢; simp [Log.add, notes]
    have e : (M.coordinated F).delivered (p, r) ⟨(c.log.add (.step p.i p.run (.inl (.coordinate r)) F.quiet [])).add
        (.step p.i p.run (.inr (.inr x)) F.quiet [.signature σ]), update c.state p.i ((c.state p.i).1, c.log.pub, (p.run, r) :: (c.state p.i).2.2),
        c.shared⟩ = S.verify c.log.pub r.share.key r.msg σ >>= fun v => pure ((M.coordinated F).Live ((c.log.add (.step p.i p.run (.inl (.coordinate r))
          F.quiet [])).add (.step p.i p.run (.inr (.inr x)) F.quiet [.signature σ])) true p r ∧ ∃ y ∈ [v], y) := by
      simp only [Model.delivered, Log.signed, n, List.mapM_cons, List.mapM_nil, LawfulMonad.bind_assoc, pure_bind]; rfl
    rw [e]
    refine le_seq (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _) fun v _ => Prog.Le.ret fun a => ⟨?_, v, List.mem_singleton.2 rfl, a.1⟩
    rw [live_iff tidy, strip_add_right rfl, strip_add_left rfl]; exact u.2.2
  | _ => exact Prog.Never.le (p := .ret False) (Prog.Never.ret id) _
theorem delivers : CoordinatorDelivers := fun τ O X RO S F M E C N idle => by
  refine Prog.Le.pr E ?_
  unfold Model.game Model.play
  simp only [LawfulMonad.bind_assoc, bind_map_left]
  refine le_seq (p := S.setup) (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _) fun ⟨pub, st, sh⟩ _ => ?_
  let c : Config F.scheme := ⟨⟨pub, C.toList.map .corrupt⟩, fun i => (st i, pub, []), sh⟩
  have e : (split c).2 = ⟨⟨pub, C.toList.map .corrupt⟩, st, sh⟩ := by
    simp only [split, c, Log.strip, List.filterMap_map, comp_def, List.filterMap_eq_map']
  have := serve_split (M := M) ((N (pub, fun i => if i ∈ C then some (st i) else none)).via F.lift) c
  rw [lift_back, e] at this
  have i : (fun i => (if i ∈ C then some (st i, pub, ([] : List (ℕ × Request τ))) else none).map Prod.fst) =
      fun i => if i ∈ C then some (st i) else none := funext fun i => by split_ifs <;> rfl
  simp only [Scheme.Forming.deliver, i, this, bind_map_left]
  rw [serve_seq, LawfulMonad.bind_assoc]
  refine le_seq (P := fun r => Early r.2) ?_ fun ⟨d, g⟩ h => last_steps idle d g h
  rw [serve_via]
  exact Leaves.serve (B := Early) _ lift_early _ c ⟨fun _ _ _ _ _ m => by simp [c] at m, fun _ => rfl⟩

theorem answer_calls {w : ℕ} (few : ∀ l k x, Law.Calls (fun _ => true) (F.notes l k x) w) (x : Move F.scheme) (s) :
    Law.Calls Move.isOracle (F.answer x s) (x.isOracle.toNat + w * (!x.isOracle).toNat) ∧
      Law.Calls (!Move.isOracle ·) (F.answer x s) (!x.isOracle).toNat := by
  cases x with
  | oracle z => exact ⟨⟨Nat.le_add_right .., fun _ => trivial⟩, le_rfl, fun _ => trivial⟩
  | ideal c z => exact ⟨⟨Nat.zero_le _, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩
  | corrupt i => exact ⟨⟨Nat.zero_le _, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩
  | step i n x =>
    rw [Scheme.Forming.answer]
    rcases sortInput x with y | y
    · exact ⟨⟨Nat.zero_le _, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩
    dsimp only; split_ifs
    · exact ⟨trivial, trivial⟩
    exact ⟨fun _ _ => Hop.calls_le (p := (F.notes (s.2 i) n y).via _) (Hop.calls_via (k := 1) (few _ _ _) fun _ => Hop.calls_call _ le_rfl) (m := 0) (fun _ => trivial) (by simp [Move.isOracle]),
      fun _ _ => Hop.calls_le (p := (F.notes (s.2 i) n y).via _) (Hop.calls_via (k := 0) (few _ _ _) fun _ => Hop.calls_call _ le_rfl) (m := 0) (fun _ => trivial) (by simp)⟩
theorem serve_calls {w : ℕ} (few : ∀ l k x, Law.Calls (fun _ => true) (F.notes l k x) w) (p : Prog (Move F.scheme) Move.Reply α) (s) {n m : ℕ}
    (a : Law.Calls Move.isOracle p n) (b : Law.Calls (!Move.isOracle ·) p m) :
    Law.Calls Move.isOracle (p.serve F.answer s) (n + w * m) ∧ Law.Calls (!Move.isOracle ·) (p.serve F.answer s) m := by
  induction p generalizing s n m with
  | ret _ => exact ⟨trivial, trivial⟩
  | draw q k ih => exact ⟨fun v h => (ih v s (a v h) (b v h)).1, fun v h => (ih v s (a v h) (b v h)).2⟩
  | ask x k ih =>
    have a1 := a.1; have b1 : (!x.isOracle).toNat ≤ m := b.1
    refine ⟨Hop.calls_le (answer_calls few x s).1 (fun r => (ih r.1 r.2 (a.2 _) (b.2 _)).1) ?_,
      Hop.calls_le (answer_calls few x s).2 (fun r => (ih r.1 r.2 (a.2 _) (b.2 _)).2) (by dsimp only; omega)⟩
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le b1
    dsimp only
    rw [Nat.add_sub_cancel_left, Nat.mul_add]; omega
theorem stripCounts : StripCounts := fun τ O X α RO S F C A w n m few a b ⟨pub, st⟩ =>
  let h := serve_calls few (A (pub, fun i => (st i).map (·, pub, []))) (⟨pub, C.toList.map .corrupt⟩, fun _ => (pub, [])) (a _) (b _)
  ⟨Law.calls_map.2 h.1, Law.calls_map.2 h.2⟩
end Common.Threshold.Coordinated
