import Graupel.Adaptive.Quantum.Proof.Strong.JoinNotes
/-! # The strong forms: padded messages are formed from sums, and each listed point is noted -/
noncomputable section
namespace Graupel.Falls.Wide.Pointed
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Scene
open Graupel.Adaptive.Strong (Note Taken noting openly against)
open Graupel.Falls.Wide.Steady (eagerExtra Cache eager)
open Graupel.Falls.Wide.Steady.Join (Bare noted code extra)
open Graupel.OneMore (unpack)
open Graupel.Release.Marks (Points steerAt pointOf)
open scoped ENNReal
variable {E : Evaluator} {α : Type} {Z : Type} {R : Z → Type} {r : Runs R}

def againstV (t : (z : Top) → z.Ans engine) (pk : PK) (spent : Bytes → Prop) (o : Output) : Bool :=
  o.elim false fun f => decide (∃ e ∈ unpack f.2.ct, ¬ spent (digestV t pk f.1 ++ w1Encode e.1))
theorem run_against {t : (z : Top) → z.Ans engine} {up : (z : Top) → Prog Z R (z.Ans engine)} (h : ∀ z, Plain z → r.run (up z) (t z)) (pk spent o) :
    r.run ((against pk spent o).via up) (againstV t pk spent o) := by
  cases o with
  | none => exact r.ret _
  | some f => exact r.seq (h _ trivial) (r.seq (h _ trivial) (r.ret _))
theorem run_steerAt (G : Scene E) {up : (z : Top) → Prog Z R (z.Ans engine)} (h : ∀ z, Plain z → r.run (up z) (G.top z)) (mu w) :
    r.run (steerAt up G.P.T.A mu w) (steerV G.top G.P.T.A mu w, pointV G mu w) :=
  r.seq (r.each fun _ => run_hash h _) (r.map _ (r.each fun _ => r.map _ (run_hash h _)))
theorem via_each {Z' β : Type} {V : Z' → Type} (k : (z : Z') → Prog Z R (V z)) : ∀ {n : ℕ} (f : Fin n → Prog Z' V β),
    (each n f).via k = each n fun i => (f i).via k
  | 0, _ => rfl
  | _ + 1, f => by simp only [each, Hop.via_bind, via_each k fun i => f i.succ]; rfl
/-- The value of the layer's own code after a pick. -/
theorem run_point (G : Scene E) {r : Runs (Two (Wide.Call.Reply (E := E)) Nothing)} (c : Seals') (B : Fixed E) (a o x μ)
    (hash : ∀ y, r.run (Falls.wide (.ora (.inl (.H y)))) (hashV G.top y))
    (read : ∀ k n, r.run (Falls.wide (.ora (.inl (.wCommit (B.rid G.P) a k n))))
      ((readV G c (.w (B.rid G.P) a k) n).1, (readV G c (.w (B.rid G.P) a k) n).2.2)) :
    r.run (openly G.F (pointOf G.P.T.A μ B.t.signers (B.rid G.P) x o a)) (noteV G c B a o x μ) := by
  let y (k : Party) := readV G c (.w (B.rid G.P) a k) ((o a k).getD 0)
  simp only [openly, pointOf, openAll, Hop.via_bind, Hop.via_map, via_each]
  refine r.seq (r.map _ (r.each (v := fun k => if k ∈ B.t.signers then some ((y k).1, (y k).2.2) else none) fun k => ?_)) ?_
  · split_ifs; exacts [r.map _ (read ..), r.ret _]
  have e : (∀ k ∈ B.t.signers, (if k ∈ B.t.signers then some ((y k).1, (y k).2.2) else none).map (·.1) = (x a).2 k) ↔
      ∀ k ∈ B.t.signers, some (y k).1 = (x a).2 k := forall₂_congr fun k i => by rw [if_pos i]; rfl
  unfold noteV
  by_cases q : ∀ k ∈ B.t.signers, some (y k).1 = (x a).2 k
  swap; · rw [if_neg (mt e.1 q), if_neg q]; exact r.ret _
  rw [if_pos (e.2 q), if_pos q]
  simp only [Hop.via_bind, via_each, Hop.via_pure, Hop.via_map]
  rw [sum_congr rfl (g := fun k => (y k).2.2) fun k i => by rw [if_pos i]; rfl]
  exact r.seq (r.each fun _ => hash _) (r.seq (r.each fun _ => r.map _ (hash _)) (r.ret _))
theorem free_all {Q : Type} {V : Q → Type} (p : Prog Q V α) : Free (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨trivial, ih⟩
/-- The state of the layer noting after a request, on the commitments c. -/
def notes (G : Scene E) (c : Seals') (s : Table × Taken E × List (Note E)) : (x : Wide.Call E) → x.Reply → Table × Taken E × List (Note E)
  | .ask j B x I _, r => (s.1, r.elim s.2.1 fun μ j' B' a => if j' = j ∧ B' = B ∧ a ∈ I then some (x, μ) else s.2.1 j' B' a, s.2.2)
  | .steer j B a o, r => match r, s.2.1 j B a with
    | some (some _), some y => (s.1, s.2.1, (noteV G c B a o y.1 y.2).toList.map (j, B, a, o, ·) ++ s.2.2)
    | _, _ => s
  | _, _ => s
theorem notes_step {G : Scene E} {m m' : Memory E} {s p c} {x : Wide.Call E} {r : x.Reply} (h : Ghost G (Adds x r) m' s p c)
    (k : Shows G m m' s p x r) (T : Table) : let n := notes G s.seals (T, fun k B a => (m.tries k B a).asked.map fun w => (w.1.x, w.1.μ), c) x r
    n.1 = T ∧ (n.2.1 = fun k B a => (m'.tries k B a).asked.map fun w => (w.1.x, w.1.μ)) ∧ Ghost G (fun _ _ _ _ => False) m' s p n.2.2 := by
  cases x
  case ask => exact ⟨rfl, k.symm, h⟩
  case steer j B a o =>
    by_cases q : ∃ c, r = some (some c)
    swap
    · have e : ∀ n : Table × Taken E × List (Note E), notes G s.seals n (.steer j B a o) r = n := fun n => by
        rcases r with _ | _ | c; exacts [rfl, rfl, absurd ⟨c, rfl⟩ q]
      simp only [e]
      exact ⟨trivial, k.1.symm, h.freed, h.point, fun k B a o c u => (h.notes k B a o c u).imp_left fun v => q v.2.2.2.2⟩
    obtain ⟨c', rfl⟩ := q
    obtain ⟨y, z, e1, e2, e3⟩ := k.2 c' rfl
    simp only [notes, show (m.tries j B a).asked.map _ = _ from e1, e2]
    refine ⟨trivial, k.1.symm, h.freed, h.point, fun k B' a' o' c u => .inr ((h.notes k B' a' o' c u).elim ?_ fun ⟨z, v, d⟩ =>
      ⟨z, List.mem_append_right _ v, d⟩)⟩
    rintro ⟨rfl, rfl, rfl, rfl, -⟩
    exact ⟨z, List.mem_append_left _ (List.mem_singleton_self _), e3⟩
  all_goals exact ⟨rfl, k.symm, h⟩
variable (F : Primitives E) (n N : ℕ)
set_option maxRecDepth 4000 in
theorem worth (n1 : 1 ≤ n) (g junk) (B) :
    ((Game.fix (Strong.idealPads F n N Strong.noted) (seen g junk)).under (noting F n N) (·.elim)).worth B ≤
      (((Strong.sums E n).fix (lowT g)).under (eager F n N) (ownT g)).worth B := by
  let G (κ) : Scene E := ⟨F, n, N, κ, g, junk⟩
  let L := Game.fix (Strong.idealPads F n N Strong.noted) (seen g junk)
  let M := (Strong.sums E n).fix (lowT g)
  let T : (y : Empty ⊕ Sums.Cell) → Two Nothing Sums.Cell.Ans y := fun | .inl e => e.elim | .inr z => lowT g z
  have raised {α : Type} (p : Prog (Empty ⊕ Sums.Cell) (Two Nothing Sums.Cell.Ans) α) : fixed (lowT g) (raise p) = fixed T p := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg q.bind (funext ih)
    | ask y k ih => rcases y with e | z; exacts [e.elim, ih _]
  have ups (κ z) (_ : Plain z) : (onTable T).run (call (Sum.inr (Sum.inl z))) ((G κ).top z) := rfl
  have host (κ x t p) : M.host x ((κ, t), p) = (star (G κ) x (t, p)).map fun r => (r.1, (κ, r.2.1), r.2.2) := by
    have a : fixed T ((Sums.sums E n true).host x (κ, t)) = ((G κ).sums x t).map fun r => (r.1, κ, r.2) := by
      refine (raised _).symm.trans ?_
      rw [Scene.sums, ← low_eq, ← fixed_map]; exact congrArg (fixed _) (raise_lower _)
    refine (raised _).trans ((fixed_bind ..).trans ((congrArg (PMF.bind · _) a).trans ((PMF.bind_map ..).trans
      (Eq.trans (congrArg _ (funext fun ⟨y, t'⟩ => ?_)) (PMF.map_comp ..).symm))))
    refine (onTable T).map (a := next (G κ) t t' p x y) _ ?_
    rcases x with _ | _ | x | _ | _ | _ | _ | _
    case moment =>
      cases y; · exact (onTable T).ret _
      exact (onTable T).seq (run_digest (ups κ) ..) ((onTable T).map _ (run_steerAt (G κ) (ups κ) ..))
    all_goals exact (onTable T).ret _
  have lift (κ) {α : Type} (p : Wide.Below α) (w : Low × Points) : lawWith (Up.beside (ownT g) M.host) p ((κ, w.1), w.2) =
      (lawWith (under (G κ)) p w).map fun r => (r.1, (κ, r.2.1), r.2.2) := by
    refine (lawWith_abs (fun w : Low × Points => ((κ, w.1), w.2)) (fun y t => ?_) p w).symm
    rcases y with x | z
    · exact (host ..).symm
    · exact (PMF.pure_map ..).trans (by rw [← own_eq]; rfl)
  have left (κ x s) : L.host x (κ, s) = (fixed (G κ).left (Steady.serve (G κ).P (code (G κ)) (extra (G κ)) x s)).map fun r => (r.1, κ, r.2) :=
    (fixed_raise (G κ) _).trans (fixed_map ..)
  let H := Up.beside (V := Nothing) (·.elim) L.host
  have asked (x) (s : L.σ) : lawWith H (Falls.wide x) s = L.host x s := lawWith_call ..
  have point (κ m w v B a o x μ) : lawWith H (openly F (pointOf (G κ).P.T.A μ B.t.signers (B.rid (G κ).P) x o a)) (κ, m, w, v) =
      .pure (noteV (G κ) w.seals B a o x μ, κ, m, w, v) := by
    refine run_point (G κ) (r := onHost H (κ, m, w, v)) w.seals B a o x μ (fun y => ?_) fun k u => ?_
    · exact (asked ..).trans ((left ..).trans ((congrArg (PMF.map _) ((G κ).L.map _ ((G κ).left_top (.inl (.inl (.inl (.h y)))) trivial))).trans (PMF.pure_map ..)))
    refine (asked ..).trans ((left ..).trans ((congrArg (PMF.map _) ((G κ).L.map _ ((G κ).L.map
      (a := readV (G κ) w.seals (.w (B.rid (G κ).P) a k) u) _ ?_))).trans (PMF.pure_map ..)))
    show (G κ).L.run (w.seals.read _ _ _) _
    unfold readV Commit.State.read
    cases w.seals.place _ u; exacts [(G κ).L.ret _, rfl]
  have fin (o ns κ m w v) : ∃ d : Bool, (d → ¬ Steady.Join.Dead m w) ∧ (L.under (noting F n N) (·.elim)).fin o (ns, κ, m, w, v) =
      PMF.pure (againstV (G κ).top κ.1.table.pk (fun z => ∃ k B a s, (k, B, a, s, z) ∈ ns.2.2 ∧ Strong.Freed (G κ).P κ m B a s ∧
        IsLeast {j | j ∈ B.t.signers ∧ j ∉ m.book.marked} k) o && d) true := by
    have key (p) (b d : Bool) (h : (G κ).L.run p b) : fixed (seen g junk) (raise ((· && d) <$> p)) true = PMF.pure (b && d) true :=
      congrArg (· true) ((fixed_raise (G κ) _).trans ((G κ).L.map _ h))
    exact ⟨_, fun c d => let c := @of_decide_eq_true (¬ m.bad ∧ ¬ m.book.bad ∧ ¬ w.seals.clash ∧ ¬ w.pads.1.bad) (_) c
      d.elim c.1 fun d => d.elim c.2.1 c.2.2.1, (val_ret ..).trans (key _ _ _ (run_against (G κ).left_top κ.1.table.pk _ o))⟩
  refine worth_le _ _ (fun (s : (Table × Taken E × List (Note E)) × Dealt × Memory E × Bare E × Cache)
      (t : (Table × Memory E × Store E × Cache) × (Dealt × Low) × Points) => ∃ l u v p,
      t = ((.above s.2.1.1.table, { s.2.2.1 with freed := l }, u, s.2.2.2.2), (s.2.1, v), p) ∧ s.1.1 = .above s.2.1.1.table ∧
      (s.1.2.1 = fun k B a => (s.2.2.1.tries k B a).asked.map fun w => (w.1.x, w.1.μ)) ∧ (G s.2.1).Inv s.2.2.1 (noted s.2.2.2.1) u v ∧
      Ghost (G s.2.1) (fun _ _ _ _ => False) s.2.2.1 u p s.1.2.2) 
    (fun s : (Table × Taken E × List (Note E)) × Dealt × Memory E × Bare E × Cache => Steady.Join.Dead s.2.2.1 s.2.2.2.1) ?_ ?_ ?_ ?_ ?_ B
  · intro x ⟨ns, s⟩ d r u
    obtain ⟨r₀, u₀, rfl⟩ := (PMF.mem_support_map_iff ..).1 u
    clear u
    refine ((free_all _).holds (H := H) (T := fun s : Dealt × Memory E × Bare E × Cache => Steady.Join.Dead s.2.1 s.2.2.1) ?_ s d r₀ u₀).2
    rintro (x | e) - ⟨κ, m, w, v⟩ d r u
    swap; · exact e.elim
    obtain ⟨r', u', rfl⟩ := (PMF.mem_support_map_iff ..).1 ((congrArg (r ∈ PMF.support ·) (left κ x (m, w, v))).mp u)
    exact Steady.Join.dead_stays (G := G κ) x d v r' u'
  · intro o ⟨ns, κ, m, w, v⟩ d
    obtain ⟨b, c, e⟩ := fin o ns κ m w v
    rw [e, Bool.eq_false_iff.2 fun h => c h d, Bool.and_false]
    exact PMF.pure_apply_of_ne false true nofun
  · let top (z : Top) := g (.top z)
    have e (κ : Dealt) : L.first = (fixed top (Two.Up.start engine)).bind fun κ => (unif _).bind fun a =>
        .pure (κ.table.toPublic, (κ, shares n (ringElement κ.x') a), .start, .start (.start, fun _ => none, 0) (), 0) := by
      refine (fixed_raise (G κ) _).trans ((fixed_map ..).trans ((congrArg (PMF.map _) ((fixed_bind ..).trans rfl)).trans ?_))
      exact (PMF.map_bind ..).trans (congrArg _ (funext fun _ => (PMF.map_bind ..).trans (congrArg _ (funext fun _ => PMF.pure_map ..))))
    have e' : M.first = (fixed top (Two.Up.start engine)).bind fun κ => (unif _).bind fun a =>
        .pure (κ.table.toPublic, ((κ, shares n (ringElement κ.x') a), .start, []), .start) := by
      have a : ((Sums.sums E n true).fix (lowT g)).first = (fixed top (Two.Up.start engine)).bind fun κ => (unif _).bind fun a =>
        .pure (κ.table.toPublic, (κ, shares n (ringElement κ.x') a), .start, []) := (Up.first_on ..).trans ((fixed_bind ..).trans rfl)
      refine (raised _).trans ((fixed_map ..).trans ((congrArg (PMF.map _) ((raised _).symm.trans a)).trans ?_))
      exact (PMF.map_bind ..).trans (congrArg _ (funext fun _ => (PMF.map_bind ..).trans (congrArg _ (funext fun _ => PMF.pure_map ..))))
    obtain ⟨κ₀, -⟩ := (fixed top (Two.Up.start engine)).support_nonempty
    show Sim _ (L.first.bind _) (M.first.bind _)
    rw [e (κ₀, 0), e']
    refine Sim.congr (Sim.draw _ fun κ u => Sim.congr (Sim.draw _ fun a _ => ?_) (PMF.bind_bind ..) (PMF.bind_bind ..)) (PMF.bind_bind ..)
      (PMF.bind_bind ..)
    let κ' : Dealt := (κ, shares n (ringElement κ.x') a)
    let R := onHost (under (G κ')) ((.start, []), .start)
    have up (z) : R.run (Wide.top z) ((G κ').top z) := (lawWith_call ..).trans (PMF.pure_map ..)
    have r := R.map (fun y => (y.1, y.2.1, y.2.2.1, y.2.2.2, (0 : Cache))) (R.seq (up (.inr (.a κ.table.rho))) (f := fun A =>
      Wide.top (.inr (.main κ.table.seed)) >>= fun a => Wide.top (.inr (.sub κ.table.seed)) >>= fun a' =>
        pure (κ.table.toPublic, Table.above ⟨κ.table.toPublic, A, a, a'⟩, (Memory.start : Memory E),
          (⟨.start _, 0, fun _ => none, .start, fun _ => none, 0, 0, fun _ => none, 0⟩ : Store E))) (R.seq (up _) (R.seq (up _) (R.ret _))))
    let R' := onHost H (κ', .start, .start (.start, fun _ => none, 0) (), 0)
    have up' (z : Oracle) (y) (h : (G κ').L.run (((extra (G κ')).reads .start (.start (.start, fun _ => none, 0) ()) 0).oracle (G κ').P .start (.inl z)) y) :
        R'.run (Falls.wide (.ora (.inl z))) y :=
      (asked ..).trans ((left ..).trans ((congrArg (PMF.map _) ((G κ').L.map _ h)).trans (PMF.pure_map ..)))
    have r' : R'.run ((noting F n N).first κ.table.toPublic) _ := R'.map _ (R'.seq (up' (.expandA _) _ ((G κ').left_top _ trivial))
      (R'.seq (up' (.halvesSk _) _ ((G κ').left_top _ trivial)) (R'.seq (up' (.halvesOk _) _ ((G κ').left_top _ trivial)) (R'.ret _))))
    refine Sim.congr (Sim.pure ?_) ((PMF.pure_bind ..).trans ((congrArg (PMF.map _) r').trans (PMF.pure_map ..))) ((PMF.pure_bind ..).trans
      ((congrArg (PMF.map _) ((lift κ' _ ((.start, []), .start)).trans ((congrArg (PMF.map _) r).trans (PMF.pure_map ..)))).trans (PMF.pure_map ..)))
    exact .inr ⟨rfl, [], _, _, _, congrArg (fun T => ((Table.above T, _), _)) (start_table u), congrArg Table.above (start_table u), rfl,
      (G κ').inv_start n1, nofun, nofun, nofun⟩
  · rintro x ⟨⟨_, _, c⟩, κ, m, w, v⟩ _ ⟨l, s, t, p, rfl, e₁, e₂, z, h⟩ d
    dsimp only at e₁ e₂ z h d
    subst e₁ e₂
    let ns : Table × Taken E × List (Note E) := (.above κ.1.table, fun k B a => (m.tries k B a).asked.map fun w => (w.1.x, w.1.μ), c)
    have law : lawWith H ((noting F n N).host x ns) (κ, m, w, v) = (fixed (G κ).left (Steady.serve (G κ).P (code (G κ)) (extra (G κ)) x (m, w, v))).map
        fun r => ((r.1, notes (G κ) r.2.2.1.seals ns x r.1), κ, r.2) := by
      cases x
      case steer j B a o =>
        refine (lawWith_seq ..).trans ((congrArg (PMF.bind · _) ((asked ..).trans (left ..))).trans ((PMF.bind_map ..).trans
          (congrArg _ (funext fun ⟨y, m', w', v'⟩ => ?_))))
        simp only [comp_def, notes]
        generalize ns.2.1 j B a = q
        rcases y with _ | _ | y <;> cases q <;> first | rfl | skip
        exact (lawWith_map ..).trans ((congrArg (PMF.map _) (point κ m' w' v' B a o _ _)).trans (PMF.pure_map ..))
      all_goals exact (lawWith_map ..).trans ((congrArg (PMF.map _) ((asked ..).trans (left ..))).trans (PMF.map_comp ..))
    refine Sim.congr (Sim.map (f := fun r => (r.1, notes (G κ) r.2.2.1.seals ns x r.1, κ, r.2))
      (f' := fun r => (r.1.1, (.above κ.1.table, r.1.2), (κ, r.2.1), r.2.2)) (Sim.mono (step (l := l) x z d h v) ?_))
      ((congrArg (PMF.map _) law).trans (PMF.map_comp ..)) ?_
    · rintro ⟨y, m', w', v'⟩ ⟨⟨r, _, s', _⟩, t', p'⟩ (h | ⟨rfl, ⟨f, rfl⟩, rfl, z, h, k⟩)
      · exact .inl h
      obtain ⟨a, b, c⟩ := notes_step h k (.above κ.1.table)
      rw [show s'.seals = w'.seals from z.tied.seals] at a b c
      exact .inr ⟨rfl, f, s', t', p', rfl, a, b, z, c⟩
    refine (congrArg (PMF.map _) ((lift κ _ (t, p)).trans (congrArg (PMF.map _) (lawWith_map ..)))).trans ?_
    exact (congrArg (PMF.map _) (PMF.map_comp ..)).trans (PMF.map_comp ..)
  · rintro o ⟨ns, κ, m, w, v⟩ _ ⟨l, s, t, p, rfl, -, -, z, h⟩ -
    obtain ⟨b, -, e⟩ := fin o ns κ m w v
    have e' : fixed T _ = _ := run_against (ups κ) κ.1.table.pk p.Spent o
    refine e.trans_le (le_of_le_of_eq ?_ ((val_ret ..).trans (congrArg (· true) ((raised _).trans e'))).symm)
    cases o with
    | none => exact (PMF.pure_apply_of_ne false true nofun).trans_le zero_le
    | some f =>
      refine Hops.Core.pure_le fun c => @decide_eq_true _ (_) ?_
      obtain ⟨e, a, c⟩ := @of_decide_eq_true _ (_) (Bool.and_eq_true_iff.1 c).1
      exact ⟨e, a, fun q => c (h.spent z.good q)⟩
/-- The tables of both games in one table. -/
def left : Up.Part (Strong.idealPads F n N Strong.noted) Joint.law :=
  ⟨(leftTables F n N true).e, (leftTables F n N true).m, (leftTables F n N true).inj, (leftTables F n N true).law⟩
def right : Up.Part ((eager F n N).comp (Strong.sums E n)) Joint.law :=
  ⟨(rightTables F n N true).e, (rightTables F n N true).m, (rightTables F n N true).inj, (rightTables F n N true).law⟩
end Graupel.Falls.Wide.Pointed
open Common Graupel.Proof Graupel.Falls.Wide in
theorem Graupel.Adaptive.Strong.joins : Graupel.Adaptive.Strong.Joins := fun E F n N _ B n1 _ _ => by
  beta_reduce
  rw [← Hop.chance_comp, ← Hop.chance_comp]
  have : IsEmpty (noting F n N).Z := inferInstanceAs (IsEmpty Empty)
  refine Up.compare' ((Pointed.left F n N).bare (noting F n N)) (Pointed.right F n N) B B fun g => ?_
  convert Pointed.worth F n N n1 (fun z => g (.inl z)) (fun x => g (.inr x)) B using 2
  · refine (Up.fix_comp ..).trans (congrArg₂ (fun a b => (Game.fix (idealPads F n N noted) a).under (noting F n N) b) (funext fun z => ?_)
      (funext fun z => z.elim))
    rcases z with ((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _ | _ | _ <;> rfl
  · refine (Up.fix_comp ..).trans (congrArg₂ (fun a b => ((sums E n).fix a).under (Steady.eager F n N) b) (funext fun z => ?_) (funext fun z => ?_))
    · rcases z with _ | _ <;> rfl
    · cases z <;> rfl
