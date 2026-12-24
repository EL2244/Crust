import SeedEngine.Witness.GameNoTies
import SeedEngine.Witness.GameUnfair
/-! # Control in the game: weights of the link that are not uniform

The program of `Witness.GameNoTies` here reads the weights zero from each opened coin, and it meets all rules but `Program.Fair`. With
the weights zero the engine runs as it does with no tie, so honest holders pass on a false tie. -/
noncomputable section
namespace SeedEngine.Witness
open Common Finset Function Classical Setting Proof.Promise Proof.Plain
open scoped ENNReal

/-- Factors, sides and a way to read weights, under which no tie counts. -/
structure Void (G : Setting) where
  factor : G.H → G.Num → (ι : G.Ties) → G.Replies → G.Res ι.1
  side : (ι : G.Ties) → G.Wire (G.residue ι.1)
  w : G.Expansion → G.Expansion
  keeps : ∀ o, (w o).2 = o.2
  zero : w 0 = 0
  left : ∀ o t ι j l e, (w o).1 t ι * factor j l ⟨t.1, ι⟩ e = 0
  right : ∀ o t ι (P : G.Program) a h e, (w o).1 t ι * P.wire (side ⟨t.1, ι⟩) a h e = 0

namespace Void
variable {G : Setting} (d : Void G)

/-- No tie, and the weights as they are. -/
def base (G : Setting) : Void G := ⟨0, fun _ => .public' G.base 0, id, fun _ => rfl, rfl, fun _ _ _ _ _ _ => mul_zero _,
  fun _ _ _ P a h e => (congrArg _ (wire_public P a h e _ _)).trans (mul_zero _)⟩

/-- The program, the step and the steps with these factors, sides and weights. -/
@[reducible] def prog (Q : G.Program) : G.Program := { Q with factor := d.factor, side := d.side, expand := fun _ x => d.w x.1 }
@[inherit_doc prog] def step (s : G.Step) : G.Step := { s with opened := d.w s.opened }
@[inherit_doc prog] def seen (v : G.Seen) : G.Seen := v.map d.step

variable (Q : G.Program) (v : G.Seen)

theorem step_eq (r) : (d.seen v).step r = d.step (v.step r) := by
  have z : d.step ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by rw [step, d.zero]
  unfold Seen.step seen
  split_ifs
  · exact z.symm
  · rw [List.getElem?_map, ← Option.getD_map d.step, z]

theorem e_eq (r) : ((d.seen v).step r).e = (v.step r).e := by rw [step_eq]; rfl
theorem coins_eq (r) : ((d.seen v).step r).coins = (v.step r).coins := by rw [step_eq]; rfl
theorem z_eq (r) : ((d.seen v).step r).z = (v.step r).z := by rw [step_eq]; rfl
theorem reply_eq : (d.prog Q).reply (d.seen v) = ((base G).prog Q).reply v := funext fun x => congrFun (d.e_eq v _) x
theorem replies_eq : (d.prog Q).replies (d.seen v) = ((base G).prog Q).replies v := funext fun _ => congrFun (d.reply_eq Q v) _
theorem chi_eq : (d.prog Q).chi (d.seen v) = ((base G).prog Q).chi v := by
  unfold Program.chi; rw [step_eq]; exact d.keeps _
theorem lam_eq : (d.prog Q).lam (d.seen v) = (d.w (v.step (Q.tied + 1)).opened).1 := by unfold Program.lam; rw [step_eq]; rfl
theorem hatted_eq : (d.prog Q).hatted (d.seen v) = ((base G).prog Q).hatted v := by
  funext j t l
  unfold Program.hatted hat
  rw [lam_eq, sum_eq_zero fun ι _ => d.left ..]
  exact congrArg ZMod.val (sum_eq_zero fun ι _ => (base G).left (v.step (Q.tied + 1)).opened ..).symm
theorem leafBit_eq (j o W) : (d.prog Q).leafBit j o W (d.seen v) = ((base G).prog Q).leafBit j o W v := by
  funext l
  cases l <;> simp only [Program.leafBit, replies_eq, reply_eq] <;> rfl
theorem eta_eq (j) : (d.prog Q).eta j (d.seen v) = ((base G).prog Q).eta j v := by
  funext l
  cases l <;> simp only [Program.eta, chi_eq, hatted_eq]
theorem goal_eq (j) : (d.prog Q).goal j (d.seen v) = ((base G).prog Q).goal j v := by
  simp only [Program.goal, chi_eq, reply_eq]
theorem leaves_eq (j o W) : (d.prog Q).leaves j o W (d.seen v) = ((base G).prog Q).leaves j o W v := by
  funext x
  simp only [Program.leaves, eta_eq, leafBit_eq]
theorem partWire_eq (j o W) : (d.prog Q).partWire j o W (d.seen v) = ((base G).prog Q).partWire j o W v := by
  funext i
  simp only [Program.partWire, reply_eq]
theorem stage_eq (j o W) : (d.prog Q).stage j o W (d.seen v) = ((base G).prog Q).stage j o W v := by
  funext i
  simp only [Program.stage, goal_eq, partWire_eq, z_eq]
theorem total_eq (j W) : (d.prog Q).total j W (d.seen v) = ((base G).prog Q).total j W v := by
  funext t
  simp only [Program.total, hatted_eq, replies_eq]
  rfl
theorem listed_eq (W x a z) : (d.prog Q).listed W x (d.seen v) a z = ((base G).prog Q).listed W x v a z := by
  funext y
  cases y <;> simp only [Program.listed, Program.quotient, total_eq, replies_eq, leaves_eq] <;> rfl
theorem linkRow_eq (o W) : (d.prog Q).linkRow o W (d.seen v) = ((base G).prog Q).linkRow o W v := by
  funext l
  cases l <;> simp only [Program.linkRow, reply_eq, stage_eq, partWire_eq, eta_eq, leafBit_eq] <;> rfl
theorem row_eq (c o W) : (d.prog Q).row c o W (d.seen v) = ((base G).prog Q).row c o W v := by
  funext l
  cases l <;> simp only [Program.row, replies_eq, linkRow_eq] <;> rfl
theorem omega_eq (c) : (d.prog Q).omega c (d.seen v) = ((base G).prog Q).omega c v := by
  funext l
  simp only [Program.omega, coins_eq]
theorem entries_eq (c o W) : (d.prog Q).entries c o W (d.seen v) = ((base G).prog Q).entries c o W v := by
  funext s
  simp only [Program.entries, row_eq, omega_eq]
theorem products_eq (c o W) : (d.prog Q).products c o W (d.seen v) = ((base G).prog Q).products c o W v := by
  funext s
  simp only [Program.products, entries_eq]
theorem batch_eq (c o W) : (d.prog Q).batch c o W (d.seen v) = ((base G).prog Q).batch c o W v := by
  simp only [Program.batch, products_eq, row_eq, omega_eq]
theorem levelWire_eq (c o W) : (d.prog Q).levelWire c o W (d.seen v) = ((base G).prog Q).levelWire c o W v := by
  funext i m
  simp only [Program.levelWire, reply_eq]
theorem folded_eq (c o W) : ∀ i, (d.prog Q).folded c o W (d.seen v) i = ((base G).prog Q).folded c o W v i
  | 0 => d.batch_eq Q v c o W
  | i + 1 => by simp only [Program.folded, folded_eq c o W i, levelWire_eq, coins_eq]
theorem delta_eq (o W) : (d.prog Q).delta o W (d.seen v) = ((base G).prog Q).delta o W v := by
  have z (d : Void G) (x t ι h e s) : (d.w x).1 t ι *
      only (d.side ⟨t.1, ι⟩).slot ((d.prog Q).wire (d.side ⟨t.1, ι⟩) o h e) s = 0 := by
    unfold only
    split_ifs
    exacts [d.right .., mul_zero _]
  funext t s
  unfold Program.delta
  rw [lam_eq, reply_eq, sum_eq_zero fun ι _ => z d ..]
  exact congrArg₂ (· - ·) rfl (sum_eq_zero fun ι _ => z (base G) (v.step (Q.tied + 1)).opened ..).symm
theorem tested_eq (c o W) : (d.prog Q).tested c o W (d.seen v) = ((base G).prog Q).tested c o W v := by
  funext i s
  cases i
  · cases c <;> simp only [Program.tested, delta_eq] <;> rfl
  · simp only [Program.tested, folded_eq, reply_eq, entries_eq, batch_eq]
    rfl
theorem term_eq (o W) : (d.prog Q).term o W (d.seen v) = ((base G).prog Q).term o W v := by
  funext y
  cases y <;> simp only [Program.term, replies_eq, folded_eq] <;> rfl
theorem blinded_eq (c o W b) : (d.prog Q).blinded c o W (d.seen v) b = ((base G).prog Q).blinded c o W v b := by
  simp only [Program.blinded, tested_eq]

/-! ## The engine -/

/-- The view and the run with these factors, sides and weights. -/
def view (v : G.View) : G.View := ⟨v.rid, v.steps.map (Prod.map d.step id)⟩
@[inherit_doc view] def live (L : G.Live) : G.Live := { L with req := { L.req with prog := d.prog L.req.prog }, view := d.view L.view }
/-- The run with no tie, on the same view. -/
def plain (L : G.Live) : G.Live := { L with req := { L.req with prog := (base G).prog L.req.prog } }
/-- A state with each live run changed by `F`, each program by `g`, and the tables named for programs changed by `κ`. -/
def moved (F : G.Live → G.Live) (g κ : G.Program → G.Program) (s : G.Real) : G.Real := { s with
  known := s.known.map (· ∘ κ)
  runs := fun i n => match s.runs i n with | .joining L => .joining (F L) | .live L => .live (F L) | r => r
  joined := fun i n => (s.joined i n).map fun y => (g y.1, y.2) }
/-- The profile that gives the changed programs. -/
@[reducible] def profile (X : G.Profile) : G.Profile :=
  { X with parse := fun x => (X.parse x).map fun y => { y with prog := d.prog y.prog } }
/-- The call that names tables for the changed programs. -/
def named (κ : G.Program → G.Program) : (c : G.Call) → Prog G.Call (Call.Ans G) (Call.Ans G c)
  | .fix k => call (Call.fix (k ∘ κ))
  | c => call c

omit Q v
variable (u : G.View) (L : G.Live) (X : G.Profile) (t : G.Table)

theorem seen_eq : (d.view u).seen = d.seen u.seen := by simp [view, View.seen, seen, Function.comp_def]
theorem len_eq : (d.view u).len = u.len := List.length_map _
theorem now_eq : (d.view u).now = u.now := by simp [view, View.now, List.getLast?_map, Function.comp_def]

theorem padded_eq (j y) : (d.live L).padded t j y = (plain L).padded t j y := by
  funext x
  simp only [Live.padded, live, plain, seen_eq, len_eq, term_eq, replies_eq, padding, covering.eq_def, now_eq]
  rfl
theorem message_eq (j y z) : (d.live L).message t j y z = (plain L).message t j y z := by
  funext x
  simp only [Live.message, padded_eq]
  simp only [live, plain, seen_eq, len_eq, listed_eq]
  rfl
theorem toward_eq (w j) : (d.live L).toward (d.profile X) t w j = (plain L).toward ((base G).profile X) t w j := by
  funext c
  simp only [Live.toward, live, plain, seen_eq, now_eq, blinded_eq]
  rfl
theorem result_eq (j) : (d.live L).result t j = (plain L).result t j := by
  simp only [Live.result, live, plain, seen_eq, now_eq, replies_eq]
  rfl
theorem send_eq (j y) : (d.live L).send (d.profile X) t j y =
    (fun o => (o.1, d.live o.2)) <$> (plain L).send ((base G).profile X) t j y := by
  simp only [Live.send, message_eq, toward_eq]
  rw [show (d.live L).view.len = L.view.len from d.len_eq _, show (d.live L).view.now = L.view.now from d.now_eq _]
  refine Eq.trans ?_ (apply_ite _ _ _ _).symm
  refine if_congr Iff.rfl (Eq.trans ?_ (apply_ite _ _ _ _).symm) rfl
  exact if_congr Iff.rfl (by rw [map_bind]; rfl) rfl

theorem trees_eq {C : Type} {R : C → Type} (ask : (z : G.Hash) → Prog C R (Hash.Ans G z)) (Q : G.Program) (g m) :
    ∀ l, trees ask (d.prog Q) g m l = trees ask ((base G).prog Q) g m l
  | [] => rfl
  | j :: l => by simp only [trees, trees_eq ask Q g m l]

theorem advance_eq (Q : G.Program) (hr : X.read (d.prog Q) = X.read ((base G).prog Q)) (j sent e) :
    advance (call (R := Hash.Ans G)) (d.profile X) (d.prog Q) j (d.view u) sent e =
      Option.map d.view <$> advance call ((base G).profile X) ((base G).prog Q) j u sent e := by
  have last (m : G.Msg) (a : G.Dg × G.Coins × G.Tail) (o o' : G.Expansion) (z) (ho : o' = d.w o) :
      let k := (d.prog Q).keep (u.len + 1) m
      let v' : G.View := ⟨u.rid, u.steps ++ [(⟨k, Q.coins (u.len + 1) a.2, o, z⟩, a.1)]⟩
      let v'' : G.View := ⟨(d.view u).rid, (d.view u).steps ++ [(⟨k, Q.coins (u.len + 1) a.2, o', z⟩, a.1)]⟩
      ∀ (B : Prop) (i i'), @ite _ ((u.len + 1 ≤ Q.depth ∧ ¬ Q.test (u.len + 1) ((d.prog Q).pub ((d.prog Q).replies v''.seen))) ∨ B) i
        none (some v'') = Option.map d.view (@ite _ ((u.len + 1 ≤ Q.depth ∧
          ¬ Q.test (u.len + 1) (((base G).prog Q).pub (((base G).prog Q).replies v'.seen))) ∨ B) i' none (some v')) := by
    intro k v' v'' B i i'
    obtain e : v'' = d.view v' := by simp [v', v'', view, step, ho]
    rw [apply_ite (Option.map d.view)]
    exact if_congr (by rw [e, seen_eq, replies_eq]; rfl) rfl (congrArg some e)
  unfold advance
  rw [len_eq, now_eq]
  dsimp only
  rw [hr]
  cases X.read ((base G).prog Q) (u.len + 1) e with
  | none => rfl
  | some m =>
    dsimp only
    refine Eq.trans ?_ (apply_ite _ _ _ _).symm
    refine if_congr Iff.rfl rfl ?_
    rw [map_bind]
    refine congrArg _ (funext fun a => ?_)
    have tail {F F₀ : (G.H → ℕ → G.K.Λ) → Option G.View} (h : ∀ z, F z = (F₀ z).map d.view) (c : Prop) [Decidable c] (g k l) :
        (if c then trees (call (R := Hash.Ans G)) (d.prog Q) g k l >>= fun z => pure (F z) else pure 0 >>= fun z => pure (F z)) =
        Option.map d.view <$> (if c then trees call ((base G).prog Q) g k l >>= fun z => pure (F₀ z)
          else pure 0 >>= fun z => pure (F₀ z)) := by
      split_ifs <;> simp only [map_bind, map_pure, trees_eq, h]
    refine Eq.trans ?_ (apply_ite _ _ _ _).symm
    refine if_congr Iff.rfl ?_ (Eq.trans ?_ (apply_ite _ _ _ _).symm)
    · exact congrArg (Prog.ask _) (funext fun x => tail (fun z => last m a _ _ z rfl _ _ _) ..)
    refine if_congr Iff.rfl ?_ (tail (fun z => last m a 0 0 z d.zero.symm _ _ _) ..)
    exact congrArg (Prog.ask _) (funext fun x => tail (fun z => last m a _ _ z rfl _ _ _) ..)

variable [G.Chosen] {X} {κ : G.Program → G.Program} (hκ : ∀ Q, κ (d.prog Q) = (base G).prog Q)
  (hr : ∀ Q, X.read (d.prog Q) = X.read ((base G).prog Q))
include hκ

theorem table_eq (s : G.Real) (F F' g g') (Q) : (moved F g κ s).table (d.prog Q) = (moved F' g' id s).table ((base G).prog Q) := by
  unfold Real.table moved
  cases s.known <;> simp [hκ]

include hr

theorem engine_eq (c : G.Call) (s : G.Real) : (named κ c).serve (engine (d.profile X)) (moved d.live d.prog κ s) =
    (fun r => (r.1, moved d.live d.prog κ r.2)) <$> engine ((base G).profile X) c (moved plain (base G).prog id s) := by
  have tb (Q) := d.table_eq hκ s d.live plain d.prog (base G).prog Q
  have put' (u : G.Real) (i n) (r : G.Run) : (moved d.live d.prog κ { u with runs := put u.runs i n r }).runs =
      put (moved d.live d.prog κ u).runs i n (match r with | .joining L => .joining (d.live L) | .live L => .live (d.live L) | r => r) := by
    funext j m
    rcases put_cases u.runs i n r j m with ⟨rfl, rfl, e⟩ | ⟨ne, e⟩
    · simp only [moved, put_self]
    · simp only [moved, e, put_ne _ _ ne]
  have again : moved d.live d.prog κ (moved plain (base G).prog id s) = moved d.live d.prog κ s := by
    simp only [moved, Option.map_map, Real.mk.injEq, true_and, and_true]
    refine ⟨by cases s.known <;> rfl, funext fun i => funext fun n => by cases s.runs i n <;> rfl,
      funext fun i => funext fun n => by cases s.joined i n <;> rfl⟩
  have set {u u' : G.Real} (a : u.hid = u'.hid) (b : u.known = u'.known) (c : u.store = u'.store) (e : u.count = u'.count)
      (f : u.salt = u'.salt) (g : u.runs = u'.runs) (h : u.joined = u'.joined) (i : u.memory = u'.memory) (j : u.stood = u'.stood) :
      u = u' := by cases u; cases u'; congr
  have kn := congrArg Real.known again
  have rn := congrArg Real.runs again
  have jn := congrArg Real.joined again
  have one (i n) (r : G.Run) := (put' (moved plain (base G).prog id s) i n r).trans (congrArg (put · i n _) rn)
  cases c with
  | hash z => simp only [named, serve_call, engine, Functor.map_map, again]
  | fix k =>
    simp only [named, serve_call, engine, map_pure]
    refine congrArg (fun u => (pure ((), u) : Prog G.Hash (Hash.Ans G) _)) ?_
    refine set rfl ?_ rfl rfl rfl rn.symm jn.symm rfl rfl
    simp only [moved]
    cases s.known <;> rfl
  | store k l v y =>
    simp only [named, serve_call, engine, map_pure]
    refine congrArg (fun u => (pure ((), u) : Prog G.Hash (Hash.Ans G) _)) ?_
    exact set rfl kn.symm rfl rfl rfl rn.symm jn.symm rfl rfl
  | result i n =>
    simp only [named, serve_call, engine, map_pure, again]
    simp only [moved]
    cases s.runs i n <;> rfl
  | peek i n late =>
    simp only [named, serve_call, engine, map_pure, again]
    have ps (rid) : Passed (moved d.live d.prog κ s).runs rid ↔ Passed (moved plain (base G).prog id s).runs rid :=
      exists_congr fun j => exists_congr fun m => exists_congr fun out => by simp only [moved]; cases s.runs j m <;> simp
    refine congrArg (fun a => pure (a, _)) ?_
    show ((s.joined i n).map _).bind _ = ((s.joined i n).map _).bind _
    cases s.joined i n with
    | none => rfl
    | some y => simp only [Option.map_some, Option.bind_some, tb, ps]
  | draw i =>
    simp only [named, serve_call, engine]
    refine Eq.trans ?_ (apply_ite _ _ _ _).symm
    refine if_congr (by simp [moved]) ?_ (by rw [map_pure, again])
    rw [Functor.map_map]
    exact congrArg (· <$> _) (funext fun a => congrArg (Prod.mk _) (set rfl kn.symm rfl rfl rfl rn.symm jn.symm rfl rfl))
  | start i x priv =>
    simp only [named, serve_call, engine]
    cases X.parse x with
    | none => exact congrArg (fun u => pure (none, u)) again.symm
    | some y =>
      simp only [Option.map_some, tb]
      refine Eq.trans ?_ (apply_ite _ _ _ _).symm
      refine if_congr Iff.rfl ?_ (by rw [map_pure, again])
      refine congrArg (Prog.ask _) (funext fun rid => congrArg (fun u => Prog.ret (_, u)) ?_)
      exact set rfl kn.symm rfl rfl rfl (one _ _ (.joining (opening (moved plain (base G).prog id s) i
        { y with prog := (base G).prog y.prog } priv rid))).symm jn.symm rfl rfl
  | join i n y entry =>
    simp only [named, serve_call, engine]
    cases h : s.runs i n with
    | joining L =>
      rw [show (moved d.live d.prog κ s).runs i n = .joining (d.live L) by simp only [moved, h],
        show (moved plain (base G).prog id s).runs i n = .joining (plain L) by simp only [moved, h]]
      dsimp only
      rw [show (moved d.live d.prog κ s).table (d.live L).req.prog = _ from tb _, send_eq]
      refine Eq.trans ?_ (apply_ite _ _ _ _).symm
      refine if_congr Iff.rfl ?_ (congrArg (fun u => pure (_, u)) ?_)
      swap
      · exact set rfl kn.symm rfl rfl rfl (one i n .stopped).symm jn.symm rfl rfl
      rw [map_bind, bind_map_left]
      refine congrArg _ (funext fun o => congrArg (fun u => pure (_, u)) ?_)
      refine set rfl kn.symm rfl rfl rfl (one i n (.live o.2)).symm ?_ rfl rfl
      funext j m
      rcases put_cases (moved plain (base G).prog id s).joined i n (some ((plain L).req.prog, (plain L).view.rid)) j m with
        ⟨rfl, rfl, e⟩ | ⟨ne, e⟩
      · simp only [moved, put_self]; rfl
      · exact (put_ne _ _ ne).trans ((congrFun₂ jn j m).symm.trans (congrArg (Option.map _) e.symm))
    | _ => simp only [moved, h]; exact congrArg (fun u => pure (_, u)) again.symm
  | reply i n e entry =>
    simp only [named, serve_call, engine]
    cases h : s.runs i n with
    | live L =>
      rw [show (moved d.live d.prog κ s).runs i n = .live (d.live L) by simp only [moved, h],
        show (moved plain (base G).prog id s).runs i n = .live (plain L) by simp only [moved, h]]
      dsimp only
      have stop := congrArg (fun u => (pure (Sent.stop, u) : Prog G.Hash (Hash.Ans G) (G.Sent × G.Real)))
        (set (u := { moved d.live d.prog κ s with runs := put (moved d.live d.prog κ s).runs i n .stopped })
          (u' := moved d.live d.prog κ { moved plain (base G).prog id s with
            runs := put (moved plain (base G).prog id s).runs i n .stopped }) rfl kn.symm rfl rfl rfl (one i n .stopped).symm jn.symm rfl rfl)
      rw [show (moved d.live d.prog κ s).table (d.live L).req.prog = _ from tb _,
        show advance call (d.profile X) (d.live L).req.prog i (d.live L).view (d.live L).sent e = _ from
          d.advance_eq L.view X L.req.prog (hr _) i L.sent e]
      refine Eq.trans ?_ (apply_ite _ _ _ _).symm
      refine if_congr (by rw [show (d.live L).view.len = L.view.len from d.len_eq _]; rfl) ?_ stop
      rw [map_bind, bind_map_left]
      refine congrArg _ (funext fun o => ?_)
      cases o with
      | none => exact stop
      | some v =>
        refine (congrArg (· >>= _) (d.send_eq { L with view := v } X _ i entry)).trans ?_
        dsimp only
        rw [map_bind, bind_map_left]
        refine congrArg _ (funext fun o => congrArg (fun u => pure (_, u)) ?_)
        exact set rfl kn.symm rfl rfl rfl (one i n (.live o.2)).symm jn.symm rfl rfl
    | _ => simp only [moved, h]; exact congrArg (fun u => pure (_, u)) again.symm
  | aside i n p y =>
    simp only [named, serve_call, engine]
    cases h : s.runs i n with
    | live L =>
      rw [show (moved d.live d.prog κ s).runs i n = .live (d.live L) by simp only [moved, h],
        show (moved plain (base G).prog id s).runs i n = .live (plain L) by simp only [moved, h]]
      dsimp only
      by_cases c : L.req.prog.target p = some i ∧ L.got p = none
      · rw [if_pos (by exact c), if_pos (by exact c)]
        refine congrArg (fun u => pure (_, u)) ?_
        exact set rfl kn.symm rfl rfl rfl (one i n (.live { plain L with got := update L.got p (some y) })).symm jn.symm rfl rfl
      · rw [if_neg (by exact c), if_neg (by exact c)]
        refine congrArg (fun u => pure (_, u)) ?_
        exact set rfl kn.symm rfl rfl rfl (one i n .stopped).symm jn.symm rfl rfl
    | _ => simp only [moved, h]; exact congrArg (fun u => pure (_, u)) again.symm
  | verdict i n y =>
    simp only [named, serve_call, engine]
    cases h : s.runs i n with
    | live L =>
      rw [show (moved d.live d.prog κ s).runs i n = .live (d.live L) by simp only [moved, h],
        show (moved plain (base G).prog id s).runs i n = .live (plain L) by simp only [moved, h]]
      dsimp only
      rw [show (moved d.live d.prog κ s).table (d.live L).req.prog = _ from tb _, result_eq, toward_eq]
      refine Eq.trans ?_ (apply_ite _ _ _ _).symm
      refine if_congr (by rw [show (d.live L).view.len = L.view.len from d.len_eq _]; rfl) ?_ ?_ <;>
        refine congrArg (fun u => pure (_, u)) ?_
      · exact set rfl kn.symm rfl rfl rfl (one i n (.passed _ _)).symm jn.symm rfl rfl
      · exact set rfl kn.symm rfl rfl rfl (one i n .stopped).symm jn.symm rfl rfl
    | _ => simp only [moved, h]; exact congrArg (fun u => pure (_, u)) again.symm

omit hκ hr in
theorem named_id (c : G.Call) : named id c = call c := by cases c <;> rfl

/-- **The engine runs as it does with no tie.** -/
theorem law_eq {α : Type} (A : Prog G.Call (Call.Ans G) α) :
    (real (d.profile X)).law (A.via (named κ)) = (real ((base G).profile X)).law A := by
  have side (d : Void G) {κ} (hκ : ∀ Q, κ (d.prog Q) = (base G).prog Q) (hr : ∀ Q, X.read (d.prog Q) = X.read ((base G).prog Q)) (t) :
      Prod.fst <$> (A.via (named κ)).serve (engine (d.profile X)) (begin t) =
        Prod.fst <$> A.serve (fun c s => engine ((base G).profile X) c (moved plain (base G).prog id s)) (begin t) := by
    have := serve_abs (moved d.live d.prog κ) (fun c s => (d.engine_eq hκ hr c s).symm) A (begin t)
    rw [serve_via]
    exact (congrArg (Prod.fst <$> ·) this.symm).trans (Functor.map_map ..)
  have both (t) : Prod.fst <$> (A.via (named κ)).serve (engine (d.profile X)) (begin t) =
      Prod.fst <$> A.serve (engine ((base G).profile X)) (begin t) := by
    have := side (base G) (κ := id) (fun _ => rfl) (fun _ => rfl) t
    rw [funext named_id, via_self] at this
    exact (side d hκ hr t).trans this.symm
  have law (Y : G.Profile) (A : Prog G.Call (Call.Ans G) α) : (real Y).law A = (unif G.Table).bind fun t =>
      (lawWith G.oracle.answer (Prod.fst <$> A.serve (engine Y) (begin t)) fun _ => none).map Prod.fst := by
    refine ext_mean fun φ => ?_
    rw [Env.mean_law, mean_bind]
    refine (mean_bind _ _ _).trans (mean_congr _ fun t _ => (mean_map _ _ _).trans ((mean_pure _ _).trans ?_))
    refine Eq.symm ((mean_map _ _ _).trans ((mean_lawWith_map ..).trans ?_))
    exact mean_lawWith_serve ..
  simp only [law, both]

end Void

section Named
variable {G : Setting} [G.Chosen] {κ : G.Program → G.Program} {α : Type} {A : Prog G.Call (Call.Ans G) α}

theorem always_named {X M s Q} (h : Always X M A s Q) : Always X M (A.via (Void.named κ)) s Q := by
  induction A generalizing s with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask c k ih => cases c <;> exact fun a s' e => ih a (h a s' e)

theorem bound_named {N : Counts} (h : N.Bound A) : N.Bound (A.via (Void.named κ)) := by
  have calls {o : G.Call → Bool} (ho : ∀ k k', o (.fix k) = o (.fix k')) :
      ∀ {A : Prog G.Call (Call.Ans G) α} {m}, A.Calls o m → (A.via (Void.named κ)).Calls o m := by
    intro A m h
    induction A generalizing m with
    | ret a => exact h
    | draw l k ih => exact fun b => ih b (h b)
    | ask c k ih =>
      cases c
      case fix f => exact ⟨ho f _ ▸ h.1, fun a => ho f _ ▸ ih a (h.2 a)⟩
      all_goals exact ⟨h.1, fun a => ih a (h.2 a)⟩
  have few : ∀ {A : Prog G.Call (Call.Ans G) α} {S}, Few Call.taken N.names A S → Few Call.taken N.names (A.via (Void.named κ)) S := by
    intro A S h
    induction A generalizing S with
    | ret a => exact h
    | draw l k ih => exact fun b => ih b (h b)
    | ask c k ih => cases c <;> exact fun a => ih a (h a)
  exact ⟨calls (fun _ _ => rfl) h.1, calls (fun _ _ => rfl) h.2.1, calls (fun _ _ => rfl) h.2.2.1, calls (fun _ _ => rfl) h.2.2.2.1,
    few h.2.2.2.2⟩

omit [G.Chosen] in
theorem expand_onto {P : G.Program} (h : P.Fair) (b) (o : G.Expansion) : ∃ x, P.expand b x = o := by
  have m := congrArg (fun p => o ∈ p.support) (h.2 b)
  obtain ⟨x, -, k⟩ := (PMF.mem_support_map_iff _ _ _).1 (m.mpr (PMF.mem_support_uniformOfFintype _))
  exact ⟨x, k⟩
end Named

/-- The claim `Realizes` with no rule on expansions: programs read uniform coins of the chain, and meet the rules once they take the
tuples. -/
def RealizesFlat : Prop := ∀ (G : Setting) [G.Chosen], G.Ok → ∀ (X : G.Profile) (M : G.Program → G.Matching),
  (∀ x y, X.parse x = some y → (∀ r, (unif (G.Coins × G.Tail)).map (y.prog.coins r) = unif G.Coins) ∧
    (tupled y.prog).Good (M y.prog) X ∧ #y.fields ≤ X.width) → 2 ≤ X.width → X.used.Nonempty →
  X.rowed ⊆ X.used → ∀ (k link : ℕ), 1 ≤ k → (∀ c ∈ X.used, k ≤ residues (G.ring c).Λ) →
  (link = 1 ∨ ∀ x y, X.parse x = some y → ¬ y.prog.Linked) →
  ∀ (α : Type) (A : Prog G.Call (Call.Ans G) α) (N : Counts), N.Bound A →
    statDist ((real X).law A) ((ideal X M).law A) ≤ bound X N k link

namespace NoTies.Flat
open Sizes
variable (Z : Sizes)

/-- The tie of the program, with the weights zero. -/
def void : Void (G Z) := ⟨(program Z).factor, (program Z).side, fun o => (0, o.2), fun _ => rfl, rfl,
  fun _ _ _ _ _ _ => zero_mul _, fun _ _ _ _ _ _ _ => zero_mul _⟩

/-- The program that reads the weights zero. -/
def flat : (G Z).Program := { program Z with expand := fun _ x => (0, x.1.2) }

/-- Its profile. -/
abbrev Y : (G Z).Profile := profile (n := names Z.N) (fun x => some ⟨flat Z, x, fun _ c => c.elim⟩) Z.N

/-- The environment of `Witness.GameNoTies`, which names one table for all programs. -/
def attack : Prog (G Z).Call (Call.Ans (G Z)) Prop := (NoTies.attack Z).via (Void.named (Void.base _).prog)

variable {Z}

theorem good (h0 : 0 ∈ Z.corrupt) : (tupled (flat Z)).Good (matching Z true) (Y Z) :=
  good_of (c := 1) (side := (program Z).side) (fun _ => placed_public _ _ _) (NoTies.good h0).gaps

theorem tie_holds (B : (G Z).Record) (t x e rid i g got y) (hB : B.req.prog = flat Z) (ok : B.Allows t x e) :
    (B.result t x rid i g got y).shown () ≠ (2 : ZMod q) := fun two => by
  have tie := ok.2.2.2.2.2.2.1
  simp only [Record.result, hB] at two tie
  have := (gap_eq (B.hand t) (B.run t x) ⟨(), ()⟩).symm.trans (congrFun (tie (singleton_nonempty _)) ⟨(), ()⟩)
  rw [show B.run t x () = (2 : ZMod q) from two] at this
  have no : ∀ b : Bool, ((b.toNat : ZMod q) - 2 : ZMod q) ≠ 0 := by decide
  exact no _ this

theorem ideal (M t) : Always (Y Z) M (attack Z) (first t, fun _ => none) fun a _ => ¬ a :=
  always_named (A := NoTies.attack Z) (Always.bind ((always_run (J := Only (flat Z) fun out => out.shown () ≠ (2 : ZMod q))
    (fun _ _ _ _ => Only.step (fun _ _ e => by cases e; rfl) tie_holds) (fun _ h => h.2) _ _
    ⟨fun _ _ k => (by cases k), fun _ _ _ k => (by cases k)⟩).mono fun _ _ h ⟨j, out, e, k⟩ => h j out e k))

/-- **Uniform weights are needed.** Let holder 0 be corrupt. The program has a link, it is not fair, and it meets all rules once it
takes the tuples. The event comes in the engine but for `2⁻²⁴³` and never in any use of the functionality, at counts for which the
bound is under `2⁻¹²⁰`. -/
theorem control (h0 : 0 ∈ Z.corrupt) : (G Z).Ok ∧ (flat Z).Linked ∧ ¬ (flat Z).Fair ∧ (flat Z).coins = (fun _ => Prod.fst) ∧
    (tupled (flat Z)).Good (matching Z true) (Y Z) ∧ 1 - .ofReal (1 / 2 ^ 243) ≤ (Setting.real (Y Z)).law (attack Z) True ∧
    (∀ S : Use (G Z), (idealWith (Y Z) (fun _ => matching Z true) S).law (attack Z) True = 0) ∧
    ∃ N : Counts, N.Bound (attack Z) ∧ bound (Y Z) N (q ^ 11) 1 < 1 / 2 ^ 120 := by
  obtain ⟨ok, -, -, re, -, N, b, lt⟩ := NoTies.control h0
  refine ⟨ok, singleton_nonempty _, fun h => ?_, rfl, good h0, re.trans_eq ?_, never (ideal _), N, bound_named b, lt⟩
  · obtain ⟨_, k⟩ := expand_onto h false (1, 0)
    exact zero_ne_one (α := ZMod q) (congrArg (fun o : (G Z).Expansion => o.1 ⟨(), (0 : Fin 9)⟩ ()) k)
  · exact congrArg (· True) ((void Z).law_eq (X := X Z) (κ := (Void.base _).prog) (fun _ => rfl) (fun _ => rfl) (NoTies.attack Z)).symm

/-- The theorem fails with no rule on expansions. -/
theorem fails : ¬ RealizesFlat := fun k => by
  obtain ⟨Z, h0⟩ : ∃ Z : Sizes, 0 ∈ Z.corrupt :=
    ⟨⟨3, 1, le_rfl, le_rfl, by norm_num, {0}, ⟨{0}, rfl⟩, Subset.rfl⟩, mem_singleton_self _⟩
  obtain ⟨ok, -, -, -, good, re, id, N, b, lt⟩ := control h0
  have hX := profile_ok h0
  obtain ⟨-, sized, rings, -⟩ := close_of_rings (X := X Z) (Z.few.trans (by norm_num)) ⟨_, hX⟩
  have a := k _ ok (Y Z) (fun _ => matching Z true) (fun x y e => by cases e; exact ⟨good.shape.fair.1, good, (hX.good x _ rfl).2⟩)
    hX.two hX.used hX.rowed
    (q ^ 11) 1 (by norm_num) (Proof.least sized rings) (.inl rfl) _ (attack Z) N b
  have c := abs_apply_sub_le ((Setting.real (Y Z)).law (attack Z)) ((Setting.ideal (Y Z) fun _ => matching Z true).law (attack Z)) True
  rw [← idealWith_own, id, idealWith_own, ENNReal.toReal_zero, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at c
  have d := ENNReal.toReal_mono (PMF.apply_ne_top _ _) re
  rw [ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.2 (by norm_num)) ENNReal.one_ne_top,
    ENNReal.toReal_ofReal (by positivity)] at d
  have := (d.trans (c.trans a)).trans_lt lt
  norm_num at this

end NoTies.Flat
end SeedEngine.Witness
