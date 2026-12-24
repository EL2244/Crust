import Graupel.Adaptive.Whole.Proof.MirrorCellsQuiet
import Common.Hops.Proof.On
import Common.Hops.Proof.Table
import Common.Tools.Mean
/-! # Graupel under adaptive corruption: from fixed tables to the games -/
noncomputable section
namespace Graupel.Falls.Mirror
open Classical Function Common Common.Hop Common.Threshold Graupel.Adaptive Graupel.Proof MeasureTheory
open Graupel.Falls.Wide (Ground Dealt names)
open scoped ENNReal
variable {Q Q' Z α β σ τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

/-! ## Tools -/
/-- A bound at each table that holds the values of T lifts to tables drawn on top of T. -/
theorem lazy_le_at [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (p p' : Prog Z V Bool) (T : Tab V)
    (h : ∀ g, Agrees T g → fixed g p true ≤ fixed g p' true) : lazy ν p T true ≤ lazy ν p' T true := by
  let : ∀ z, MeasurableSpace (V z) := fun _ => ⊤
  have : ∀ z, DiscreteMeasurableSpace (V z) := fun _ => ⟨fun _ => trivial⟩
  simp only [← avg_true, lazy_eq_integral] at h ⊢
  exact lintegral_mono fun g => h _ fun z v e => by simp [cover, e]
theorem fixed_route {g : (z : Z) → V z} {r : (x : Q) → Prog Z V (R x)} {g' : (x : Q) → R x} (e : ∀ x, fixed g (r x) = .pure (g' x))
    (p : Prog Q R α) : fixed g (p.via r) = fixed g' p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask x k ih => exact (fixed_bind g (r x) _).trans (by rw [e, PMF.pure_bind]; exact ih _)
theorem fixed_still {g : (z : Z) → V z} {h : (x : Q) → Unit → Prog Z V (R x × Unit)} {g' : (x : Q) → R x}
    (e : ∀ x, fixed g (h x ()) = .pure (g' x, ())) (p : Prog Q R α) : fixed g (p.serve h ()) = (fixed g' p).map (·, ()) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, ()) a).symm
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask x k ih => exact (fixed_bind g (h x ()) _).trans (by rw [e, PMF.pure_bind]; exact ih _)
theorem val_seq (h : (x : Q) → σ → PMF (R x × σ)) (fin : β → σ → ℝ≥0∞) (p : Prog Q R α) (f : α → Prog Q R β) (s : σ) :
    val h fin (p >>= f) s = val h (fun a s => val h fin (f a) s) p s := by
  unfold val; rw [show p >>= f = p.bind f from rfl, lawWith_bind, avg_bind]; rfl
theorem val_served (h : (y : Q') → τ → PMF (R' y × τ)) (g : (x : Q) → σ → Prog Q' R' (R x × σ)) (fin : α × σ → τ → ℝ≥0∞)
    (p : Prog Q R α) (s : σ) (t : τ) : val h fin (p.serve g s) t =
      val (fun x (u : σ × τ) => (lawWith h (g x u.1) u.2).map fun r => (r.1.1, r.1.2, r.2)) (fun a u => fin (a, u.1) u.2) p (s, t) := by
  unfold val; rw [lawWith_serve, avg_map]; rfl
theorem avg_seq (p : PMF β) (f : β → PMF α) (φ : α → ℝ≥0∞) : avg (p.bind f) φ = avg p fun b => avg (f b) φ := avg_bind ..
/-- A layer with no private oracle. -/
theorem val_aside (ν : (e : Empty) → PMF (Nothing e)) (h : (x : Q ⊕ Empty) → σ → PMF (Two R Nothing x × σ)) (fin : α → σ → ℝ≥0∞)
    (p : Prog (Q ⊕ Empty) (Two R Nothing) α) (s : σ) : val (fun x => h (.inl x)) fin (aside ν p) s = val h fin p s := by
  suffices k : ∀ T, val (fun x => h (.inl x)) fin (Prod.fst <$> p.serve (keeps ν) T) s = _ from k _
  induction p generalizing s with
  | ret a => intro T; rw [val_ret]; exact val_ret ..
  | draw q k ih => intro T; rw [val_draw]; exact (val_draw ..).trans (congrArg _ (funext fun b => ih b s T))
  | ask y k ih =>
    intro T
    rcases y with x | e
    · rw [val_ask]; exact (val_ask ..).trans (congrArg _ (funext fun r => ih r.1 r.2 T))
    · exact e.elim

theorem unif_first [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] : (unif (α × β)).map Prod.fst = unif α :=
  (Reprogram.unif_prod fun u : α × β => PMF.pure u.1).trans (by simp only [PMF.bind_const, PMF.bind_pure])

/-! ## One family of tables -/
abbrev Joint := Ground ⊕ Keyed.Cell Key (Party × Party) PrfInput
abbrev Joint.Ans : Joint → Type := Two Ground.Ans (Keyed.Cell.Ans PrfInput.Ans)
def Joint.law : (z : Joint) → PMF z.Ans := laws Ground.law (Keyed.Cell.law PrfInput.dist)
def place : Query → Joint
  | .inl (.H x) => .inl (.top (.inl (.inl (.inl (.h x)))))
  | .inl (.expandA ρ) => .inl (.top (.inr (.a ρ)))
  | .inl (.halvesSk seed) => .inl (.top (.inr (.main seed)))
  | .inl (.halvesOk seed) => .inl (.top (.inr (.sub seed)))
  | .inl (.coinCommit tid i o) => .inl (.seal (.coin tid i, o))
  | .inl (.coin tid L pieces) => .inl (.coin (tid, L, pieces))
  | .inl (.blockId coin b) => .inl (.top (.inl (.inr (.name coin b))))
  | .inl (.streams id) => .inl (.top (.inl (.inr (.gen id))))
  | .inl (.wCommit rid a i o) => .inl (.seal (.w rid a i, o))
  | .inl (.gate view i κ a) => .inl (.mask (view, i, κ, a))
  | .inl (.lockMatrix rid a ct tag) => .inl (.top (.inl (.inl (.inr ⟨((rid, a), ct), tag⟩))))
  | .inl (.zMask rid a i uk) => .inl (.top (.inl (.inl (.inl (.hide (rid, a) i uk)))))
  | .inr (k, x) => .inr (.base k x)
def reading : (z : Query) → (place z).Ans → z.Ans
  | .inl (.coinCommit ..), y => (y.1, y.2.1)
  | .inl (.wCommit ..), y => (y.1, y.2.2)
  | .inl (.H _), y | .inl (.expandA _), y | .inl (.halvesSk _), y | .inl (.halvesOk _), y | .inl (.coin ..), y | .inl (.blockId ..), y
  | .inl (.streams _), y | .inl (.gate ..), y | .inl (.lockMatrix ..), y | .inl (.zMask ..), y | .inr _, y => y
theorem place_law (z : Query) : (Joint.law (place z)).map (reading z) = Query.law z := by
  rcases z with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | ⟨k, x⟩
  all_goals try exact PMF.map_id _
  · show (unif (Digest × Digest × Rounded)).map (fun y => (y.1, y.2.1)) = unif (Digest × Digest)
    rw [show (fun y : Digest × Digest × Rounded => (y.1, y.2.1)) = Prod.fst ∘ (Equiv.prodAssoc _ _ _).symm from rfl,
      ← PMF.map_comp, Common.unif_map_equiv, unif_first]
  · show (unif (Digest × Digest × Rounded)).map (fun y => (y.1, y.2.2)) = unif (Digest × Rounded)
    rw [show (fun y : Digest × Digest × Rounded => (y.1, y.2.2)) = Prod.fst ∘
      ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm) from rfl,
      ← PMF.map_comp, Common.unif_map_equiv, unif_first]
theorem place_inj : Injective place := by
  rintro (a | ⟨k, x⟩) (b | ⟨k', x'⟩) h
  · cases a <;> cases b <;> cases h <;> rfl
  · cases a <;> cases h
  · cases b <;> cases h
  · cases h; rfl
instance countable_prf (x : PrfInput) : Countable x.Ans := by
  rcases x with ⟨_, _, m, _⟩ | _ | ⟨_, _, u, _⟩ <;> (try cases m) <;> (try cases u) <;> infer_instance
instance countable_query (z : Query) : Countable z.Ans := by
  rcases z with z | ⟨_, x⟩
  · exact (by cases z <;> infer_instance : Countable (Oracle.Ans z))
  · exact countable_prf x
instance countable_joint (z : Joint) : Countable z.Ans := by
  rcases z with (z | _ | _ | _) | (⟨_, x⟩ | ⟨_, x⟩ | _)
  · exact (by rcases z with ((z | z) | z) | z <;> (try cases z) <;> infer_instance : Countable (Sign.Top.Ans engine.toEngine z))
  · exact (inferInstance : Countable (Digest × Digest × Rounded))
  · exact (inferInstance : Countable Digest)
  · exact (inferInstance : Countable Opener)
  · exact countable_prf x
  · exact countable_prf x
  · exact (inferInstance : Countable Key)
/-- The values of a table on this family. -/
def data (G : (z : Joint) → z.Ans) : Data := ⟨fun z => G (.inl z), fun k x => G (.inr (.base k x)), fun h => G (.inr (.name h))⟩
def route (z : Query) : Prog Joint Joint.Ans z.Ans := reading z <$> call (place z)
theorem fixed_left (G : (z : Joint) → z.Ans) (p : Prog Query Query.Ans α) : fixed G (p.via route) = fixed (data G).query p :=
  fixed_route (fun z => by rcases z with z | ⟨_, _⟩ <;> (try cases z) <;> rfl) p
/-- The keys K at the names of all pairs. -/
def named (K : Party × Party → Key) : Tab Joint.Ans | .inr (.name h) => some (K h) | _ => none
theorem lazy_named (p : Prog Joint Joint.Ans α) :
    ((unif (Party × Party → Key)).bind fun K => lazy Joint.law p (named K)) = lazy Joint.law p fun _ => none :=
  Moment.fill_all (V := Joint.Ans) (e := fun h : Party × Party => .inr (.name h)) (fun _ _ h => by cases h; rfl) (fun _ => rfl)
    (fun _ => rfl) named (fun _ _ => rfl) (fun _ z h => by
      rcases z with _ | (_ | _ | f)
      exacts [rfl, rfl, rfl, (h f rfl).elim]) p
theorem lazy_left (K : Party × Party → Key) (p : Prog Query Query.Ans α) :
    lazy Joint.law (p.via route) (named K) = lazy Query.law p fun _ => none :=
  (congrArg (lazy Joint.law · _) (Moment.via_renamed place reading p)).trans
    (lazy_renamed place_inj place_law p _ _ fun z => by rcases z with z | ⟨_, _⟩ <;> (try cases z) <;> rfl)

/-! ## The left side -/
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (rel : Bool)
/-- The dealer's output as the keys of the game below. -/
def below (κ : Keys) : Up.Keys engine := ⟨κ.table.below, ⟨κ.table.pk, κ.table.t, κ.s, κ.Γ, κ.g⟩, κ.sk, κ.ok⟩
/-- The real run on the keys K. -/
def leftRun (A : Adaptive.Adversary F T N) (K : Party × Party → Key) : Prog Query Query.Ans Bool :=
  keyGen.via (fun z => call (R := Query.Ans) (.inl z)) >>= fun κ => sample (unif (Fin (T - 1) → RQ)) >>= fun a =>
    (A (κ.table, fun _ => none)).serve (host F T N)
      (realStart F T N ⟨fun z => z.law.support_nonempty.some, fun _ x => x.dist.support_nonempty.some, K⟩
        (below κ, shares T (ringElement κ.ok) a)) >>= fun r => last F T N rel r.1 r.2
theorem checked_chance (A : Adaptive.Adversary F T N) : (checked F T N rel).chance A =
    (((unif (Party × Party → Key)).bind fun K => lazy Query.law (leftRun F T N rel A K) fun _ => none) true).toReal := by
  refine (chance_on ..).trans (congrArg ENNReal.toReal ?_)
  have e (g : (z : Query) → z.Ans) : fixed g (play ((fun d => ((d.1, fun _ => none),
      (⟨⟨⟨d.1, []⟩, d.2.1, ()⟩, [], [], []⟩ : Real F T N))) <$> (Adaptive.scheme F T N).setup) (host F T N) (last F T N rel) A) =
      fixed g (sample (unif (Party × Party → Key)) >>= leftRun F T N rel A) := by
    show _ = (unif _).bind fun K => fixed g (leftRun F T N rel A K)
    have s : (Adaptive.scheme F T N).setup = keyGen.via (fun z => call (R := Query.Ans) (.inl z)) >>= fun κ =>
        sample (unif (Fin (T - 1) → RQ)) >>= fun a => sample (unif (Party × Party → Key)) >>= fun K =>
          pure (κ.table, (realStart F T N ⟨fun z => z.law.support_nonempty.some, fun _ x => x.dist.support_nonempty.some, K⟩
            (below κ, shares T (ringElement κ.ok) a)).g.state, ()) := by
      show _ <$> (deal F T N).via _ = _
      simp only [deal, Common.via_bind, Common.via_sample, Common.via_pure]
      rfl
    rw [s]
    refine (congrArg (fixed g) ((congrArg (Prog.bind · _) (Law.bind_assoc ..)).trans (Law.bind_assoc ..))).trans ?_
    refine (fixed_bind ..).trans (Eq.trans ?_ (congrArg (PMF.bind _) (funext fun K => (fixed_bind ..).symm)))
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun κ => ?_)
    exact PMF.bind_comm ..
  exact le_antisymm (lazy_le_at _ _ (sample (unif (Party × Party → Key)) >>= leftRun F T N rel A) _ fun g _ => (congrArg (· true) (e g)).le)
    (lazy_le_at _ (sample (unif (Party × Party → Key)) >>= leftRun F T N rel A) _ _ fun g _ => (congrArg (· true) (e g)).ge)
/-- The table holds the values of the three oracles that expand seeds. -/
def Fits (D : Data) (k : Up.Keys engine) : Prop := k.table.A = D.ground (.top (.inr (.a k.table.rho))) ∧
  k.table.a = D.ground (.top (.inr (.main k.table.seed))) ∧ k.table.a' = D.ground (.top (.inr (.sub k.table.seed)))
theorem keyGen_below (D : Data) : (fixed D.query (keyGen.via fun z => call (R := Query.Ans) (.inl z))).map below =
    fixed (fun z => D.ground (.top z)) (Two.Up.start engine) := by
  rw [fixed_route (g' := fun z => D.query (.inl z)) fun _ => rfl]
  simp only [keyGen, Two.Up.start, fixed_bind, fixed_pure, Two.Sign.holder, sample, call, fixed, PMF.map_bind, PMF.pure_map,
    PMF.bind_bind, PMF.bind_map, PMF.pure_bind, PMF.bind_pure]
  rfl
theorem start_fits (D : Data) : ∀ k ∈ (fixed (fun z => D.ground (.top z)) (Two.Up.start engine)).support, Fits D k := by
  intro k hk
  simp only [Two.Up.start, fixed_bind, fixed_pure, sample, call, fixed, PMF.pure_bind, PMF.bind_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hk
  obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, rfl⟩ := hk
  exact ⟨rfl, rfl, rfl⟩
theorem left_eq (A : Adaptive.Adversary F T N) (D : Data) : fixed D.query (leftRun F T N rel A D.K) true =
    avg (fixed (fun z => D.ground (.top z)) (Two.Up.start engine)) fun k => avg (unif (Fin (T - 1) → RQ)) fun a =>
      val (fun x s => fixed D.query (host F T N x s)) (fun f s => fixed D.query (last F T N rel f s) true)
        (A (table (k, shares T (ringElement k.x') a), fun _ => none)) (realStart F T N D (k, shares T (ringElement k.x') a)) := by
  rw [← keyGen_below, avg_map, leftRun, fixed_bind, bind_true]
  refine congrArg _ (funext fun κ => (bind_true _ _).trans (congrArg _ (funext fun a => ?_)))
  exact fixed_run ..

/-! ## The right side -/
/-- The game on hidden keys, as a host on its cells. -/
def keys : (x : Keyed.Call Key names) → Unit →
    Prog (Keyed.Cell Key (Party × Party) PrfInput) (Keyed.Cell.Ans PrfInput.Ans) (Keyed.Call.Reply PrfInput.Ans names x × Unit)
  | .ask n x, s => .ask (.base n x) fun y => .ret (y, s)
  | .eval h x _, s => .ask (.name h) fun n => .ask (.base n x) fun y => .ret (y, s)
  | .show h, s => .ask (.name h) fun n => .ret (n, s)
theorem fixed_right (G : (z : Joint) → z.Ans) (p : Prog (Keyed.Call Key names ⊕ Ground) Low α) :
    fixed G (p.serve (under Ground.Ans keys) ()) = (fixed (data G).low p).map (·, ()) :=
  fixed_still (fun y => by rcases y with (_ | _ | _) | _ <;> rfl) p
theorem early_keys : Keyed.early names PrfInput.dist =
    Game.on (Keyed.Cell.law PrfInput.dist) (pure ((), ())) keys fun b _ => pure b := by
  unfold Keyed.early Hop.box
  congr 1
  · funext x s; cases x <;> rfl
  · funext b s; simp
/-- The three parts of the layer on hidden keys. -/
def lowFirst : Prog (Keyed.Call Key names ⊕ Ground) Low (Wide.Public engine × Dealt × Floor E) := (Wide.keyed F T N rel).first ()
def lowHost (x : Wide.Call E) (s : Dealt × Floor E) : Prog (Keyed.Call Key names ⊕ Ground) Low (x.Reply × Dealt × Floor E) :=
  (Wide.keyed F T N rel).host x s
def lowLast (o : Wide.Output) (s : Dealt × Floor E) : Prog (Keyed.Call Key names ⊕ Ground) Low Bool := (Wide.keyed F T N rel).last o s
/-- The run of the game on single attempts, on the one family. -/
def rightRun (B : Wide.Caller E) : Prog Joint Joint.Ans Bool :=
  play ((fun r => (r.1.1, r.1.2, r.2)) <$> (lowFirst F T N rel).serve (under Ground.Ans keys) ())
    (Law.nest (lowHost F T N rel) (under Ground.Ans keys))
    (fun a s => (lowLast F T N rel a s.1).serve (under Ground.Ans keys) s.2 >>= fun r => pure r.1) B
theorem early_eq (B : Wide.Caller E) : (Wide.early F T N rel).chance B =
    (lazy Joint.law (rightRun F T N rel B) (fun _ => none) true).toReal := by
  refine (chance_comp ..).trans ?_
  rw [early_keys]
  exact (comp_on ..).trans (chance_on ..)
variable (D : Data) (κ : Dealt)
theorem fixed_reply (x : Wide.Call E) (s : Floor E) : fixed D.low (lowHost F T N rel x (κ, s)) =
    .pure ((reply F T N rel D κ (.inl x) s).1, κ, (reply F T N rel D κ (.inl x) s).2) := by
  refine (fixed_eval D.low (p := lowHost F T N rel x (κ, s)) (Wide.noDraw_keyed ..)).trans ?_
  refine congrArg PMF.pure (Prod.ext rfl (Prod.ext ?_ rfl))
  exact (congrArg (fun r : x.Reply × Dealt × Floor E => r.2.1) (eval_map D.low _ _)).trans rfl
theorem right_le (G : (z : Joint) → z.Ans) (p : Prog (Wide.Call E) Wide.Call.Reply Wide.Output) (s : Floor E) :
    val (fun x s => PMF.pure (reply F T N rel (data G) κ (.inl x) s))
      (fun o s => fixed (data G).low (lowLast F T N rel o (κ, s)) true) p s ≤
    val (fun x s => fixed G (Law.nest (lowHost F T N rel) (under Ground.Ans keys) x s)) (fun a s => fixed G
      ((lowLast F T N rel a s.1).serve (under Ground.Ans keys) s.2 >>= fun r => pure r.1) true) p ((κ, s), ()) := by
  refine val_le_rel (fun s t => t = ((κ, s), ())) (fun o s t e => le_of_eq ?_) (fun x s t f f' e h => ?_) p s _ rfl
  · subst e
    rw [fixed_bind, fixed_right, PMF.bind_map]
    simp only [comp_def, fixed_pure, PMF.bind_pure]
  · subst e
    unfold Law.nest
    rw [fixed_map, fixed_right, fixed_reply, PMF.pure_map, PMF.pure_map, avg_pure, avg_pure]
    exact h _ _ _ rfl
theorem front_eq (A : Adaptive.Adversary F T N) (fit : Fits D κ.1) (fin : Wide.Output → Floor E → ℝ≥0∞) :
    val (fun x s => PMF.pure (reply F T N rel D κ (.inl x) s)) fin ((front F T N).run A κ.1.table.toPublic) (.start, .start) =
      val (right F T N rel D κ) (fun f s => fin (if weight f.sig.h ≤ 55 then some (f.msg, f.sig) else none) s.2)
        (A (table κ, fun _ => none)) (thinStart F T N D κ, .start, .start) := by
  refine (val_aside _ (fun y s => .pure (reply F T N rel D κ y s)) ..).trans ((val_seq ..).trans ?_)
  have one (z : Query) (v : z.Ans) (s : Floor E) (h : reply F T N rel D κ (.inl (.ora z)) s = (v, s))
      (k : z.Ans → Lower E (Given E × Holding F T N)) (fin) :
      val (fun y s => PMF.pure (reply F T N rel D κ y s)) fin (wide (.ora z) >>= k) s =
        val (fun y s => PMF.pure (reply F T N rel D κ y s)) fin (k v) s := (val_ask ..).trans (by rw [avg_pure, h]; rfl)
  refine (one (.inl (.expandA _)) κ.1.table.A _ (Prod.ext fit.1.symm rfl) _ _).trans
    ((one (.inl (.halvesSk _)) κ.1.table.a _ (Prod.ext fit.2.1.symm rfl) _ _).trans
    ((one (.inl (.halvesOk _)) κ.1.table.a' _ (Prod.ext fit.2.2.symm rfl) _ _).trans ((val_ret ..).trans ?_)))
  refine (val_seq ..).trans ((val_served ..).trans ?_)
  exact congrArg (val _ · _ _) (funext fun f => funext fun s => val_ret ..)
theorem rightEnd_eq : rightEnd F T N rel D κ = fun f s =>
    fixed D.low (lowLast F T N rel (if weight f.sig.h ≤ 55 then some (f.msg, f.sig) else none) (κ, s.2)) true := by
  funext f s; unfold rightEnd lowLast; with_reducible rfl
theorem lifted : Lifted := fun sim E F T N rel A h1 h2 h3 => by
  rw [checked_chance, early_eq, ← lazy_named]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [bind_true, bind_true]
  refine avg_le_avg fun K _ => ?_
  rw [← lazy_left K]
  refine lazy_le_at _ _ _ _ fun G hG => ?_
  obtain rfl : (data G).K = K := funext fun h => hG (.inr (.name h)) _ rfl
  rw [fixed_left, left_eq, rightRun, play, fixed_bind, bind_true, fixed_map, fixed_right, avg_map, avg_map]
  have first : fixed (data G).low (lowFirst F T N rel) = (fixed (fun z => (data G).ground (.top z)) (Two.Up.start engine)).bind
      fun k => (unif (Fin (T - 1) → RQ)).map fun a => (k.table.toPublic, (k, shares T (ringElement k.x') a), .start, .start) :=
    (fixed_bind ..).trans (congrArg₂ PMF.bind (fixed_route (fun _ => rfl) _) rfl)
  rw [first, avg_seq]
  refine avg_le_avg fun k hk => ?_
  refine le_of_le_of_eq (avg_le_avg fun a _ => ?_) (avg_map ..).symm
  refine (sim E F T N rel (data G) k a (A (table (k, shares T (ringElement k.x') a), fun _ => none)) h1 h2 h3).trans ?_
  rw [rightEnd_eq]
  refine le_of_eq_of_le (front_eq F T N rel (data G) (k, shares T (ringElement k.x') a) A (start_fits _ k hk)
    fun o s => fixed (data G).low (lowLast F T N rel o ((k, shares T (ringElement k.x') a), s)) true).symm ?_
  exact (right_le ..).trans (le_of_eq (fixed_run ..).symm)
end Graupel.Falls.Mirror
