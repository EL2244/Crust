import Flurry.Proof.SetFine
import Flurry.Proof.SetMass
import Common.OracleGames.Proof.Count
import Common.MLDSA
import Common.Basic
import Common.Oracle
import Common.Prog
import Common.Tools.Prog
import Common.OracleGames.Proof.CountLaw
import Common.Tools.RingSlots
import Common.Laws
import Common.OracleGames.Statement.Base
/-! # The step Sets: the relay, and each of its steps against the game before or after the step

At a last binding the relay names the distribution of the point and the nonce, and then asks at the point and at the first 48
bytes of its value. -/
noncomputable section
namespace Flurry.Planting
open Classical Finset Function
open Common hiding map_bind bind_assoc
open scoped ENNReal
variable {G : Setting} {α β : Type} {ε : ℝ≥0∞} (A : Mat)

def padAt (k : Key G) (a : Token G) (g : Party G → ZMod 512) (x : Pair) : Cover :=
  a.sw - full (enc k.row.b (rot (-g k.i) (image A x)))
def spot (k : Key G) (a : Token G) (ct : Request G) (g : Party G → ZMod 512) (pads : Party G → Cover) (x : Pair) : Bytes :=
  point A k.row ct g (update pads k.i (padAt A k a g x))
/-- What the last binder keeps, from its opening, its nonce, its point and the two answers of the hash. -/
def kept (K : Mid G) (k : Key G) (a : Token G) (ct : Request G) (g : Party G → ZMod 512) (sd : Seed) (τ : ℕ) (x : Pair)
    (y : Bytes) (out o : Out) : Mid G := { K.write True (k.token k.i) sd (a.cm, padAt A k a g x) with
  set := update K.set y out, z := update K.z ct (modq (scale₂ (G.clip (sampleInBall o)) (K.secret τ) + (x + K.sum ct)).1)
  chal := update K.chal ct (G.clip (sampleInBall o)) }
def padsAt (K : Mid G) (k : Key G) (ct : Request G) : MidAct G (Party G → Cover) :=
  each G.N fun j => if j ∈ ct.S ∩ G.C then up (own (.pad (k.token j) (ct.L j))) else pure (K.pads ct j)
/-- The end of a last binding, above the game and below it. -/
def lastUp (K : Mid G) (k : Key G) (a : Token G) (ct : Request G) (g : Party G → ZMod 512) (sd : Seed) (τ : ℕ)
    (pads : Party G → Cover) : UpAct G Seed := do
  let z ← up (setAt ((k.row.wide 1).map fun x => (spot A k a ct g pads x, x)))
  let out ← up (askF z.1); let o ← up (askF (take 48 out))
  set (kept A K k a ct g sd τ z.2 z.1 out o); pure sd
def lastDown (new : Bool) (K : Mid G) (k : Key G) (a : Token G) (ct : Request G) (g : Party G → ZMod 512) (sd : Seed) (τ : ℕ)
    (pads : Party G → Cover) : MidAct G Seed := do
  let x ← up (sample (k.row.wide 1))
  let out ← up (if new then sample (unif Out) else fipsCall (spot A k a ct g pads x))
  let o ← up (if new then readH fipsCall (take 48 out) K.toKept else fipsCall (take 48 out))
  set (kept A K k a ct g sd τ x (spot A k a ct g pads x) out o); pure sd
def earlier (K : Mid G) (k : Key G) (a : Token G) (ct : Request G) (g : Party G → ZMod 512) (sd : Seed) : MidAct G Seed := do
  let x ← up (sample (k.row.wide 1))
  set { K.write True (k.token k.i) sd (a.cm, padAt A k a g x) with
    pads := update K.pads ct (update (K.pads ct) k.i (padAt A k a g x)), early := update K.early ct (K.early ct + image A x)
    sum := update K.sum ct (K.sum ct + x) }
  pure sd
theorem ahead_reveal (new : Bool) (m : Mem G) (τ k a ct) : (ahead A new).reveal m τ k a ct =
    up (sample (unif Seed)) >>= fun sd => spinsOf ct >>= fun g => get >>= fun K =>
      if Final ct.S k.i (m.Bound ct) then test (∀ j, (j, ct) ∉ m.answered) >>= fun _ =>
        need (K.plant k.kid) >>= fun p => padsAt K k ct >>= lastDown A new K k a ct g sd p.1
      else earlier A K k a ct g sd := rfl
def setting : Code G (Mid G) (Above G Pair) := { (ahead A false).via route with
  reveal := fun m _ k a ct => Act.via route (up (sample (unif Seed))) >>= fun sd => Act.via route (spinsOf ct) >>= fun g =>
    get >>= fun K => if Final ct.S k.i (m.Bound ct) then test (∀ j, (j, ct) ∉ m.answered) >>= fun _ =>
      need (K.plant k.kid) >>= fun p => (padsAt K k ct).via route >>= lastUp A K k a ct g sd p.1
    else (earlier A K k a ct g sd).via route }

theorem spot_ne (k : Key G) (a ct g pads x) (out : Out) : take 48 out ≠ spot A k a ct g pads x := by
  intro h
  have := congrArg List.length h
  rw [encodings.2.2.2.2.1 48 out (by norm_num), spot, point, List.length_append, encodings.1] at this
  omega
theorem along_last (K : Mid G) (k a ct w sd τ pads) :
    Along K (lastUp A K k a ct w sd τ pads) fun new => lastDown A new K k a ct w sd τ pads := by
  intro g new
  unfold Tracks lastUp lastDown
  simp only [act_run_bind, up_run, bind_map_left, set_run, pure_bind, act_run_pure, Common.serve_seq, fx_bind, serve_set,
    serve_ask, PMF.bind_bind, PMF.bind_map, PMF.map_bind, fx_sample, PMF.pure_bind, fx_pure]
  refine congrArg _ (funext fun x => ?_)
  simp only [Function.comp_def, PMF.bind_bind, PMF.pure_bind, fixed_read, PMF.pure_map]
  cases new
  · simp only [Bool.false_eq_true, if_false, lay, Option.getD_none, PMF.bind_const, fixed_fips, PMF.pure_bind, serve_pure]
  · simp only [if_true, lay, fx_sample, update_self, Option.getD_some, update_of_ne (spot_ne A k a ct w pads x _),
      serve_pure, after, kept]
theorem calm_pads (K : Mid G) (k ct) : Calm (padsAt K k ct) := .each fun _ => .ite _ (.own _) (.pure _)
theorem leaves_pads (K K' : Mid G) (k ct) : Leaves (fun r => r.2 = K') ((padsAt K k ct).run K') :=
  leaves_mono (ALeaves.each (I := (· = K')) (P := fun _ _ => True) (fun _ => .ite _
    (fun _ => .up _ fun _ _ h => ⟨h, fun _ _ => trivial⟩) fun _ => .pure _ fun _ h => ⟨h, fun _ _ => trivial⟩) K' rfl)
    fun _ h => h.1
theorem still_earlier (K : Mid G) (k a ct w sd) : Still after K.set ((earlier A K k a ct w sd).run K) := fun _ => rfl
/-- Fine from one state. -/
structure FineAt (ε : ℝ≥0∞) (a n : ℕ) (K : Mid G) (p : UpAct G α) (p' : Bool → MidAct G α) : Prop where
  along : Along K p p'
  asks : Law.Calls isAsk (p.run K) a
  sets : Law.Calls isSet (p.run K) n
  small : (p.run K).Only (Small ε)
theorem Fine.get {a n : ℕ} {f : Mid G → UpAct G α} {f' : Bool → Mid G → MidAct G α}
    (h : ∀ K, FineAt ε a n K (f K) fun new => f' new K) : Fine ε a n (get >>= f) fun new => get >>= f' new :=
  ⟨fun K => (h K).along, fun K => (h K).asks, fun K => (h K).sets, fun K => (h K).small⟩
theorem FineAt.still {a n : ℕ} {K : Mid G} {p : MidAct G α} (h : Still after K.set (p.run K)) :
    FineAt ε a n K (p.via route) fun _ => p :=
  ⟨fun _ _ => h.tracks, Law.calls_mono (calls_none (fun _ => rfl) h.only) (Nat.zero_le _),
    Law.calls_mono (calls_none (fun _ => rfl) h.only) (Nat.zero_le _),
    Only.mono h.only fun x hx => by rcases x with y | z; exacts [absurd hx (by simp), trivial]⟩
theorem FineAt.front {a n : ℕ} {K : Mid G} {p : MidAct G α} {f : α → UpAct G β} {f' : Bool → α → MidAct G β} (h : Calm p)
    (keep : Leaves (fun r => r.2 = K) (p.run K)) (along : ∀ x, Along K (f x) fun new => f' new x)
    (asks : ∀ x, ACalls isAsk (f x) a) (sets : ∀ x, ACalls isSet (f x) n) (small : ∀ x K, ((f x).run K).Only (Small ε)) :
    FineAt ε a n K (p.via route >>= f) fun new => p >>= f' new :=
  ⟨Along.bind (I := (· = K)) ((h.fine (ε := ε)).along K) (fun _ => keep) fun x _ e => e ▸ along x,
    ((h.fine (ε := ε)).asks.bind asks).mono (by omega) K, ((h.fine (ε := ε)).sets.bind sets).mono (by omega) K,
    only_bind h.fine.small small K⟩
/-- A Reveal asks twice at most, and names one distribution at most. -/
theorem fine_reveal (m : Mem G) (τ k a ct)
    (mass : ∀ w pads y, ((k.row.wide 1).map fun x => (spot A k a ct w pads x, x)).map Prod.fst y ≤ ε) :
    Fine ε 2 1 ((setting A).reveal m τ k a ct) fun new => (ahead A new).reveal m τ k a ct := by
  simp only [ahead_reveal]
  dsimp only [setting]
  refine (Calm.sample _).fine.front fun sd => (Calm.spinsOf _).fine.front fun w => .get fun K => ?_
  split_ifs
  · by_cases quiet : ∀ j, (j, ct) ∉ m.answered
    swap
    · simp only [Flurry.test, if_neg quiet]; exact ⟨fun _ _ => .pure rfl, trivial, trivial, trivial⟩
    simp only [Flurry.test, if_pos quiet]
    cases K.plant k.kid with
    | none => exact ⟨fun _ _ => .pure rfl, trivial, trivial, trivial⟩
    | some p =>
      show FineAt ε 2 1 K ((padsAt K k ct).via route >>= lastUp A K k a ct w sd p.1)
        fun new => padsAt K k ct >>= lastDown A new K k a ct w sd p.1
      exact .front (calm_pads K k ct) (leaves_pads K K k ct) (along_last A K k a ct w sd p.1)
        (fun _ _ => ⟨Nat.zero_le _, fun _ => ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩)
        (fun _ _ => ⟨le_rfl, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩)
        fun pads _ => ⟨mass w pads, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩
  · exact .still (still_earlier A K k a ct w sd)

/-! ## The other parts, and the steps -/
theorem fine_h (x : GIn G) (e : x.Ans → Mid G → Option α × Mid G) (he : ∀ v K, (e v K).2.set = K.set) :
    Fine ε 0 0 (OptionT.mk fun K => (e · K) <$> (setting A).g x K) fun new => OptionT.mk fun K => (e · K) <$> (ahead A new).g x K := by
  have c : Calm (OptionT.mk fun K => (e · K) <$> readG x K.toKept : MidAct G α) :=
    ⟨fun K => (still_readH x K.toKept K.set).bind (f := fun v => pure (e v K)) fun v _ => he v K⟩
  have := c.fine (ε := ε)
  refine cast (congrArg (Fine ε 0 0 · _) (funext fun K => ?_)) this
  exact Common.via_map ..
theorem fine_H (x : GIn G) : Fine ε 0 0 ((setting A).callG x) fun new => (ahead A new).callG x :=
  fine_h A x (fun v K => (some v, (mark x v).elim K ((ahead A false).note (.inl x) · K))) fun v K => by
    cases mark x v <;> rfl
theorem fine_f (y : Bytes) (e : Out → Mid G → Option α × Mid G) (he : ∀ v K, (e v K).2.set = K.set) :
    Fine ε 1 0 (OptionT.mk fun K => (e · K) <$> (setting A).h y K) fun new => OptionT.mk fun K => (e · K) <$> (ahead A new).h y K :=
  ⟨fun K _ _ => (tracks_read y K.toKept).map _ fun v => he v K, fun _ => ⟨le_rfl, fun _ => trivial⟩,
    fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩, fun _ => ⟨trivial, fun _ => trivial⟩⟩
theorem lift_fips {Q σ : Type} {R : Q → Type} (c : Code G σ R) (y : Bytes) : (liftM (c.callH y) : Act σ R Out) =
    OptionT.mk fun K => (fun o => (some o, c.note (.inr y) (head o) K)) <$> c.h y K :=
  funext fun K => (lift_run K _).trans (Functor.map_map ..)
theorem fine_fips (y : Bytes) :
    Fine (G := G) ε 1 0 (liftM ((setting (G := G) A).callH y)) fun new => liftM ((ahead (G := G) A new).callH y) := by
  simp only [lift_fips]
  exact fine_f A y (fun o K => (some o, (ahead A false).note (.inr y) (head o) K)) fun _ _ => rfl
theorem fine_pads (S : Finset (Party G)) (st sd d) :
    Fine ε 0 0 ((setting A).pads S st sd d) fun new => (ahead A new).pads S st sd d := by
  unfold Code.pads
  exact .each fun _ => .ite _ ((fine_H A _).front fun _ => (Fine.need _).front fun _ => .pure _) (.pure _)
/-- The bound on the masses of the distributions that last binders name. -/
def Light (G : Setting) (ε : ℝ≥0∞) (A : Mat) : Prop := ∀ (k : Key G) a ct w pads y, k.i ∈ ct.S →
  ((k.row.wide 1).map fun x => (spot A k a ct w pads x, x)).map Prod.fst y ≤ ε
theorem fine_inner (mass : Light G ε A) (rho : Rho) (m : Mem G) (x : Call G) :
    Fine ε 4 x.isReveal.toNat (inner (guard (setting A)) rho A m x) fun new => inner (guard (ahead A new)) rho A m x := by
  have n {α} (o : Option α) := Fine.need (G := G) (ε := ε) o
  have z {α} {k : ℕ} {p : UpAct G α} {p'} (h : Fine ε 0 0 p p') : Fine ε 4 k p p' := h.mono (by omega) (by omega)
  cases x with
  | g x => exact z (fine_h A x (fun v K => (some (v, m), K)) fun _ _ => rfl)
  | h y => exact (fine_f A y (fun v K => (some (v, m), K)) fun _ _ => rfl).mono (by omega) le_rfl
  | name i p => exact z (.pure _)
  | peek => exact z (.pure _)
  | offer grp i => exact z ((n _).front fun _ => (calm_offer A false m grp i).fine.back _)
  | «open» o e sum =>
    exact z ((n _).front fun _ => (n _).front fun _ => (fine_H A _).front fun _ =>
      ((n _).front fun _ => (calm_open A false m o _).fine).back _)
  | finish κ sp sum =>
    refine z ((n _).front fun k => ?_)
    cases k.done with
    | none => exact (fine_pads A ..).front fun _ => ((fine_H A _).map _).front fun _ => (calm_keep A false m ..).fine.back _
    | some d => exact .pure _
  | agree κ j => exact z ((n _).front fun _ => (n _).front fun _ => (calm_give A false m ..).fine.back _)
  | vouch κ => exact z ((n _).front fun _ => (n _).front fun _ => (n _).front fun _ => .pure _)
  | check κ tag =>
    exact z ((n _).front fun _ => (n _).front fun _ => (n _).front fun _ =>
      (Fine.each fun _ => .ite _ ((calm_take A false m ..).fine.back _) (.pure _)).front fun _ => (n _).front fun _ => .pure _)
  | commit κ => exact z ((n _).front fun k => (calm_commit A false m k).fine.back _)
  | reveal κ τ salt S L sum msg =>
    refine (n _).front fun k => (n _).front fun d => (n _).front fun a => .test _ fun ok => ?_
    simp only [lift_muOf]
    exact ((fine_fips A _).bind fun _ => (fine_fips A _).back _).bind fun mu =>
      ((n _).front fun _ => fine_reveal A m τ k a _ fun w pads y => mass k a _ w pads y ok.2.2.2.1).back _
  | answer τ sd =>
    exact (n _).front fun _ => (n _).front fun _ => (n _).front fun _ => (fine_pads A ..).front fun _ =>
      ((fine_H A _).map _).front fun _ => ((fine_fips A _).bind fun _ => (fine_fips A _).bind fun _ =>
        (fine_H A _).front fun _ => (calm_answer A false m ..).fine.back _).mono (by omega) le_rfl
  | enter grp i r ds sum v =>
    exact z ((n _).front fun _ => ((fine_H A _).map _).front fun _ => ((n _).front fun _ =>
      (calm_enter A false m ..).fine.front fun _ => (n _).front fun _ => .pure _).back _)
  | give κ j nu γ => exact z ((n _).front fun _ => (n _).front fun _ => (calm_give A false m ..).fine.back _)
  | take κ J γ tag =>
    exact z ((n _).front fun _ => (n _).front fun _ =>
      (Fine.each fun _ => .ite _ ((calm_take A false m ..).fine.back _) (.pure _)).back _)
end Flurry.Planting
