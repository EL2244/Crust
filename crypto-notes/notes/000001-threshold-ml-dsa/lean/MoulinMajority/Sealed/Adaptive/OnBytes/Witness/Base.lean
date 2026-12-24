import MoulinMajority.Sealed.Adaptive.OnBytes.Witness
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.NodesStill
import MoulinMajority.Sealed.Adaptive.OnBytes.Tables.GamesLog
import MoulinMajority.Sealed.OnBytes.Witness.Control
import MoulinMajority.Sealed.Witness.Eval
/-! # The game on bytes at a fixed table -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Witness
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Sessions (Still)
open MoulinMajority.Sealed.OnBytes (calm_mapM)
variable {G : Setup} {V α β : Type} {N : Setting G V} {o : Tables G}

/-! ## Steps draw nothing -/
theorem noDraw_oracle (N : Setting G V) (z : Oracle G) : NoDraw (N.oracle z) := by
  have one (x : Point G) : NoDraw ((N.input x).elim (spare x) fun f => (fun y => x.cut (bytesOf f y)) <$> fn f) := by
    cases N.input x <;> exact fun _ => trivial
  rcases z with z | x
  · exact fun _ => trivial
  cases x
  case streams rk a b =>
    have s (u h) : NoDraw ((streamIn rk a b u h).elim (pure none) fun f =>
        (fun y => some fun n => Stream.draw (fun k => bytesOf f y k) (modulus h) n) <$> fn f : Octets G (Option MoulinMajority.Drawn)) := by
      cases streamIn rk a b u h
      exacts [trivial, fun _ => trivial]
    show NoDraw (if _ then _ else _)
    split
    · exact noDraw_bind (p := spare _) (fun _ => trivial) fun _ =>
        noDraw_bind (calm_mapM (fun u => noDraw_bind (noDraw_map _ (s u false)) fun _ => noDraw_map _ (s u true)) _) fun _ => trivial
    · exact fun _ => trivial
  case dither =>
    show NoDraw (if _ then _ else _)
    split
    · exact noDraw_each fun _ _ => trivial
    · exact fun _ => trivial
  all_goals exact one _
theorem still_real (i : Party G) (keys hedge) (x : Want G) : Still (x.real i keys hedge) := by
  have a (x : Point G) : Still (at' x) := ⟨fun _ => trivial⟩
  have m {γ δ : Type} {f : γ → Prog (Oracle G) (Oracle.Ans G) δ} (h : ∀ c, Still (f c)) (l : List γ) : Still (l.mapM f) := ⟨calm_mapM (fun c => (h c).1) l⟩
  cases x with
  | ora z => exact ⟨fun _ => trivial⟩
  | hash | pub | runKey | tag => exact a _
  | nonce => exact (a _).bind fun _ => a _
  | seeds => exact (a _).bind fun _ => (a _).bind fun _ => a _
  | check | expects => exact (a _).map _
  | due => exact Still.map _ (m (fun _ => by exact a (.keyed _ (.mark ..))) _)
  | close l v s last b =>
    refine Still.bind (m (fun _ => by exact a (.keyed _ (.mark ..))) _) fun _ => Still.bind (m (fun _ => by exact a (.keyed _ (.mark ..))) _) fun _ => ?_
    cases last
    exacts [(Still.ret _).bind fun _ => (a _).bind fun _ => .ret _, Still.bind (m (fun _ => by exact a (.markHash ..)) _) fun _ => (a _).bind fun _ => .ret _]
theorem still_answer (i s) (x : Want G) : Still (answer N i s x) := (still_real ..).via fun z => ⟨noDraw_oracle N z⟩
variable (N) in
/-- The order for an input. -/
def ordered (l : Shares G) (x : Command (types G V) ⊕ Bid) : Octets G (Command (types G V) ⊕ Order G V) :=
  x.elim (pure ∘ .inl) fun b => .inr <$> N.order (l.map (·.2.1)) b
theorem noDraw_ordered (l x) : NoDraw (ordered N l x) := by
  rcases x with x | _ | _ | _
  · trivial
  · refine noDraw_map _ ?_
    rw [Setting.order]; split
    exacts [fun _ _ _ _ => trivial, trivial]
  all_goals trivial
theorem via_on (p : Octets G α) {r} (h : ∀ z, r (.inl z) = .ask z .ret) : (onOracles (Ask := Empty) (Ans := fun _ => Unit) p).via r = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact (congrArg (Prog.bind · _) (h x)).trans (congrArg _ (funext ih))
theorem machine_eq (i s x) : machine N i s x = ordered N s.1.1 x >>= fun y => (fun z => (z.1, s.1, z.2)) <$> (s.2.step i N.form s.1.1 y).via (answer N i s.1) := by
  refine (congrArg _ (via_on _ fun _ => rfl)).trans ?_
  rw [_root_.map_bind]
  refine congrArg _ (funext fun y => ?_)
  rw [Functor.map_map, Common.via_via]; rfl
theorem noDraw_machine (i s x) : NoDraw (machine N i s x) :=
  machine_eq (N := N) i s x ▸ noDraw_bind (noDraw_ordered ..) fun _ => noDraw_map _ ((still_desk ..).via (still_answer i s.1)).1
variable (N o) in
/-- The answers to the processes of machine i with the store s. -/
def asks (i : Party G) (s : Store G) (x : Want G) : x.Ans := eval o (answer N i s x)
variable (N o) in
/-- The step of machine i in the state s. -/
def stepOf (i : Party G) (s : Store G × Desk G V) (x : Command (types G V) ⊕ Bid) : Said G × Store G × Desk G V := eval o (machine N i s x)
theorem fixed_machine (i s x) : fixed o (machine N i s x) = .pure (stepOf N o i s x) := fixed_eval o (noDraw_machine ..)
theorem stepOf_eq (i s x) : stepOf N o i s x = let z := eval (asks N o i s.1) (s.2.step i N.form s.1.1 (eval o (ordered N s.1.1 x))); (z.1, s.1, z.2) := by
  rw [stepOf, machine_eq, eval_bind, eval_map, eval_via]; rfl
theorem stepOf_store (i s x) : (stepOf N o i s x).2.1 = s.1 := by rw [stepOf_eq]
theorem serve_on (bad i) (p : Octets G α) (z : (onBytes N).Shared) : (onOracles p).serve ((onBytes N).link bad i) z = (·, z) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
/-- The state of the game after a step of machine i. -/
def stepped (o : Tables G) (g : Config (onBytes N)) (i : Party G) (run : ℕ) (x : Command (types G V) ⊕ Bid) : Config (onBytes N) :=
  ⟨g.log.add (.step i run x (stepOf N o i (g.state i) x).1 []), update g.state i (stepOf N o i (g.state i) x).2, g.shared⟩
theorem step_on (i run x) (s : Store G × Desk G V) : (onBytes N).step i run x () s = onOracles ((fun y => ((y.1, []), y.2)) <$> machine N i s x) := by
  rw [machine_eq, _root_.map_bind]
  refine congrArg onOracles (congrArg _ (funext fun y => ?_))
  rw [Functor.map_map, Common.via_via]; rfl
theorem fixed_step {g : Config (onBytes N)} {i run x} : fixed o ((modelOnBytes N).answer (.step i run x) g) = .pure
    (if ¬ g.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ g.log.Started i run t) then (some ((stepOf N o i (g.state i) x).1, []), stepped o g i run x) else (none, g)) := by
  split_ifs with h
  · rw [Model.answer, if_pos ⟨h.1, trivial, h.2⟩, fixed_bind]
    show (PMF.bind (PMF.bind (PMF.pure ()) _) _) = _
    rw [PMF.pure_bind]
    show (PMF.bind (PMF.pure ()) _) = _
    rw [PMF.pure_bind, fixed_bind, step_on, serve_on, fixed_map, fixed_map, fixed_machine, PMF.pure_map, PMF.pure_map, PMF.pure_bind]
    exact congrArg PMF.pure (by unfold stepped; congr; exact Subsingleton.elim ..)
  · rw [Model.answer, if_neg fun u => h ⟨u.1, u.2.2⟩]; rfl
theorem eval_of {Z : Type} {W : Z → Type} {g : (z : Z) → W z} {p : Prog Z W α} {a} (h : fixed g p = .pure a) : eval g p = a := by
  have := MoulinMajority.Sealed.Seen.eval_mem g p
  rwa [h, PMF.mem_support_pure_iff] at this
theorem answer_fall {g : Config (onBytes N)} {i} (h : ¬ g.log.Corrupt i) :
    (modelOnBytes N).answer (.corrupt i) g = pure (some (g.state i), { g with log := g.log.add (.corrupt i) }) := by rw [Model.answer, if_pos ⟨trivial, h⟩]
theorem mem_fallen {z : Config (onBytes N)} {j} : j ∈ fallen z ↔ z.log.Corrupt j := by simp only [fallen, mem_filter, mem_univ, true_and]
theorem serve_seq (p : Net N α) (k : α → Net N β) (g) :
    (p >>= k).serve (modelOnBytes N).answer g = p.serve (modelOnBytes N).answer g >>= fun r => (k r.1).serve (modelOnBytes N).answer r.2 := Law.serve_bind ..
/-- A property that steps and falls keep holds on each path. -/
theorem kept_path {I : Config (onBytes N) → Prop} (fall : ∀ g i, I g → I { g with log := g.log.add (.corrupt i) })
    (step : ∀ g i run x, I g → ¬ g.log.Corrupt i → I (stepped o g i run x)) (p : Net N α) : ∀ g, I g → ∀ y ∈ outcomes o p g, I y.2 := by
  induction p with
  | ret a => intro g h y m; cases (PMF.mem_support_pure_iff ..).1 m; exact h
  | draw q k ih => intro g h y m; obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b g h y m
  | ask x k ih =>
    intro g h y m
    have m : y ∈ (fixed o ((modelOnBytes N).answer x g >>= fun r => (k r.1).serve (modelOnBytes N).answer r.2)).support := m
    rw [fixed_bind] at m
    obtain ⟨r, u, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    refine ih r.1 r.2 ?_ y m
    cases x with
    | oracle z => cases (PMF.mem_support_pure_iff ..).1 u; exact h
    | ideal _ x => exact x.elim
    | corrupt i =>
      cases (PMF.mem_support_pure_iff ..).1 u
      split_ifs; exacts [fall g i h, h]
    | step i run x =>
      rw [fixed_step] at u
      cases (PMF.mem_support_pure_iff ..).1 u
      split_ifs with c; exacts [step g i run x h c.1, h]

/-! ## The set-up -/
/-- The state of the game after a set-up that ends in z and keeps the shares l, with the pair keys K and the hedges h. -/
def begun (N : Setting G V) (v : V) (z : Stand G) (l : Shares G) (K : Party G × Party G → Dig) (h : Party G → Dig) : Config (onBytes N) :=
  ⟨⟨(l.map (·.2.1), v), z.falls.map .corrupt⟩,
    fun i => ((if i ∈ z.falls then l.map fun y => (y.1, y.2.1, 0) else mine l i, fun j => K (pairOf i j), h i), {}), z.falls⟩
theorem fixed_low (p : X α) : fixed o ((p.via fun z => (.ask (.inl z) .ret : Prog (Oracle G) (Oracle.Ans G) _)).via N.oracle) = fixed (fun z => o (.inl z)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (PMF.bind q) (funext ih)
  | ask z k ih => exact ih _
/-- The paths of the game are the paths of the set-up, with any pair keys and hedges, and then those of the adversary. -/
theorem mem_play {A : Threshold.Adversary (onBytes N) α} {y} : y ∈ (fixed o (play N A)).support ↔
    ∃ r ∈ (fixed (fun z => o (.inl z)) (N.driver.serve Stand.answer .init)).support, ∃ K h,
      let g := begun N r.1.1 r.2 (r.2.s.stored.filter fun y => r.1.2 y.2.1 && decide (y.2.1.committee = N.home)) K h
      y ∈ outcomes o (A (g.log.pub, fun i => if i ∈ g.shared then some (g.state i) else none)) g := by
  have e : N.form.driver = Functor.map (f := Prog _ _) (fun r => (r.1, fun k => r.2 k && decide (k.committee = N.home))) N.driver := rfl
  rw [play, fixed_bind, show (onBytes N).setup = Prog.via N.oracle (_ >>= _) from rfl, Hop.via_bind, fixed_bind, fixed_low, e, MoulinMajority.Threshold.serve_map', fixed_map]
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
  constructor
  · rintro ⟨_, ⟨_, ⟨r, mr, rfl⟩, ms⟩, m⟩
    obtain ⟨K, -, ms⟩ := (PMF.mem_support_bind_iff ..).1 ms
    obtain ⟨h, -, ms⟩ := (PMF.mem_support_bind_iff ..).1 ms
    cases (PMF.mem_support_pure_iff ..).1 ms
    exact ⟨r, mr, K, h, m⟩
  · rintro ⟨r, mr, K, h, m⟩
    refine ⟨_, ⟨_, ⟨r, mr, rfl⟩, (PMF.mem_support_bind_iff ..).2 ⟨K, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_bind_iff ..).2
      ⟨h, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩⟩, m⟩
theorem full_support (o : Tables G) (z) : o z ∈ (Octet.law G z).support := by
  rcases z with z | f | x
  · cases z <;> exact PMF.mem_support_uniformOfFintype _
  · cases f <;> exact PMF.mem_support_uniformOfFintype _
  · cases x with
    | keyed _ u => cases u <;> exact PMF.mem_support_uniformOfFintype _
    | _ => exact PMF.mem_support_uniformOfFintype _
end MoulinMajority.Adaptive.Sealed.OnBytes.Witness
