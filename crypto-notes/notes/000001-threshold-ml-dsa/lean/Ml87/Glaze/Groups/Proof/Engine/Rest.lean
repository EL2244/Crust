import Common.Hops.Proof.LawVal
import Common.Hops.Proof.LawPlay
import Ml87.Glaze.Groups.Proof.Engine.Hosted
-- A copy of `Ml87.Glaze.Joined.Proof.Engine.Rest` for keys on small groups.
/-! # The games of the engine's theorem and of the simulator, as games of machines -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical
open Moulin.Engine (Face Mode World Crs Top Trapdoor hybrid inTop)
open MoulinUnaided.Engine (Consistent honestPart)
attribute [local irreducible] Prog.Same layout Moulin.Engine.crs Moulin.Engine.trapdoor
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {τ : Testing} {r : ℕ} {s : Crs (setup Γ C)} {π : Trapdoor (setup Γ C)} {n : Numbers}

abbrev Outer (Γ : Setting) (τ : Testing) := Config (scheme₂ Γ τ (late Γ))
def pools (g : Outer Γ τ) (l : Pools Γ) : Outer Γ τ := { g with shared := (l, g.shared.2) }
theorem store_eq (told u) (g : Outer Γ τ) (l) : store told u (pools g l) = (lodge told u l).map (pools g) := by
  unfold store lodge
  show Option.elim (do let y ← decode told; pure (y, ← l y.1)) _ _ = _
  generalize (do let y ← decode told; pure (y, ← l y.1) : Option _) = o
  rcases o with _ | ⟨y, p⟩
  · exact sure_map rfl
  · simp only [Option.elim_some]; split
    · rw [PMF.map_comp]; rfl
    · exact sure_map rfl
theorem late_call {Qa Qs} {g : Outer Γ τ} (bad : g.log.Corrupt = (· ∈ C)) (y : Late.Net Γ) (l) :
    ((fun z => (z.1.getD y.refuse, z.2)) <$> (model₂ Γ τ (late Γ) Qa Qs).answer (.ideal none (.inl y)) (pools g l)).Same
      ((fun z => (z.1, pools g z.2)) <$> sample ((late Γ).net (· ∈ C) y l)) := by
  have e : (model₂ Γ τ (late Γ) Qa Qs).answer (.ideal none (.inl y)) (pools g l) = (fun z => (some z.1, (⟨g.log, g.state, z.2⟩ : Outer Γ τ))) <$>
      sample (((late Γ).net g.log.Corrupt y l).map fun z => (z.1, z.2, g.shared.2)) := by rw [Model.answer, if_pos (by simp)]; rfl
  rw [e, bad, Functor.map_map]
  exact (mapped ((late Γ).net (· ∈ C) y l) (fun z => (z.1, z.2, g.shared.2)) fun z => (z.1, (⟨g.log, g.state, z.2⟩ : Outer Γ τ))).symm
/-- The simulator's mode, where each session passes by the final call. -/
def boxing {F : Face (setup Γ C)} : Mode F := { (hybrid (rules r) s π r : Mode F) with pass := fun w _ a => w.finalCall (rules r) s a }
theorem act_boxing {F : Face (setup Γ C)} (v : F.W) (x : Act (setup Γ C)) {w : World (setup Γ C)} (h : w.Sane (rules r)) :
    (x.on v).serve (fun y w => ofCoins (Moulin.Engine.answer (rules r) s (hybrid (rules r) s π r) y w)) w =
      (x.on v).serve (fun y w => ofCoins (Moulin.Engine.answer (rules r) s (boxing (r := r) (s := s) (π := π)) y w)) w := by
  cases x with
  | pass c =>
    simp only [Act.on, serve_map, serve_call, Moulin.Engine.answer]
    rcases ha : w.runs[c]? with _ | a
    · rfl
    · have : c < r := (List.getElem?_eq_some_iff.1 ha).1.trans_le h.length
      simp only [hybrid, boxing, this, true_or, if_true]
  | _ => simp only [Act.on, serve_call]; rfl
theorem inTop_call {F : Face (setup Γ C)} (x : F.Q) : ofCoins (inTop F (Coin.call x)) = call (R := Top.Reply F) (.base x) := rfl
/-- The final call, beside a host that answers it as `f` does. -/
theorem final_hosted {F : Face (setup Γ C)} {E σ : Type} {v : F.W} {k : (y : Top F) → σ → Oracles Γ (y.Reply F × σ)} {put : E × Pools Γ → σ} {f}
    (h : ∀ a u out l, ((fun y => (y.1.map fun _ => (), y.2)) <$> (ofCoins (inTop F (F.box (some v) (.final a u out)))).serve k (put l)).Same
      ((fun y => (y.1, put y.2)) <$> sample (if Consistent layout [] a u out then (f a u out l.2).map (some (), l.1, ·) else .pure (none, l)))) (w a l) :
    ((fun y => (y.1.map fun _ => (), y.2)) <$> (ofCoins (w.finalCall (rules r) s a v)).serve k (put l)).Same ((fun y => (y.1, put y.2)) <$> sample (closing r s f w a l)) := by
  unfold World.finalCall closing
  rcases a.kept with _ | κ
  · exact sure (none, l) fun y : Option Unit × _ => (y.1, put y.2)
  rcases e : κ.out with _ | out <;> simp only [e, Option.bind_eq_bind, Option.bind_some, Option.bind_none, Option.pure_def, Option.elim_none, Option.elim_some]
  · exact sure (none, l) fun y : Option Unit × _ => (y.1, put y.2)
  · exact h ..

/-! ## The adversary of the engine's theorem -/
variable (B : Adversary (scheme₂ Γ τ (deferred (engine Γ C r))) (Forgery (types Γ)))
abbrev Above (C : Finset (Party Γ.ρ)) (τ : Testing) := Outer Γ τ × Moulin.Engine.Tossed (setup Γ C)
theorem coupled_game {ν : Mode (rest C τ n).face} {μ pass} {k : (y : Top (rest C τ n).face) → Above C τ → Oracles Γ (y.Reply _ × Above C τ)}
    (base : ∀ y g, k (.base (.inl y)) (g, []) = (fun z => (z.1, z.2, [])) <$> (rest C τ n).answer y g)
    (act : ∀ (g : Outer Γ τ) (x : Act (setup Γ C)) w l, w.Sane (rules r) → (((x.on ()).serve (fun y w => ofCoins (Moulin.Engine.answer (rules r) s ν y w)) w).serve k (pools g l.2, [])).Same
      (shape (fun l : Unit × Pools Γ => (pools g l.2, [])) <$> sample (acted (rules r) s μ pass x w l))) (x) :
    ((coupled B (x.1, s)).serve (paired (fun y w => ofCoins (Moulin.Engine.answer (rules r) s ν y w)) k)
        (⟨[], [], [], []⟩, ⟨⟨x.1.1, C.toList.map .corrupt⟩, x.2, fun _ => none, {}⟩, []) >>= fun z => verdict τ n.Qa n.Qs z.1 z.2.2.1.log).Same
      (sample (onLate r s μ pass (fun _ _ l => l) ()).start >>= (onLate r s μ pass (fun _ _ l => l) ()).from τ C n.Qa n.Qs B x) := by
  let H := paired (fun y w => ofCoins (Moulin.Engine.answer (rules r) s ν y w)) k
  have outer (y : Move (scheme₂ Γ τ (late Γ))) (nf : ∀ c id u, y ≠ .ideal c (.inl (.finish id u))) (w g) :
      H (.base (.inl y)) (w, g, []) = (fun z => (some z.1, w, z.2, [])) <$> (model₂ Γ τ (late Γ) n.Qa n.Qs).answer y g := by
    have e : (rest C τ n).answer y g = (model₂ Γ τ (late Γ) n.Qa n.Qs).answer y g := by
      rcases y with y | _ | _ | ⟨c, (_ | _ | _ | _ | _) | y⟩ <;> first | rfl | exact absurd rfl (nf _ _ _)
    simp only [H, paired, Moulin.Engine.answer, Sum.isLeft_inl, if_true, ofCoins_map, serve_map]
    erw [serve_call, base, e]
    simp only [Functor.map_map]
  refine .trans ?_ (Prog.Same.sample_pure ..).symm
  rw [coupled, serve_map, bind_map_left, Machine.from]
  refine Like.same ((relayed_inv (H := H) (mk := fun (w : World (setup Γ C) × Unit) g => (w.1, g, [])) (Inv := fun _ w => w.1.Sane (rules r)) rfl (fun y w g ne => .of_eq ?_)
    (fun y t w g iv bad => ?_) (fun y z iv u hu => ?_) (fun _ _ _ _ h => h) _ _ (⟨[], [], [], []⟩, ()) _ _ _ Moulin.Engine.sane_empty).bind fun a b ⟨e, w, g, e', lg, _⟩ => ?_)
  · rw [serve_map, serve_call, outer _ fun _ _ _ => ne _ _, Functor.map_map]; rfl
  · rw [serve_via]
    refine (couple_hosted (μ := μ) (pass := pass) (hint := fun _ _ l => l) (fun u : World (setup Γ C) × Unit × Pools Γ => (u.1, pools g u.2.2, [])) (fun q u nf su => ?_) y t
      ((), g.shared.1) iv).trans (mapped _ (fun y : _ × _ × _ × _ × _ => (y.1, y.2.1, (y.2.2.1, y.2.2.2.1), y.2.2.2.2))
        fun z => ((z.1, z.2.1), z.2.2.1.1, pools g z.2.2.2, []))
    rcases q with (q | q) | q
    · simp only [H, serve_paired]
      refine ((act g q u.1 u.2 su).map _).trans (.of_eq ?_)
      rw [Functor.map_map]; rfl
    · exact sure ((), u) fun y => (y.1, y.2.1, pools g y.2.2.2, [])
    · simp only [serve_map, serve_call]
      rw [outer (.ideal none (.inl q)) (fun _ _ _ e => by cases e; cases nf), Functor.map_map, Functor.map_map]
      have := (late_call (Qa := n.Qa) (Qs := n.Qs) bad q u.2.2).map fun z => (z.1, u.1, z.2, ([] : Moulin.Engine.Tossed (setup Γ C)))
      rw [Functor.map_map, Functor.map_map] at this
      exact this.trans (mapped _ (fun y : _ × Pools Γ => (y.1, u.1, u.2.1, y.2)) fun y => (y.1, y.2.1, pools g y.2.2.2, []))
  · obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
    exact joint_sane _ _ _ iv v hv
  · rw [e, e', lg, verdict_eq]; exact .refl _
theorem env_eq : (world₂ Γ).env = Env.random (rest C τ n).ν := congrArg Env.random (funext fun | .inl _ => rfl | .inr (.inl _) => rfl | .inr (.inr _) => rfl)
theorem init_same {β : Type} (f : (rest C τ n).I × Above C τ → Oracles Γ β) : (((draw C τ n).after layout).init >>= f).Same
    (opening C >>= fun x => f (x.1, ⟨⟨x.1.1, C.toList.map .corrupt⟩, x.2, fun _ => none, {}⟩, [])) := by
  refine .trans (.of_eq (show _ = dealing >>= fun d => sample (PMF.pure fun _ => none) >>= fun z => f ((d.1, fun i => if i ∈ C then some (d.2 i, fun _ => none) else none),
    ⟨⟨d.1, C.toList.map .corrupt⟩, fun i => (d.2 i, fun _ => none), z, {}⟩, []) from ?_)) ?_
  · simp only [MoulinUnaided.Engine.Draw.after, MoulinUnaided.Engine.Rest.after, bind_map_left, LawfulMonad.bind_assoc, pure_bind]; rfl
  · unfold opening; erw [bind_map_left]; exact Prog.Same.right _ fun d => Prog.Same.sample_pure ..
theorem no_toss (p v g) : ((draw C τ n).after layout).answer (.inr (none, .toss p v)) (g, []) = pure (none, g, []) := by
  show MoulinUnaided.Engine.Rest.functionality _ layout (.inr (none, .toss p v)) (g, []) = _
  rw [MoulinUnaided.Engine.Rest.functionality]; exact if_neg (Nat.lt_irrefl 0)

section
variable {G : Moulin.Engine.Setup} {F : Face G} {α : Type} (K : Moulin.Engine.After F α) (ρ : Moulin.Engine.Rules G) (A : F.I × Crs G → Prog (Moulin.Engine.Move F) Moulin.Engine.Move.Reply α)
theorem play_real : (K.real ρ).play A = Moulin.Engine.draws Moulin.Engine.crs >>= fun s => K.init >>= fun y =>
    (A (y.1, s)).serve (paired (fun y w => ofCoins (Moulin.Engine.answer ρ s (Moulin.Engine.real ρ s) y w)) K.around) (⟨[], [], [], []⟩, y.2) >>= fun z => K.last z.1 z.2.2 := by
  simp only [Game.play, Hop.play, Moulin.Engine.After.real, Moulin.Engine.After.under, (Hop.plays.1 _ _ _).1, LawfulMonad.bind_assoc, ofCoins_pure, serve_pure, pure_bind]
  refine (Law.bind_assoc ..).trans (congrArg _ (funext fun s => (Law.bind_assoc ..).trans (congrArg _ (funext fun y => ?_))))
  show (A (y.1, s)).serve (fun x (t : (Crs G × Mode F) × World G × K.σ) => (fun r => (r.1.1, t.1, r.1.2, r.2)) <$> (ofCoins (Moulin.Engine.answer ρ t.1.1 t.1.2 x t.2.1)).serve K.around t.2.2)
    ((s, Moulin.Engine.real ρ s), ⟨[], [], [], []⟩, y.2) >>= (fun z => (· && @decide True (Classical.propDecidable _)) <$> K.last z.1 z.2.2.2) = _
  rw [← serve_abs (fun u => ((s, Moulin.Engine.real ρ s), u)) (h := paired (fun y w => ofCoins (Moulin.Engine.answer ρ s (Moulin.Engine.real ρ s) y w)) K.around)
    (fun _ _ => by rw [paired, Functor.map_map]), bind_map_left]
  refine bind_congr fun z => ?_
  simp only [decide_true, Bool.and_true]
  exact id_map _
/-- How the ideal game answers the simulator's runs. -/
def within : (y : Top F) → K.σ → Prog K.Z K.V (y.Reply F × K.σ)
  | .base x, u => K.answer x u | .draw e l, u => (·, u) <$> sample (l.pmf e) | .enter .., u => pure (none, u)
theorem serve_inIdeal {β : Type} (p : Moulin.Engine.Mid F β) (u) : ((Moulin.Engine.inIdeal p).via strip).serve K.answer u = (ofCoins p).serve (within K) u := by
  rw [Moulin.Engine.inIdeal, via_via, serve_via]
  exact congrArg (Prog.serve · _ _) (funext₂ fun y u => by cases y; exacts [serve_call .., rfl, rfl])
theorem play_ideal : Hop.play K.init K.answer K.last ((Moulin.Engine.simulator ρ).run A) = K.init >>= fun y =>
    (ofCoins (do pure (← Moulin.Engine.crs, ← Moulin.Engine.trapdoor) : Moulin.Engine.Mid F (Crs G × Trapdoor G))).serve (within K) y.2 >>= fun p =>
    (A (y.1, p.1.1.withTrapdoor p.1.2)).serve (paired (fun y w => ofCoins (Moulin.Engine.answer ρ (p.1.1.withTrapdoor p.1.2) (hybrid ρ (p.1.1.withTrapdoor p.1.2) p.1.2 ρ.nb) y w)) (within K))
      (⟨[], [], [], []⟩, p.2) >>= fun z => K.last z.1 z.2.2 := by
  refine bind_congr fun y => ?_
  have e : (Moulin.Engine.simulator ρ).run A y.1 = Prog.via strip (Moulin.Engine.inIdeal (F := F) (do
      let s ← Moulin.Engine.crs; let π ← Moulin.Engine.trapdoor; pure ((y.1, s.withTrapdoor π), (s.withTrapdoor π, π), (⟨[], [], [], []⟩ : World G))) >>= fun u =>
      (A u.1).serve (fun x (t : (Crs G × Trapdoor G) × World G) => Moulin.Engine.inIdeal ((fun r => (r.1, t.1, r.2)) <$> Moulin.Engine.answer ρ t.1.1 (hybrid ρ t.1.1 t.1.2 ρ.nb) x t.2)) u.2 >>=
        fun r => pure r.1) := aside_strip _ _
  rw [e]
  simp only [via_bind, via_pure, serve_seq, serve_pure, serve_inIdeal, MoulinUnaided.Joined.ofCoins_bind', ofCoins_pure, LawfulMonad.bind_assoc, pure_bind]
  refine congrArg _ (funext fun s => congrArg _ (funext fun π => ?_))
  rw [via_serve, serve_serve_pair, bind_map_left, ← serve_abs (fun u : World G × K.σ => (((s.1.withTrapdoor π.1, π.1), u.1), u.2))
    (h := paired (fun y w => ofCoins (Moulin.Engine.answer ρ (s.1.withTrapdoor π.1) (hybrid ρ (s.1.withTrapdoor π.1) π.1 ρ.nb) y w)) (within K))
    (fun _ _ => by simp only [paired, serve_inIdeal, ofCoins_map, serve_map, Functor.map_map]) _ (⟨[], [], [], []⟩, π.2), bind_map_left]
theorem real_chance : (K.real ρ).chance A = (lazy K.ν (sample (fixed (fun _ => ()) (Moulin.Engine.draws Moulin.Engine.crs : Closed _)) >>= fun s => K.init >>= fun y =>
    (A (y.1, s)).serve (paired (fun y w => ofCoins (Moulin.Engine.answer ρ s (Moulin.Engine.real ρ s) y w)) K.around) (⟨[], [], [], []⟩, y.2) >>= fun z => K.last z.1 z.2.2)
      (fun _ => none) true).toReal := by
  refine Hop.chance_law _ _ ?_
  rw [play_real]
  exact ((draws_same _).left _).lazy_eq K.ν fun _ => none
def drawer : (y : Top (bare G)) → Unit → PMF (y.Reply _ × Unit) | .base y, _ => y.elim | .draw exact l, u => (l.pmf exact).map (·, u) | .enter .., u => pure (none, u)
variable (G) in
def plant : PMF ((Crs G × Trapdoor G) × Unit) := lawWith drawer (ofCoins (do pure (← Moulin.Engine.crs, ← Moulin.Engine.trapdoor) : Moulin.Engine.Mid (bare G) _)) ()
theorem ideal_chance : K.ideal.chance ((Moulin.Engine.simulator ρ).run A) = (lazy K.ν (K.init >>= fun y => sample ((plant G).map fun p => (p.1.1.withTrapdoor p.1.2, p.1.2)) >>= fun p =>
    (A (y.1, p.1)).serve (paired (fun y w => ofCoins (Moulin.Engine.answer ρ p.1 (hybrid ρ p.1 p.2 ρ.nb) y w)) (within K)) (⟨[], [], [], []⟩, y.2) >>= fun z => K.last z.1 z.2.2)
      (fun _ => none) true).toReal := by
  rw [Moulin.Engine.After.ideal, (Hop.fixes _ _ _ _ _ _ _ _ _ _ _ _).2.1, play_ideal]
  refine congrArg (fun μ : PMF Bool => (μ true).toReal) ((Prog.Same.right _ fun y => ?_).lazy_eq K.ν fun _ => none)
  refine ((Twin.same (k := within K) (h := drawer) (fun _ _ _ => .refl _) (fun _ _ _ => rfl) twin_plant y.2).left _).trans ?_
  rw [bind_map_left]
  refine .symm ((Prog.Same.sample_map _ _ _).trans ?_)
  unfold plant; exact .refl _
end
theorem last_eq (f u) : ((draw C τ n).after layout).last f u = (decide ·) <$> verdict τ n.Qa n.Qs f u.1.log :=
  congrArg (fun p : Oracles Γ Prop => (decide ·) <$> p) (goal_eq n.Qa n.Qs f u.1)

theorem chance_of {ι : Type} (μ : PMF ι) (m : ι → Machine (deferred (engine Γ C r))) {q : Oracles Γ Bool}
    (h : q.Same (opening C >>= fun x => sample μ >>= fun i => (decide ·) <$> (sample (m i).start >>= (m i).from τ C n.Qa n.Qs B x))) :
    (lazy (rest C τ n).ν q (fun _ => none) true).toReal = chance r n B μ m := by
  rw [chance, env_eq (C := C) (τ := τ) (n := n)]
  refine chance_eq (Z := Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) (V := Hashes₂ Γ) _ (h.trans (.of_eq ?_))
  exact ((_root_.map_bind ..).trans (bind_congr fun _ => _root_.map_bind ..)).symm
variable (C τ n) in
def aroundK : (y : Top (rest C τ n).face) → Above C τ → Oracles Γ (y.Reply _ × Above C τ) := ((draw C τ n).after layout).around
variable (C τ n) in
def withinK : (y : Top (rest C τ n).face) → Above C τ → Oracles Γ (y.Reply _ × Above C τ) := within ((draw C τ n).after layout)
abbrev lodged (g : Outer Γ τ) (l : Unit × Pools Γ) : Above C τ := (pools g l.2, [])
theorem hosts_real (g : Outer Γ τ) : Hosts (Moulin.Engine.real (rules r) s) () (aroundK C τ n) (lodged g) (Moulin.Engine.real (rules r) s) (entered r s) := by
  refine ⟨rfl, rfl, rfl, rfl, fun _ _ _ => .refl _, fun p v l => ?_, fun w c a l _ => ?_⟩
  · rw [inTop_call, serve_call]; exact .of_eq (no_toss ..)
  · simp only [Moulin.Engine.real, entered]
    rcases w.entry (rules r) s a with _ | e
    · exact sure (none, l) fun y : Option Unit × _ => (y.1, lodged g y.2)
    refine .trans (.of_eq (show _ = (fun y => (some (), y, [])) <$> sample (store e.told (fun _ => pure fun i => quartetAt ((honestPart e).shares i)) (pools g l.2)) from ?_)) ?_
    · simp only [Option.elim_some]
      erw [serve_call]
      simp only [aroundK, Moulin.Engine.After.around, MoulinUnaided.Engine.Draw.after, MoulinUnaided.Engine.Rest.after, MoulinUnaided.Engine.Rest.handOver, if_true, Functor.map_map]; rfl
    · rw [store_eq]
      exact (mapped _ _ fun y => (some (), y, [])).symm.trans (mapped _ (fun y => (some (), (), y)) fun y : Option Unit × _ => (y.1, lodged g y.2))
theorem hosts_ideal (g : Outer Γ τ) : Hosts (boxing (r := r) (s := s) (π := π)) () (withinK C τ n) (lodged g) (hybrid (rules r) s π r) (closing r s drawing) := by
  refine ⟨rfl, rfl, rfl, rfl, fun _ _ _ => .refl _, fun p v l => ?_, fun w c a l _ => final_hosted (put := lodged g) (fun a u out l => ?_) w a l⟩
  · rw [inTop_call, serve_call]; exact .of_eq (no_toss ..)
  · rw [inTop_call, serve_call]
    show Prog.Same (_ <$> (draw C τ n).functionality layout (.inr (some (), .final a u out)) (pools g l.2, [])) _
    rw [MoulinUnaided.Engine.Draw.functionality]
    by_cases c : Consistent layout [] a u out
    · rw [if_pos ⟨trivial, c⟩, if_pos c, draw, store_eq, Functor.map_map, Functor.map_map]
      exact (mapped _ _ fun y => (some (), y, [])).symm.trans (mapped _ (fun y => (some (), (), y)) fun y : Option Unit × _ => (y.1, lodged g y.2))
    · rw [if_neg fun q => c q.2, if_neg c]
      exact sure (none, l) fun y : Option Unit × _ => (y.1, lodged g y.2)
theorem strings_eq : strings C r = fixed (fun _ => ()) (Moulin.Engine.draws Moulin.Engine.crs : Closed _) := by
  unfold strings; dsimp only; rw [PMF.map_comp]; exact PMF.map_id _
theorem played {ν : Mode (rest C τ n).face} {μ pass} {k : (y : Top (rest C τ n).face) → Above C τ → Oracles Γ (y.Reply _ × Above C τ)}
    (base : ∀ y g, k (.base (.inl y)) (g, []) = (fun z => (z.1, z.2, [])) <$> (rest C τ n).answer y g)
    (act : ∀ (g : Outer Γ τ) (x : Act (setup Γ C)) w l, w.Sane (rules r) → (((x.on ()).serve (fun y w => ofCoins (Moulin.Engine.answer (rules r) s ν y w)) w).serve k (pools g l.2, [])).Same
      (shape (fun l : Unit × Pools Γ => (pools g l.2, [])) <$> sample (acted (rules r) s μ pass x w l))) (x) :
    ((coupled B (x.1, s)).serve (paired (fun y w => ofCoins (Moulin.Engine.answer (rules r) s ν y w)) k)
        (⟨[], [], [], []⟩, ⟨⟨x.1.1, C.toList.map .corrupt⟩, x.2, fun _ => none, {}⟩, []) >>= fun z => ((draw C τ n).after layout).last z.1 z.2.2).Same
      ((decide ·) <$> (sample (onLate r s μ pass (fun _ _ l => l) ()).start >>= (onLate r s μ pass (fun _ _ l => l) ()).from τ C n.Qa n.Qs B x)) := by
  refine .trans (.of_eq ?_) ((coupled_game B base act x).map _)
  rw [_root_.map_bind]
  exact bind_congr fun z => last_eq ..
theorem real_game : RealGame r n B := by
  rw [RealGame, real_chance, ← strings_eq (r := r)]
  generalize strings C r = μ
  exact chance_of B _ _ (.trans (Prog.Same.right _ fun s => init_same _) ((Prog.Same.sample_comm ..).trans (Prog.Same.right _ fun x => Prog.Same.right _ fun s =>
    played (s := s) (n := n) B (k := aroundK C τ n) (fun _ _ => rfl) (fun g q w l _ => (hosts_real (r := r) (s := s) g).acted q w l) x)))
theorem start_eq : (simulating C r).start = (plant (setup Γ C)).map fun y => ((y.1.1.withTrapdoor y.1.2, y.1.2), ({}, fun _ => (0, none)), ⟨[], [], [], []⟩, 0) := by
  unfold simulating plant
  dsimp only
  generalize ofCoins (do pure (← Moulin.Engine.crs, ← Moulin.Engine.trapdoor) : Moulin.Engine.Mid (bare (setup Γ C)) (Crs (setup Γ C) × Trapdoor (setup Γ C))) = p
  exact congrArg (fun h => PMF.map _ (lawWith h p ())) (funext₂ fun y _ => by cases y <;> rfl)
theorem planted_eq : planted C r = (plant (setup Γ C)).map fun y => (y.1.1.withTrapdoor y.1.2, y.1.2) := by rw [planted, start_eq]; exact PMF.map_comp ..
theorem ideal_game : IdealGame r n B := by
  rw [IdealGame, ideal_chance, ← planted_eq (r := r)]
  generalize planted C r = μ
  exact chance_of B _ _ ((init_same _).trans (Prog.Same.right _ fun x => Prog.Same.right _ fun y =>
    played (s := y.1) (n := n) B (ν := hybrid (rules r) y.1 y.2 r) (μ := hybrid (rules r) y.1 y.2 r) (pass := closing r y.1 drawing) (k := withinK C τ n)
      (fun _ _ => rfl) (fun g q w l sane => by rw [act_boxing _ _ sane]; exact (hosts_ideal g).acted q w l) x))

/-! ## The simulator beside the late session -/
def onward (y : Move (scheme₂ Γ τ (late Γ))) : Prog (Move (scheme₂ Γ τ (late Γ))) Move.Reply y.Reply := call y
def asking (z : Late.Net Γ) : Prog (Move (scheme₂ Γ τ (late Γ))) Move.Reply z.Reply := (·.getD z.refuse) <$> onward (.ideal none (.inl z))
theorem asked_late {g : Outer Γ τ} (bad : g.log.Corrupt = (· ∈ C)) (y l) : ((asking y).serve (model₂ Γ τ (late Γ) n.Qa n.Qs).answer (pools g l)).Same
    ((fun z => (z.1, pools g z.2)) <$> sample ((late Γ).net (· ∈ C) y l)) := by
  rw [asking, onward, serve_map, serve_call]; exact late_call bad y l
theorem watching_hosted {g : Outer Γ τ} (bad : g.log.Corrupt = (· ∈ C)) (q) (u : World (setup Γ C) × Table Γ × Pools Γ) (sane : u.1.Sane (rules r)) :
    (paired (fun q z => (watching r s π q z).via asking) (model₂ Γ τ (late Γ) n.Qa n.Qs).answer q ((u.1, u.2.1), pools g u.2.2)).Same
      ((fun y => (y.1, (y.2.1, y.2.2.1), pools g y.2.2.2)) <$> sample (beneath r s (hybrid (rules r) s π r) (closing r s finishing) (naming r s) q u)) := by
  let M := (model₂ Γ τ (late Γ) n.Qa n.Qs).answer
  rcases q with (q | ⟨id, i, c, t⟩) | q
  · let v : (y : Top (boxed (setup Γ C))) → Prog (Late.Net Γ) Late.Net.Reply (y.Reply _)
      | .base (.final a u out) => if Consistent layout [] a u out then
          (decode (Γ := Γ) out.told).elim (pure (some ())) fun y => some <$> call (R := Late.Net.Reply) (.finish y.1 (named a u out)) else pure none
      | .base (.toss ..) => pure none | .draw exact l => sample (l.pmf exact) | .enter .. => pure none
    let k (y : Top (boxed (setup Γ C))) (z : Table Γ × Outer Γ τ) : Oracles Γ (y.Reply _ × Table Γ × Outer Γ τ) := (fun x => (x.1, z.1, x.2)) <$> ((v y).via asking).serve M z.2
    have H : Hosts (boxing (r := r) (s := s) (π := π)) () k (fun l : Table Γ × Pools Γ => (l.1, pools g l.2)) (hybrid (rules r) s π r) (closing r s finishing) := by
      refine ⟨rfl, rfl, rfl, rfl, fun _ _ _ => .refl _, fun _ _ _ => .refl _, fun w c a l _ =>
        final_hosted (put := fun l : Table Γ × Pools Γ => (l.1, pools g l.2)) (fun a u out l => ?_) w a l⟩
      rw [inTop_call, serve_call]
      simp only [k, v, finishing]
      split
      swap; · exact sure (none, l) fun y : Option Unit × _ => (y.1, y.2.1, pools g y.2.2)
      rcases decode (Γ := Γ) out.told with _ | y
      · simp only [Option.elim_none, PMF.pure_map]; exact sure (some (), l) fun y : Option Unit × _ => (y.1, y.2.1, pools g y.2.2)
      simp only [Option.elim_some, via_map, via_call, serve_map, Functor.map_map, PMF.map_comp]
      refine ((asked_late bad _ l.2).map _).trans ?_
      rw [Functor.map_map]
      exact mapped ((late Γ).net (· ∈ C) (.finish y.1 (named a u out)) l.2) (fun x => (some (), l.1, x.2)) fun y : Option Unit × Table Γ × Pools Γ => (y.1, y.2.1, pools g y.2.2)
    have := (H.acted (ρ := rules r) (s := s) q u.1 u.2).map fun y : (q.Reply × World (setup Γ C)) × Table Γ × Outer Γ τ => (y.1.1, (y.1.2, y.2.1), y.2.2)
    rw [← act_boxing _ _ sane, ← serve_abs (fun x => (u.2.1, x)) (h := fun y x => ((v y).via asking).serve M x) (fun _ _ => rfl), Functor.map_map, Functor.map_map, ← serve_via, ← via_via] at this
    refine .trans (.of_eq ?_) this
    simp only [paired, watching, via_map, serve_map, Functor.map_map]
    exact congrArg (fun v' => _ <$> Prog.serve M (Prog.via asking (Prog.via v' _)) _) (funext fun y => by rcases y with (_ | _) | _ | _ <;> rfl)
  · simp only [paired, watching, via_bind, via_call, via_pure, serve_seq, serve_pure, _root_.map_bind, map_pure]
    refine ((asked_late bad _ u.2.2).left _).trans ?_
    rw [bind_map_left]
    refine (Prog.Same.sample_pure ..).trans (.trans (.of_eq ?_) (sure ((), u.1, naming r s (id, i, c, t) u.1 u.2) fun y => (y.1, (y.2.1, y.2.2.1), pools g y.2.2.2)))
    simp only [naming]; congr!
  · simp only [paired, watching, via_map, via_call, serve_map, Functor.map_map]
    refine ((asked_late bad q u.2.2).map _).trans ?_
    rw [Functor.map_map]
    exact mapped _ (fun y : _ × Pools Γ => (y.1, u.1, u.2.1, y.2)) fun y => (y.1, (y.2.1, y.2.2.1), pools g y.2.2.2)
theorem sim_game : SimGame r n B := by
  let T := simulating C r
  let M := (model₂ Γ τ (late Γ) n.Qa n.Qs).answer
  let ν (x : (deferred (engine Γ C r)).Net) (z : T.State × Unit × Pools Γ) : PMF ((deferred (engine Γ C r)).Reply x × T.State × Unit × Pools Γ) :=
    (joint r z.1.1.1 (hybrid (rules r) z.1.1.1 z.1.1.2 r) (closing r z.1.1.1 finishing) (naming r z.1.1.1) x z.1.2.1 z.1.2.2.1 (z.1.2.2.2, z.2.2)).map fun y =>
      (y.1, (z.1.1, y.2.1, y.2.2.1, y.2.2.2.1), (), y.2.2.2.2)
  refine Prog.Same.pr ?_ _
  rw [game_eq]
  refine Prog.Same.right _ fun x => (Prog.Same.sample_pure ..).trans ?_
  have st : T.start = (planted C r).map fun y => (y, ({}, fun _ => (0, none)), ⟨[], [], [], []⟩, 0) := by rw [planted_eq, PMF.map_comp, start_eq]; rfl
  show Prog.Same ((sample T.start >>= fun θ => Prod.fst <$> (B x.1).serve (relaying C onward (fun y s => (T.net y s).via asking) T.own) θ).serve M _ >>= _) _
  rw [serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc, st]
  refine (Prog.Same.sample_map ..).trans (Prog.Same.right _ fun y => .trans ?_ (Prog.Same.sample_pure ..).symm)
  refine .trans ?_ (Machine.tied τ C n.Qa n.Qs B (m := stacked (late Γ) C (.pure ((y, ({}, fun _ => (0, none)), ⟨[], [], [], []⟩, 0), (), fun _ => none)) ν T.own) (m' := simBelow r y.1 y.2)
    (I := fun z z' => z = ((y, z'.1, z'.2.1), (), z'.2.2)) (fun q z z' e => ?_) (fun i q z z' e => ?_) x rfl)
  · rw [serve_map, bind_map_left, Machine.from]
    refine Like.same ((relayed_inv (H := M) (mk := fun (_ : Unit) g => g) (Inv := fun t _ => t.2.2.1.Sane (rules r)) rfl (fun q _ g _ => .of_eq ?_)
      (fun q t _ g iv bad => ?_) (fun q z iv u hu => ?_) (fun _ _ _ _ h => h) _ _ () _ _ _ Moulin.Engine.sane_empty).bind fun a b ⟨e, w, g, e', lg, _⟩ => ?_)
    · rw [onward, serve_call]; exact (id_map _).symm
    · have := (couple_hosted (k := paired (fun q z => (watching r t.1.1 t.1.2 q z).via asking) M) (fun u : World (setup Γ C) × Table Γ × Pools Γ => ((u.1, u.2.1), pools g u.2.2))
        (fun q u _ su => watching_hosted bad q u su) q t.2.1 (t.2.2.2, g.shared.1) iv).map fun z => ((z.1.1, t.1, z.1.2, z.2.1), z.2.2)
      rw [serve_paired, ← via_serve, Functor.map_map, Functor.map_map] at this
      refine .trans (.of_eq ?_) (this.trans (mapped _ (fun y : _ × Coupled Γ C × World (setup Γ C) × Table Γ × Pools Γ => ((y.1, (t.1, y.2.1, y.2.2.1, y.2.2.2.1), (), y.2.2.2.2) : _ × T.State × Unit × Pools Γ))
        fun z => ((z.1, z.2.1), pools g z.2.2.2)))
      simp only [T, simulating, via_map, serve_map]; rfl
    · obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
      exact joint_sane _ _ _ iv v hv
    · rw [e, e', lg, verdict_eq]; exact .refl _
  · subst e; exact .both _ fun _ _ => ⟨rfl, rfl⟩
  · subst e; dsimp only; split
    · exact .pure ⟨rfl, rfl⟩
    · exact .both _ fun _ _ => ⟨rfl, rfl⟩

end Glaze.Game.Joined.OnEngine
