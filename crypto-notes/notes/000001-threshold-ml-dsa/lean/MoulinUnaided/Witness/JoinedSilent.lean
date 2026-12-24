import MoulinUnaided.Proof.Released.PathNever
import MoulinUnaided.Witness.Silent
/-! # On the engine, the goal of delivery fails with a silent signer

These are the controls of `Path.Delivers` and `Late.Witness.Delivers`. A network may make any moves in the engine and after it, and hand the
coordinator any values. If it never hands one signer the reply that opens round 4, then it never meets the goal. One such relay still meets
the plain goal `Model.delivered` on the path of zeros. -/
noncomputable section
namespace MoulinUnaided.Joined
open Common Common.Threshold Common.Channels Moulin Finset Classical Function Middle
open Moulin.Engine (Crs World Tossed Top After Face)
open MoulinUnaided.Witness (caps com request mem_pure mem_of_eq)
open MoulinUnaided.Witness.Stops (last isSum stray step_calls leaves_marked fetch_named answer_step answer_other)
open Path (pair built judged start fixed_map')
open Late.Witness (Answers restBy sure_serve of_lazy leaves_fst)

/-- The moves that hand party `i` the reply before round 4. -/
def opens (i : ℕ) : Move (scheme caps) → Bool | .step j _ (.inr (.sum _)) => j = i | _ => false
/-- The same mark on the moves of a joined game. -/
def lifted {G α} (K : Engine.Rest G α) (mark : K.Q → Bool) : Engine.Move K.face → Bool | .base (.inl x) => mark x | _ => false
/-- **Round 4 of each signer is needed.** -/
def Path.Silent : Prop := ∀ i (A : _ → Path.Player (Session τ × Request τ)), (∀ x, (A x).Calls (lifted _ (opens i)) 0) →
  (∀ x, Leaves (i ∈ ·.2.signers) (A x)) → ((judged built).real (rules 4)).chance A = 0
/-- A relay that loads no batch, so that both signers stay silent on the request, and that hands the coordinator the values 0. -/
def Path.junk (msg : Bytes) : Path.Player (Session τ × Request τ) :=
  (fun key => let k := key.getD default; (⟨⟨k, com⟩, 0, 3⟩, request k msg)) <$> OptionT.run do
    let key ← Path.opening; let _ ← OptionT.mk (Path.batched 2 Path.loaded ⟨1, key, 0, 0⟩)
    Path.later do
      Path.both 1 (.inl (.other (.batch 1 0 {0, 1} .small))); Path.both 2 (.inl (.sign (request key msg)))
      let _ ← Path.go 0 3 (.inl (.coordinate (request key msg))); let _ ← Path.go 0 3 (.inr (.last .small 0 0 0))
    pure key
/-- **The goal tells this relay from the honest one**, which the plain goal does not. -/
def Path.Junk : Prop := ∀ msg, 0 < ((judged (model caps).delivered).real (rules 4)).chance (fun _ => Path.junk msg) ∧
  ((judged built).real (rules 4)).chance (fun _ => Path.junk msg) = 0
/-- **Round 4 of each signer is needed with the notes of late approval too.** -/
def Late.Witness.Silent : Prop := ∀ i (A : _ → Late.Witness.Player (Late.answer caps) built (Session τ × Request τ)),
  (∀ x, (A x).Calls (lifted _ (opens i)) 0) → (∀ x, Leaves (i ∈ ·.2.signers) (A x)) →
  (((restBy (Late.answer caps) built).after layout).real (rules 4)).chance A = 0

attribute [local irreducible] Prog.Same handed Engine.crs
variable {i : ℕ} {α γ : Type}
/-- Party `i` is honest and has sent nothing in round 4. -/
def Mute (i : ℕ) (c : Cfg caps) : Prop := ¬ c.log.Corrupt i ∧ ∀ a, last a → c.shared.2.sent a i = none
theorem Mute.loses {c : Cfg caps} (h : Mute i c) {x : Session τ × Request τ} (hi : i ∈ x.2.signers) : Leaves (¬ ·) (built x c) :=
  Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun _ _ ⟨_, sid, a, _, _, _, _, _, _, all⟩ => by
    obtain ⟨b, -, -, hS, -, -, _, _, _, _, -, -, -, -, s, -⟩ := all i hi h.1
    have := Option.ite_none_right_eq_some.1 s |>.1 i (mem_filter.2 ⟨show i ∈ b.task.S from hS ▸ hi, h.1⟩)
    cases (congrArg Option.isSome (h.2 _ rfl)).symm.trans this
theorem step_sent {j n m bad} (x) (hx : opens i (.step j n x) = false) (z) : Leaves (fun r => ∀ a, last a → r.2.2.sent a i = z.2.sent a i)
    ((Machine.step j n m x).serve (Witness.Stops.link bad j) z) := by
  refine (leaves_marked (T := fun _ => True) (I := fun s : Witness.Stops.Shared => ∀ a, last a → s.2.sent a i = z.2.sent a i)
    (fun y s e h => ?_) (step_calls x) (Leaves.of_forall (fun _ => trivial) _) z fun _ _ => rfl).mono fun _ h => h.2
  rcases y with (y | _ | ⟨sid, u, new⟩) | y
  · exact fun _ => h
  · cases e
  · exact Leaves.bind (Leaves.map _ (Leaves.of_forall (fun _ => by exact h) _)) fun _ => id
  · show ∀ a, last a → (ite _ _ _ : _ × Witness.Stops.Shared).2.2.sent a i = _
    split_ifs
    · exact h
    refine fun a l => Eq.trans ?_ (h a l)
    cases y with
    | send a' v =>
      simp only [Board.act]
      split_ifs; swap; · rfl
      refine (put_apply ..).trans (if_neg ?_)
      rintro ⟨rfl, rfl⟩
      simp only [stray, l, Bool.true_and, Bool.not_eq_false'] at e
      rcases x with _ | x; · cases e
      cases x <;> first | exact Bool.noConfusion e | simp [opens] at hx
    | release a' => simp only [Board.act]; split; split_ifs <;> rfl; rfl
    | passes a' => simp only [Board.act]; split_ifs <;> rfl
    | _ => rfl
theorem early_mute {x c} (hx : opens i x = false) (h : Mute i c) : Leaves (Mute i ·.2) ((model caps).answer x c) := by
  by_cases q : ∀ j n y, x ≠ .step j n y
  · exact (answer_other q).mono fun r ⟨e₁, _, e₃, _⟩ => ⟨e₁ ▸ h.1, e₃ ▸ h.2⟩
  push Not at q
  obtain ⟨j, n, y, rfl⟩ := q
  exact answer_step (Mute i) h ((step_sent y hx _).mono fun r s =>
    ⟨fun m => h.1 ((List.mem_cons.1 m).resolve_left nofun), fun a l => (s a l).trans (h.2 a l)⟩)
theorem late_mute {x c} (hx : opens i x = false) (h : Mute i c) : Leaves (Mute i ·.2) (Late.answer caps x c) := by
  cases x with
  | step j n y =>
    refine Leaves.map _ ((early_mute hx h).mono fun ⟨o, _⟩ s => ?_)
    cases o; exacts [s, ⟨fun m => h.1 ((List.mem_cons.1 m).resolve_left nofun), s.2⟩]
  | _ => exact early_mute hx h
theorem play_any {G : Engine.Setup} {F : Face G} (K : After F α) (ρ : Engine.Rules G) (A : F.I × Crs G → Prog (Engine.Move F) Engine.Move.Reply α) {u z}
    (hi : K.init = pure (u, z)) : Prog.Same (Q := K.Z) (R := K.V) ((K.real ρ).play A) (Engine.draws Engine.crs >>= fun s =>
      (A (u, s)).serve (fun y (t : World G × K.σ) => (fun r => (r.1.1, r.1.2, r.2)) <$> (ofCoins (Engine.answer ρ s (Engine.real ρ s) y t.1)).serve K.around t.2)
        (⟨[], [], [], []⟩, z) >>= fun r => (fun b => b && @decide True (propDecidable _)) <$> K.last r.1 r.2.2) := by
  simp only [Game.play, Hop.play, Engine.After.real, Engine.After.under, (Hop.plays.1 _ _ _).1, hi]
  erw [LawfulMonad.bind_assoc]
  refine Prog.Same.right _ fun s => ?_
  have := (serve_hosts (B := fun _ => True) (φ := fun t : World G × K.σ => ((s, Engine.real ρ s), t))
    (h := fun y t => (fun r => (r.1.1, r.1.2, r.2)) <$> (ofCoins (Engine.answer ρ s (Engine.real ρ s) y t.1)).serve K.around t.2)
    (h' := fun x t => (fun r => (r.1.1, t.1, r.1.2, r.2)) <$> (ofCoins (Engine.answer ρ t.1.1 t.1.2 x t.2.1)).serve K.around t.2.2)
    (mark := fun _ => false) (fun _ _ _ _ => Leaves.of_forall (fun _ => trivial) _) (fun _ _ _ _ => by rw [Functor.map_map])
    (A (u, s)) (Prog.Calls.none _ 0).law (⟨[], [], [], []⟩, z) trivial).left fun r => (fun b => b && @decide True (propDecidable _)) <$> K.last r.1 r.2.2.2
  exact .trans this (.of_eq (bind_map_left ..))
def judgedBy (h : Answers) (win : Goal (scheme caps) γ) : After (restBy h win).face (Session τ × Request τ) :=
  let K := (restBy h win).after layout; ⟨K.σ, K.Z, K.V, K.ν, K.init, K.answer, K.enter, fun a w => (decide ·) <$> built a w.1.1⟩
variable {h : Answers} (hh : ∀ x c, opens i x = false → Mute i c → Leaves (Mute i ·.2) (h x c))
include hh
theorem move_mute {win : Goal (scheme caps) γ} (g : Table) (s) (y : Engine.Move (restBy h win).face) (t : Under caps pair ∅ 2) (m : lifted _ (opens i) y = false)
    (u : Mute i t.2.1.1) : ∀ r ∈ (fixed g (Late.Witness.real h win s y t)).support, Mute i r.2.2.1.1 := fun r hr => by
  by_cases q : ∃ x, y = .base x
  · obtain ⟨x | x, rfl⟩ := q
    · rw [show Late.Witness.real h win s (.base (.inl x)) t = _ from (serve_call ..).symm.trans (Late.Witness.below_real s x t), fixed_map', PMF.mem_support_map_iff] at hr
      obtain ⟨r, hr, rfl⟩ := hr
      by_cases ho : Open caps t.2.1.2 x
      · rw [gate_open ho] at hr; exact Core.fix_leaves g (hh x _ m u) r hr
      · obtain ⟨a, e⟩ := gate_shut ho
        rw [e] at hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact u
    · rw [Late.Witness.real, Engine.answer, if_neg nofun] at hr
      cases (PMF.mem_support_pure_iff ..).1 hr; exact u
  rw [Late.Witness.real, fixed_map', PMF.mem_support_map_iff] at hr
  obtain ⟨r, hr, rfl⟩ := hr
  let e : Top (restBy h win).face → Bool | .base (.inr (none, .toss ..)) => false | .base _ => true | _ => false
  refine sure_serve g (B := fun z : (Cfg caps × Lives) × Tossed (pair.setup ∅ 2) => Mute i z.1.1) (mark := e) (fun y z m hz => ?_) _
    (cnt_mode (e := e) (fun _ _ => rfl) (fun _ _ => ⟨le_rfl, fun _ => trivial⟩) (rules 4) s (cnt_real (fun _ _ => rfl) (rules 4) s) y
      (fun x e => (q ⟨x, e⟩).elim) t.1) t.2 u r hr
  refine Core.fix_leaves g ?_
  rcases y with (y | ⟨_ | v, _ | _⟩) | _ | ⟨v, o⟩ <;> first | cases m | skip
  · show Leaves _ (ite _ _ _)
    split_ifs; exacts [fun _ => hz, hz]
  · exact fun _ => hz
  · show Leaves _ ((restBy h win).handOver v o z)
    rw [Engine.Rest.handOver, if_pos trivial]
    refine Leaves.map _ ?_
    show Leaves _ (ite _ _ _)
    split_ifs; exacts [fun _ => hz, hz]
theorem never_built {win : Goal (scheme caps) γ} (A : _ → Late.Witness.Player h win (Session τ × Request τ))
    (c : ∀ x, (A x).Calls (lifted _ (opens i)) 0) (l : ∀ x, Leaves (i ∈ ·.2.signers) (A x)) : ((judgedBy h win).real (rules 4)).chance A = 0 := by
  rw [chance_real _ _ _ _ (play_any (judgedBy h win) _ A rfl), (PMF.apply_eq_zero_iff ..).2 fun m => ?_, ENNReal.toReal_zero]
  obtain ⟨g, -, m⟩ := of_lazy _ m
  obtain ⟨s, -, m⟩ := (PMF.mem_support_bind_iff ..).1 (fixed_bind' g _ _ ▸ m)
  obtain ⟨r, hr, m⟩ := (PMF.mem_support_bind_iff ..).1 (fixed_bind' g _ _ ▸ m)
  generalize (_, s) = x at hr
  replace hr : r ∈ (fixed g ((A x).serve (Late.Witness.real h win s) start)).support := by
    rwa [show (judgedBy h win).around = ((restBy h win).after layout).around from funext₂ fun x _ => by cases x <;> rfl] at hr
  obtain ⟨b, m, e⟩ := (PMF.mem_support_map_iff ..).1 (fixed_map' g _ _ ▸ m)
  obtain ⟨P, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 (fixed_map' g _ (built r.1 r.2.2.1.1) ▸ m)
  have mute := sure_serve g (B := fun t : Under caps pair ∅ 2 => Mute i t.2.1.1) (move_mute hh g s) _ (c _).law start
    ⟨by simp [start, Cfg.start, Log.Corrupt], fun _ _ => rfl⟩ r hr
  exact Core.fix_leaves g (mute.loses (Core.fix_leaves g (leaves_fst (l _) _ _) r hr)) P m' (by simpa using e)
omit hh
theorem Path.silent : Path.Silent := fun _ A c l => never_built (h := (model caps).answer) (win := (model caps).unanswered 4) (fun _ _ => early_mute) A c l
theorem Late.Witness.silent : Late.Witness.Silent := fun _ A c l => never_built (fun _ _ => late_mute) A c l
namespace Path
theorem junk_calls (msg) : (junk msg).Calls (lifted _ (opens 0)) 0 := by
  have seq {α β} {p : OptionT Player α} {k : α → OptionT Player β} (e : p.run.Calls (lifted _ (opens 0)) 0)
      (h : ∀ r, (k r).run.Calls (lifted _ (opens 0)) 0) : (p >>= k).run.Calls (lifted _ (opens 0)) 0 :=
    Prog.Calls.bind (a := 0) (b := 0) e fun r => by cases r; exacts [trivial, h _]
  have W : Late.Witness.Weighs (opens 0) 0 0 := ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ _ _ x s => by
    rcases x with _ | x; · exact le_rfl
    cases x <;> first | exact le_rfl | cases s⟩
  have ses (o t v) : (session o t v).Calls (lifted _ (opens 0)) 0 :=
    Late.Witness.session_calls (h := (model caps).answer) (win := (model caps).unanswered 4) (k := 0)
      (fun y n => by cases y <;> first | exact (n _ rfl).elim | exact le_rfl) o t v
  have lat {α} {p : Witness.Relay α} (u : p.Calls (opens 0) 0) : (later p).run.Calls (lifted _ (opens 0)) 0 :=
    Late.Witness.move_calls (h := (model caps).answer) (win := (model caps).unanswered 4) (Late.Witness.calls_stopping u)
  refine Prog.Calls.map (seq (seq (ses ..) fun _ => lat (Late.Witness.calls_keygen W)) fun _ => seq (Prog.Calls.bind (a := 0) (b := 0) (ses ..) fun _ =>
    ⟨le_rfl, fun _ => trivial⟩) fun _ => seq (lat ?_) fun _ => trivial)
  exact .bind (b := 0) (Late.Witness.calls_both W _ _ fun _ => rfl) fun _ => .bind (b := 0) (Late.Witness.calls_both W _ _ fun _ => rfl) fun _ =>
    ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
theorem two_start {live cmd c n notes M₀ M₁ m₀ m₁ b b₀ b₁ B B₀ B₁ t} (one : Witness.One cmd) (A : At cmd c (upto n) notes (two M₀ M₁) b B) (e : t = cmd n)
    (ho : ∀ i, Open caps live (.step i n (.inl t))) (h : (((none, []), m₀), (b₀, 0), B₀) ∈ (Run 0 (M₀.step 0 n (.inl t)) (b, 0) B).support)
    (h' : (((none, []), m₁), (b₁, 0), B₁) ∈ (Run 1 (M₁.step 1 n (.inl t)) (b₀, 0) B₀).support) :
    Can live (both n (.inl t)) c fun _ c' => At cmd c' (upto (n + 1)) notes (two m₀ m₁) b₁ B₁ :=
  (can_go one A (fun _ q => by cases q; exact ⟨e, rfl⟩) (ho 0) ((two_zero M₀ M₁).symm ▸ h)).then fun _ _ ⟨_, A⟩ =>
    (can_go (o := none) (l := []) (m' := m₁) (b' := b₁) (B' := B₁) one A (fun _ q => by cases q; exact ⟨e, rfl⟩) (ho 1)
      (by rw [update_of_ne one_ne_zero, two_one]; exact h')).then fun _ _ ⟨_, A⟩ => .pure (by rwa [two_set, bump_two] at A)
theorem junk_fails : Junk := fun msg => by
  refine ⟨chance_pos (.map (leads_opening.goes fun _ _ o => ?_)),
    silent 0 _ (fun _ => junk_calls msg) fun _ => Leaves.map _ (Leaves.of_forall (fun _ => mem_insert_self ..) _)⟩
  obtain ⟨x, rfl, f, G, X, b, B, live, g, w, coins, K, Tr, lv, b₁, b₂, b₃, F, A, go⟩ := leads_loaded o
  refine Leads.goes go ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine Leads.goes (Can.leads (P := fun _ c => True ∈ (fixed Witness.table ((model caps).delivered (⟨hold x, 0, 3⟩, request (keyOn x) msg) c)).support)
    ?_ w _) fun _ _ h => ⟨_, mem_pure _, h.1⟩
  have no (i) : (bm f G x i []).step i 2 (.inl (.sign (request (keyOn x) msg))) = (bm f G x i []).quiet := by
    simp only [Machine.step, Machine.start, request]
    exact if_neg fun ⟨⟨_, h, _⟩, _⟩ => nomatch h
  have still (i z B) : (((none, []), bm f G x i []), z, B) ∈
      (Run i ((bm f G x i []).step i 2 (.inl (.sign (request (keyOn x) msg)))) z B).support := by rw [no]; exact mem_pure _
  obtain ⟨_, e₀⟩ := b₀ (f := f) (x := x) 0 b (by simp [Prep.may, b₁, b₃, clean, Task.S]; rfl) b₂ B
  obtain ⟨_, e₁⟩ := b₀ (f := f) (g := G) (x := x) 1 (b.give 0 1 false G) (by simp [Prep.may, Prep.give, b₁, b₃, clean, Task.S]; rfl) (by simp [Prep.give]) _
  refine (two_start (one msg) (A msg) rfl (fun _ => trivial) e₀ e₁).then fun _ _ A => ?_
  refine (two_start (n := 2) (one msg) A rfl (fun _ => lv) (still 0 _ _) (still 1 _ _)).then fun _ _ A => ?_
  refine (can_go (x := .inl (.coordinate (request (keyOn x) msg))) (i := 0) (n := 3) (o := none) (l := []) (one msg) A
    (fun t e => by cases e; exact ⟨rfl, rfl⟩) trivial (mem_pure _)).then fun _ _ ⟨_, A⟩ => ?_
  have z {n} (Λ) : liftVec (n := n) Λ 0 0 = 0 := funext fun _ => Witness.lift_zero _
  have hW : unpack 0 + pubDigits .small 0 0 = 0 := by
    rw [pubDigits, app_zero', zero_add, Prod.snd_zero, z, Witness.phase_zero, add_zero]; exact funext fun _ => by simp [unpack]
  have hZ : Moulin.reduce 0 + liftVec Size.small.lift₁ (0 : Vec 5 Fp × Vec 6 Fp).1 0 = 0 := by
    rw [Prod.fst_zero, z, add_zero]; exact funext fun _ => by simp [Moulin.reduce]
  have fin (z B) : (((none, [.signature (Witness.sig0 (Witness.pick0 0).offset)]), ((bm f G x 0 []).set 3 (Run.gathering (keyOn x) msg)).set 3 none), z, B) ∈
      (Run 0 (((bm f G x 0 []).set 3 (Run.gathering (keyOn x) msg)).step 0 3 (.inr (.last .small 0 0 0))) z B).support := mem_of_eq (by
    simp only [Machine.step, Witness.set_runs]; exact g₁ msg (keyOn_snd x) _ _ _ _ hW hZ _ _)
  simp only [two_zero] at A
  exact (can_msg (one msg) A (fin _ _)).then fun _ _ ⟨_, A⟩ => .pure (noted (rest := []) A.told nofun)
end Path
end MoulinUnaided.Joined
