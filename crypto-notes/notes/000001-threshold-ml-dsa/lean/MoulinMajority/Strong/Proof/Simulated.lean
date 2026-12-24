import MoulinMajority.Strong.Proof.Link
import MoulinMajority.Proof.All
/-! # The simulation keeps the count of releases -/
open Common Common.Hop Moulin.Proof
noncomputable section
namespace MoulinMajority.Strong
open Classical Finset Function Shared.Games Shared.Gauss.Tidy
open Moulin.Proof.Box (Ora KeyState Attempt)
open Moulin.Proof.Up (serve_bind)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {p : Passed' G} {γ : Gap G} {l : List KeyState}
  {B : List (ℕ × Bytes)}

theorem answer_noted (hG : G.Ok) (W : Well w g s ds) (J : Joined g w s ds p γ l) (h : Booked g (w.crowds ds) s (l, B)) (x : OnlineMove G) :
    ∀ r ∈ (onBook G.caps g (State.answer Sim.hooks x (s.less γ l)) (l, B)).support,
      ∀ z ∈ (fixed g (State.answer (plainHooks midWide) x s)).support, Booked g (w.crowds ds) z.2 r.2 := by
  intro r hr z hz
  have gr := grows_answer _ x s z hz
  have h' := h.grow (List.Subset.refl _) gr
  have W' := ((kept_holds G g hG).2 w s ds W).2.2.2 x _ z hz
  have still {β : Type} {y : β} {r : β × Kept} (hr : r ∈ (onBook G.caps g (pure y) (l, B)).support) : Booked g (w.crowds ds) z.2 r.2 :=
    (PMF.mem_support_pure_iff ..).1 hr ▸ h'
  cases x with
  | ora y => exact calm_keeps (p := State.answer Sim.hooks (.ora y) _) ⟨trivial, fun _ => trivial⟩ h' r hr
  | look => exact still hr
  | sign c ts msg =>
    rw [answer_wave] at hr; split at hr
    · exact still hr
    · split at hr
      · split_ifs at hr
        · exact settle_plain (waved_get ..) (fun f k e => by cases e; rfl) h' r hr
        · exact still hr
      · exact still hr
  | next c y q =>
    rw [answer_next] at hr hz
    cases ha : s.runs[c]? with
    | none => rw [less_runs, List.getElem?_map, ha] at hr; exact still hr
    | some a =>
      rw [less_get ha] at hr; rw [ha] at hz
      change r ∈ (onBook G.caps g (match a.take s.tags _ y q with | none => _ | some (.inl x) => _ | some (.inr P) => _) _).support at hr
      dsimp only at hz
      rcases ht : a.take s.tags (fun _ => False) y q with _ | x | P <;> rw [ht] at hr hz
      · exact still hr
      · exact still hr
      have hm := List.mem_of_getElem? ha
      obtain ⟨C, hC, hC', hn, -⟩ := W.crowd hm
      rcases settle_support P _ (put_get (less_get ha) _) r hr with e | ⟨f, k, e, v, hv, e'⟩
      · exact e ▸ h'
      rcases (truth G g s _ hG W.tidy a hm C hC).1 y q P ht with rfl | ⟨rfl, re⟩
      · cases e
      dsimp only at hz
      rw [fixed_settle g _ _ _ (put_get ha _), PMF.mem_support_pure_iff] at hz
      have m : ((a.took y).send f (f.body a.own.2) k ((s.put c (a.took y)).called g (a.took y) (C.flow g a.party (a.took y).transcript)).tags).1 ∈ z.2.runs := by
        rw [hz, State.ends]; erw [e]
        exact List.mem_of_getElem? (List.getElem?_set_self (by rw [called_runs]; exact (List.getElem?_eq_some_iff.1 (put_get ha _)).1))
      exact e' ▸ before_noted hG W J hC' hm hn re e gr W'.tidy m ⟨rfl, rfl, rfl, List.suffix_rfl, List.subset_cons_self ..⟩ List.mem_cons_self h' rfl hn _ v hv

/-! ## The simulated game, move by move -/
variable (G g) in
def onList : Above G where
  σ := State G × Kept
  takes t j s := (s.1.share t j).isSome
  enter e s := (onBook G.caps g (State.enter Sim.hooks e s.1) s.2).map fun r => (r.1.1, r.1.2, r.2)
  after x s := (onBook G.caps g (State.answer Sim.hooks x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2)
  lose := id
  Lost _ := False
variable (g) in
def listMode : Mode G (Laws (onList G g)) := { mode' Task.plan (onList G g) false World.ideal 0 with
  firstCommit := fun w a κ s => (onBook G.caps g (Sim.firstCommit w a κ) s.2).map fun r => (r.1, s.1, r.2) }
def named (o : ℕ × Many) (s : State G) : ℕ × Many := s.stored[o.1]?.elim (0, [], []) fun y => (y.2.1.keyNo, o.2)
def idealWins (o : ℕ × Many) (σ : Kept) : Box.X Bool := (σ.1[o.1]?.bind (·.live)).elim (pure false) fun k =>
  outnumber (fun y => call (Ora.h y)) k.1 (fun mu => σ.2.count (o.1, mu)) o.2
variable (g) in
def listPay : Pay (onList G g) (ℕ × Many) := fun o s => fixed g (idealWins (named o s.1) s.2) true
variable (g) in
def lined (o : ℕ × Many) (s : State G × Bool) : ℝ≥0∞ := if s.2 ∨ s.1.Split then 0 else fixed g (wins true o s.1) true
theorem sim_run (A : Adversary G (ℕ × Many)) :
    (simulator G).run A () = (A ()).serve (host (mode Sim.hooks Sim.firstCommit)) .init >>= fun r => pure (named r.1 r.2.2) := by
  have : (simulator G).run A () = aside (simulator G).ν
      (lowered ((A ()).serve (host (mode Sim.hooks Sim.firstCommit)) .init >>= fun r => pure (named r.1 r.2.2))) := by
    rw [lowered, Hop.via_bind, Hop.via_serve]; rfl
  rw [this]
  refine (congrArg (Prod.fst <$> ·) (keeps_lowered _ _ _)).trans ?_
  rw [Functor.map_map]
  exact LawfulFunctor.id_map _
variable (g) in
def listHom : Hom (StateT (State G) OverIdeal) (Laws (onList G g)) where
  f p s := (onBook G.caps g (p s.1) s.2).map fun r => (r.1.1, r.1.2, r.2)
  pure' a := by
    funext s
    exact PMF.pure_map _ _
  bind' p k := by
    funext s
    rw [show (p >>= k) s.1 = p s.1 >>= fun x => k x.1 x.2 from rfl, onBook_bind, PMF.map_bind]
    refine Eq.trans ?_ (PMF.bind_map _ _ _).symm
    rfl
  map' k p := by
    funext s
    rw [show (k <$> p) s.1 = p s.1 >>= fun x => pure (k x.1, x.2) from rfl, onBook_bind, PMF.map_bind]
    refine Eq.trans ?_ (PMF.bind_map _ _ _).symm
    exact congrArg _ (funext fun x => PMF.pure_map _ _)
theorem listHom_carries : (listHom (G := G) g).Carries (mode Sim.hooks Sim.firstCommit) (listMode g) := by
  constructor
  · intro w
    funext s
    simp only [listMode, mode', mode, listHom, Above.pick, Sim.hooks, onBook_map, onBook_boxed, Up.fixed_sample, PMF.map_comp]
    rfl
  · intro w a
    funext s
    simp only [listMode, mode', mode, listHom, Above.pick, Sim.hooks, onBook_map, onBook_boxed, Up.fixed_sample, PMF.map_comp,
      PMF.monad_map_eq_map]
    rfl
  · intro t j
    funext s
    exact (PMF.pure_map (fun r : (Bool × State G) × Kept => (r.1.1, r.1.2, r.2)) (((s.1.share t j).isSome, s.1), s.2)).symm
  · intro w a κ
    funext s
    simp only [listMode, mode, listHom, onBook_map, PMF.map_comp]
    rfl
  · intro e
    rfl
  · intro x
    rfl
theorem unrolls (A : Adversary G (ℕ × Many)) : fixed g ((idealGame G.caps).play ((simulator G).run A)) true =
    worth Task.plan (listMode g) (listPay g) (A ()) (GameState.init.2, [], []) := by
  let H := host (mode (Sim.hooks (G := G)) Sim.firstCommit)
  have e : (idealGame G.caps).play ((simulator G).run A) = (A ()).serve (Law.nest H (bookAnswer G.caps)) (GameState.init, [], []) >>= fun r =>
      idealWins (named r.1 r.2.1.2) r.2.2 := by
    rw [show (idealGame G.caps).play ((simulator G).run A) = _ from play_on Box.Ora.law _ _ _ _]
    simp only [play, pure_bind, sim_run, Law.serve_serve, map_eq_pure_bind, serve_bind, LawfulMonad.bind_assoc, H]
    rfl
  rw [e]
  refine (fixed_run g _ (fun o (z : GameState G × Kept) => idealWins (named o z.1.2) z.2) (A ()) (GameState.init, [], [])).trans ?_
  refine (val_embed _ _ _ _ (fun z : GameState G × Kept => (z.1.1, z.1.2, z.2)) (fun x z => ?_) (fun o z => ?_) (A ()) (GameState.init, [], [])).symm
  swap; · rfl
  simp only [step, StateT.run]
  rw [listHom_carries.answer Task.plan x z.1.1]
  simp only [listHom, Law.nest, H, host, Up.fixed_map, PMF.map_comp]
  rw [show ∀ p : OverIdeal (x.Reply × GameState G), fixed g (p.serve (bookAnswer G.caps) z.2) = onBook G.caps g p z.2
    from fun _ => rfl, onBook_map, PMF.map_comp]
  rfl

/-! ## The link -/
theorem outnumber_le (pk : PK) {n n' : Bytes → ℕ∞} (h : ∀ mu, n' mu ≤ n mu) (o : Many) :
    fixed g (outnumber hash pk n o) true ≤ fixed g (outnumber hash pk n' o) true := by
  simp only [outnumber, fixed_bind, fixed_pure]
  refine Up.bind_true_le _ fun ok => Up.bind_true_le _ fun mu => Up.pure_true_le fun z => ?_
  rw [decide_eq_true_eq] at z ⊢
  exact ⟨z.1, z.2.1, (h mu).trans_lt z.2.2⟩
def Linked (g : Oracles) (z : World G × State G × Bool) (z' : World G × State G × Kept) : Prop := ∃ ds p γ,
  z.2.2 = false ∧ Well z.1 g z.2.1 ds ∧ Joined g z.1 z.2.1 ds p γ z'.2.2.1 ∧ Booked g (z.1.crowds ds) z.2.1 z'.2.2 ∧
    z'.1 = { z.1 with committed := p } ∧ z'.2.1 = z.2.1.less γ z'.2.2.1
theorem pays (hG : G.Ok) (o z z') (h : Linked (G := G) g z z') : lined g o z.2 ≤ listPay g o z'.2 := by
  obtain ⟨w, s, b⟩ := z; obtain ⟨w', s', l, B⟩ := z'
  obtain ⟨ds, p, γ, e0, W, J, N, e1, e2⟩ := h
  dsimp only at W J N e0 e1 e2 ⊢
  subst e0 e1 e2
  refine le_trans (b := fixed g (wins true o s) true) (by unfold lined; split; exacts [zero_le, le_rfl]) ?_
  cases e : s.stored[o.1]? with
  | none => simp [wins, e, PMF.pure_apply]
  | some x =>
    obtain ⟨k, hk, -, lv, -⟩ := J.has hG W (List.mem_of_getElem? e)
    simp only [wins, e, Option.elim, listPay, named, less_rec e, idealWins, show l[x.2.1.keyNo]? = some k from hk, Option.bind_some, lv,
      fixed_bind, Up.fixed_call, PMF.pure_bind]
    exact outnumber_le _ (fun mu => (N.count_le _ mu).trans (Set.encard_le_encard fun y hy => Shown.released W.tidy hy)) _
theorem links (hG : G.Ok) (A : Prog (Move G) Move.Reply (ℕ × Many)) :
    worth Task.plan (midMode g) (lined g) A (GameState.init.2, false) ≤ worth Task.plan (listMode g) (listPay g) A (GameState.init.2, [], []) := by
  have kept := kept_holds G g hG
  have quiet := says_of enters_holds; have stores := stores_of enters_holds
  refine val_le_live (Linked g) Void (fun _ _ d => if_pos d) (void_stays parts) (pays hG) ?_ A _ _
    ⟨[], [], 0, rfl, kept.1, ⟨rfl, nofun, nofun, rfl, nofun⟩, noted_nil, rfl, rfl⟩
  rintro x ⟨w, s, b⟩ ⟨w', s', l, B⟩ F F' ⟨ds, p, γ, e0, W, J, N, e1, e2⟩ live dead rel
  dsimp only at W J N e0 e1 e2
  subst e0 e1 e2
  obtain ⟨k1, k2, k3, k4⟩ := kept.2 w s ds W
  have enter {w₁ : World G} {ds p γ l B a κ I} (f : Response G → x.Reply) (R : Ready w₁ g s ds a κ I) (J : Joined g w₁ s ds p γ l)
      (N : Booked g (w₁.crowds ds) s (l, B)) :
      avg (((laterOn G g midWide).enter (w₁.entryAt I a κ) (s, false)).map fun r => (f r.1, w₁, r.2)) F ≤
      avg (((onList G g).enter (World.entryAt { w₁ with committed := p } I a κ) (s.less γ l, l, B)).map
        fun r => (f r.1, { w₁ with committed := p }, r.2)) F' := by
    rw [Up.mean_map, Up.mean_map]
    refine (Up.mean_map ..).trans_le ((lift_le _ g (enter_noted _ _ N) (enter_link quiet stores befores hG J enters_holds R _ _
      fun r s γ l m J => le_iInf₂ fun B N => ?_)).trans_eq (Up.mean_map ..).symm)
    exact rel _ _ _ ⟨ds, p, γ, rfl, (kept.2 w₁ _ ds R.well).2.2.1 a κ I _ R _ m, J,
      Booked.grow N (List.Subset.refl _) (grows_enter _ _ _ _ m), rfl, rfl⟩
  refine (congrArg (avg · F) ((parts G).1 _ (midMode g) x w (s, false) link_mid_plain)).trans_le (le_of_le_of_eq ?_
    (congrArg (avg · F') ((parts G).1 _ (listMode g) x { w with committed := p } (s.less γ l, l, B)
      ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩)).symm)
  rw [show (fun t j => (onList G g).takes t j (s.less γ l, l, B)) = s.takes from less_takes, (parts G).2 w _ x p]
  refine (Up.mean_bind ..).trans_le (le_of_le_of_eq (Up.mean_mono _ fun y hy => ?_) ((Up.mean_bind ..).trans (Up.mean_map ..)).symm)
  have fr := (fronts_holds G w s.takes x hG W.sane).2 y hy
  cases y with
  | said r w₁ =>
    exact (Up.mean_pure' ..).trans_le ((rel _ _ _ ⟨ds, p, γ, rfl, k1 w₁ fr.1 fr.2.1, J.goes fr.2.1, crowds_congr fr.2.1.passed ▸ N,
      rfl, rfl⟩).trans_eq (Up.mean_pure' ..).symm)
  | late y f =>
    refine (Up.mean_map ..).trans_le (le_of_le_of_eq ?_ (Up.mean_map ..).symm)
    refine (Up.mean_map ..).trans_le ((lift_le _ g (answer_noted hG W J N y) (answer_link quiet stores befores hG W J truth y _ _
      fun r s γ l m J => le_iInf₂ fun B N => ?_)).trans_eq (Up.mean_map ..).symm)
    exact rel _ _ _ ⟨ds, p, γ, rfl, k4 y _ _ m, J, N _ m, rfl, rfl⟩
  | pass w₁ a κ f =>
    obtain ⟨I, ps⟩ := fr
    have R := k2 w₁ a κ I ps
    have N₁ : Booked g (w₁.crowds ds) s (l, B) := crowds_congr ps.grows.passed ▸ N
    have look : (p.lookup I).isSome = (w.committed.lookup I).isSome := lookup_isSome_fst I J.rids
    simp only [MoveOutcome.put, MoveOutcome.rest, ps.run.2.2, Option.elim, look, ps.grows.passed]
    refine (Up.mean_bind ..).trans_le (le_of_le_of_eq ?_ (Up.mean_bind ..).symm)
    split_ifs at R ⊢ with c
    · refine (Up.mean_pure' ..).trans_le (le_of_le_of_eq ?_ (Up.mean_pure' ..).symm)
      exact enter f R (J.goes ps.grows) N₁
    · refine (Up.mean_map ..).trans_le (le_of_le_of_eq ?_ (Up.mean_map ..).symm)
      by_cases sd : w₁.Sound Task.plan a.transcript
      · have first : FirstOn g fun t => t = a.transcript.task := fun w₀ w s ds p γ l a' κ I W J h1 h2 h3 h4 h5 => by
          rcases ht : a'.transcript.task with _ | _ | _
          exacts [firstMake firsts_holds G g hG w₀ w s ds p γ l a' κ I W J h1 h2 h3 h4 (by rw [ht]),
            firstBatch firsts_holds G g hG w₀ w s ds p γ l a' κ I W J h1 h2 h3 h4 (by rw [ht]),
            firstHand firsts_holds G g hG w₀ w s ds p γ l a' κ I W J h1 h2 h3 h4 (by rw [ht])]
        refine (Up.mean_congr _ fun r hr => ?_).trans_le ((lift_le G.caps g (p := Sim.firstCommit { w₁ with committed := p } a κ) (σ := (l, B))
          (Q := fun r => Booked g (w₁.crowds ds) s r.2) (first_noted _ a κ N₁)
          (first w w₁ s ds p γ l a κ I W J (fun h => live (.inr h)) ps (Option.not_isSome_iff_eq_none.1 c) sd rfl (R sd)
            (fun v => avg (((laterOn G g midWide).enter ((w₁.with I v).entryAt I a κ) (s, false)).map fun y => (f y.1, w₁.with I v, y.2)) F) _
            fun v v' l' dr => le_iInf₂ fun B' N' => ?_)).trans_eq (Up.mean_map ..).symm)
        · obtain ⟨v, z⟩ := r
          obtain rfl : z = (s, false) := (mid_first_state w₁ a κ _ _ hr).trans (if_pos sd)
          rfl
        · obtain ⟨γ', J', e⟩ := joined_first hG W J ps.grows ps.run.2.2 dr
          obtain ⟨⟨aim, π, u, rfl⟩, -⟩ := dr
          have := enter f (R sd aim π u) J' (Booked.grow N' (by
            rw [crowds_with (ps.grows.passed ▸ W.owes.length)]; exact List.subset_append_left ..) (.refl s))
          rw [e] at this; exact this
      · refine le_of_eq_of_le (le_zero_iff.1 (Up.mean_le _ fun r hr => ?_)) zero_le
        obtain ⟨v, z⟩ := r
        obtain rfl : z = (s, true) := (mid_first_state w₁ a κ _ _ hr).trans (if_neg sd)
        exact (Up.mean_map ..).trans_le (Up.mean_le _ fun y hy => (dead _ _ (void_enter (.inl rfl) y hy)).le)

/-! ## The whole step -/
theorem cuts (A : Adversary G (ℕ × Many)) : upper g (wins true) A ≤
    afterEngine g (fun u => (fun _ => ()) <$> A u) State.Split + worth Task.plan (leftMode g) (lined g) (A ()) (GameState.init.2, false) := by
  refine val_split (step Task.plan (leftMode g)) (fun a z => paid g (wins true) a z.2) (fun a z => lined g a z.2)
    (fun a z => payOn g State.Split a z.2) (fun o z => ?_) (A ()) _
  simp only [paid, payOn, lined]
  by_cases h : z.2.2 = true
  · simp [h]
  · by_cases h' : z.2.1.Split
    · simp only [h, h', if_true, if_false, or_true, add_zero, Bool.false_eq_true]
      exact PMF.coe_le_one _ _
    · simp [h, h']
theorem upper_le (ok : G.Ok) (A : Adversary G (ℕ × Many)) : upper g (wins true) A ≤
    G.maxRuns / 2 ^ 690 + .ofReal (samplerFactor G) * fixed g ((idealGame G.caps).play ((simulator G).run A)) true :=
  (cuts A).trans (add_le_add (handsSplit_holds G g _ ok) ((wides_of keeps planned G _ g _ _ _ ok).trans
    ((mul_le_mul_right ((Round.sums_of keeps planned passed G _ g _ _ _ ok).trans (mul_le_mul_right ((links ok _).trans_eq (unrolls A).symm) _)) _).trans_eq
      (by rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; rfl))))
theorem ends {α : Type} (last : α → State G → Box.X Bool) (A : Adversary G α) : fixed g ((game last).play A) true =
    worth Task.plan (mode' Task.plan (later G g) false World.ideal 0) (paid g last) (A ()) (GameState.init.2, false) := by
  rw [show (game last).play A = _ from play_on Ora.law _ _ _ A]
  rw [show ∀ (H : (x : Move G) → GameState G → Box.X (x.Reply × GameState G)) (L : α → GameState G → Box.X Bool),
    play (pure ((), (GameState.init : GameState G))) H L A = (A ()).serve H GameState.init >>= fun r => L r.1 r.2 from fun _ _ => rfl]
  refine (fixed_run g _ (fun a (z : GameState G) => last a z.2) (A ()) GameState.init).trans ?_
  refine (val_embed _ _ _ _ (fun z => (z.1, z.2, false)) (fun x z => ?_) (fun a z => ?_) (A ()) GameState.init).symm
  · simp only [step, host, fixed_map, StateT.run]
    rw [(fixHom_carries g).answer Task.plan x z.1]
    simp only [fixHom, PMF.map_comp]
    rfl
  · simp only [paid, Bool.false_eq_true, if_false]
theorem simulated : Simulated := by
  intro G A ok
  have : ∀ z : Box.Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  set d : ℝ≥0∞ := (G.maxRuns : ℝ≥0∞) / 2 ^ 690 + G.maxRuns * ENNReal.ofReal (2 ^ (-329.2 : ℝ)) with hd
  have fix (g : Oracles) : fixed g ((game (wins true)).play A) true ≤
      ENNReal.ofReal (samplerFactor G) * fixed g ((idealGame G.caps).play ((simulator G).run A)) true +
        fixed g (pure false : Box.X Bool) true + d := by
    rw [ends]
    refine (earlyOpenings G _ (later G g) (paid g (wins true)) (A ()) _ ok (later_ok g _)).trans
      ((add_le_add (upper_le ok A) le_rfl).trans (le_of_eq ?_))
    rw [fixed_pure, PMF.pure_apply, if_neg (by decide), hd]
    ring
  have l := lazy_le Ora.law _ _ _ _ d fix
  rw [chance_eq, chance_eq]
  have r0 : 0 ≤ samplerFactor G := (Real.exp_pos _).le
  have lf : lazy Ora.law (pure false : Box.X Bool) (fun _ => none) true = 0 := by
    rw [show (pure false : Box.X Bool) = .ret false from rfl, lazy_ret, PMF.pure_apply, if_neg (by decide)]
  rw [lf, add_zero] at l
  have dt : d ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by positivity),
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top⟩
  have m := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := samplerFactor G)) (PMF.apply_ne_top (lazy Ora.law
    ((idealGame G.caps).play ((simulator G).run A)) fun _ => none) true)
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨m, dt⟩) l
  rw [ENNReal.toReal_add m dt, ENNReal.toReal_mul, ENNReal.toReal_ofReal r0] at this
  refine this.trans ?_
  rw [add_comm]
  exact add_le_add (terms_le G.maxRuns) le_rfl
end MoulinMajority.Strong
