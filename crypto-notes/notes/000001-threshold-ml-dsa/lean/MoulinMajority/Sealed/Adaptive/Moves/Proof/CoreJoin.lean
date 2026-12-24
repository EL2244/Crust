import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreJoinLast
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreRead
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreJoinTally
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreFallDefs
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreTopJoin
noncomputable section
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown)
variable {G : Setup} {α β : Type} {W : Gear G}
open MoulinMajority.Adaptive.Approvals (pubs)
open MoulinMajority.Threshold
open scoped ENNReal
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (Tallied Tally tallied_init on_le_dead both_le le_avg gone shows)
/-- The parties of F count as corrupt. -/
abbrev atF (F : List (Party G)) : Bad := OnBytes.Core.at' F

/-- The relation at the table g, with room for m more steps. It holds for each lens that fits the state, and for the books with the log of hashes of the service. -/
def Linked (g : Fix G) (m : ℕ) (s : Seats W × Mid G) (t : Books W × Standing G) : Prop :=
  (∀ K, Fits W g s.2 K → ∃ fedX opened,
    @Both.Inv (atF s.2.vault.fallen) G W ⟨g, s.1, s.2, logged' s.2.seen t.1, t.2.1, plainly t.2.2.1, t.2.2.2.1, t.2.2.2.2, fedX, opened, K⟩ m ∧
      Both.Fine ⟨g, s.1, s.2, logged' s.2.seen t.1, t.2.1, plainly t.2.2.1, t.2.2.2.1, t.2.2.2.2, fedX, opened, K⟩) ∧
  Akin t.1.chest.seen s.2.seen ∧ t.2.2.1.falls = s.2.vault.fallen ∧ Tallied t.2.2.1 ∧ ∀ i, (s.1.desk i).Drew i s.2.vault
/-- A hash, a ciphertext or a run key has collided, or the budget or a cap is broken. -/
def Lost (s : Seats W × Mid G) : Prop := ¬ (s.2.Apart ∧ s.2.Clean ∧ Budget s.1.log ∧ Capped s.1.log)
variable {g : Fix G} {m : ℕ} {S : Seats W} {s : Mid G} {B : Books W} {d : Dict G} {z : Stand G} {u : Shelf G} {used : Used G}
theorem left_step {i} (run x) (hi : ¬ S.log.Corrupt i → i ∉ s.vault.fallen) (dr : (S.desk i).Drew i s.vault) :
    letI := atF s.vault.fallen; fixed g (Law.nest moving' (mid W true true true) (.step i run x) (S, s)) =
    if ¬ S.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ S.log.Started i run t) then
      let y := lefts W g i ((S.desk i).step W i x) s
      .pure (some (y.1.1, []), ⟨S.log.add (.step i run x y.1.1 []), update S.desk i y.1.2⟩, y.2)
    else .pure (none, S, s) := by
  rw [Law.nest, moving']
  split_ifs with c
  · rw [serve_map', fixed_map, fixed_map, mid_desk (now := atF s.vault.fallen) (n := rfl) (hi := hi c.1) (h := dr), PMF.pure_map, PMF.pure_map]
  · rfl
theorem left_call (x : Svc G) {y : Threshold.Move (layered W)} (f : x.Ans → y.Reply × Seats W) (e : moving' y S = .ask x fun a => .ret (f a)) :
    fixed g (Law.nest moving' (mid W true true true) y (S, s)) = let r := eval g (mid W true true true x s); .pure ((f r.1).1, (f r.1).2, r.2) := by
  rw [Law.nest, e]
  show fixed g (_ <$> (mid W true true true x s >>= _)) = _
  rw [fixed_map, fixed_bind, fixed_eval g (noDraw_mid ..), PMF.pure_bind]; exact PMF.pure_map ..
theorem left_fall {j} (c : ¬ S.log.Corrupt j) : fixed g (Law.nest moving' (mid W true true true) (.corrupt j) (S, s)) =
    .pure (some (s.toChest.store W j, {}), { S with log := S.log.add (.corrupt j) }, if j ∈ s.vault.fallen then s else s.fellAt g true j) := by
  rw [left_call (.fall j) (fun k => (some (k, {}), { S with log := S.log.add (.corrupt j) })) (by rw [moving', if_neg c]), eval_fall]
theorem leaves_served {P : α → Prop} {p : Served G α} (l : Leaves P p) (s : Mid G) : ∀ q ∈ (fixed g (p.serve (mid W true true true) s)).support, P q.1 := by
  induction p generalizing s with
  | ret a => exact fun q mq => by cases (PMF.mem_support_pure_iff ..).1 mq; exact l
  | draw q k ih => exact fun q mq => let ⟨b, _, m⟩ := (PMF.mem_support_bind_iff ..).1 mq; ih b (l b) s q m
  | ask x k ih =>
    intro q mq
    replace mq : q ∈ ((fixed g (mid W true true true x s)).bind fun r => fixed g ((k r.1).serve (mid W true true true) r.2)).support := (fixed_bind ..) ▸ mq
    exact let ⟨b, _, m⟩ := (PMF.mem_support_bind_iff ..).1 mq; ih _ (l _) _ q m
theorem stays_lost (g : Fix G) (x : Threshold.Move (layered W)) (s : Seats W × Mid G) (d : Lost s) :
    ∀ r ∈ (fixed g (Law.nest moving' (mid W true true true) x s)).support, Lost r.2 := fun r mr u => by
  obtain ⟨S, s⟩ := s
  rw [Law.nest, fixed_map] at mr
  obtain ⟨q, mq, rfl⟩ := (PMF.mem_support_map_iff ..).1 mr
  let _ := atF s.vault.fallen
  have lg := holds_served _ _ q mq
  have all {γ δ : Type} {P : δ → Prop} (f : γ → δ) (h : ∀ a, P (f a)) (p : Served G γ) : Leaves P (f <$> p) := by
    induction p with
    | ret a => exact h a
    | draw q k ih => exact ih
    | ask x k ih => exact ih
  refine d ⟨lg.raw u.1, lg.clean u.2.1, ?_⟩
  have : q.1.2.log = S.log ∨ ∃ e, q.1.2.log = S.log.add e := by
    refine leaves_served (P := fun y => y.2.log = S.log ∨ ∃ e, y.2.log = S.log.add e) ?_ _ q mq
    rcases x with ((y | y) | y) | j | ⟨c, j⟩ | ⟨i, run, y⟩
    all_goals first | exact fun _ => .inl rfl | (rw [moving']; split_ifs <;>
      first | exact .inl rfl | exact fun _ => .inl rfl | exact fun _ => .inr ⟨_, rfl⟩ | exact all _ (fun _ => .inr ⟨_, rfl⟩) _)
  rcases this with e | ⟨_, e⟩
  exacts [e ▸ u.2.2, ⟨budget_add (e ▸ u.2.2.1), capped_add (e ▸ u.2.2.2)⟩]
theorem falling_eq (j : Party G) (b : Books W) :
    (falling j).run b = deed (.fall j) >>= fun y => y.elim (pure (none, b)) fun y => (afterFall j y).run b := by
  have lift {γ δ : Type} (p : Deeds G γ) (f : γ → Work W δ) (c : Books W) : ((liftM p : Work W γ) >>= f).run c = p >>= fun a => (f a).run c :=
    (StateT.run_bind ..).trans (LawfulMonad.bind_assoc p (fun a => pure (a, c)) _)
  show ((liftM (deed (.fall j)) : Work W _) >>= _).run b = _
  rw [lift]
  refine congrArg (deed (.fall j) >>= ·) (funext fun y => ?_)
  cases y with
  | none => rfl
  | some y =>
    have gets {δ : Type} (f : Books W → Work W δ) (c : Books W) : (get >>= f).run c = (f c).run c := rfl
    rw [Option.elim, afterFall, gets, stocking, LawfulMonad.bind_assoc, gets]
    show ((liftM (@settling G W b (atF b.chest.vault.fallen) j y) : Work W _) >>= _).run b = _
    simp only [telling, closing, ripening, lift, LawfulMonad.bind_assoc, pure_bind]
    rfl
theorem start_inv {k : Keys G} {x K} (room : Room G m) (fits : Fits W g { vault := { keys := k }, ring := { seeds := x } } K) :
    @Both.Inv (atF ([] : List (Party G))) G W ⟨g, ⟨⟨([], ()), []⟩, fun _ => {}⟩, { vault := { keys := k }, ring := { seeds := x } },
      { log := ⟨([], ()), []⟩, chest := { vault := { keys := k }, ring := { seeds := x } } }, {}, GameState.init, {}, [], fun _ => [], 0, K⟩ m := by
  let _ := atF ([] : List (Party G))
  have no (i : Party G) : i ∉ G.corrupt := fun c => by simpa using OnBytes.Core.corrupt_at.1 c
  have led (n) : leaders (GameState.init (G := G)).1 n = 0 := Nat.le_zero.1 (Finset.sup_le fun _ _ => le_rfl)
  have sp : spent (GameState.init (G := G)).2 = 0 := Nat.le_zero.1 (Finset.sup_le fun _ _ => le_rfl)
  refine ⟨{ log := rfl, bad := fun i => by simp [Log.Corrupt, no], tidy := tidy_init
            room := ⟨(Nat.zero_add _).trans_le room.2.1, by rw [led]; exact (Nat.zero_add _).trans_le room.2.2.1, by rw [sp]; exact (Nat.zero_add _).trans_le room.2.2.2⟩
            caps := ⟨(led 0).trans_le (Nat.zero_le _), (led 2).trans_le (Nat.zero_le _)⟩, chest := rfl, fits := fits, fallen := fun i => by simp [no]
            stock := ⟨rfl, nofun, nofun⟩, draws := nofun, sources := nofun, armed := fun _ => ⟨rfl, nofun⟩, seen := ⟨nofun, nofun⟩, sown := nofun, signed := nofun },
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ => .inl ⟨rfl, rfl⟩⟩
  all_goals constructor <;> intros <;> simp_all [Mid.Gave, Books.Gave, Both.Spoke, Stored, GameState.init, Opened, Desk.records]
/-- A step keeps the relation. -/
def Stepping (W : Gear G) : Prop := ∀ [Bad], G.Ok → ∀ (w : Both W) m i run x, Sound w.g → w.Inv (m + 1) → w.Fine → i ∉ G.corrupt → w.StepsFed i run x m
/-- A fall keeps the relation. -/
def Falling (W : Gear G) : Prop := ∀ (w : Both W) m j, w.Falls m j → G.Bears (w.F ++ [j]).toFinset ∧ letI := atF (w.F ++ [j]); ∃ B d z u used,
    acts w.g (afterFall j (w.held j)) w.B (w.d, gone w.F w.z j, w.u, w.used) = .pure ((some (w.s.toChest.store W j), B), d, z, u, used) ∧
    Both.Inv ⟨w.g, { w.S with log := w.S.log.add (.corrupt j) }, w.struck j, { B with log := w.B.log.add (.corrupt j) }, d, z, u, used, w.fedX, w.opened, w.K⟩ m
/-- One move on both sides. -/
def Keeps (g : Fix G) (m : ℕ) (x : Threshold.Move (layered W)) (s : Seats W × Mid G) (t : Books W × Standing G) : Prop := ∀ F F',
  (∀ r s', Lost s' → F (r, s') = 0) → (∀ r s' t', Linked g m s' t' → F (r, s') ≤ F' (r, t')) →
  avg (fixed g (Law.nest moving' (mid W true true true) x s)) F ≤ avg (fixed g (Law.nest inFront deeds x t)) F'
theorem right_le {x : Threshold.Move (layered W)} {a} {F' : x.Reply × Books W × Standing G → ℝ≥0∞} (tl : Tallied z) {z₀ : Stand G} {p} {c : Bad}
    (ec : Bad.of z₀.fallen = c) {y B' d' z' u' used'} (r : rights g p (d, plainly z₀, u, used) = .pure ((y, B'), d', z', u', used'))
    (e : lazies g (inFront x B) (d, z, u, used) = lazies g p (d, z₀, u, used)) (l : u'.fallen.length < u.fallen.length + 2)
    (h : ∀ z₁ : Stand G, z₁.falls = z₀.falls → plainly z₁ = z' → Tallied z₁ → a ≤ F' (y, B', d', z₁, u', used')) :
    a ≤ avg (fixed g (Law.nest inFront deeds x (B, d, z, u, used))) F' := by
  rw [Law.nest, Sessions.mean_map]
  refine le_avg fun q mq => ?_
  obtain ⟨z₁, rfl, e₂, e₃⟩ := bridged ec r l q (by rw [← e]; exact mq)
  exact h z₁ e₂ e₃ (tallied_lazies _ (d, z, u, used) tl _ mq)
theorem Linked.mono {k} {s t} (J : Linked (W := W) g k s t) (e : m ≤ k) : Linked g m s t :=
  ⟨fun K f => let ⟨fx, op, I⟩ := J.1 K f; ⟨fx, op, @Both.Inv.mono (atF _) G W _ _ _ I.1 e, I.2⟩, J.2⟩
theorem Linked.some {s t} (J : Linked (W := W) g m s t) : ∃ K fedX opened,
    @Both.Inv (atF s.2.vault.fallen) G W ⟨g, s.1, s.2, logged' s.2.seen t.1, t.2.1, plainly t.2.2.1, t.2.2.2.1, t.2.2.2.2, fedX, opened, K⟩ m ∧ s.2.Good :=
  let ⟨K, f⟩ := exists_fits W g s.2; let ⟨fx, op, I⟩ := J.1 K f; ⟨K, fx, op, I.1, I.2.1⟩
theorem relog_back (l : Seen G) : relog (shift' l B.chest.seen) (logged' l B) = B :=
  show logged' (shift' l B.chest.seen ([] ++ l)) B = B by rw [shift_append]; rfl
/-- The books do what the books with the log l do. -/
theorem front_logged {l} (A : Akin B.chest.seen l) (x) : inFront x B = (fun r => (r.1, relog (shift' l B.chest.seen) r.2)) <$> inFront x (logged' l B) :=
  (congrArg (inFront x) (relog_back l).symm).trans (re_front (b := logged' l B) A x)
theorem keeps_same {x} (J : Linked g m (S, s) (B, d, z, u, used)) {y : x.Reply} (l : fixed g (Law.nest moving' (mid W true true true) x (S, s)) = .pure (y, S, s))
    (r : @rights (atF s.vault.fallen) G _ g (inFront x (logged' s.seen B)) (d, plainly z, u, used) = .pure ((y, logged' s.seen B), d, plainly z, u, used)) :
    Keeps g m x (S, s) (B, d, z, u, used) := fun F F' _ h => by
  obtain ⟨J, A, fl, tl, dr⟩ := J
  let _ := atF s.vault.fallen
  have r' := rights_map (fun r => (r.1, relog (shift' s.seen B.chest.seen) r.2)) r
  rw [← front_logged A, relog_back] at r'
  rw [l, avg_pure]
  exact right_le tl (by rw [Stand.fallen, show z.falls = _ from fl]) r' rfl (by omega) fun z₁ e₂ e₃ t => h _ _ _ ⟨e₃ ▸ J, A, e₂.trans fl, t, dr⟩
theorem Both.Fine.fell {w : Both W} (h : w.Fine) {j} (sd : (w.struck j).Sound) {B d z u used fx op} :
    Both.Fine ⟨w.g, { w.S with log := w.S.log.add (.corrupt j) }, w.struck j, B, d, z, u, used, fx, op, w.K⟩ := by
  have V : Both.Onto w ⟨w.g, { w.S with log := w.S.log.add (.corrupt j) }, w.struck j, B, d, z, u, used, fx, op, w.K⟩ :=
    .of rfl rfl (fun _ => List.prefix_rfl) (holds_fell ..) (fun _ => id)
      (grows_fell (g := w.g) w.s.toChest true j (fun rid k => (w.g.extra (.flow rid j k), w.g.extra (.flow rid k j))) fun u th => w.g.extra (.wide j u th))
  refine ⟨⟨h.1.1, sd⟩, fun a m => (h.2.1 a m).mono (fun _ => id) V, fun i p a e => (h.2.2.1 i p a e).mono (fun _ => id) V, fun i run x y n e key k => ?_⟩
  obtain ⟨o, v, H, z', e₁, e₂, e₃⟩ := h.2.2.2 i run x y n ((List.mem_cons.1 e).resolve_left nofun) key k
  exact ⟨o, v, H, z', e₁, V.at' _ _ _ _ e₂, e₃⟩
theorem keeps_fall (falls : Falling W) (hG : G.Fit) (sd : Sound g) (J₀ : Linked g m (S, s) (B, d, z, u, used)) (j) : Keeps g m (.corrupt j) (S, s) (B, d, z, u, used) := by
  obtain ⟨K₀, fx₀, op₀, J, gd⟩ := J₀.some
  obtain ⟨all, A, fl, tl, dr⟩ := id J₀
  dsimp only at J gd all A fl tl dr
  let c := atF s.vault.fallen
  have lg : S.log = (logged' s.seen B).log := J.static.log
  have uf : u.fallen = s.vault.fallen := J.static.stock.fallen
  by_cases n : S.log.Corrupt j
  · exact keeps_same J₀ (by rw [Law.nest, moving', if_pos n]; rfl) (by rw [inFront, if_pos (lg ▸ n)]; exact rights_pure ..)
  have nj : j ∉ s.vault.fallen := fun v => n (lg ▸ (J.static.bad j).2 ((J.static.fallen j).1 v))
  intro F F' zero h
  rw [left_fall n, if_neg nj, avg_pure]
  by_cases k : (s.fellAt g true j).Apart ∧ (s.fellAt g true j).Clean ∧ Budget (S.log.add (.corrupt j)) ∧ Capped (S.log.add (.corrupt j))
  swap; · exact (zero _ ({ S with log := S.log.add (.corrupt j) }, s.fellAt g true j) k).trans_le zero_le
  generalize eB : logged' s.seen B = B₀ at J all lg
  have go (K) (f : Fits W g (s.fellAt g true j) K) : ∃ fx op, G.Bears (s.vault.fallen ++ [j]).toFinset ∧ letI := atF (s.vault.fallen ++ [j]); ∃ B' d' z' u' used',
      acts g (afterFall j (d.held true j (shows (plainly z) j))) B₀ (d, gone s.vault.fallen (plainly z) j, u, used) = .pure ((some (s.toChest.store W j), B'), d', z', u', used') ∧
      Both.Inv ⟨g, { S with log := S.log.add (.corrupt j) }, s.fellAt g true j, { B' with log := B₀.log.add (.corrupt j) }, d', z', u', used', fx, op, K⟩ m ∧
      Both.Fine ⟨g, { S with log := S.log.add (.corrupt j) }, s.fellAt g true j, { B' with log := B₀.log.add (.corrupt j) }, d', z', u', used', fx, op, K⟩ :=
    let ⟨fx, op, I, fn⟩ := all K (back_fall hG J gd.1 k.1.2.2.2 k.2.1 f)
    let ⟨br, B', d', z', u', used', e, I'⟩ := falls ⟨g, S, s, B₀, d, plainly z, u, used, fx, op, K⟩ m j ⟨hG, sd, I, gd, nj, k.2.2.1, k.2.1, f, k.1.2.2.2⟩
    ⟨fx, op, br, B', d', z', u', used', e, I', fn.fell k.1.2⟩
  obtain ⟨K₁, f₁⟩ := exists_fits W g (s.fellAt g true j)
  obtain ⟨_, _, br, B', d', z', u', used', e, J', -⟩ := go K₁ f₁
  have may : z.May j := ⟨by rwa [Stand.fallen, fl, List.mem_toFinset], by
    rwa [Stand.fallen, fl, show insert j s.vault.fallen.toFinset = (s.vault.fallen ++ [j]).toFinset by ext; simp [or_comm]]⟩
  have e' : @rights (atF (s.vault.fallen ++ [j])) G _ g ((afterFall j (d.held true j (z.history j))).run B₀) (d, plainly (z.without j), u, used) =
      .pure ((some (s.toChest.store W j), B'), d', z', u', used') := by rw [← fl] at e ⊢; exact e
  have st := @Both.Inv.static (atF _) G W _ _ J'
  have uf' : u'.fallen = s.vault.fallen ++ [j] := (@Both.Static.stock (atF _) G W _ _ st).fallen
  have ch : B'.chest = (s.fellAt g true j).toChest := @Both.Static.chest (atF _) G W _ _ st
  refine right_le tl (c := atF (s.vault.fallen ++ [j])) (by rw [← fl]; rfl)
    (@rights_map (atF _) G _ _ g _ _ _ _ (fun y => (y.1.map (·, ({} : Desk G)), relog (shift' s.seen B.chest.seen) { y.2 with log := B₀.log.add (.corrupt j) })) e') ?_ (by rw [uf', uf]; simp)
    fun z₁ e₂ e₃ t => h _ _ _ ⟨fun K f => ?_, (shift_akin A _).trans (ch ▸ .refl _), e₂.trans (congrArg (· ++ [j]) fl), t, dr⟩
  · rw [front_logged A, eB, inFront, if_neg (lg ▸ n), falling_eq, Functor.map_map, _root_.map_bind, lazies_bind, lazies_fell, if_pos may, PMF.pure_bind, Option.elim]
  · obtain ⟨fx, op, -, _, _, _, _, _, e₁, I⟩ := go K f
    cases pure_inj (e.symm.trans e₁)
    dsimp only
    rw [show logged' (s.fellAt g true j).seen (relog (shift' s.seen B.chest.seen) { B' with log := B₀.log.add (.corrupt j) }) = _ from Both.logged_eq ch B'.chest.seen _, e₃]
    exact ⟨fx, op, I⟩
theorem keeps_step (steps : Stepping W) (hG : G.Fit) (sd : Sound g) (J₀ : Linked g (m + 1) (S, s) (B, d, z, u, used)) (i run y) :
    Keeps g m (.step i run y) (S, s) (B, d, z, u, used) := by
  obtain ⟨K₀, fx₀, op₀, J, -⟩ := J₀.some
  obtain ⟨all, A, fl, tl, dr⟩ := id J₀
  dsimp only at J all A fl tl dr
  let c := atF s.vault.fallen
  have ec : Bad.of z.fallen = c := by rw [Stand.fallen, fl]
  have ok : G.Ok := ec ▸ hG.ok tl.bears
  have lg : S.log = (logged' s.seen B).log := J.static.log
  have uf : u.fallen = s.vault.fallen := J.static.stock.fallen
  have st (v : ¬ S.log.Corrupt i) : i ∉ G.corrupt := fun v' => v (lg ▸ (J.static.bad i).2 v')
  have l := left_step (g := g) run y (fun v v' => st v ((J.static.fallen i).1 v')) (dr i)
  by_cases n : ¬ S.log.Corrupt i ∧ (y.isLeft → ∀ t, ¬ S.log.Started i run t)
  swap; · exact keeps_same (J₀.mono (Nat.le_succ m)) (l.trans (if_neg n)) (by rw [inFront, if_neg (lg ▸ n)]; exact rights_pure ..)
  intro F F' zero h
  generalize eB : logged' s.seen B = B₀ at J all lg
  have sp (K) (f : Fits W g (lefts W g i ((S.desk i).step W i y) s).2 K) : ∃ fx op, Both.StepsFed ⟨g, S, s, B₀, d, plainly z, u, used, fx, op, K⟩ i run y m :=
    let ⟨fx, op, I⟩ := all K (J.back (st n.1) _ (still_desk ..).1 f); ⟨fx, op, steps ok _ m i run y sd I.1 I.2 (st n.1)⟩
  have rd := runs_desk (W := W) (g := g) (guard := true) (hid := true) (ideal := true) (dr i) y
  rw [l, if_pos n, avg_pure]
  simp only [Both.StepsFed, Both.seats, Both.left, lefts] at sp rd ⊢
  generalize runs W g true true true i ((S.desk i).step W i y) s = Y at sp rd ⊢
  by_cases k : Y.2.Apart ∧ Y.2.Clean ∧ Budget (S.log.add (.step i run y Y.1.1 [])) ∧ Capped (S.log.add (.step i run y Y.1.1 []))
  swap; · exact (zero _ (⟨S.log.add (.step i run y Y.1.1 []), update S.desk i Y.1.2⟩, Y.2) k).trans_le zero_le
  obtain ⟨K₁, f₁⟩ := exists_fits W g Y.2
  obtain ⟨_, _, sp₁⟩ := sp K₁ f₁
  obtain ⟨B', d', z', u', used', _, _, e, A', J', -⟩ := sp₁ k.1 k.2.1 f₁ k.2.2.1 k.2.2.2
  obtain ⟨dr', vt⟩ := rd
  have vf : Y.2.vault.fallen = s.vault.fallen := by rw [vt]
  have uf' : u'.fallen = s.vault.fallen := J'.static.stock.fallen.trans vf
  refine right_le tl ec (rights_map (fun r => (some (r.1, []), relog (shift' s.seen B.chest.seen) { r.2 with log := B₀.log.add (.step i run y r.1 []) })) e) ?_ (by rw [uf', uf]; omega)
    fun z₁ e₂ e₃ t => h _ _ _ ⟨fun K f => ?_, (shift_akin A _).trans A', e₂.trans (fl.trans vf.symm), t, fun k => ?_⟩
  · rw [front_logged A, eB, inFront, if_pos (lg ▸ n), Functor.map_map, show Bad.of B₀.chest.vault.fallen.toFinset = c by rw [show B₀.chest = s.toChest from J.static.chest]]
  · obtain ⟨_, _, sp₂⟩ := sp K f
    obtain ⟨_, _, _, _, _, fx, op, e₁, -, I⟩ := sp₂ k.1 k.2.1 f k.2.2.1 k.2.2.2
    cases pure_inj (e.symm.trans e₁)
    dsimp only
    rw [vf, e₃]; exact ⟨fx, op, I⟩
  · by_cases e : k = i
    · subst e; simpa only [update_self] using dr'
    · dsimp only; rw [update_of_ne e]; exact (dr k).mono (by rw [vt]; exact List.subset_append_right ..)
/-- The steps give the game with the numbers of the scheme. -/
theorem coded_by (steps : Stepping W) (falls : Falling W) {fin : α → Seats W → X Bool} {pick : Pick G α} {ver : Win → Stand G → X Bool}
    (lost : ∀ o f s, ¬ (Budget s.log ∧ Capped s.log) → fixed o (fin f s) true = 0)
    (ends : ∀ o f (w : Both W) (z : Stand G) m, @Setup.Ok (Bad.of z.fallen) G → @Both.Inv (Bad.of z.fallen) G W w m → w.z = plainly z → Tally z →
      fixed o (fin f w.S) true ≤ fixed o (ver (pick f w.place) z) true)
    {A M} (room : Room G M) (hM : Common.Sends Threshold.Move.isOracle A M) :
    (shut W).chance ((worldBy W fin).run A) ≤ (codedBy G ver).chance (through pick true (booked W A)) := by
  have := countable_below (G := G)
  have hG := room.1
  have vd (g : Fix G) (f) (s : Seats W × Mid G) : fixed g ((aside' (fin f s.1)).serve (mid W true true true) s.2 >>= fun r =>
      pure (r.1 && decide ((if true then r.2.Apart else r.2.Sound) ∧ (true → r.2.Clean)))) =
      (fixed (ora g) (fin f s.1)).bind fun b => .pure (b && decide (s.2.Apart ∧ s.2.Clean)) := by
    rw [fixed_bind, mid_aside, PMF.bind_map]
    exact congrArg _ (funext fun b => congrArg (fun c => PMF.pure (b && c)) (decide_eq_decide.2 (by simp)))
  rw [shut, staged, world_on, coded_on]
  refine on_le_dead _ (!Threshold.Move.isOracle ·) M Linked Lost stays_lost (fun g f s d => ?_) (fun g F F' h => ?_)
    (fun g sd m x s t F F' J zero h => ?_) (fun g m f s t J => ?_) A hM
  · rw [vd]
    by_cases a : s.2.Apart ∧ s.2.Clean
    · exact le_antisymm ((both_le _ _).trans_eq (lost _ f s.1 fun b => d ⟨a.1, a.2, b⟩)) zero_le
    · rw [decide_eq_false a]; simp
  · show avg ((unif (Keys G)).bind fun k => (unif (Party G → Dig)).bind fun x => _) F ≤ avg ((unif (Keys G)).bind fun k => (unif (Party G → Dig)).bind fun x => _) F'
    simp only [avg_bind]
    refine avg_le_avg fun k _ => avg_le_avg fun x _ => (avg_pure ..).trans_le (le_trans (h _ _ (_, {}, Stand.init, {}, []) ?_) (Eq.ge (avg_pure ..)))
    exact ⟨fun K f => ⟨_, _, start_inv room f, ⟨nofun, List.nodup_nil, nofun, rfl⟩, nofun, nofun, fun _ _ _ _ _ m => (List.not_mem_nil m).elim⟩, .refl _, rfl, tallied_init, fun _ _ _ m => (by cases m)⟩
  · obtain ⟨S, s⟩ := s
    obtain ⟨B, d, z, u, used⟩ := t
    refine (?_ : Keeps g m x (S, s) (B, d, z, u, used)) F F' zero h
    obtain ⟨K, fx, op, I, gd⟩ := J.some
    let _ := atF s.vault.fallen
    cases x with
    | oracle y =>
      rcases y with (y | y) | y
      · exact keeps_same J rfl (rights_map _ (PMF.pure_map ..))
      · exact keeps_same J ((left_call (.ask y) (·, S) rfl).trans (by rw [mid, eval_map]; rfl)) (rights_map _ (ask_same I gd.1 y))
      · exact keeps_same J ((left_call (.more y) (·, S) rfl).trans (by rw [mid, eval_map]))
          (rights_map _ (by rw [show (logged' s.seen B).chest = s.toChest from I.static.chest]; exact more_same ..))
    | ideal c j =>
      have lg : S.log = (logged' s.seen B).log := I.static.log
      refine keeps_same (y := if ∀ i ∈ c, S.log.Corrupt i then some (publicKeys W s.ring.seeds j) else none) (J.mono (Nat.le_succ m)) ?_ ?_
      · rw [Law.nest, moving']; split_ifs <;> rfl
      · rw [inFront, lg, show (logged' s.seen B).chest = s.toChest from I.static.chest]; exact rights_pure ..
    | corrupt j => exact keeps_fall falls hG sd (J.mono (Nat.le_succ m)) j
    | step i run y => exact keeps_step steps hG sd J i run y
  · obtain ⟨K, fx, op, I, -⟩ := J.some
    obtain ⟨-, A, fl, tl, -⟩ := J
    obtain ⟨B, d, z, u, used⟩ := t
    have ec : Bad.of z.fallen = atF s.2.vault.fallen := by rw [Stand.fallen, show z.falls = _ from fl]
    rw [← ec] at I
    rw [vd, fixed_bind, show fixed g ((last pick f (B, d) true).serve codedStand (z, u, used)) =
      .pure (pick f (d.place true B.chest.vault.fallen (pubs (plainly z))), z, u, used) from rfl, PMF.pure_bind, fixed_down_top]
    exact (both_le _ _).trans (ends (ora g) f _ z _ (hG.ok tl.bears) I rfl tl.tally)
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
