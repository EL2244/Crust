import MoulinMajority.Sealed.Identify.Proof.FindBindBase
import MoulinMajority.Sealed.Identify.Proof.FindSplitAll
/-! # Hashes of seeds and run keys bind -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Binding
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions (types pairOf)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof Split
open scoped ENNReal
variable {G : Setup} {V α β : Type} {D : Form G V}

abbrev Ask (D : Form G V) := Threshold.Move (layered D) ⊕ Shot G
abbrev Ans (D : Form G V) : Ask D → Type := Two Threshold.Move.Reply fun _ => Dig
abbrev Low (G : Setup) := Prog (Oracle G ⊕ Ctx G) (Wide G)
def salting : (x : Ask D) → Config (layered D) → Reading G (Ans D x × Config (layered D))
  | .inl m, c => (model D).answer m c
  | .inr _, c => (·, c) <$> sample (unif Dig)
theorem serve_salts (p : Opened D α) (c) : (p.via fun | .inl x => call x | .inr _ => sample (unif Dig)).serve (model D).answer c = p.serve salting c := by
  induction p generalizing c with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b c)
  | ask x k ih =>
    rcases x with x | x
    · exact congrArg (Prog.bind _) (funext fun r => ih r.1 r.2)
    · exact congrArg (Prog.draw _) (funext fun r => ih r c)
/-- Some cell of the list holds two inputs with one value. -/
def probe.dec (f : Dig → Bind) : Decidable (¬ Injective f) := propDecidable _
def probe : List (Ctx G) → Low G Bool
  | [] => pure false
  | x :: l => .ask (.inr x) fun f => (@decide _ (probe.dec f) || ·) <$> probe l
def shotCells (x : Shot G) : List (Ctx G) := if x.t.Ok then cells x.t x.h.nonces x.h.rid else []
def probing : (x : Ask D) → Config (layered D) × Bool → Low G (Ans D x × Config (layered D) × Bool)
  | .inl m, s => (fun r => (r.1, r.2, s.2)) <$> ((model D).answer m s.1).via route
  | .inr x, s => probe (shotCells x) >>= fun b => (·, s.1, b || s.2) <$> sample (unif Dig)
def begin (D : Form G V) : Low G (Start D × Config (layered D) × Bool) := (fun r => (r.1, r.2, false)) <$> (start' D).via route
def probed (D : Form G V) : Game (Start D) (Ans D) (RunSummary G × Held G) := .on (wideLaw G) (begin D) probing fun _ s => pure s.2
theorem fixed_probe (g) (l : List (Ctx G)) : fixed g (probe l) = .pure (decide (∃ x ∈ l, ¬ Injective (g (.inr x)))) := by
  induction l with
  | nil => simp [probe]; rfl
  | cons x l ih =>
    show fixed g (_ <$> probe l) = _
    rw [show ∀ f : Bool → Bool, f <$> probe l = probe l >>= fun b => pure (f b) from fun _ => rfl, Hop.fixed_bind, ih, PMF.pure_bind]
    exact congrArg PMF.pure (by simp)

/-- Each loose hash was seen at the call for its salt. -/
theorem to_probed (dec) (B : Cheaters D) (n) : chanceOf dec B n loose ≤ (probed D).chance (B.opened dec n) := by
  have := countable_wide (G := G)
  have e : chanceOf dec B n loose = (Game.on (Oracle.law G) (start' D) salting fun f c => (fun b => decide b) <$> loose f c).chance (B.opened dec n) := by
    rw [chanceOf, adv_eq', chance_on, chance_on]
    simp only [Hop.play, Cheaters.logged]
    congr 4; funext y; rw [← serve_salts]; rfl
  rw [e, ← on_via route keep, probed, chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have := Hop.lazy_le (wideLaw G) (Hop.play ((start' D).via route) (fun x s => (salting x s).via route)
      (fun a s => ((fun b => decide b) <$> loose a s).via route) (B.opened dec n)) (Hop.play (begin D) probing (fun _ s => pure s.2) (B.opened dec n)) (pure false) 1 0 fun g => by
    have walk (p : Opened D (RunSummary G × Held G)) : ∀ L c b, Along (fun _ _ => True) (fun L y => Logs y.2 L L.length ∧ L.length ≤ n) p L →
        (∀ x ∈ L, (∃ z ∈ shotCells x.1, ¬ Injective (g (.inr z))) → b = true) →
        val (fun x s => fixed g ((salting x s).via route)) (fun a s => fixed g (((fun b => decide b) <$> loose a s).via route) true) p c ≤
          val (fun x s => fixed g (probing x s)) (fun _ s => fixed g (pure s.2) true) p (c, b) := by
      induction p with
      | ret a =>
        intro L c b h u
        rw [val_ret, val_ret]
        cases b
        swap; · exact (PMF.coe_le_one _ _).trans_eq (PMF.pure_apply_self ..).symm
        rw [fixed_route]
        refine le_of_eq_of_le ((PMF.apply_eq_zero_iff ..).2 fun m => ?_) zero_le
        refine Bool.false_ne_true (Only.map (T := (· = false)) (Only.map fun y my => ?_) true m).symm
        refine @decide_eq_false _ (propDecidable _) fun ⟨q, mq, nq⟩ => nq (Only.mapM (P := id) (fun d md => only_binds d fun z mz => by_contra fun bad => ?_) y my q mq)
        obtain ⟨md, ok⟩ := List.mem_filter.1 md
        obtain ⟨x, mx, f⟩ := h.1.follows d md
        refine Bool.false_ne_true (u x mx ⟨z, ?_, bad⟩)
        rw [shotCells, f.task, f.nonces, f.rid, if_pos (of_decide_eq_true ok)]; exact mz
      | draw q k ih => intro L c b h u; rw [val_draw, val_draw]; exact avg_le_avg fun y m => ih y L c b (h y m) u
      | ask x k ih =>
        intro L c b h u
        rw [val_ask, val_ask]
        rcases x with x | x
        · rw [probing, Sessions.mean_map]; exact avg_le_avg fun r _ => ih r.1 L r.2 b (h r.1 trivial) u
        · rw [probing, salting, Hop.via_map, Sessions.mean_bind, fixed_probe, avg_pure, Sessions.mean_map, Sessions.mean_map]
          refine avg_le_avg fun r _ => ih r _ c _ (h r) fun y m z => ?_
          rcases List.mem_cons.1 m with rfl | m
          · rw [decide_eq_true z]; rfl
          · rw [u y m z, Bool.or_true]
    rw [Hop.play, Hop.play, Hop.fixed_bind, Hop.fixed_bind, bind_true, bind_true]
    rw [one_mul, add_zero]
    refine le_trans ?_ le_self_add
    rw [begin, Sessions.mean_map]
    exact avg_le_avg fun y _ => (fixed_run ..).trans_le ((walk _ [] y.2 false (opened_logs dec B n y.1) nofun).trans_eq (fixed_run ..).symm)
  simpa [lazy_pure] using this

/-! ## The search -/
def watch : Oracle G ⊕ Ctx G → Bool := Sum.isRight
def rare : (z : Oracle G ⊕ Ctx G) → Set (Wide G z) | .inl _ => ∅ | .inr _ => {f | ¬ Injective f}
def Found (L : Hop.Seen (Wide G)) : Prop := ∃ a ∈ L, a.2 ∈ rare a.1
theorem grows (p : Low G α) (L : Hop.Seen (Wide G)) : Leaves (fun r => L ⊆ r.2) (p.serve (logger watch) L) :=
  Hop.leaves_serve (logger watch) (Inv := (L ⊆ ·)) (fun z _ u _ => by dsimp only; split; exacts [List.subset_cons_of_subset _ u, u]) p L (List.Subset.refl _)
theorem Found.up {L L' : Hop.Seen (Wide G)} (h : Found L) (u : L ⊆ L') : Found L' := let ⟨a, m, e⟩ := h; ⟨a, u m, e⟩
theorem probe_found (l : List (Ctx G)) (L) : Leaves (fun r => L ⊆ r.2 ∧ (r.1 → Found r.2)) ((probe l).serve (logger watch) L) := by
  induction l generalizing L with
  | nil => exact ⟨List.Subset.refl _, nofun⟩
  | cons x l ih =>
    intro f
    show Leaves _ (Prog.serve _ (_ <$> probe l) (⟨.inr x, f⟩ :: L))
    rw [show ∀ (f : Bool → Bool) (p : Low G Bool), f <$> p = p.bind fun b => .ret (f b) from fun _ _ => rfl, Law.serve_bind]
    refine Rule.leaves_bind (ih _) fun r h => ⟨fun _ m => h.1 (.tail _ m), fun e => ?_⟩
    rcases Bool.or_eq_true_iff.1 e with e | e
    exacts [⟨_, h.1 (.head _), @of_decide_eq_true (¬ Injective f) (probe.dec f) e⟩, h.2 e]
abbrev cost (z : Oracle G ⊕ Ctx G) : ℕ := (watch z).toNat
theorem pay_probe (l : List (Ctx G)) : Pay cost (probe l) l.length fun _ => True := by
  induction l with
  | nil => trivial
  | cons x l ih => exact ⟨Nat.le_add_left .., fun _ => Pay.map _ ih⟩
def price : Oracle G → ℕ | .inr (.bindSeed ..) | .inr (.bindKey ..) => 1 | _ => 0
theorem pay_route (z : Oracle G) : Pay cost (route z) (price z) fun _ => True := by
  rcases z with z | x; · exact ⟨le_rfl, fun _ => trivial⟩
  cases x <;> exact ⟨le_rfl, fun _ => trivial⟩
def rate' : Want G → ℕ | .pub _ => 1 | _ => 0
theorem pay_real (i keys hedge) (x : Want G) : Pay price (x.real i keys hedge) (rate' x) fun _ => True := by
  have one (x : Point G) (h : price (.inr x) = 0) : Pay price (at' x) 0 fun _ => True := ⟨h.le, fun _ => trivial⟩
  have many {γ δ} (l : List γ) {f : γ → Reading G δ} (h : ∀ y, Pay price (f y) 0 fun _ => True) : Pay price (l.mapM f) 0 fun _ => True :=
    (Pay.mapM l fun y _ => h y).mono (Nat.mul_zero _).le fun _ _ => trivial
  cases x with
  | pub x => exact ⟨by cases x <;> first | exact le_rfl | exact zero_le_one, fun _ => trivial⟩
  | close l v s last m =>
    refine Pay.bind (m := 0) (many _ fun _ => one _ rfl) fun _ _ => Pay.bind (m := 0) (many _ fun _ => one _ rfl) fun _ _ => ?_
    dsimp only
    split_ifs
    · exact Pay.bind (m := 0) (many _ fun _ => one _ rfl) fun _ _ => Pay.bind (m := 0) (one _ rfl) fun _ _ => trivial
    · exact Pay.bind (m := 0) (n := 0) (P := fun _ => True) trivial fun _ _ => Pay.bind (m := 0) (one _ rfl) fun _ _ => trivial
  | due => exact Pay.map _ (many _ fun _ => one _ rfl)
  | nonce => exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  | seeds => exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
  | _ => exact ⟨le_rfl, fun _ => trivial⟩
def Fit (c : Config (layered D)) : Prop := ∀ i p, ∀ a ∈ (c.state i).2.procs p, a.Fit
theorem pay_answer (hG : G.Ok) (m : Threshold.Move (layered D)) (nx : ¬ m.isOracle) {c} (h : Fit c) :
    Pay price ((model D).answer m c) (2 * G.n + 192) fun y => Fit y.2 := by
  cases m with
  | oracle => exact (nx rfl).elim
  | corrupt i => rw [Model.answer, if_neg fun u => u.1]; exact h
  | ideal _ x => exact x.elim
  | step i run x =>
    rw [Model.answer]; split_ifs
    swap; · exact h
    show Pay price (Prog.draw (.pure ()) fun _ => Prog.serve _ (onOracles (_ <$> Prog.via _ _)) c.shared >>= _) _ _
    intro _ _
    have k := ((pay_desk (w := rate') (o := 0) (a := 0) (p := 1) (d := 0) (k := 0) (t := 0) (c := 0) (s := 0) (u := 0) (e := 0) (D := D) (i := i) (l := (c.state i).1.1)
      (by constructor <;> intros <;> exact le_rfl) hG (h i) x).via (pay_real i (c.state i).1.2.1 (c.state i).1.2.2)).up (m := 2 * G.n + 192) (by simp [rate])
    refine Pay.bind (m := 0) (P := fun y : (((layered D).Out × List (Note (types G V))) × (layered D).State) × (layered D).Shared => ∀ p, ∀ a ∈ y.1.2.2.procs p, a.Fit) (Pay.serve (w := Sum.elim price fun _ => 0)
      (P := fun y : ((layered D).Out × List (Note (types G V))) × (layered D).State => ∀ p, ∀ a ∈ y.2.2.procs p, a.Fit)
      (Pay.via (r := fun z => call (Sum.inl z)) (Pay.map _ (k.mono le_rfl fun y hy p a m => (hy.1 p a m).1)) fun z => ⟨le_rfl, fun _ => trivial⟩) (fun z s => ?_) _)
      fun y hy => ?_
    · rcases z with z | z
      exacts [⟨le_rfl, fun _ => trivial⟩, z.elim]
    · obtain ⟨⟨y₁, y⟩, z⟩ := y
      intro j p a m
      dsimp only at m
      by_cases e : j = i
      · subst e; rw [Moment.upd_self] at m; exact hy p a m
      · rw [Moment.upd_ne e] at m; exact h j p a m
theorem pay_lower {p : Low G α} {n m P} (h : Pay cost p n P) (l : n ≤ m) : Law.Spends (onSide watch) (lower p) m fun y _ => P y :=
  Pay.spends (h.via (w' := fun x => (onSide (Q' := Empty) watch x).toNat) fun z => ⟨le_rfl, fun _ => trivial⟩) l fun _ _ u _ => u

theorem probed_le (hG : G.Ok) {dec} {B : Cheaters D} {n M c} {v : Gains} (hv : v.Bounds marked (B.opened dec n)) (hM : Common.Sends marked (B.opened dec n) M)
    (hc : own G M ≤ c) : (probed D).chance (B.opened dec n) ≤ max 0 (v.search 1 c (1 / 2 ^ 513)) := by
  obtain ⟨c1, c2⟩ := tools.collides _ _ _ _ (probed D) marked watch (B.opened dec n)
  have own := tools.owns _ _ _ _ _ _ _ _ (probed D) marked (onSide watch) _ _ hM
  refine le_trans ?_ ((c2 v 1 c (fun x s o => ?_) hv).2 rare (1 / 2 ^ 513) (by positivity) (fun z w => ?_)
    (own.2.2 _ _ (le_trans ?_ hc) (own.1 (fun s => Fit s.1) (2 * G.n + 128 * 192) ⟨fun _ => ?_, fun x s o h => ?_, fun _ _ _ => trivial⟩)))
  · rw [← c1]
    simp only [Game.logged, probed, Game.on, raise_lower]
    refine on_le_inv _ _ _ (fun _ (s : (_ × Bool) × Hop.Seen (Wide G)) => (pure s.1.2 : Low G Bool).serve (logger watch) s.2) _ (fun s => s.1.2 → Found s.2) _ _
      (Hop.leaves_bind (P := fun r => r.1.2.2 = false) ?_ fun _ i e => by cases i.symm.trans e) (fun x s i => ?_) fun a s i e => ?_
    · rw [begin, show ∀ (f : _ → Start D × Config (layered D) × Bool) (p : Low G _), f <$> p = p.bind fun b => .ret (f b) from fun _ _ => rfl, Law.serve_bind]
      exact Rule.leaves_bind (Rule.leaves_true _) fun _ _ => rfl
    · rcases x with x | x
      · have e : ∀ (p : Low G _), (fun r : x.Reply × Config (layered D) => (r.1, r.2, s.1.2)) <$> p = p.bind fun r => .ret (r.1, r.2, s.1.2) := fun _ => rfl
        split_ifs
        · exact Hop.leaves_bind (P := fun r => r.2.2 = s.1.2) (Hop.leaves_map _ fun _ => rfl) fun _ u w => i (u ▸ w)
        · refine Hop.leaves_bind (P := fun r : (_ × _ × Bool) × _ => r.1.2.2 = true → Found r.2) ?_ fun _ u => u
          rw [probing, e, Law.serve_bind]
          exact Rule.leaves_bind (grows _ _) fun _ u w => (i w).up u
      · rw [if_neg (by simp [marked])]
        refine Hop.leaves_bind (P := fun r : (_ × _ × Bool) × _ => r.1.2.2 = true → Found r.2) ?_ fun _ u => u
        show Leaves _ (Prog.serve _ (Prog.bind _ _) _)
        rw [Law.serve_bind]
        refine Rule.leaves_bind (probe_found _ _) fun r u _ w => ?_
        rcases Bool.or_eq_true_iff.1 w with w | w
        exacts [u.2 w, (i w).up u.1]
    · exact @decide_eq_true _ (propDecidable _) (i (@of_decide_eq_true _ (propDecidable _) e))
  · rcases x with (z | _ | _ | _) | _ <;> first | cases o | skip
    refine ⟨lower (route z), ?_, fun _ => ?_⟩
    · rcases z with z | x; · rfl
      cases x <;> rfl
    · rcases z with z | x; · exact ⟨le_rfl, fun _ => trivial⟩
      cases x <;> exact ⟨le_rfl, fun _ => trivial⟩
  · rcases z with z | z; · cases w
    refine (wide_rare (W := Dig) (U := Bind) (Oracle.law G) z).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    simp only [Fintype.card_fun, Fintype.card_fin]
    have e (k : ℕ) : ((256 ^ k : ℕ) : ℝ) = 2 ^ (8 * k) := by rw [pow_mul]; norm_num
    rw [e, e]
    rw [div_eq_div_iff (by positivity) (by positivity), ← pow_mul, ← pow_add, one_mul, ← pow_succ']
  · exact Nat.mul_le_mul_right _ (by omega)
  · refine pay_lower (n := 0) (Pay.map _ (Pay.via (w := price) (Pay.map _ ?_) pay_route)) (Nat.zero_le _)
    exact Pay.bind (m := 0) ((Pay.free _).via fun _ => ⟨le_rfl, fun _ => trivial⟩) fun _ _ _ _ _ _ _ _ _ m => by cases m
  · rcases x with x | x
    · exact pay_lower (Pay.map _ ((pay_answer hG x o h).via pay_route)) (by omega)
    · refine pay_lower (Pay.bind (m := 0) (pay_probe _) fun _ _ _ _ => h) ?_
      rw [shotCells]; split_ifs with ok
      · exact (cells_le hG ok _ _).trans (Nat.le_add_left ..)
      · exact Nat.zero_le _
theorem binds : Binds := fun _ _ _ dec B n _ _ _ hG hv hM hc => (to_probed dec B n).trans (probed_le hG hv hM hc)
end MoulinMajority.Sealed.Identify.Binding
