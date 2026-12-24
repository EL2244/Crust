import MoulinMajority.Sealed.Identify.Proof.AuditSame
import MoulinMajority.Sealed.Identify.Proof.SeatSalts
import MoulinMajority.Sealed.Identify.Proof.FindBind
/-! # The hashes of the seeds of committed batches bind -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure.Audit
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sealed.Identify.Row (Top chosen)
open MoulinMajority.Find (rowDraw)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {V α β : Type} {D : Form G V}
open MoulinMajority.Sealed.Identify.Split (Trace Keeps Walk)
open MoulinMajority.Sealed.Identify.Row (keeps_further)
variable {dec : Reader G} {t : Task G} {key : KeyInfo} {c : Party G → ℕ} {m : Held G} {L : Trace G}
theorem walk_grows (p : Split.Code D α) : ∀ L, Walk (Row.all D) p L fun _ L' => L ⊆ L' := by
  induction p with
  | ret a => exact fun _ => List.Subset.refl _
  | draw q k ih => exact fun L b _ => ih b L
  | ask x k ih =>
    rcases x with x | x
    · exact fun L r _ => ih r L
    · refine fun L a => Split.Walk.mono (fun _ _ u => List.Subset.trans ?_ u) _ _ (ih a _)
      cases x.2.salt
      exacts [List.Subset.refl _, List.subset_cons_self ..]
theorem walk_both {Q Q' : α → Trace G → Prop} (p : Split.Code D α) : ∀ L, Walk (Row.all D) p L Q → Walk (Row.all D) p L Q' → Walk (Row.all D) p L fun a L => Q a L ∧ Q' a L := by
  induction p with
  | ret a => exact fun _ u v => ⟨u, v⟩
  | draw q k ih => exact fun L u v b e => ih b L (u b e) (v b e)
  | ask x k ih => rcases x with x | x; exacts [fun L u v r e => ih r L (u r e) (v r e), fun L u v a => ih a _ (u a) (v a)]
theorem walk_and {p : Coordinator D α} {Q Q'} (u : Sure.Walks p m L Q) (v : Sure.Walks p m L Q') : Sure.Walks p m L fun a m L => Q a m L ∧ Q' a m L := walk_both _ _ u v
theorem grows (p : Coordinator D α) : Sure.Walks p m L fun _ _ L' => L ⊆ L' := walk_grows _ _
/-- The nonces and the identifier of the record stay. -/
def Stays (h : Record G) (y : Finding G ⊕ PrepResult G × Record G × (Party G → Input G V)) : Prop :=
  ∀ κ h' x', y = .inr (κ, h', x') → h'.nonces = h.nonces ∧ h'.rid = h.rid
theorem onward_stays {κ : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)} {n old} {h : Record G} {x} (one : 1 ≤ h.log.rounds.length)
    (ih : ∀ r l (h : Record G) x, 2 ≤ h.log.rounds.length → Quiet (early (D := D) dec t key c (κ r l) h x) (Stays h)) :
    Quiet (Row.onward (D := D) dec t key c κ n old (.inr (h, x))) (Stays h) := by
  refine (Quiet.of (keeps_further _ _ _ _)).bind fun r _ => ?_
  unfold Row.tail; dsimp only
  rw [← Row.ite_bind]
  refine (Quiet.of (P := fun _ => True) (.ite (fun _ => Split.keeps_unbound _ _) fun _ => .pure trivial)).bind fun names _ => ?_
  refine .ite (fun _ => .pure nofun) fun _ => (Quiet.of (Split.keeps_wrap _ _ _)).bind ?_
  rintro ⟨h', x'⟩ ⟨th, eh⟩
  dsimp only at eh ⊢
  refine .ite (fun _ => .map (still_disclose.quiet.mono fun _ _ => nofun)) fun _ => ?_
  exact (ih _ _ h' x' (by rw [eh]; simp; omega)).mono fun y u => by subst eh; exact u
theorem early_stays (p : PreCommit G (PrepResult G)) : ∀ (h : Record G) x, 2 ≤ h.log.rounds.length → Quiet (early (D := D) dec t key c p h x) (Stays h) := by
  induction p with
  | done κ => exact fun _ _ _ => .pure fun _ _ _ e => by cases e; exact ⟨rfl, rfl⟩
  | fail => exact fun _ _ _ => .map (still_disclose.quiet.mono fun _ _ => nofun)
  | ask z => exact z.elim
  | send s k ih =>
    intro h x two
    rw [Row.early_send]
    refine still_give.quiet.bind fun y _ => ?_
    rw [if_neg (by omega)]
    refine (Quiet.of (Split.Keeps.map (R := fun y => (∃ f, y = .inl f) ∨ ∃ x, y = .inr (h, x)) ((Split.keeps_opened _ _ _).mono fun y _ => ?_))).bind fun y u => ?_
    · rcases y with f | x
      exacts [.inl ⟨f, rfl⟩, .inr ⟨x, rfl⟩]
    obtain ⟨f, rfl⟩ | ⟨x, rfl⟩ := u
    exacts [.pure nofun, onward_stays (by omega) ih]
/-- The batch goes on from a shot of the trace. -/
def Shot' (L : Trace G) (t : Task G) (h : Record G) : Prop := ∃ x ∈ L, x.1.t = t ∧ x.1.h.nonces = h.nonces ∧ x.1.h.rid = h.rid
theorem early_shot {s k} {h : Record G} {x} (one : h.log.rounds.length = 1) :
    Sure.Walks (early (D := D) dec t key c (.send s k) h x) m L fun y _ L' => ∀ κ h' x', y = .inr (κ, h', x') → Shot' L' t h' := by
  rw [Row.early_send]
  refine still_give.quiet.then fun y m₁ _ _ => ?_
  rw [if_pos one]
  unfold Record.dealt; dsimp only
  split_ifs with some
  · exact Split.Gives.bind (Split.Gives.pure (Split.Gives.pure nofun))
  refine .bind (.map fun a => ?_)
  have fin (h₁ : Record G) (x₁) (m₂ : Held G) (y₀ : Shot G × Dig) (n old) (e₁ : h₁.log = h.log) (e₂ : y₀.1.t = t) (e₃ : y₀.1.h.nonces = h₁.nonces) (e₄ : y₀.1.h.rid = h₁.rid) :
      Sure.Walks (Row.onward (D := D) dec t key c k n old (.inr (h₁, x₁))) m₂ (y₀ :: L) fun y _ L' => ∀ κ h' x', y = .inr (κ, h', x') → Shot' L' t h' :=
    (onward_stays (e₁ ▸ one.ge) (fun r l => early_stays _) m₂ _).mono fun y _ L' st κ h' x' u =>
      ⟨y₀, st.2.2 ▸ .head _, e₂, e₃.trans (st.1 κ h' x' u).1.symm, e₄.trans (st.1 κ h' x' u).2.symm⟩
  exact fin _ _ _ _ _ _ rfl rfl rfl rfl
theorem batch_shot {pub S i K n} : Sure.Walks (batchAudited (D := D) dec pub S i key K n) m L fun y _ L' => ∀ x ∈ y.2, Shot' L' x.t x.h := by
  rw [batchAudited]
  refine (still_hear rfl).quiet.then fun a m₁ _ _ => (Quiet.of (Split.Keeps.modify (by exact fun _ => ⟨rfl, rfl⟩))).then fun _ m₂ _ _ =>
    (still_gather rfl).quiet.then fun y m₃ _ _ => ?_
  refine Split.Gives.ite (fun _ => .pure nofun) fun _ => ?_
  refine (still_point _).quiet.then fun e m₄ _ _ => (still_point _).quiet.then fun rid m₅ _ _ => (still_point _).quiet.then fun th m₆ _ _ => ?_
  obtain ⟨k, e₁, e₂⟩ := Find.member_first (Task.batch S.toFinset key K) i
  obtain ⟨k', e₂⟩ := e₂ {} 0
  rw [e₁]
  dsimp only
  rw [e₂]
  refine .bind ((early_shot rfl).mono ?_)
  rintro (f | ⟨κ, h, x⟩) m₇ L₇ u
  · exact .pure nofun
  · refine .map ((grows _).mono fun _ _ _ sub x hx => ?_)
    cases List.mem_singleton.1 hx
    exact (u _ _ _ rfl).imp fun _ z => ⟨sub z.1, z.2⟩
theorem life_shot {pub K} (n : ℕ) : ∀ {p} {m : Held G} {L : Trace G},
    Sure.Walks (lifetimeAudited (D := D) dec pub key K n p) m L fun y _ L' => ∀ x ∈ y.2, Shot' L' x.t x.h := by
  induction n with
  | zero => exact .pure nofun
  | succ n ih =>
    intro p m L
    rw [lifetimeAudited]
    refine (still_hear rfl).quiet.then fun a m₁ _ _ => ?_
    split
    swap; · exact .pure nofun
    refine .bind (batch_shot.mono ?_)
    rintro ⟨⟨y, signed⟩, e⟩ m₂ L₂ u
    refine .bind ((walk_and ih (grows _)).mono ?_)
    rintro ⟨⟨q, l⟩, e'⟩ m₃ L₃ ⟨v, sub⟩
    exact .pure fun x hx => (List.mem_append.1 hx).elim (fun hx => (u x hx).imp fun _ z => ⟨sub z.1, z.2⟩) (v x)
open MoulinMajority.Sealed.Identify.Binding
open Common.Hop
/-- The program with the log, where each salt is the answer to a call. -/
def openedBy (dec : Reader G) (B : Cheaters D) (n : ℕ) (z : Start D) :=
  ((whole (D := D) dec z.1.1 n).run {}).serve (Row.hand B.act) (B.first z)
theorem opened_by (B : Cheaters D) (n z) : B.opened dec n z =
    (fun y => ((y.1.1.1, y.1.1.2.1.1, y.1.1.2.1.2, y.1.2.missed), y.1.2)) <$> openedBy dec B n z := by
  unfold Cheaters.opened
  dsimp only
  rw [whole_eq, StateT.run_map, Common.serve_map, Functor.map_map]
  refine congrArg (_ <$> Prog.serve · _ _) (funext fun x => funext fun s => ?_)
  rcases x with x | x <;> rfl
theorem audited_by (B : Cheaters D) (n z) : B.audited dec n z = (fun u => (((u.1.1.1, u.1.1.2.1.1, u.1.1.2.1.2, u.1.2.missed), u.1.1.2.2), u.1.2.read)) <$>
    (openedBy dec B n z).via fun | .inl x => call x | .inr _ => sample (unif Dig) := by
  have back {β} (p : Prog (Threshold.Move (layered D)) Threshold.Move.Reply β) : ((p.via fun m => (.ask (.inl m) .ret :
      Prog (Threshold.Move (layered D) ⊕ Shot G) (Common.Two Threshold.Move.Reply fun _ => Dig) _)).via fun | .inl x => call x | .inr _ => sample (unif Dig)) = p := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg _ (funext ih)
    | ask x k ih => exact congrArg _ (funext ih)
  rw [audited_eq, openedBy, via_serve]
  refine congrArg (_ <$> Prog.serve · _ _) (funext fun x => funext fun s => ?_)
  rcases x with x | x
  · rfl
  · refine Eq.symm ((Common.via_bind ..).trans ?_)
    rw [back]
    refine congrArg _ (funext fun y => ?_)
    cases x.2.salt <;> rfl
theorem opened_shot (B : Cheaters D) (n z) : Split.Along (Row.all D) (fun L y => ∀ x ∈ y.1.1.2.2, Shot' L x.t x.h) (openedBy dec B n z) [] := by
  refine Split.Walk.serve B.act (Q := fun (y : (KeyInfo × (Selector G × List (List (Party G) × Finding G)) × List (Committed G)) × Held G) L => ∀ x ∈ y.1.2.2, Shot' L x.t x.h) _ [] _ ?_
  exact (still_hear rfl).quiet.then (m := {}) (L := []) (Q := fun (y : KeyInfo × (Selector G × List (List (Party G) × Finding G)) × List (Committed G)) _ L => ∀ x ∈ y.2.2, Shot' L x.t x.h) fun a m₁ _ _ => .bind ((life_shot n).mono fun _ _ _ u => .pure u)
/-- Each loose hash was seen at the call for its salt. -/
theorem to_probed_of (A : Start D → Split.Opened D β) (l : β → List (Shown G)) (along : ∀ z, Split.Along (Row.all D) (fun L y => ∀ d ∈ l y, d.t.Ok ∧ Shot' L d.t d.h) (A z) []) :
    (Game.on (Oracle.law G) (start' D) Binding.salting fun f _ => (fun b => decide b) <$> (fun l => ∃ p ∈ l, ¬ p) <$> (l f).mapM Shown.binds).chance A ≤
      (Game.on (Binding.wideLaw G) (Binding.begin D) probing fun _ s => pure s.2).chance A := by
  have := Binding.countable_wide (G := G)
  rw [← on_via Binding.route keep, chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have := Hop.lazy_le (Binding.wideLaw G) (Hop.play ((start' D).via Binding.route) (fun x s => (Binding.salting x s).via Binding.route)
      (fun a _ => ((fun b => decide b) <$> (fun l => ∃ p ∈ l, ¬ p) <$> (l a).mapM Shown.binds).via Binding.route) A) (Hop.play (Binding.begin D) probing (fun _ s => pure s.2) A) (pure false) 1 0 fun g => by
    have walk (p : Split.Opened D β) : ∀ L c b, Split.Along (Row.all D) (fun L y => ∀ d ∈ l y, d.t.Ok ∧ Shot' L d.t d.h) p L →
        (∀ x ∈ L, (∃ z ∈ shotCells x.1, ¬ Injective (g (.inr z))) → b = true) →
        val (fun x s => fixed g ((Binding.salting x s).via Binding.route)) (fun a _ => fixed g (((fun b => decide b) <$> (fun l => ∃ p ∈ l, ¬ p) <$> (l a).mapM Shown.binds).via Binding.route) true) p c ≤
          val (fun x s => fixed g (probing x s)) (fun _ s => fixed g (pure s.2) true) p (c, b) := by
      induction p with
      | ret a =>
        intro L c b h u
        rw [val_ret, val_ret]
        cases b
        swap; · exact (PMF.coe_le_one _ _).trans_eq (PMF.pure_apply_self ..).symm
        rw [Binding.fixed_route]
        refine le_of_eq_of_le ((PMF.apply_eq_zero_iff ..).2 fun m => ?_) zero_le
        refine Bool.false_ne_true (Binding.Only.map (T := (· = false)) (Binding.Only.map fun y my => ?_) true m).symm
        refine @decide_eq_false _ (propDecidable _) fun ⟨q, mq, nq⟩ => nq (Binding.Only.mapM (P := id) (fun d md => only_binds d fun z mz => by_contra fun bad => ?_) y my q mq)
        obtain ⟨ok, x, mx, f₁, f₂, f₃⟩ := h d md
        refine Bool.false_ne_true (u x mx ⟨z, ?_, bad⟩)
        rw [shotCells, f₁, f₂, f₃, if_pos ok]; exact mz
      | draw q k ih => intro L c b h u; rw [val_draw, val_draw]; exact avg_le_avg fun y m => ih y L c b (h y m) u
      | ask x k ih =>
        intro L c b h u
        rw [val_ask, val_ask]
        rcases x with x | x
        · rw [probing, Sessions.mean_map]; exact avg_le_avg fun r _ => ih r.1 L r.2 b (h r.1 trivial) u
        · rw [probing, Binding.salting, Hop.via_map, Sessions.mean_bind, fixed_probe, avg_pure, Sessions.mean_map, Sessions.mean_map]
          refine avg_le_avg fun r _ => ih r _ c _ (h r) fun y m z => ?_
          rcases List.mem_cons.1 m with rfl | m
          · rw [decide_eq_true z]; rfl
          · rw [u y m z, Bool.or_true]
    rw [Hop.play, Hop.play, Hop.fixed_bind, Hop.fixed_bind, bind_true, bind_true]
    rw [one_mul, add_zero]
    refine le_trans ?_ le_self_add
    rw [Binding.begin, Sessions.mean_map]
    exact avg_le_avg fun y _ => (fixed_run ..).trans_le ((walk _ [] y.2 false (along y.1) nofun).trans_eq (fixed_run ..).symm)
  simpa [lazy_pure] using this
theorem loose_le : Loose := fun G V D dec B n M v hG hv hM => by
  refine le_trans ?_ (probed_le hG hv hM le_rfl)
  have key := to_probed_of (openedBy dec B n) (fun y => (y.1.1.2.2.filter (·.t.Ok)).map fun x => (⟨x.t, x.h, 0, 0⟩ : Shown G)) fun z =>
    Split.Along.mono (fun L y u d md => by
      obtain ⟨x, mx, rfl⟩ := List.mem_map.1 md
      exact ⟨of_decide_eq_true (List.mem_filter.1 mx).2, u x (List.mem_filter.1 mx).1⟩) _ _ (opened_shot B n z)
  refine le_of_eq_of_le ?_ (key.trans_eq ?_)
  · rw [advOf, adv_eq', chance_on, chance_on, show B.audited dec n = _ from funext (audited_by B n)]
    simp only [Hop.play, Common.serve_map, bind_map_left, loose, List.mapM_map]
    congr 4; funext y; rw [← serve_salts]; rfl
  · rw [probed, chance_on, chance_on, show B.opened dec n = _ from funext (opened_by B n)]
    simp only [Hop.play, Common.serve_map, bind_map_left]
end MoulinMajority.Sealed.Identify.Sure.Audit
