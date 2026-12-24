import MoulinMajority.Sealed.Identify.Proof.AuditPlan
import MoulinMajority.Sealed.Identify.Proof.SeatSalts
/-! # The mean of the event along the coordinator's code -/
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
open Split (Trace)
open Row (top Next)
variable {w : World D} {t : Task G} {h : Record G} {dec : Reader G} {c : Party G → ℕ} {key : KeyInfo} {m : Held G} {p : ℝ} {s : ℕ} {P : ℕ → Prop} {a b δ : ℝ≥0∞}

theorem top_under {Φ Ψ : α → ℝ≥0∞} {Q : α → Trace G → Prop} (u : ∀ y L, Q y L → Φ y ≤ Ψ y) (x : Split.Code D α) : ∀ L, Split.Walk (Row.all D) x L Q → top Φ x ≤ top Ψ x := by
  induction x with
  | ret y => exact fun L v => u y L v
  | draw q κ ih => exact fun L v => Hop.avg_le_avg fun y my => ih y L (v y my)
  | ask x κ ih =>
    rcases x with x | x
    exacts [fun L v => iSup_mono fun r => ih r L (v r trivial), fun L v => iSup_mono fun r => ih r _ (v r)]
theorem top_add {Q : Type} {R : Q → Type} (Φ : α → ℝ≥0∞) (e : ℝ≥0∞) (x : Prog Q R α) : top (fun y => Φ y + e) x ≤ top Φ x + e := by
  induction x with
  | ret y => exact le_rfl
  | draw q κ ih => exact (Hop.avg_le_avg fun y _ => ih y).trans (le_of_eq (by
    show ∑' y, q y * (top Φ (κ y) + e) = ∑' y, q y * top Φ (κ y) + e
    simp only [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]))
  | ask x κ ih => exact iSup_le fun r => (ih r).trans (add_le_add (le_iSup (fun r => top Φ (κ r)) r) le_rfl)
theorem walk_any (x : Split.Code D α) : ∀ L, Split.Walk (Row.all D) x L fun _ _ => True := by
  induction x with
  | ret y => exact fun _ => trivial
  | draw q κ ih => exact fun L y _ => ih y L
  | ask x κ ih => rcases x with x | x; exacts [fun L r _ => ih r L, fun L r => ih r _]
theorem Top.under {x : Coordinator D α} {Φ Ψ : α → Held G → ℝ≥0∞} {Q} (v : Quiet x Q) (u : ∀ y m', Q y → m'.salts = m.salts → Φ y m' ≤ Ψ y m' + a) :
    Top Φ x m ≤ Top Ψ x m + a :=
  (top_under (Ψ := fun r : α × Held G => Ψ r.1 r.2 + a) (fun r _ e => u r.1 r.2 e.1 e.2.1) (x m) [] (v m [])).trans (top_add ..)
theorem Top.quiet {x : Coordinator D α} {f : α → Coordinator D β} {Φ : β → Held G → ℝ≥0∞} {Q} (v : Quiet x Q) (u : ∀ y m', Q y → m'.salts = m.salts → Top Φ (f y) m' ≤ a) :
    Top Φ (x >>= f) m ≤ a := (Row.Top.bind Φ).trans_le (Row.Top.gives (v m []) fun y m' _ e => u y m' e.1 e.2.1)
theorem Top.ends {x : Coordinator D α} {Φ : α → Held G → ℝ≥0∞} {Q} (v : Quiet x Q) (u : ∀ y m', Q y → m'.salts = m.salts → Φ y m' ≤ a) : Top Φ x m ≤ a :=
  Row.Top.gives (v m []) fun y m' _ e => u y m' e.1 e.2.1
abbrev Early (G : Setup) := Finding G ⊕ PrepResult G × Record G × (Party G → Input G V)
def Gets (R : Record G → Prop) (y : Early (V := V) G) : Prop := ∀ κ h' x', y = .inr (κ, h', x') → R h'
theorem quiet_tail {κ : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)} {n old x r} (one : 1 ≤ h.log.rounds.length)
    (ih : ∀ r l (h : Record G) x, 2 ≤ h.log.rounds.length → Quiet (early (D := D) dec t key c (κ r l) h x) (Gets (Row.Grows h))) :
    Quiet (Row.tail (D := D) dec t key c κ n old h x r) (Gets (Next h x (Row.viewOf t n h (fun j => (x j).1.1) r))) := by
  unfold Row.tail; dsimp only
  rw [← Row.ite_bind]
  refine (Quiet.of (P := fun _ => True) (.ite (fun _ => Split.keeps_unbound _ _) fun _ => .pure trivial)).bind fun names _ => ?_
  refine .ite (fun _ => .pure nofun) fun _ => (Quiet.of (Split.keeps_wrap _ _ _)).bind ?_
  rintro ⟨h', x'⟩ ⟨th, rfl⟩
  dsimp only
  refine .ite (fun _ => .map (still_disclose.quiet.mono fun _ _ => nofun)) fun _ => ?_
  exact (ih _ _ _ _ (by simp only [List.length_append, List.length_singleton]; omega)).mono fun y u κ h' x' e => ⟨th, u κ h' x' e⟩
theorem quiet_opened {among last x} : Quiet ((·.map id (h, ·)) <$> h.opened (D := D) dec t among last c x) fun y => ∀ z, y = .inr z → z.1 = h :=
  Quiet.of (Split.Keeps.map ((Split.keeps_opened _ _ _).mono fun y _ z e => by cases y <;> cases e; rfl))
theorem quiet_early (q : PreCommit G (PrepResult G)) : ∀ (h : Record G) x, 2 ≤ h.log.rounds.length → Quiet (early (D := D) dec t key c q h x) (Gets (Row.Grows h)) := by
  induction q with
  | done κ => exact fun _ _ _ => .pure fun _ _ _ e => by cases e; exact .refl _
  | fail => exact fun _ _ _ => .map (still_disclose.quiet.mono fun _ _ => nofun)
  | ask z => exact z.elim
  | send st κ ih =>
    intro h x two
    rw [Row.early_send]
    refine still_give.quiet.bind fun y _ => ?_
    rw [if_neg (by omega)]
    refine quiet_opened.bind ?_
    rintro (y | ⟨h', m'⟩) u
    · exact .pure nofun
    obtain rfl : h' = h := u _ rfl
    exact (Quiet.of (Row.keeps_further _ _ _ _)).bind fun r _ => (quiet_tail (by omega) ih).mono fun y u κ h' x' e => (u κ h' x' e).grows
theorem slips_congr {h h' : Record G} (e₁ : h'.nonces = h.nonces) (e₂ : h'.rid = h.rid) (e₃ : h'.salt = h.salt) (e₄ : h'.seeds = h.seeds)
    (e₅ : h'.log.rounds[1]? = h.log.rounds[1]?) (e₆ : h'.log.roundingSum t = h.log.roundingSum t) :
    metAt w t h' = metAt w t h ∧ errAt w t h' = errAt w t h := by
  have a : tableOf w h' = tableOf w h := by unfold tableOf; rw [e₁, e₂, e₃]
  have b : seedAt w t h' = seedAt w t h := by unfold seedAt; rw [a, e₄]
  have d : dealtTo w h' = dealtTo w h := by unfold dealtTo; rw [e₂, e₅]
  exact ⟨by unfold metAt Meets; rw [a, b, e₄], by unfold errAt slip; rw [a, b, d, e₆]⟩
def Hit (w : World D) (t : Task G) (p : ℝ) (s : ℕ) (P : ℕ → Prop) (y : Early (V := V) G) : Prop := ∃ κ h' x', y = .inr (κ, h', x') ∧ P h'.no ∧ Bad w t h' p s
theorem top_third (draws : ∀ Met E, avg (rowDraw t) (fun r => Row.ind (Slips t p s Met E r)) ≤ δ) (q : PreCommit G (PrepResult G)) (x) (two : h.log.rounds.length = 2) :
    Top (fun y _ => Row.ind (Hit w t p s P y)) (early (D := D) dec t key c q h x) m ≤ if P h.no then δ else 0 := by
  split_ifs with no
  swap
  · exact Top.ends (quiet_early q h x two.ge) fun y _ u _ => Row.ind_zero fun ⟨κ, h', x', e, v, _⟩ => no ((u κ h' x' e).1 ▸ v)
  cases q with
  | done κ => exact Row.ind_zero fun ⟨_, _, _, e, _, y, hy, _⟩ => by cases e; rw [List.getElem?_eq_none two.le] at hy; cases hy
  | fail => exact Top.ends (Q := Gets fun _ => False) (.map (still_disclose.quiet.mono fun _ _ => nofun)) fun y _ u _ => Row.ind_zero fun ⟨κ, h', x', e, _⟩ => u κ h' x' e
  | ask z => exact z.elim
  | send st κ =>
    rw [Row.early_send]
    refine Top.quiet still_give.quiet fun y m₁ _ _ => ?_
    rw [if_neg (by omega)]
    refine Top.quiet quiet_opened ?_
    rintro (y | ⟨h', m'⟩) m₂ v -
    · exact Row.ind_zero fun ⟨_, _, _, e, _⟩ => by cases e
    obtain rfl : h' = h := v _ rfl
    have fur (old b) : Row.further (D := D) t key 2 old h' b = drawn (rowDraw t) := by
      unfold Row.further; rw [if_neg (by omega), if_neg (by omega)]; rfl
    rw [Row.onward, two, fur, Row.Top.drawn]
    let h₃ : Record G := { h' with log.rounds := h'.log.rounds ++ [(fun j => (m' j).1.1, {})] }
    refine le_trans (Hop.avg_le_avg fun r _ => ?_) (draws (metAt w t h₃) (errAt w t h₃))
    refine Top.ends (quiet_tail (by omega) fun r l => quiet_early _) fun y _ u _ => Row.ind_le fun ⟨κ', h₄, x', e, _, y₂, hy, bad⟩ => ?_
    obtain ⟨th, -, g₁, g₂, g₃, -, g₅, l, g₆⟩ := u _ _ _ e
    dsimp only at g₁ g₂ g₃ g₅ g₆
    have at₂ : h₄.log.rounds[2]? = some (fun j => (m' j).1.1, Row.viewOf t 2 h' (fun j => (m' j).1.1) r) := by
      rw [← g₆, List.getElem?_append_left (by simp [two]), ← two, List.getElem?_concat_length]
    obtain rfl := Option.some.inj (at₂.symm.trans hy)
    obtain ⟨c₁, c₂⟩ := slips_congr (w := w) (t := t) (h := h₃) (h' := h₄) g₁ g₂ g₅ g₃
      (by rw [← g₆, List.getElem?_append_left (by simp [two]), List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)])
      (by unfold RoundLog.roundingSum; rw [at₂, show h₃.log.rounds[2]? = some (fun j => (m' j).1.1, {}) by rw [← two]; exact List.getElem?_concat_length]; rfl)
    rw [c₁, c₂] at bad
    have e₁ : (Row.viewOf t 2 h' (fun j => (m' j).1.1) r).broadcast.audited = r.audited := by unfold Row.viewOf; dsimp only; split_ifs <;> rfl
    have e₂ : (Row.viewOf t 2 h' (fun j => (m' j).1.1) r).broadcast.rows = r.rows := by unfold Row.viewOf; dsimp only; split_ifs <;> rfl
    simpa only [Slips, Passes, pos, e₁, e₂] using bad
theorem top_early (draws : ∀ Met E, avg (rowDraw t) (fun r => Row.ind (Slips t p s Met E r)) ≤ δ) (q : PreCommit G (PrepResult G)) (x) (one : h.log.rounds.length = 1)
    {Φ : Early G → Held G → ℝ≥0∞} (same : ∀ y m', m'.salts = m.salts → Gets (fun h' => ¬ Bad w t h' p s) y → Φ y m' ≤ b)
    (next : ∀ y m', m'.salts = m.salts + 1 → Φ y m' ≤ Row.ind (Hit w t p s P y) + a) (le : (if P m.salts then δ else 0) + a ≤ b) :
    Top Φ (early (D := D) dec t key c q h x) m ≤ b := by
  cases q with
  | done κ => exact same _ _ rfl fun _ _ _ e ⟨y, hy, _⟩ => by cases e; rw [List.getElem?_eq_none (by omega)] at hy; cases hy
  | fail => exact Top.ends (Q := Gets fun h' => ¬ Bad w t h' p s) (.map (still_disclose.quiet.mono fun _ _ => nofun)) fun y _ u e => same y _ e u
  | ask z => exact z.elim
  | send st κ =>
    rw [Row.early_send]
    refine Top.quiet still_give.quiet fun y m₁ _ s₁ => ?_
    rw [if_pos one, one]
    rcases u : Record.dealt t h y with y | z
    · exact same _ _ s₁ nofun
    have len : z.1.log.rounds.length = 1 := by rw [Row.dealt_same u]; exact one
    rw [Sum.elim_inr, bind_map_left]
    unfold Row.Top; rw [Row.salted_eq]
    refine iSup_le fun v => ?_
    change Top Φ _ _ ≤ b
    rw [Row.onward, Row.further_one, pure_bind]
    unfold Row.tail; dsimp only
    rw [if_neg (by omega), pure_bind, if_neg (by simp)]
    refine Top.quiet (Quiet.of (Split.keeps_wrap _ _ _)) ?_
    rintro ⟨h', x'⟩ m₂ ⟨th, rfl⟩ s₂
    dsimp only at s₂ ⊢
    rw [if_neg (fun z => z.elim (fun y => absurd y.1 (by omega)) fun y => absurd y.1 (by omega))]
    have two : (z.1.log.rounds ++ [(fun j => (z.2 j).1.1, Row.viewOf t 1 { z.1 with no := m₁.salts, salt := v.salt } (fun j => (z.2 j).1.1) { sid := v.salt })]).length = 2 := by
      rw [List.length_append, len]; rfl
    refine (Top.under (Ψ := fun y _ => Row.ind (Hit w t p s P y)) (quiet_early _ _ _ two.ge) fun y m' _ e => next y m' (by rw [e, s₂, s₁])).trans ?_
    exact (add_le_add (top_third draws _ _ two) le_rfl).trans (s₁ ▸ le)
def Among (w : World D) (p : ℝ) (s : ℕ) (P : ℕ → Prop) (l : List (Committed G)) : Prop := ∃ x ∈ l, P x.h.no ∧ Bad w x.t x.h p s
theorem top_batch (draws : ∀ (t : Task G) Met E, avg (rowDraw t) (fun r => Row.ind (Slips t p s Met E r)) ≤ δ) {pub S i K n}
    {Φ : (Option (Finding G) × Bool) × List (Committed G) → Held G → ℝ≥0∞} (same : ∀ y m', m'.salts = m.salts → ¬ Among w p s P y.2 → Φ y m' ≤ b)
    (next : ∀ y m', m'.salts = m.salts + 1 → Φ y m' ≤ Row.ind (Among w p s P y.2) + a) (le : (if P m.salts then δ else 0) + a ≤ b) :
    Top Φ (batchAudited (D := D) dec pub S i key K n) m ≤ b := by
  have none' : ¬ Among w p s P [] := fun ⟨_, u, _⟩ => by cases u
  rw [batchAudited]
  refine Top.quiet (still_hear rfl).quiet fun v m₁ _ s₁ => Top.quiet (Quiet.of (Split.Keeps.modify (by exact fun _ => ⟨rfl, rfl⟩))) fun _ m₂ _ s₂ =>
    Top.quiet (still_gather rfl).quiet fun y m₃ _ s₃ => ?_
  dsimp only
  split
  · exact same _ _ (s₃.trans (s₂.trans s₁)) none'
  refine Top.quiet (still_point _).quiet fun _ m₄ _ s₄ => Top.quiet (still_point _).quiet fun _ m₅ _ s₅ => Top.quiet (still_point _).quiet fun _ m₆ _ s₆ => ?_
  have e : m₆.salts = m.salts := s₆.trans (s₅.trans (s₄.trans (s₃.trans (s₂.trans s₁))))
  have rest {t : Task G} {c} {κ : PrepResult G} {h : Record G} {x m'} {u : ℝ≥0∞} (k : ∀ y m'', m''.salts = m'.salts → Φ (y, [⟨t, c, h⟩]) m'' ≤ u) (word) :
      Top Φ ((·, [(⟨t, c, h⟩ : Committed G)]) <$> (do
        match ← late (D := D) dec t i c none (openMaskedKey t.afterCommit i key word (PrepResult.revealed κ)) h x false none with
        | .inr (some p, h) => phases dec t pub i c h n p false
        | y => pure (y.getLeft?, false))) m' ≤ u := by
    refine Top.ends (Q := fun y => y.2 = [⟨t, c, h⟩]) (Quiet.map (Quiet.mono (P := fun _ => True) (still_late.quiet.bind fun y _ => ?_) fun _ _ => rfl)) fun y m'' e e' => ?_
    · split
      exacts [(Still.of (Split.keeps_phases pub i n _ false)).quiet, .pure trivial]
    · obtain ⟨y, l⟩ := y
      cases e; exact k y m'' e'
  rw [Row.Top.bind]
  refine top_early (w := w) (P := P) (a := a) (draws _) _ _ rfl ?_ ?_ (e ▸ le)
  · rintro (f | ⟨κ, h, x⟩) m₇ s₇ u
    · exact same _ _ (s₇.trans e) none'
    · exact rest (fun y m'' e' => same _ _ (e'.trans (s₇.trans e)) fun ⟨_, v, _, bad⟩ => by cases List.mem_singleton.1 v; exact u _ _ _ rfl bad) _
  · rintro (f | ⟨κ, h, x⟩) m₇ s₇
    · exact (next _ _ (by rw [s₇, e])).trans (add_le_add (Row.ind_zero none') le_rfl)
    · exact rest (fun y m'' e' => (next _ _ (by rw [e', s₇, e])).trans (add_le_add (Row.ind_le fun ⟨_, v, u⟩ => by
        cases List.mem_singleton.1 v; exact ⟨_, _, _, rfl, u⟩) le_rfl)) _
theorem ind_or {p q r : Prop} (u : p → q ∨ r) : Row.ind p ≤ Row.ind q + Row.ind r := by
  unfold Row.ind; split_ifs <;> simp_all
theorem top_life (draws : ∀ (t : Task G) Met E, avg (rowDraw t) (fun r => Row.ind (Slips t p s Met E r)) ≤ δ) (β : ℕ → ℕ → ℝ≥0∞) (up : ∀ k n, β k n ≤ β k (n + 1))
    (step : ∀ k n, (if P k then δ else 0) + β (k + 1) n ≤ β k (n + 1)) {pub K} (n : ℕ) : ∀ q (m : Held G),
    Top (fun y _ => Row.ind (Among w p s P y.2)) (lifetimeAudited (D := D) dec pub key K n q) m ≤ β m.salts n := by
  have none' : ¬ Among w p s P [] := fun ⟨_, u, _⟩ => by cases u
  induction n with
  | zero => exact fun _ _ => Row.ind_zero none'
  | succ n ih =>
    intro q m
    rw [lifetimeAudited]
    refine Top.quiet (still_hear rfl).quiet fun v m₁ _ s₁ => ?_
    split
    swap; · exact Row.ind_zero none'
    rw [Row.Top.bind, ← s₁]
    have rest (l : List (Committed G)) (q) (m') (f : (Selector G × List (List (Party G) × Finding G)) → Selector G × List (List (Party G) × Finding G)) :
        Top (fun y _ => Row.ind (Among w p s P y.2)) (lifetimeAudited (D := D) dec pub key K n q >>= fun y => pure (f y.1, l ++ y.2)) m' ≤
          Row.ind (Among w p s P l) + β m'.salts n := by
      rw [Row.Top.bind, add_comm]
      refine le_trans ?_ ((top_add _ _ _).trans (add_le_add (ih q m') le_rfl))
      exact top_under (Q := fun _ _ => True) (fun r _ _ => ind_or fun ⟨x, mx, u⟩ => (List.mem_append.1 mx).symm.imp (⟨x, ·, u⟩) (⟨x, ·, u⟩)) _ [] (walk_any _ _)
    refine top_batch (w := w) (P := P) (a := β (m₁.salts + 1) n) draws ?_ ?_ (step _ _)
    · rintro ⟨⟨y, signed⟩, l⟩ m₂ e u
      exact (rest l _ m₂ fun y' => (y'.1, _ ++ y'.2)).trans ((add_le_add (Row.ind_zero u) le_rfl).trans (by rw [zero_add, e]; exact up _ _))
    · rintro ⟨⟨y, signed⟩, l⟩ m₂ e
      exact (rest l _ m₂ fun y' => (y'.1, _ ++ y'.2)).trans (by rw [e])
theorem means : Means := fun draws G V D w dec pub n p s hp => by
  have all (P : ℕ → Prop) (β : ℕ → ℕ → ℝ≥0∞) (up : ∀ k n, β k n ≤ β k (n + 1)) (step : ∀ k n, (if P k then .ofReal (p ^ s + 1 / 2 ^ 40) else 0) + β (k + 1) n ≤ β k (n + 1)) :
      Top (fun y _ => Row.ind (Among w p s P y.2.2)) (whole (D := D) dec pub n) {} ≤ β 0 n :=
    Top.quiet (still_hear rfl).quiet fun v m₁ _ s₁ => (Row.Top.bind _).trans_le ((top_life (fun t Met E => draws G t p s Met E hp) β up step n _ m₁).trans (by rw [s₁]))
  refine ⟨fun k => (all (· = k) (fun j _ => if j ≤ k then .ofReal (p ^ s + 1 / 2 ^ 40) else 0) (fun _ _ => le_rfl) fun j _ => ?_).trans (by rw [if_pos (Nat.zero_le _)]),
    le_trans (le_of_eq ?_) (all (fun _ => True) (fun _ n => n * .ofReal (p ^ s + 1 / 2 ^ 40)) (fun _ _ => by gcongr; exact Nat.le_succ _) fun _ _ => ?_)⟩
  · split_ifs <;> first | omega | simp
  · simp only [Among, true_and]
  · rw [if_pos trivial, Nat.cast_succ, add_mul, one_mul, add_comm]
end MoulinMajority.Sealed.Identify.Sure.Audit
