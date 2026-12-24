import Common.Ladder.Proof.RulesRed
/-! # The second box: the points of rejected attempts are hidden -/
noncomputable section
namespace Common.Ladder.Rules
open Classical Function Sim Hop
open scoped ENNReal
variable {Z α : Type} {V : Z → Type}

inductive Msg | key | attempt (mu : Bytes) (o o' : Out)
abbrev Msg.Reply : Msg → Type | .key => Pub | .attempt .. => Option (Option Sig)
abbrev HQ (Z : Type) := Hide.Call Msg (Bytes ⊕ Z)
abbrev HR (V : Z → Type) : HQ Z → Type := Hide.Call.Reply Msg.Reply (WR V)
abbrev HS := Key × ℕ × List Entry
def readH (b : Bool) (s : HS) : (p : Bytes ⊕ Z) → Prog (Bytes ⊕ Z) (WR V) (WR V p)
  | .inl x => ((view b s.2.2).lookup x).elim (.ask (.inl x) .ret) fun e => .ret e.1
  | .inr z => .ask (.inr z) .ret
/-- The state after an attempt with the nonce `y`. -/
def after (s : HS) (mu : Bytes) (o o' : Out) (y : Vec 5 Fq) : HS :=
  (s.1, s.2.1 + 1, (pt s.1.1.2 mu y, o, result s.1 o o' y) :: s.2.2)
def sendH (m : ℕ) : (x : Msg) → HS → Prog (Bytes ⊕ Z) (WR V) (x.Reply × HS)
  | .key, s => .ret (pub s.1, s)
  | .attempt mu o o', s => if Room m s.2.1 s.1.1.2 mu then
      .draw nonce fun y => .ret (some (result s.1 o o' y), after s mu o o' y) else .ret (none, s)
/-- The point of a rejected attempt. -/
def rej (l : List Entry) (x : Bytes) : Prop := ∃ e ∈ l, e.1 = x ∧ e.2.2 = none
def hitH (s : HS) : Bytes ⊕ Z → Prog (Bytes ⊕ Z) (WR V) Bool
  | .inl x => .ret (decide (rej s.2.2 x))
  | .inr _ => .ret false
variable (ν : (z : Z) → PMF (V z)) (μ : PMF (Rho × Mat)) (χ : PMF Pair) (m L : ℕ) {γ : Type} (test : Test γ)
abbrev hideHost : Hide.Host Msg.Reply (WR V) (WR V) :=
  ⟨HS, νW ν, (fun k => (k, 0, [])) <$> sample (keys μ χ), sendH m, readH, hitH⟩
theorem lookup_view {l : List Entry} {x : Bytes} (h : ¬ rej l x) : (view false l).lookup x = (view true l).lookup x := by
  simp only [view, Bool.false_eq_true, if_false, if_true]
  induction l with
  | nil => rfl
  | cons e l ih =>
    have ih := ih fun ⟨a, b, c⟩ => h ⟨a, List.mem_cons_of_mem _ b, c⟩
    obtain ⟨y, o, r⟩ := e
    cases r with
    | some r => simp only [List.filter_cons, Option.isSome_some, if_true, List.lookup_cons, ih]
    | none =>
      have : x ≠ y := fun e => h ⟨_, List.mem_cons_self, e.symm, rfl⟩
      simp only [List.filter_cons, Option.isSome_none, Bool.false_eq_true, if_false, List.lookup_cons, ih, beq_false_of_ne this]
theorem hide_ok : (hideHost ν μ χ m).Ok := by
  refine ⟨?_, ?_, ?_⟩
  · rintro b s (x | z)
    · show NoDraw (Option.elim _ _ _)
      cases (view b s.2.2).lookup x
      exacts [fun _ => trivial, trivial]
    · exact fun _ => trivial
  · rintro s (x | z) <;> trivial
  · rintro g s (x | z) h
    · have : ¬ rej s.2.2 x := fun c => by
        have e : PMF.pure (decide (rej s.2.2 x)) = PMF.pure false := h
        have := congrArg (· false) e
        simp [c] at this
      show fixed g (Option.elim _ _ _) = fixed g (Option.elim _ _ _)
      rw [lookup_view this]
    · rfl

/-! ## The set is hidden -/
section Hidden
variable {ν μ χ m} {g : (x : Bytes ⊕ Z) → WR V x}
def readV (g : (x : Bytes ⊕ Z) → WR V x) (l : List Entry) : (p : Bytes ⊕ Z) → WR V p
  | .inl x => rdL (fun x => g (.inl x)) l x
  | .inr z => g (.inr z)
theorem fx_read (b : Bool) (s : HS) (p) (F) : fx g (readH b s p) F = F (readV g (view b s.2.2) p) := by
  rcases p with x | z
  · rw [readH, readV, rdL]; cases (view b s.2.2).lookup x <;> exact fx_ret (g := g) _ F
  · exact fx_ret (g := g) _ F
theorem unseen (φ : α → ℝ≥0∞) (P : Prog (HQ Z) (HR V) α) (s s' : HS) (a : s.1 = s'.1) (b : s.2.1 = s'.2.1)
    (c : view false s.2.2 = view false s'.2.2) :
    fx g (P.serve ((hideHost ν μ χ m).answer false) s) (fun r => φ r.1) = fx g (P.serve ((hideHost ν μ χ m).answer false) s') fun r => φ r.1 := by
  induction P generalizing s s' with
  | ret x => exact (fx_ret _ _).trans (fx_ret (x, s') fun r : α × HS => φ r.1).symm
  | draw p k ih => rw [Prog.serve, Prog.serve, fx_draw, fx_draw]; exact mean_congr _ fun x _ => ih x s s' a b c
  | ask x k ih =>
    rw [Prog.serve, Prog.serve, fx_bind', fx_bind']
    rcases x with (_ | ⟨mu, o, o'⟩) | p | p
    · refine (fx_ret _ _).trans (Eq.trans ?_ (fx_ret _ _).symm)
      rw [a]; exact ih _ s s' a b c
    · show fx g (if _ then _ else _) _ = fx g (if _ then _ else _) _
      rw [← a, ← b]
      split_ifs
      · simp only [fx_draw, fx_ret]
        refine mean_congr _ fun y _ => ih _ _ _ a (congrArg (· + 1) b) ?_
        simp only [after, view, Bool.false_eq_true, if_false, List.filter_cons, ← a] at c ⊢
        rw [c]
      · simp only [fx_ret]; exact ih _ s s' a b c
    all_goals
      show fx g (_ <$> readH false s p) _ = fx g (_ <$> readH false s' p) _
      rw [fx_map, fx_map, fx_read, fx_read, c]; exact ih _ s s' a b c
def named (R : Bytes → Prop) (o : Option (Bytes ⊕ Z)) : Prop := ∃ x, o = some (.inl x) ∧ R x
theorem fx_add (p : Prog (Bytes ⊕ Z) (WR V) α) (φ φ') : fx g p (fun a => φ a + φ' a) = fx g p φ + fx g p φ' := mean_add _ _ _
theorem fx_add_const (p : Prog (Bytes ⊕ Z) (WR V) α) (φ c) : fx g p (fun a => φ a + c) = fx g p φ + c := mean_add_const _ _ _
theorem new_point {c : ℕ} {A mu} (h : Room m c A mu) (p : Prog (Bytes ⊕ Z) (WR V) (Option (Bytes ⊕ Z) × HS)) :
    mean nonce (fun y => fx g p fun r => ind (named (· = pt A mu y) r.1)) ≤ .ofReal (1 / 2 ^ 6142) := by
  unfold fx
  rw [mean_comm]
  refine mean_le _ fun r _ => ?_
  by_cases e : ∃ x, r.1 = some (.inl x)
  · obtain ⟨x, e⟩ := e
    refine le_trans (mean_mono _ fun y _ => ind_mono (p' := x ∈ [pt A mu y]) fun ⟨x', a, b⟩ => ?_) (le_trans ?_ (h.2 x))
    · rw [e] at a; cases a; exact List.mem_singleton.2 b
    · rw [← mean_ind_true, mean_map, pts, mean_map']
  · exact mean_le _ fun y _ => (ind_neg fun ⟨x, a, _⟩ => e ⟨x, a⟩).le.trans zero_le
theorem few (P : Prog (HQ Z) (HR V) (Option (Bytes ⊕ Z))) (s : HS) :
    fx g (P.serve ((hideHost ν μ χ m).answer false) s) (fun r => ind (named (rej r.2.2.2) r.1)) ≤
      fx g (P.serve ((hideHost ν μ χ m).answer false) s) (fun r => ind (named (rej s.2.2) r.1)) + (m - s.2.1 : ℕ) * .ofReal (1 / 2 ^ 6142) := by
  induction P generalizing s with
  | ret x => exact (fx_ret _ _).le.trans (le_add_right (fx_ret _ fun r : _ × HS => ind (named (rej s.2.2) r.1)).ge)
  | draw p k ih =>
    rw [Prog.serve, fx_draw, fx_draw, ← mean_add_const]; exact mean_mono _ fun x _ => ih x s
  | ask x k ih =>
    rw [Prog.serve, fx_bind', fx_bind']
    rcases x with (_ | ⟨mu, o, o'⟩) | p | p
    · exact (fx_ret _ _).le.trans ((ih _ s).trans (add_le_add_left (fx_ret _ fun r : _ × HS =>
        fx g ((k r.1).serve ((hideHost ν μ χ m).answer false) r.2) fun r => ind (named (rej s.2.2) r.1)).ge _))
    · show fx g (if _ then _ else _) _ ≤ fx g (if _ then _ else _) _ + _
      split_ifs with c
      · simp only [fx_draw, fx_ret]
        have n : m - s.2.1 = m - (s.2.1 + 1) + 1 := by have := c.1; omega
        rw [n, Nat.cast_succ, add_mul, one_mul, add_comm (_ * _), ← add_assoc]
        refine le_trans ?_ (add_le_add_left (add_le_add_right
          (new_point (g := g) c ((k (some none)).serve ((hideHost ν μ χ m).answer false) (s.1, s.2.1 + 1, s.2.2))) _) _)
        rw [← mean_add, ← mean_add_const]
        refine mean_mono _ fun y _ => (ih _ _).trans (add_le_add_left ?_ _)
        cases e : result s.1 o o' y with
        | some r =>
          refine le_add_right (fx_mono _ fun r => ind_mono fun ⟨x, a, w, b, c, d⟩ => ⟨x, a, w, ?_, c, d⟩)
          refine (List.mem_cons.1 b).resolve_left fun q => ?_
          rw [q, e] at d; cases d
        | none =>
          rw [← unseen (fun r => ind (named (· = pt s.1.1.2 mu y) r)) _ (after s mu o o' y) (s.1, s.2.1 + 1, s.2.2) rfl rfl (by
            simp only [after, view, e, Bool.false_eq_true, if_false, List.filter_cons, Option.isSome_none]), ← fx_add]
          refine fx_mono _ fun r => le_trans (ind_mono fun ⟨x, a, w, b, c, d⟩ => ?_) (ind_or_le _ _)
          obtain q | b := List.mem_cons.1 b
          · exact .inr ⟨x, a, by rw [← c, q]⟩
          · exact .inl ⟨x, a, w, b, c, d⟩
      · simp only [fx_ret]; exact ih _ s
    all_goals
      show fx g (_ <$> readH false s p) _ ≤ fx g (_ <$> readH false s p) _ + _
      rw [fx_map, fx_map, fx_read, fx_read]; exact ih _ s
end Hidden
theorem hidden [∀ z, Countable (V z)] : Hide.Hidden (hideHost ν μ χ m) (m * (1 / 2 ^ 6142)) := fun P => by
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  have := ch_le' ν (p' := pure false) (d := m * .ofReal (1 / 2 ^ 6142)) (p := do
    let r ← P.serve ((hideHost ν μ χ m).answer false) (← (hideHost ν μ χ m).start)
    r.1.elim (pure false) (hitH r.2)) fun g => by
    rw [fx_bind, fx_map, fx_sample]
    refine le_add_left (mean_le _ fun k _ => ?_)
    rw [fx_bind]
    refine le_trans (fx_mono _ fun r => ?_) ((few (g := g) P (k, 0, [])).trans (add_le_of_nonpos_left ?_))
    · rcases r with ⟨_ | x | z, s⟩
      · exact (fx_ret _ _).le.trans zero_le
      · exact (fx_ret _ _).le.trans ((indB_decide _).le.trans (ind_mono fun h => ⟨x, rfl, h⟩))
      · exact (fx_ret _ _).le.trans zero_le
    · exact mean_le _ fun r _ => (ind_neg fun ⟨_, _, _, h, _⟩ => nomatch h).le
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  simpa [ch, lazy_pure] using this

/-! ## The layer -/
abbrev HP (V : Z → Type) := Prog (HQ Z ⊕ Empty) (Two (HR V) Nothing)
def lookH (x : Bytes) : HP V Out := .ask (.inl (.look (.inl x))) .ret
def hidAttempts (mu : Bytes) : ℕ → HP V (Option Sig)
  | 0 => .ret none
  | L + 1 => .draw (unif Out) fun o => lookH (take 48 o) >>= fun o' => .ask (.inl (.send (.attempt mu o o'))) fun
    | none => .ret none
    | some r => r.elim (hidAttempts mu L) fun s => .ret (some s)
def hidHost : (x : Ask Z) → Pub × Log → HP V (Reply V x × Pub × Log)
  | .inl y, s => (·, s) <$> .ask (.inl (.ask y)) .ret
  | .inr m, s => digest lookH (pkOf s.1) m >>= fun mu => (fun r => (r, s.1, (m, r) :: s.2)) <$> hidAttempts mu L
abbrev hidLayer : Layer Pub (Reply V) (Bytes × γ) Unit (HR V) Bool :=
  ⟨Pub × Log, Empty, Nothing, fun e => e.elim, fun _ => .ask (.inl (.send .key)) fun p => .ret (p, p, []), hidHost L,
    fun f s => verdict lookH test s.1 f s.2⟩
abbrev notSend : HQ Z → Bool := fun c => !c matches .send _
theorem law_lookH (x : Bytes) : Law.Calls (onBelow notSend) (lookH (V := V) x) 1 := ⟨le_rfl, fun _ => trivial⟩
theorem law_hidAttempts (mu) (L : ℕ) : Law.Calls (onBelow notSend) (hidAttempts (V := V) mu L) L := by
  induction L with
  | zero => trivial
  | succ L ih =>
    refine fun o _ => calls_le (law_lookH _) (m := L) (fun o' => ⟨Nat.zero_le _, fun r => ?_⟩) (by omega)
    rcases r with _ | _ | s
    exacts [trivial, ih, trivial]
theorem hid_own {B : Asker V γ} {qs : ℕ} (hB : Sends Sum.isLeft B qs) :
    (hidLayer L test).Own Sum.isLeft (onBelow notSend) B ((2 * L + 3) * qs + 7) := by
  obtain ⟨-, b, u⟩ := Pass.owns _ _ _ _ _ _ _ _ (hidLayer L test) Sum.isLeft (onBelow notSend) B qs hB
  refine b (fun _ j => (2 * L + 3) * j + 7) _ ⟨fun _ => ⟨Nat.zero_le _, fun _ => le_rfl⟩, ?_, fun a s j => ?_⟩
  · rintro (y | m) s j h
    · exact absurd rfl h
    · refine Law.spends_of_calls (k := 2 + L) (calls_add (law_digest law_lookH _ _) fun mu =>
        Law.calls_map.2 (law_hidAttempts _ _)) (by rw [Nat.mul_succ]; omega) fun _ _ l => ?_
      rw [Nat.mul_succ] at l; omega
  · exact Law.calls_mono (law_verdict test law_lookH _ _ _) (by omega)
/-- The chance in world `b`. -/
def hidChance (b : Bool) (B : Asker V γ) : ℝ :=
  Hide.chance (hideHost ν μ χ m) b ((hidLayer L test).run B ()) fun r _ => pure r
theorem hid_near [∀ z, Countable (V z)] {B : Asker V γ} {qs : ℕ} {v : Gains} (hv : v.Bounds Sum.isLeft B)
    (hB : Sends Sum.isLeft B qs) : let n := (2 * L + 3) * qs + 7
    Near (hidChance ν μ χ m L test true B) (hidChance ν μ χ m L test false B)
      (v.hideX 1 n (m * (1 / 2 ^ 6142))) (v.hideE 1 n (m * (1 / 2 ^ 6142))) := by
  intro n
  have := ((hv 1 n).1 (m * (1 / 2 ^ 6142)) (by positivity)).1 Msg (Bytes ⊕ Z) Msg.Reply (WR V)
    (Rule.relayOf (hidLayer L test) (((fun _ => 0, 0), 0), [])) (Rule.fits_relayOf _ _ (by
      rintro (y | msg) s h
      · exact ⟨.ask (.inl (.ask y)) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
      · cases h) (by convert hid_own L test hB using 2; funext x; cases x <;> rfl))
  rw [Rule.run_relayOf] at this
  exact this _ _ _ _ (hide_ok ν μ χ m) (hidden ν μ χ m)

/-! ## The value of the box -/
variable (b : Bool)
def second' : (z : Empty ⊕ (Bytes ⊕ Z)) → Bytes ⊕ Z | .inl e => e.elim | .inr x => x
def secondTo : (z : Empty ⊕ (Bytes ⊕ Z)) → WR V (second' z) → Two Nothing (WR V) z | .inl e, _ => e.elim | .inr _, v => v
abbrev hideBox := Hop.under Nothing ((hideHost ν μ χ m).answer b)
variable {g : (z : Empty ⊕ (Bytes ⊕ Z)) → Two Nothing (WR V) z}
theorem fx_second (p : Prog (Bytes ⊕ Z) (WR V) α) (F) : fx g (second p) F = fx (fun x => g (.inr x)) p F := by
  induction p with
  | ret a => exact (fx_ret _ _).trans (fx_ret _ _).symm
  | draw p k ih => exact (fx_draw _ _ _).trans ((mean_congr _ fun x _ => ih x).trans (fx_draw _ _ _).symm)
  | ask z k ih => exact ih _
theorem box_look (s : HS) (x F) :
    fx g ((lookH x).serve (hideBox ν μ χ m b) s) F = F (rdL (fun x => g (.inr (.inl x))) (view b s.2.2) x, s) := by
  show fx g ((second ((·, s) <$> readH b s (.inl x))).bind _) F = _
  rw [fx_bind', fx_second, fx_map, fx_read]; exact fx_ret _ F
theorem box_hid (k : Key) (mu : Bytes) (F) (j : ℕ) (s : ℕ × List Entry) :
    fx g ((hidAttempts mu j).serve (hideBox ν μ χ m b) (k, s)) F =
      hidLoop (fun x => g (.inr (.inl x))) k m b mu (fun r s => F (r, k, s)) j s := by
  induction j generalizing s with
  | zero => exact fx_ret _ _
  | succ j ih =>
    rw [hidAttempts, hidLoop, Prog.serve, fx_draw]
    refine mean_congr _ fun o _ => ?_
    rw [serve_seq, fx_bind, box_look, Prog.serve, fx_bind']
    show fx g (second (if Room m s.1 k.1.2 mu then _ else _)) _ = _
    by_cases c : Room m s.1 k.1.2 mu
    · rw [if_pos c, if_pos c, fx_second, fx_draw]
      refine mean_congr _ fun y _ => (fx_ret _ _).trans ?_
      simp only [after]
      cases result k o _ y with
      | none => exact ih _
      | some r => exact fx_ret _ F
    · rw [if_neg c, if_neg c]; exact (fx_ret _ _).trans (fx_ret _ F)
def hidValue (g : (x : Bytes ⊕ Z) → WR V x) (B : Asker V γ) (k : Key) : ℝ≥0∞ :=
  value (semHid (fun x => g (.inl x)) k m b L) (fun z => g (.inr z)) (pkOf (pub k))
    (fun f s l => ind (wins test (rdL (fun x => g (.inl x)) (view b s.2)) (pub k) f l)) (B (pub k)) (0, []) []
theorem hid_chance (B : Asker V γ) : ∃ p, hidChance ν μ χ m L test b B = (ch ν p).toReal ∧
    ∀ g, fx g p indB = mean (keys μ χ) (hidValue m L test b g B) := by
  have e := comp_on (hidLayer L test) (νW ν) (((), ·) <$> (hideHost ν μ χ m).start) ((hideHost ν μ χ m).answer b)
    (fun r _ => pure r) B
  have same : hidChance ν μ χ m L test b B = (Game.on (νW ν) (((), ·) <$> (hideHost ν μ χ m).start)
      ((hideHost ν μ χ m).answer b) fun r _ => pure r).chance ((hidLayer L test).run B) := by
    rw [chance_on]; rfl
  refine ⟨_, same.trans (e.trans ((chance_on ..).trans (congrArg ENNReal.toReal (ch_pull ν (e := second') (m := secondTo)
    (by rintro (a | a) (c | c) h; exacts [a.elim, a.elim, c.elim, congrArg _ h])
    (by rintro (z | x); exacts [z.elim, PMF.map_id _]) _)))), fun g => ?_⟩
  rw [fx_pull, play, fx_bind, fx_bind]
  refine (fx_draw _ _ _).trans (mean_congr _ fun k _ => (fx_ret _ _).trans ((fx_ret _ _).trans ?_))
  rw [fx_bind]
  refine (bridge (semHid (fun x => g (.inl x)) k m b L) (fun z => g (.inr z)) (pkOf (pub k)) _
    (fun s l => ((pub k, l), k, s)) (fun y s l F => ?_) (fun z s l F => ?_) (fun msg s l F => ?_) _ _ _ _).trans ?_
  · show fx _ (_ <$> (second ((·, _) <$> readH b (k, s) (.inl y))).bind _) F = _
    rw [fx_map, fx_bind', fx_second, fx_map, fx_read]; exact fx_ret _ _
  · exact fx_ret (g := fun z => secondTo z (g (second' z))) _ F
  · simp only [Law.nest, hidHost, map_eq_bind, serve_seq, fx_bind, served_digest (box_look ν μ χ m b (k, s))]
    exact (box_hid ν μ χ m b k _ _ L s).trans
      (congrArg (fun φ => hidLoop _ k m b _ φ L s) (funext fun r => funext fun s' => (fx_ret _ _).trans (fx_ret _ F)))
  · unfold hidValue
    congr 1; funext f s l
    rw [fx_bind, served_verdict (box_look ν μ χ m b (k, s))]
    exact (fx_ret _ _).trans (indB_decide _)
end Common.Ladder.Rules
