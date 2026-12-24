import Stateless.Steps.Proof.Realizes.Lock.Sender
/-! # Two runs in step: the replies of an evaluator up to its proof -/
noncomputable section
namespace Stateless.Steps.Ops.Fix
open Classical Finset Function Common Eval
open Nunatak.Engine (B64)
open Stateless.Sessions (Pieces Book label)

variable {P : Setup} {X : Fix P} {Memo τ : Type} {s : Sess} {mu : Bytes} {x y : Place} {m n : ℕ} {slots : ℕ → Slots}
  {D : Recs P} {z : Notes} {a a' b' : St P} {b : St P × Book} {d : Delivery P} {old old' msg msg' : Msgs P} {w : Run P Unit}
  {w' : Run P Shown} {inbox inbox' out out' : Place → Option (Payload P)}
theorem due_open {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ s.C.E + 1) (hx : x ≠ 0) : s.Due j x (across x) := by
  rcases h2.lt_or_eq with h | rfl
  exacts [(Sess.due_low (by omega)).2 (.inr ⟨h1, hx, rfl⟩), Sess.due_one.2 (across_ne x).symm]
theorem due_back {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ s.C.E + 1) (hx : x ≠ 0) : s.Due j (across x) x := by
  simpa only [across_across hx] using due_open (s := s) h1 h2 (across_ne_zero x)
theorem pairKey_held (hy : y ≠ 0) : (pairKey s).HeldBy X.J ↔ s.party y = X.J ∨ s.party (across y) = X.J := by
  rcases place_cases hy with rfl | rfl <;> simp [pairKey, KeyName.HeldBy, eq_comm, or_comm]
theorem both_honest (hy : y ≠ 0) (h : s.party y ≠ X.J) (h' : s.party (across y) ≠ X.J) : s.S.E₁ ≠ X.J ∧ s.S.E₂ ≠ X.J := by
  rcases place_cases hy with rfl | rfl
  exacts [⟨h, h'⟩, ⟨h', h⟩]
variable (X) in
/-- The links of place `y` carried the messages of the rounds before `n`. -/
def Cars (a b : St P) (s : Sess) (views : ℕ → B64) (slots : ℕ → Slots) (y : Place) (n : ℕ) (msg msg' : Msgs P) : Prop :=
  ∀ m < n, ∀ x x', x = y ∨ x' = y → s.Due m x x' → X.Car a s views slots m x x' (msg m x x') ∧
    X.Car b s views slots m x x' (msg' m x x') ∧ X.Alike s m x x' (msg m x x') (msg' m x x')
section Cars
variable {views : ℕ → B64} {b : St P} (c : X.Cars a b s views slots y n msg msg')
include c
/-- If the other evaluator is `J`, the shares sent and taken are the same in both games. -/
theorem Cars.held (hy : y ≠ 0) (ho : s.party (across y) = X.J) {N : ℕ} (hN : N ≤ n) (hE : N ≤ s.C.E + 2) :
    ∑ j ∈ Ico 1 N, (msg j y (across y)).1 = ∑ j ∈ Ico 1 N, (msg' j y (across y)).1 ∧
      ∑ j ∈ Ico 1 N, (msg j (across y) y).1 = ∑ j ∈ Ico 1 N, (msg' j (across y) y).1 :=
  ⟨sum_congr rfl fun j hj => have ⟨h1, h2⟩ := mem_Ico.1 hj; congrArg Prod.fst
      ((c j (by omega) _ _ (.inl rfl) (due_open h1 (by omega) hy)).2.2.held (holds_iff.2 (.inr ho))),
    sum_congr rfl fun j hj => have ⟨h1, h2⟩ := mem_Ico.1 hj; congrArg Prod.fst
      ((c j (by omega) _ _ (.inr rfl) (due_back h1 (by omega) hy)).2.2.held (holds_iff.2 (.inl ho)))⟩
/-- If both evaluators are honest, the dealt halves are the same in both games. -/
theorem Cars.dealt (h : s.S.E₁ ≠ X.J ∧ s.S.E₂ ≠ X.J) (hy : y = 2) {N : ℕ} (hN : N ≤ n) (hE : N ≤ s.C.E + 1) :
    ∑ j ∈ range N, (msg j 0 2).1 = ∑ j ∈ range N, (msg' j 0 2).1 := sum_congr rfl fun j hj => have := mem_range.1 hj
  ((c j (by omega) _ _ (.inr hy.symm) ((Sess.due_low (by omega)).2 (.inl ⟨rfl, rfl⟩))).2.2.dealer h.1 h.2 rfl).1
end Cars
/-- The messages of an honest dealer have records. -/
theorem Ready.dealer (R : X.Ready D z a b s mu y n slots d old old' w w' inbox inbox') (c : X.Cars a b.1 s w.views slots y n msg msg')
    (hD : s.S.D ≠ X.J) (hm : m < n) (due : s.Due m 0 y) :
    X.From X.one a s mu w.views m 0 y (msg m 0 y) ∧ X.From X.two b.1 s mu w.views m 0 y (msg' m 0 y) :=
  have k := c m hm _ _ (.inr rfl) due
  R.inv.carried R.blank R.started.length R.drewA.hist hm.le due (not_holds hD R.started.honest) k.1 k.2.1
theorem dealer_honest (v : s.Valid) (hy : y ≠ 0) (h : s.party y = X.J) : s.S.D ≠ X.J :=
  fun e => hy (v.party_inj (h.trans e.symm))

/-- The state after the messages of the last round are taken. -/
def taken (y : Place) (n : ℕ) (inbox : Place → Option (Payload P)) (w : Run P Memo) : Run P Memo :=
  { w with
    got := w.got + if y = 2 then (bodyOf (inbox 0)).1 else 0
    theirs := w.theirs + if 2 ≤ n then (bodyOf (inbox (across y))).1 else 0 }
theorem Ready.opener (R : X.Ready D z a b s mu y (m + 1) slots d old old' w w' inbox inbox') (hy : y ≠ 0) (hm : m ≤ s.C.E)
    {F F' : Pieces} {l r r' M Q} (k : Sealed s y (m + 1) inbox inbox' → X.SyncO M a b
      (opening F X.A s l y (m + 1) r (taken y (m + 1) inbox w)) (opening F' X.A s l y (m + 1) r' (taken y (m + 1) inbox' w')) Q) :
    X.SyncO M a b (Ops.opener F X.A s l r y (m + 1) inbox w) (Ops.opener F' X.A s l r' y (m + 1) inbox' w') Q := by
  have opt (c : Prop) [Decidable c] (x : Place) {f f'} (k : (c → ∃ c c', inbox x = some (.sealed c) ∧ inbox' x = some (.sealed c')) →
      X.SyncO M a b (f (if c then (bodyOf (inbox x)).1 else 0)) (f' (if c then (bodyOf (inbox' x)).1 else 0)) Q) :
      X.SyncO M a b ((if c then (·.1) <$> bodyFrom inbox x else Pure.pure 0) >>= f)
        ((if c then (·.1) <$> bodyFrom inbox' x else Pure.pure 0) >>= f') Q := by
    split_ifs at k ⊢ with h
    · rw [bind_map_left, bind_map_left]; exact R.body x fun u => k fun _ => u
    · rw [pure_bind, pure_bind]; exact k fun u => absurd u h
  rw [opener_eq, opener_eq]
  refine opt _ _ fun u => opt _ _ fun u' => k fun j x e due => ?_
  obtain rfl : m = j := by omega
  rcases (Sess.due_low hm).1 due with ⟨rfl, c⟩ | ⟨h, hx, rfl⟩
  · exact u c
  · rw [across_across hx] at u'; exact u' (by omega)
/-- The sums after an opening round. -/
theorem opened_sums {F : Pieces} {l r} {w : Run P Memo} {sh : Planes} (hy : y ≠ 0) (hm : m ≤ s.C.E)
    (S : Sums F X.A s l r y m w (extend s old (m + 1) y inbox out))
    (c : ∀ x, s.Due m x y → shape s m x y (extend s old (m + 1) y inbox out m x y) = extend s old (m + 1) y inbox out m x y)
    (e : sh = sharesAt s y (m + 1) (halfE F X.A s l y (taken y (m + 1) inbox w)) r
      ((taken y (m + 1) inbox w).mine + (taken y (m + 1) inbox w).theirs)) (g : (bodyOf (out (across y))).1 = sh) :
    Sums F X.A s l r y (m + 1) { taken y (m + 1) inbox w with mine := w.mine + sh } (extend s old (m + 1) y inbox out) := by
  simp only [extend_in] at c
  refine S.open hy hm (fun h => ?_) ?_ ?_ rfl rfl rfl rfl rfl e (by rw [extend_out, shape_shares hy _ (g.trans e), g])
  · subst h
    rw [if_pos rfl, extend_in]
    exact ⟨rfl, c 0 ((Sess.due_low hm).2 (.inl ⟨rfl, rfl⟩)) ▸ dealsAt_shape _⟩
  · simp only [extend_in, Nat.succ_le_succ_iff]
  · split_ifs with h
    · exact c _ (due_back (by omega) (by omega) hy) ▸ opensAt_shape (across_ne_zero y) (by omega) _
    · exact opensAt_zero
theorem Own.of_sums {G : Game P Memo τ} {σ : St P} {u : Run P Memo} (hy : y ≠ 0) (hn : n ≤ s.C.E + 1)
    (S : Sums G.F X.A s (label mu) (X.r G.F s (label mu)) y n u msg)
    (p : n = s.C.E + 1 → ∃ sh VP ms c, X.Viewed σ y (u.views n) (u.views 0) (pairKey s) sh VP ∧
      X.Proved σ (.seed (s.party (across y))) (pairKey s) (u.views 0) VP (openerSide₁ s (halfE G.F X.A s (label mu) y u))
        (openerSide₂ s y (X.r G.F s (label mu)) (u.mine + u.theirs) u.mine) ms c ∧
      msg n y (across y) = (sh, ms, 0) ∧ msg n y 0 = (0, 0, c, VP, 0)) : X.Own G σ s mu y n u msg :=
  ⟨S.got, fun _ => S.theirs, fun _ => S.mine, fun _ => S.shares, (absurd · hy), (absurd · hy), fun _ => p, (absurd · hy),
    fun _ _ => by omega, fun _ _ => by omega, fun _ _ => by omega, fun _ _ => by omega, fun _ _ => by omega, fun _ _ => by omega⟩

/-- If the other evaluator is `J`, the match of the streams gives the same shares in both games. -/
theorem Ready.shares (hX : X.Ok) (R : X.Ready D z a b s mu y n slots d old old' w w' inbox inbox') (hy : y ≠ 0) (h1 : 1 ≤ n)
    (hn : n ≤ s.C.E + 1) (ho : s.party (across y) = X.J) (c : X.Cars a b.1 s w.views slots y n msg msg') {u : Run P Unit}
    {u' : Run P Shown} (dA : X.Drew a s mu y n slots u) (dB : X.Drew b.1 s mu y n slots u') (v : u.views = w.views)
    (v' : u'.views = w.views) (g : y = 2 → u.got = ∑ j ∈ range n, (msg j 0 2).1) (g' : y = 2 → u'.got = ∑ j ∈ range n, (msg' j 0 2).1)
    {e : Planes} (he : e = ∑ j ∈ Ico 1 n, (msg j y (across y)).1 + ∑ j ∈ Ico 1 n, (msg j (across y) y).1) :
    sharesAt s y n (halfE X.one.F X.A s (label mu) y u) (X.r X.one.F s (label mu)) e =
      sharesAt s y n (halfE X.two.F X.A s (label mu) y u') (X.r X.two.F s (label mu)) e := by
  have h0 := across_ne_zero y
  have f (k : y = 2) (j) (hj : j < n) := R.dealer c (dealer_honest R.started.valid h0 ho) hj
    (k ▸ (Sess.due_low (by omega)).2 (.inl ⟨rfl, rfl⟩))
  have nA := dA.near_canon (G := X.one) hy hn g fun k j hj => v ▸ k ▸ (f k j hj).1
  have nB := dB.near_canon (G := X.two) hy hn g' fun k j hj => v' ▸ k ▸ (f k j hj).2
  have drawn : a.2.S (w.views n) ≠ none := by
    have := R.drewA.drawn R.started.honest
    rcases place_cases hy with rfl | rfl
    exacts [this.1 ho n (by omega), this.2 ho n (by omega)]
  have wired (x x' : Place) (k : x = y ∧ x' = across y ∨ x = across y ∧ x' = y) (j) (hj : j ∈ Ico 1 n) :
      Wired X.held a.T s w.views slots j x x' (msg j x x') := by
    obtain ⟨h1, h2⟩ := mem_Ico.1 hj
    rcases k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (c j h2 _ _ (.inl rfl) (due_open h1 (by omega) hy)).1.wired (holds_iff.2 (.inr ho))
    · exact (c j h2 _ _ (.inr rfl) (due_back h1 (by omega) hy)).1.wired (holds_iff.2 (.inl ho))
  have M := (R.inv.streams.same s _ _ slots n _ R.started.valid R.blank hn h0 ho R.drewA.hist drawn).2.2 msg
    (fun j hj => ⟨wired _ _ (by rcases place_cases hy with rfl | rfl <;> decide) j hj, wired _ _ (by rcases place_cases hy with rfl | rfl <;> decide) j hj⟩) n (mem_Icc.2 ⟨h1, le_rfl⟩)
  have he' : ∑ j ∈ Ico 1 n, ((msg j 1 2).1 + (msg j 2 1).1) = e := by
    rw [he, sum_add_distrib]
    rcases place_cases hy with rfl | rfl
    exacts [rfl, add_comm _ _]
  rw [across_across hy, he'] at M
  rw [v] at nA
  rw [v'] at nB
  exact ((sharesAt_congr nA (fun _ _ _ => rfl) .rfl).trans M).trans
    (sharesAt_congr nB.symm (fun k i _ => congrFun₂ (hX.r_eq h0 ho) k i) .rfl)

/-! ## The messages -/
theorem shape_opened {h r e} {ms : Levels P} (hy : y ≠ 0) (f : (shape s n y (across y) (sharesAt s y n h r e, ms, 0)).2.1 = ms) :
    shape s n y (across y) ((sharesAt s y n h r e, ms, 0) : Body P) = (sharesAt s y n h r e, ms, 0) :=
  Prod.ext (shape_shares hy _ rfl) (Prod.ext f (by simp [shape, funext_iff]))
theorem shape_view (hy : y ≠ 0) (c : Coins P) (VP : B64) : shape s (s.C.E + 1) y 0 ((0, 0, c, VP, 0) : Body P) = (0, 0, c, VP, 0) :=
  Prod.ext (shape_bits_to_dealer _ _ _ hy) (by simp [shape, funext_iff])
theorem due_opener (hy : y ≠ 0) (h1 : 1 ≤ n) (hn : n ≤ s.C.E) : s.Due n y x ↔ x = across y := by simp [Sess.due_low hn, hy, h1]

/-- **Replies 0 to `E + 1` of an evaluator.** -/
theorem openerSpec (hX : X.Ok) (h₂ : X.ProofSpecs) (h₃ : X.CarSpec) : X.OpenerSpec := by
  intro D z a b s mu y n slots d old old' w w' inbox inbox' R ⟨hy, hn⟩ fA fB
  have t := R.inv.twins
  have v := R.started.valid
  have hJ := R.started.honest
  unfold speak
  rw [if_neg hy, if_neg hy, if_pos (by omega), if_pos (by omega), R.blank]
  change X.SyncO _ a b (early _ _ s _ (X.r X.one.F s (label mu)) y n inbox w) (early _ _ s _ (X.r X.two.F s (label mu)) y n inbox' w') _
  unfold early
  rcases n with _ | m
  · rw [if_pos rfl, if_pos rfl]
    obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := R.first rfl
    have no (x) : ¬ s.Due 0 y x := by simp [Sess.due_low, hy]
    exact .pure t ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, nofun, fun x => by simp [no, Said.only], ⟨rfl, rfl, rfl, rfl⟩,
      .of_sums hy hn ⟨fun _ => by simp [e₁], by simp [e₃], by simp [e₂], by simp⟩ nofun,
      .of_sums hy hn ⟨fun _ => by simp [e₄], by simp [e₆], by simp [e₅], by simp⟩ nofun,
      ⟨R.views.symm, nofun, fun m hm x k => absurd (Nat.le_zero.1 hm ▸ k) (no x), fun _ _ => by omega⟩⟩
  rw [if_neg m.succ_ne_zero, if_neg m.succ_ne_zero, if_pos hn, if_pos hn]
  have hm : m ≤ s.C.E := by omega
  refine R.opener hy hm fun se => ?_
  unfold opening
  generalize e : sharesAt s y (m + 1) (halfE X.one.F X.A s (label mu) y (taken y (m + 1) inbox w)) _ _ = sh
  generalize e' : sharesAt s y (m + 1) (halfE X.two.F X.A s (label mu) y (taken y (m + 1) inbox' w')) _ _ = sh'
  have cars (out out') : X.Cars a b.1 s w.views slots y (m + 1) (extend s old (m + 1) y inbox out) (extend s old' (m + 1) y inbox' out') :=
    h₃ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ out out' R se
  have sums (out out') (g : (bodyOf (out (across y))).1 = sh) (g' : (bodyOf (out' (across y))).1 = sh') := And.intro
    (opened_sums hy hm (R.sums (out := out) (out' := out') hy).1 (fun x k => (cars out out' m m.lt_succ_self _ _ (.inr rfl) k).1.shaped)
      e.symm g)
    (opened_sums hy hm (R.sums (out := out) (out' := out') hy).2
      (fun x k => (cars out out' m m.lt_succ_self _ _ (.inr rfl) k).2.1.shaped) e'.symm g')
  obtain ⟨S, S'⟩ := sums (fun _ => some (.sealed (sh, 0))) (fun _ => some (.sealed (sh', 0))) rfl rfl
  have c := cars (fun _ => some (.sealed (sh, 0))) fun _ => some (.sealed (sh', 0))
  have dA : X.Drew a s mu y (m + 1) slots (taken y (m + 1) inbox w) := ⟨R.drewA.1, R.drewA.2, R.drewA.3⟩
  have dB : X.Drew b.1 s mu y (m + 1) slots (taken y (m + 1) inbox' w') := ⟨R.drewB.1, R.drewB.2, R.drewB.3⟩
  have got := S.got
  have got' := S'.got
  rw [min_eq_left hn] at got got'
  have held (ho : s.party (across y) = X.J) :
      w.mine = w'.mine ∧ (taken y (m + 1) inbox w).theirs = (taken y (m + 1) inbox' w').theirs ∧ sh = sh' := by
    obtain ⟨k, k'⟩ := c.held hy ho le_rfl (by omega)
    obtain ⟨⟨-, -, p, -⟩, -, -, p', -⟩ := R.sums (out := fun _ => some (.sealed (sh, 0))) (out' := fun _ => some (.sealed (sh', 0))) hy
    have q := S.theirs
    have q' := S'.theirs
    rw [min_eq_left (by omega), ← Ico_add_one_right_eq_Icc] at p p'
    rw [min_eq_left (by omega)] at q q'
    have e₁ : w.mine = w'.mine := by rw [p, p', k]
    have e₂ : (taken y (m + 1) inbox w).theirs = (taken y (m + 1) inbox' w').theirs := q.trans (k'.trans q'.symm)
    refine ⟨e₁, e₂, ?_⟩
    rw [← e, ← e', ← e₂, show (taken y (m + 1) inbox' w').mine = w.mine from e₁.symm]
    exact R.shares hX hy (by omega) hn ho c dA dB rfl R.views got got' (congrArg₂ (· + ·) p q)
  have spoke {a' b' out out'} (ch : a'.kept.chan = a.kept.chan ∧ b'.kept.chan = b.1.kept.chan)
      (due : ∀ x, if s.Due (m + 1) y x then ∃ c c', out x = some (.sealed c) ∧ out' x = some (.sealed c') else out x = none ∧ out' x = none)
      (g : (bodyOf (out (across y))).1 = sh) (g' : (bodyOf (out' (across y))).1 = sh') (p) (p')
      (al : ∀ x, s.Due (m + 1) y x → X.Alike s (m + 1) y x (shape s (m + 1) y x (bodyOf (out x))) (shape s (m + 1) y x (bodyOf (out' x)))) :
      X.Spoke a a' b.1 b' s mu y (m + 1) old old' w w' inbox inbox' (.only out, { taken y (m + 1) inbox w with mine := w.mine + sh })
        (.only out', { taken y (m + 1) inbox' w' with mine := w'.mine + sh' }) :=
    ⟨⟨rfl, rfl, rfl, ch.1⟩, ⟨rfl, rfl, rfl, ch.2⟩, se, due, ⟨rfl, rfl, rfl, rfl⟩, .of_sums hy hn (sums out out' g g').1 p,
      .of_sums hy hn (sums out out' g g').2 p', R.views.symm, fun j hj x k => (cars out out' j hj _ _ (.inr rfl) k).2.2,
      fun j hj x k => hj.lt_or_eq.elim (fun lt => (cars out out' j lt _ _ (.inl rfl) k).2.2) fun c => by
        subst c; simp only [Said.only, extend_out]; exact al x k, fun _ _ => by omega⟩
  dsimp only
  split_ifs with hE
  · refine .pure t (spoke ⟨rfl, rfl⟩ (fun x => ?_) (by simp [toOne]) (by simp [toOne]) (fun _ => by omega) (fun _ => by omega)
      fun x k => ?_)
    · simp only [due_opener hy (by omega) hE, toOne]
      split_ifs
      exacts [⟨_, _, rfl, rfl⟩, ⟨rfl, rfl⟩]
    · obtain rfl := (due_opener hy (by omega) hE).1 k
      simp only [toOne, if_true, bodyOf_sealed]
      refine ⟨by simp [shape], by simp [shape], by simp [shape], fun _ _ c => absurd c hy, fun _ _ _ => by omega, fun k => ?_⟩
      rw [(held ((holds_iff.1 k).resolve_left hJ)).2.2]
  obtain rfl : m = s.C.E := by omega
  have T₂ {Memo : Type} {F r} {u : Run P Memo} {sh} (e : sharesAt s y (s.C.E + 1) (halfE F X.A s (label mu) y u) r (u.mine + u.theirs) = sh) :
      openerSide₂ s y r (u.mine + u.theirs) (u.mine + sh) = openerSide₂ s y r (u.mine + sh + u.theirs) (u.mine + sh) := by
    rw [add_right_comm]; exact openerSide₂_congr v (fun _ _ _ => rfl) ((e ▸ opensAt_shares).seen le_rfl) _
  rw [T₂ e, T₂ e', show (taken y (s.C.E + 1) inbox' w').views (s.C.E + 1) = w.views (s.C.E + 1) from congrFun R.views _,
    show (taken y (s.C.E + 1) inbox' w').views 0 = w.views 0 from congrFun R.views _]
  refine .lift (Sync.bind ((h₂ a b t).proveE _ _ _ _ _ _ _ _ _ _ _ _ fA fB ?_ (fine_opener v ..) (fine_opener v ..) (S.holds v)
    (S'.holds v) (fun k => ?_) fun k => ?_) ?_)
  · rw [pairKey_held hy]; exact (ne_or_eq _ _).imp_right .inr
  · exact congrArg _ (hX.halfE_eq hy k dA dB R.views fun u =>
      (got u).trans ((c.dealt (both_honest hy hJ k) u le_rfl le_rfl).trans (got' u).symm))
  · have ho := ((pairKey_held hy).1 k).resolve_left hJ
    obtain ⟨e₁, e₂, rfl⟩ := held ho
    exact ⟨by rw [← e₂, show (taken y (s.C.E + 1) inbox' w').mine = (taken y (s.C.E + 1) inbox w).mine from e₁.symm,
      show X.r X.two.F s (label mu) = X.r X.one.F s (label mu) from (hX.r_eq (across_ne_zero y) ho).symm], rfl⟩
  rintro ⟨VP, ms, cs⟩ ⟨VP', ms', cs'⟩ a' b' went ⟨rfl, rfl, q, vA, vB, pA, pB, ch⟩
  have h0 : (0 : Place) ≠ across y := (across_ne_zero y).symm
  have fit {Memo : Type} {σ F r} {u : Run P Memo} {sh ms k₁ k₂ V₀ T₂}
      (e : sharesAt s y (s.C.E + 1) (halfE F X.A s (label mu) y u) r (u.mine + u.theirs) = sh)
      (p : X.Proved σ k₁ k₂ V₀ VP (openerSide₁ s (halfE F X.A s (label mu) y u)) T₂ ms cs) :
      shape s (s.C.E + 1) y (across y) ((sh, ms, 0) : Body P) = (sh, ms, 0) := by
    subst e
    refine shape_opened hy ?_
    rw [shape_levels, ← p.fit (x := y) (s.tables_sum fun _ _ => s.shape_opener₁ hy _)]
    have : across y = 2 ∨ y = 2 ∧ across y = 1 := by rcases place_cases hy with rfl | rfl <;> decide
    simp only [this, true_and]
    funext j i
    split_ifs <;> rfl
  let out (sh : Planes) (ms : Levels P) (x : Place) : Option (Payload P) :=
    if x = across y then some (.sealed (sh, ms, 0)) else if x = 0 then some (.sealed (0, 0, cs, VP, 0)) else none
  have o₁ (sh ms) : out sh ms (across y) = some (.sealed (sh, ms, 0)) := if_pos rfl
  have o₀ (sh ms) : out sh ms 0 = some (.sealed (0, 0, cs, VP, 0)) := (if_neg h0).trans (if_pos rfl)
  refine .pure went.twins (spoke (out := out sh ms) (out' := out sh' ms') ch (fun x => ?_) (by rw [o₁]; rfl) (by rw [o₁]; rfl)
    (fun _ => ⟨sh, VP, ms, cs, vA, pA, extend_out.trans ((congrArg (shape _ _ _ _ <| bodyOf ·) (o₁ ..)).trans (fit e pA)),
      extend_out.trans ((congrArg (shape _ _ _ _ <| bodyOf ·) (o₀ ..)).trans (shape_view hy ..))⟩)
    (fun _ => ⟨sh', VP, ms', cs, R.views ▸ vB, R.views ▸ pB,
      extend_out.trans ((congrArg (shape _ _ _ _ <| bodyOf ·) (o₁ ..)).trans (fit e' pB)),
      extend_out.trans ((congrArg (shape _ _ _ _ <| bodyOf ·) (o₀ ..)).trans (shape_view hy ..))⟩) fun x k => ?_)
  · simp only [Sess.due_one]
    split_ifs with k
    · by_cases hx : x = across y
      · exact hx ▸ ⟨_, _, o₁ .., o₁ ..⟩
      · obtain rfl : x = 0 := by clear * - hy k hx; revert x y; decide
        exact ⟨_, _, o₀ .., o₀ ..⟩
    · obtain rfl := not_not.1 k
      exact ⟨(if_neg (across_ne y).symm).trans (if_neg hy), (if_neg (across_ne y).symm).trans (if_neg hy)⟩
  · by_cases hx : x = across y
    · subst hx
      rw [o₁, o₁, bodyOf_sealed, bodyOf_sealed, fit e pA, fit e' pB]
      refine ⟨rfl, rfl, rfl, fun _ _ c => absurd c hy, fun _ _ _ => by omega, fun k => ?_⟩
      have ho := (holds_iff.1 k).resolve_left hJ
      rw [(held ho).2.2, show ms = ms' from q ((pairKey_held hy).2 (.inr ho))]
    · simp only [out, if_neg hx]
      exact .rfl
end Stateless.Steps.Ops.Fix
