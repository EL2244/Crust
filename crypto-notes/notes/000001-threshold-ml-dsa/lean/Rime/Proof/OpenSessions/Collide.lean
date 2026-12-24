import Common.Hops.Proof.LawVal
import Rime.Proof.Functions
import Rime.Proof.OpenSessions.OnceRel
import Rime.Proof.OpenSessions.ShapeCount
import Rime.Proof.OpenSessions.TriesCost
open Common.Hop
noncomputable section
set_option exponentiation.threshold 600
namespace Rime.Sess.Clash
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open
open scoped ENNReal
variable {ℓ : Line} {W : World ℓ.n} {I Q Z α β σ : Type} {R : Q → Type} {V : Z → Type}

theorem lazy_leaves (ν : (z : Z) → PMF (V z)) {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) (T) : ∀ a ∈ (lazy ν p T).support, P a := by
  induction p generalizing T with
  | ret a => intro b hb; obtain rfl := (PMF.mem_support_pure_iff ..).1 hb; exact h
  | draw q k ih => intro b hb; obtain ⟨c, -, hc⟩ := (PMF.mem_support_bind_iff ..).1 hb; exact ih c (h c) T b hc
  | ask z k ih =>
    intro b hb; simp only [lazy] at hb; split at hb
    · exact ih _ (h _) T b hb
    · obtain ⟨c, -, hc⟩ := (PMF.mem_support_bind_iff ..).1 hb; exact ih c (h c) _ b hc
theorem serve_leaves {Inv : σ → Prop} {h : (x : Q) → σ → Prog Z V (R x × σ)}
    (keep : ∀ x s, Inv s → Leaves (fun r => Inv r.2) (h x s)) (p : Prog Q R α) {s : σ} (hs : Inv s) :
    Leaves (fun r => Inv r.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hs
  | draw q k ih => exact fun b => ih b hs
  | ask x k ih => exact leaves_bind (p := h x s) (keep x s hs) fun r hr => ih r.1 hr
theorem serve_map_leaves {h : (x : Q) → σ → Prog Z V (R x × σ)} {p : Prog Q R α} {f : α → β} {s : σ} {P : α × σ → Prop}
    {P' : β × σ → Prop} (a : Leaves P (p.serve h s)) (b : ∀ r, P r → P' (f r.1, r.2)) : Leaves P' ((f <$> p).serve h s) :=
  (Law.serve_bind p _ s) ▸ leaves_bind a b
theorem three (ν : (z : Z) → PMF (V z)) (f : Prog Z V (I × σ)) (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V β)
    (E E₁ E₂ : β → Bool) (Inv : σ → Prop) (hf : Leaves (Inv ·.2) f) (hh : ∀ x s, Inv s → Leaves (Inv ·.2) (h x s))
    (hl : ∀ a s, Inv s → Leaves (fun b => E b → E₁ b ∨ E₂ b) (l a s)) (A : I → Prog Q R α) :
    (Game.on ν f h fun a s => E <$> l a s).chance A ≤
      (Game.on ν f h fun a s => E₁ <$> l a s).chance A + (Game.on ν f h fun a s => E₂ <$> l a s).chance A := by
  let q := lazy ν (play f h l A) fun _ => none
  have e (E : β → Bool) : (Game.on ν f h fun a s => E <$> l a s).chance A = (avg q fun b => indB (E b)).toReal := by
    rw [chance_on, ← map_true, ← lazy_map, ← play_map]
  have fin (E : β → Bool) : (avg q fun b => indB (E b)) ≠ ⊤ := map_true q E ▸ PMF.apply_ne_top _ _
  have all := lazy_leaves ν (p := play f h l A) (leaves_bind hf fun y hy => leaves_bind (serve_leaves hh (A y.1) hy)
    fun r hr => hl r.1 r.2 hr) fun _ => none
  rw [e, e, e, ← ENNReal.toReal_add (fin _) (fin _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin _, fin _⟩)
    ((avg_le_avg (F' := fun b => indB (E₁ b) + indB (E₂ b)) fun b hb => ?_).trans (le_of_eq ?_))
  · have := all b hb; revert this; cases E b <;> cases E₁ b <;> cases E₂ b <;> simp [indB]
  · simp only [avg, mul_add, ENNReal.tsum_add]

abbrev Ora (ℓ : Line) (W : World ℓ.n) := Dealt.Ora (Sig ℓ W)
abbrev Ans (ℓ : Line) (W : World ℓ.n) : Ora ℓ W → Type := Dealt.Ora.Ans
def watch : Ora ℓ W → Bool | .s (.nonce ..) | .s (.floor ..) | .own .. | .pair .. => false | _ => true
def marks : (z : Ora ℓ W) → Ans ℓ W z → Option Dig | .s x, v => mark x v | .f _, o => some (B.take 64 o) | _, _ => none
def point : Pt ℓ W ⊕ Bytes → Ora ℓ W | .inl x => .s x | .inr y => .f y
theorem point_inj : Injective (point (ℓ := ℓ) (W := W)) := by rintro (a | a) (b | b) h <;> cases h <;> rfl
theorem mass_map [Fintype α] [Nonempty α] (f : α → Dig) (h : (unif α).map f = unif Dig) (o : Option Dig) :
    (unif α).toOuterMeasure {y | some (f y) = o} ≤ .ofReal (1 / 2 ^ 512) := by
  have c : (Fintype.card Dig : ℝ≥0∞)⁻¹ = .ofReal (1 / 2 ^ 512) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
      show (256 : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul, one_div, ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  rcases o with _ | d
  · simp
  · rw [← c, ← PMF.uniformOfFintype_apply d, show PMF.uniformOfFintype Dig = unif Dig from rfl, ← h, ← PMF.toOuterMeasure_apply_singleton,
      PMF.toOuterMeasure_map_apply]
    exact le_of_eq (congrArg _ (Set.ext fun y => by simp))
theorem map_fst [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] : (unif (α × β)).map Prod.fst = unif α := by
  ext a
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, sum_eq_single a (fun b _ h => by simp [Ne.symm h]) (by simp)]
  simp only [if_true, PMF.uniformOfFintype_apply, sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
  rw [ENNReal.mul_inv (.inr (by simp)) (.inl (by simp)), mul_left_comm, ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]
theorem map_take : (unif Out).map (B.take 64) = unif Dig := by
  refine (congrArg (PMF.map (B.take 64)) (unif_map_equiv (Fin.appendEquiv (α := Fin 256) 64 192)).symm).trans
    ((PMF.map_comp ..).trans ((congrArg (PMF.map · _) (funext fun x => funext fun i => ?_)).trans (map_fst (β := B 192))))
  have h : 0 + i.val < 256 := by have := i.2; omega
  simp only [comp, B.take, B.slice, h, dif_pos]
  rw [show (⟨0 + i.val, h⟩ : Fin 256) = Fin.castAdd 192 i from Fin.ext (Nat.zero_add _)]; exact Fin.append_left x.1 x.2 i
variable (C' : PieceSet (setting ℓ W)) (c : Win)
theorem spread (E) : Spread (logged C' c E) watch marks (1 / 2 ^ 512) := fun z z' y' h _ _ => by
  rcases z with x | y | _ | _
  · cases x <;> first | exact mass_map id (PMF.map_id _) _ | exact mass_map Prod.fst map_fst _ | cases h
  · exact mass_map (B.take 64) map_take _
  · cases h
  · cases h

def Sub (K : Kept ℓ W) (L : Seen (Ans ℓ W)) : Prop := ∀ e ∈ K.log, ∃ a ∈ L, a.1 = point e.1 ∧ marks a.1 a.2 = some e.2
theorem Sub.apart {K : Kept ℓ W} {L} (h : Sub K L) (ap : Apart marks L) : K.Clear := fun a ha b hb e => by
  obtain ⟨x, hx, x1, x2⟩ := h a ha; obtain ⟨y, hy, y1, y2⟩ := h b hb
  exact point_inj (x1.symm.trans ((ap x hx y hy (x2.trans (e ▸ y2.symm))).trans y1))
theorem grows (K : Kept ℓ W) (p : Prog (Ora ℓ W) (Ans ℓ W) α) {L} (h : Sub K L) : Leaves (Sub K ·.2) (p.serve (logger watch) L) :=
  serve_leaves (Inv := Sub K) (fun z L h y e he => let ⟨a, ha, k⟩ := h e he; ⟨a, by split <;> simp [ha], k⟩) p h
def Logs (p : M ℓ W (Ans ℓ W) α) : Prop := ∀ K L, Sub K L → Leaves (fun r => Sub r.1.2 r.2) ((p K).serve (logger watch) L)
theorem Logs.bind {p : M ℓ W (Ans ℓ W) α} {f : α → M ℓ W (Ans ℓ W) β} (h : Logs p) (h' : ∀ a, Logs (f a)) : Logs (p >>= f) :=
  fun K L s => (Law.serve_bind (p K) _ L) ▸ leaves_bind (h K L s) fun r hr => h' r.1.1 r.1.2 r.2 hr
theorem Logs.still (p : Kept ℓ W → Prog (Ora ℓ W) (Ans ℓ W) α) (f : Kept ℓ W → α → β × Kept ℓ W) (e : ∀ K a, (f K a).2.log = K.log) :
    Logs fun K => f K <$> p K := fun K L s =>
  (Law.serve_bind (p K) _ L) ▸ leaves_bind (grows K _ s) fun r hr x hx => hr x (e K r.1 ▸ hx)
theorem Logs.noted (y : Pt ℓ W ⊕ Bytes) (f : Kept ℓ W → Ans ℓ W (point y) → β × Kept ℓ W)
    (e : ∀ K a, ∀ x ∈ (f K a).2.log, x ∈ K.log ∨ x.1 = y ∧ watch (point y) ∧ marks _ a = some x.2) :
    Logs fun K => f K <$> call (point y) := fun K L s a x hx => (e K a x hx).elim
  (fun h => let ⟨b, hb, k⟩ := s x h; ⟨b, by show b ∈ ite _ _ _; split <;> simp [hb], k⟩)
  fun h => ⟨⟨point y, a⟩, by show _ ∈ ite _ _ _; simp [h.2.1], congrArg point h.1.symm, h.2.2⟩
theorem logs_up (p : Prog (Ora ℓ W) (Ans ℓ W) α) : Logs (up p) := Logs.still (fun _ => p) (fun K a => (a, K)) fun _ _ => rfl
theorem logs_look (x : Pt ℓ W) : Logs (look real x) := Logs.noted (.inl x) _ fun K a y hy => by
  cases x <;> first | exact .inl hy | exact (List.mem_cons.1 hy).elim (fun e => .inr ⟨e ▸ rfl, rfl, e ▸ rfl⟩) .inl
theorem closed : Closed (real (ℓ := ℓ) (W := W)) real fun p _ => Logs p where
  pure _ _ _ s := s
  bind := Logs.bind
  look := logs_look
  ask x := Logs.still (fun _ => call (Dealt.Ora.s (T := Sig ℓ W) x)) (fun K a => (a, K)) fun _ _ => rfl
  mu k msg K L s t := Logs.noted (.inr (take 64 t ++ msg)) (fun K o => (B.take 64 o, K.note (.inr (take 64 t ++ msg)) (B.take 64 o)))
    (fun _ _ _ hy => (List.mem_cons.1 hy).elim (fun e => .inr ⟨e ▸ rfl, rfl, e ▸ rfl⟩) .inl) K _ (grows K (call (Dealt.Ora.f k.encode)) s t)
  number _ _ _ s := s
  close st x n := by
    cases st <;> [refine Logs.noted (.inl (.ns _ _ _ x)) _ ?_; refine Logs.noted (.inl (.cs _ _ _ x)) _ ?_;
      refine Logs.noted (.inl (.cm _ _ _ x)) _ ?_] <;>
      exact fun K a y hy => (List.mem_cons.1 hy).elim (fun e => by subst e; exact .inr ⟨rfl, rfl, rfl⟩) .inl
  «show» _ _ _ _ _ s := s
  renew _ _ _ _ _ _ s := s
  results _ _ _ _ _ _ := logs_up _
  eager _ _ _ _ _ _ := logs_up _
theorem logs_seeds (gid i) : Logs ((real (ℓ := ℓ) (W := W)).seeds gid i) := by
  dsimp only [real]
  refine Logs.bind (logs_up _) fun f => ?_
  refine Logs.bind ?_ fun _ => logs_up _
  exact Logs.noted (.inl (.offer gid i f)) _ fun K a y hy =>
    (List.mem_cons.1 hy).elim (fun e => by subst e; exact .inr ⟨rfl, rfl, rfl⟩) .inl
theorem logs_answer (x) (s : State ℓ W) {L} (h : Sub s.kept L) :
    Leaves (fun r => Sub r.1.2.kept r.2) ((answer real C' x s).serve (logger watch) L) := by
  have keep {γ : Type} {p : Prog (Ora ℓ W) (Ans ℓ W) (γ × State ℓ W)} (e : Leaves (·.2.kept.log = s.kept.log) p) :
      Leaves (fun r => Sub r.1.2.kept r.2) (p.serve (logger watch) L) := by
    have all : ∀ L, Leaves (·.1.2.kept.log = s.kept.log) (p.serve (logger watch) L) := by
      induction p with
      | ret a => exact fun _ => e
      | draw q k ih => exact fun L b => ih b (e b) L
      | ask z k ih => exact fun L y => ih y (e y) _
    exact leaves_mono (leaves_and (all L) (grows s.kept p h)) fun r k x hx => k.2 x (k.1 ▸ hx)
  cases x with
  | s x => exact keep (leaves_map _ fun _ => rfl)
  | f y => exact keep (leaves_map _ fun _ => rfl)
  | tries => refine keep ?_; simp only [answer]; split <;> [exact leaves_map _ fun _ => rfl; rfl]
  | deal img => refine keep ?_; simp only [answer]; split <;> [exact leaves_map _ fun _ => rfl; rfl]
  | load i E k =>
    refine keep ?_; simp only [answer]; split <;> [skip; rfl]
    split_ifs <;> first
      | rfl
      | (refine leaves_bind (leaves_true _) fun _ _ => ?_
         show (State.kept (Prod.snd (ite _ _ _))).log = _; split <;> rfl)
  | name gid vs => refine keep ?_; show (State.kept _).log = _; simp only; split <;> [skip; rfl]; split <;> rfl
  | request i l free x =>
    simp only [answer]; split <;> [skip; exact h]
    rename_i g E _ _
    have := closed.step C' g ⟨i, s.ks i, E⟩ { room (G := setting ℓ W) (s.log.map (g.gid, ·)) g.gid with
      offer := free && (room (G := setting ℓ W) (s.log.map (g.gid, ·)) g.gid).offer } x (s.links (i, l))
      (logs_seeds _ _)
      (fun _ => logs_up _) (fun _ _ => logs_up _) (fun _ _ _ s => s) s.kept L h
    exact serve_map_leaves this fun _ hr => hr

theorem profile (E) : (logged C' c E).Profile isOra (fun _ => false) fun _ => 1 := fun x s h => by
  cases x <;> simp only [Dealt.Call.isOra, Bool.false_eq_true] at h
  · exact ⟨call (Sum.inr (Dealt.Ora.s _)), rfl, fun _ => weigh_side _ le_rfl⟩
  · exact ⟨call (Sum.inr (Dealt.Ora.f _)), rfl, fun _ => weigh_side _ le_rfl⟩
theorem priced : (real (ℓ := ℓ) (W := W)).Priced watch 1 1 1 0 0 0 where
  h _ _ := calls_one _
  f _ := calls_one _
  seeds _ _ := Cost.bind (n := 0) (Cost.up (calls_sample _)) fun _ => Cost.bind (n' := 0) (fun _ => Law.calls_map.2 (calls_one _))
    fun _ => Cost.up (Law.calls_map.2 (calls_call _ le_rfl))
  coins _ _ := calls_add (n := 1) (m := 3) (calls_one _) fun _ => calls_add (n := 1) (m := 2) (calls_one _) fun _ =>
    calls_add (n := 1) (m := 1) (calls_one _) fun _ => calls_add (n := 1) (m := 0) (calls_one _) fun _ => calls_pure _
  close st _ _ _ := by cases st <;> exact Law.calls_map.2 (calls_one _)
  «show» _ _ _ _ := trivial
  sign _ _ _ _ := trivial
  tries := calls_sample _
  deal _ _ _ := trivial
  check _ _ _ := trivial
  renew _ _ _ _ _ := trivial
  results _ _ _ _ _ _ := Law.calls_mono (calls_resultsOf (fun _ => calls_one _) ..) (le_max_right _ _)
theorem calls_lower {w : Z → Bool} {p : Prog Z V α} {n : ℕ} (h : Law.Calls w p n) : Law.Calls (onSide w) (lower p) n :=
  Law.calls_mono (calls_via (k := 1) h fun _ => calls_call _ (Nat.one_mul _).ge) (Nat.one_mul _).le
theorem steps (E) : (logged C' c E).Steps isOra (onSide watch) (fun _ => True) (work ℓ) where
  first _ := spends_of (calls_lower (calls_le (n := 0) (m := 0) (calls_sample _) (fun _ => calls_le (n := 0) (m := 0) (calls_sample _)
    (fun _ => Law.calls_map.2 (calls_sample _)) le_rfl) (Nat.zero_le _))) (leaves_true _)
  host x s hx _ := spends_of (calls_lower (priced.answer C' x hx s (by unfold work; omega) (by unfold work; omega)
    (by unfold work; omega) (by simp))) (leaves_true _)
  last o s _ := calls_lower (by
    unfold ending; cases s.group
    · trivial
    · exact calls_le (n := 7 * 1 + (7 * 1 + 0)) (calls_add (pointOf_calls (fun _ => calls_one _) ..) fun _ =>
        calls_add (pointOf_calls (fun _ => calls_one _) ..) fun _ => trivial)
        (fun _ => calls_add (m := 0) (priced.mu _ _ _) fun _ => trivial) (by unfold work; omega))

def closing (o : Dealt.Output) (s : State ℓ W) : Prog (Ora ℓ W) (Ans ℓ W) (Bool × State ℓ W) :=
  s.group.elim (pure (false, s)) fun g => do
    let ok ← verdict (Sig ℓ W) c real.f g.pk s.log o.1 o.2.1 o.2.2.1 o.2.2.2
    let r ← muOf real.f g.pk (format o.1 o.2.1) s.kept
    pure (ok && !s.lost, { s with kept := r.2 })
theorem ending_closing (E o) (s : State ℓ W) : ending real c E o s = (fun r => decide (E r.1 r.2)) <$> closing c o s := by
  unfold ending closing; cases s.group
  · rfl
  · simp only [Option.elim, map_eq_pure_bind, LawfulMonad.bind_assoc, pure_bind]
theorem logs_closing (o) (s : State ℓ W) {L} (h : Sub s.kept L) :
    Leaves (fun r => Sub r.1.2.kept r.2) ((closing c o s).serve (logger watch) L) := by
  unfold closing; cases s.group
  · exact h
  · exact (Law.serve_bind _ _ L) ▸ leaves_bind (grows s.kept _ h) fun r hr =>
      (Law.serve_bind _ _ r.2) ▸ leaves_bind (closed.mu _ _ s.kept r.2 hr) fun _ k => k
theorem logged_eq (E : Event ℓ W) (fin : Bool → Seen (Ans ℓ W) → Prop) : (logged C' c E).logged isOra watch (fun b _ l => fin b l) =
    Game.on Dealt.Ora.law ((fun r => (r.1.1, r.1.2, r.2)) <$> (first : Prog (Ora ℓ W) (Ans ℓ W) _).serve (logger watch) [])
      (fun x s => if isOra x then (fun r => (r.1, r.2, s.2)) <$> answer real C' x s.1
        else (fun r => (r.1.1, r.1.2, r.2)) <$> (answer real C' x s.1).serve (logger watch) s.2)
      fun o s => (fun r => decide (fin (decide (E r.1.1 r.1.2)) r.2)) <$> (closing c o s.1).serve (logger watch) s.2 := by
  simp only [Game.logged, logged, gameBy, Game.on, raise_lower, ending_closing]
  congr 1; funext o s; congr 1
  exact (congrArg _ (Law.serve_bind _ _ _)).trans ((Law.bind_assoc ..).trans rfl)
end Rime.Sess.Clash
namespace Rime.Sess
open Classical Shared.Games Shared.GamesRime Common Rime.Sess.Clash
theorem clashes (T : Tools) : Clashes := by
  intro ℓ W C' c B _ _ v N hv hN
  have k (E) := T.collides _ _ _ _ (logged C' c E) isOra watch B
  refine le_trans ?_ (add_le_add le_rfl ((((k fun ok _ => ok).2 v 1 _ (profile C' c _) hv).1 _ marks _ (by positivity)
    (Clash.spread C' c _)).1 ((T.owns _ _ _ _ _ _ _ _ _ _ _ B N hN).1 _ _ (steps C' c _))))
  rw [← (k _).1, ← (k clear).1, logged_eq C' c _ fun b _ => b, logged_eq C' c _ fun b _ => b]
  refine le_trans ?_ (add_le_add le_rfl (congrArg (Game.chance · B) (logged_eq C' c _ fun _ l => ¬ Apart marks l)).ge)
  refine three _ _ _ _ _ _ _ (fun s => Clash.Sub s.1.kept s.2) ?_ (fun x s h => ?_) (fun o s h => ?_) B
  · exact fun _ _ _ _ h => nomatch h
  · split
    · rename_i hx; cases x <;> first | exact leaves_fmap (leaves_map _ fun _ => h) | cases hx
    · exact leaves_fmap (logs_answer C' x s.1 h)
  · refine leaves_mono (logs_closing c o s.1 h) fun r hr ok => ?_
    by_cases ap : Apart marks r.2
    · exact .inl (by simp only [decide_eq_true_eq] at ok ⊢; exact ⟨ok, hr.apart ap⟩)
    · exact .inr (by simpa using ap)
end Rime.Sess
