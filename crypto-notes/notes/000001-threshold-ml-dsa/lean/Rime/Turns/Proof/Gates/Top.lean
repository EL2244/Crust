import Common.Hops.Main
import Rime.Turns.Proof.Gates.Base
/-! # Rime in turns: keys that were not sent hide the gates -/
open Common Common.Hop
noncomputable section
namespace Rime.Turns.Gates
open Classical Finset Function Shared.Games Common
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {T : ℕ} {α : Type}
abbrev Table (ρ : Row) (W : World ρ.n) (T : ℕ) := (z : Side ρ W T) → z.Ans
/-- The input with the true keys, at a table. -/
def trueAt (t : Table ρ W T) (x : Gate ρ W T) : Gate ρ W T := x.fill fun p => t (.key p x.i (t (.ap x.gid x.mu)))
theorem noDraw_true (x : Gate ρ W T) : NoDraw (true_ x) :=
  noDraw_bind (noDraw_call _) fun _ => noDraw_map _ (noDraw_each fun _ => by split_ifs; exacts [noDraw_call _, trivial])
theorem eval_true (t : Table ρ W T) (x : Gate ρ W T) : eval t (true_ x) = trueAt t x := by
  simp only [true_, eval_bind, eval_call, eval_map, eval_each, trueAt]
  exact x.fill_congr _ _ fun p hp => by rw [if_pos hp, eval_call]
/-- World true reads the table shade at each input whose honest keys are the true ones. -/
def trueRead : (y : Pt ρ W T) → Code ρ W T y.Ans
  | .gate x => true_ x >>= fun x' => if x.needs ≠ ∅ ∧ x' = x then call (Side.shade (x.fill 0)) else call (Side.gate x)
  | y => realAt y
def differ (s : Sent ρ) (x : Gate ρ W T) : Code ρ W T Bool := do
  let ap ← call (Side.ap x.gid x.mu); let x' ← true_ x; pure (decide ¬ (x' = x ↔ Right s x ap))
def hit (s : Sent ρ) : Pt ρ W T → Code ρ W T Bool | .ap .. => pure false | .gate x | .test x => differ s x
def host (ρ : Row) (W : World ρ.n) (T : ℕ) : Hide.Host (Msg.Reply (ρ := ρ) (W := W) (T := T)) (Pt.Ans (ρ := ρ) (W := W) (T := T)) (Side.Ans (ρ := ρ) (W := W) (T := T)) where
  σ := Sent ρ
  ν := Side.law
  start := pure fun _ => none
  send m s := idealHost (.send m) s
  read b s y := if b then trueRead y else idealAt s y
  hit := hit
theorem noDraw_differ (s : Sent ρ) (x : Gate ρ W T) : NoDraw (differ s x) :=
  noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_true x) fun _ => trivial
theorem eval_differ (t : Table ρ W T) (s : Sent ρ) (x : Gate ρ W T) :
    eval t (differ s x) = decide ¬ (trueAt t x = x ↔ Right s x (t (.ap x.gid x.mu))) := by
  simp only [differ, eval_bind, eval_call, eval_true, eval_pure]
theorem noDraw_trueRead (y : Pt ρ W T) : NoDraw (trueRead y) := by
  cases y with
  | ap => exact noDraw_call _
  | gate x => exact noDraw_bind (noDraw_true x) fun _ => by split_ifs <;> exact noDraw_call _
  | test x => exact noDraw_map _ (noDraw_true x)
theorem noDraw_idealAt (s : Sent ρ) (y : Pt ρ W T) : NoDraw (idealAt s y) := by
  cases y with
  | ap => exact noDraw_call _
  | gate x => exact noDraw_bind (noDraw_call _) fun _ => by split_ifs <;> exact noDraw_call _
  | test x => exact noDraw_map _ (noDraw_call _)
theorem host_ok : (host ρ W T).Ok := by
  refine ⟨fun b s y => ?_, fun s y => ?_, fun g s y e => ?_⟩
  · cases b; exacts [noDraw_idealAt s y, noDraw_trueRead y]
  · cases y; exacts [trivial, noDraw_differ _ _, noDraw_differ _ _]
  · change Sent ρ at s
    show fixed g (trueRead y) = fixed g (idealAt s y)
    rw [fixed_eval g (noDraw_trueRead y), fixed_eval g (noDraw_idealAt s y)]
    have same (x : Gate ρ W T) (e : fixed g (differ s x) = .pure false) : trueAt g x = x ↔ Right s x (g (.ap x.gid x.mu)) := by
      rw [fixed_eval g (noDraw_differ s x), eval_differ] at e
      simpa using congrArg (· false) e
    congr 1
    cases y with
    | ap => rfl
    | gate x =>
      simp only [trueRead, idealAt, eval_bind, eval_call, eval_true, same x e]; congr
    | test x => simp only [trueRead, realAt, idealAt, eval_map, eval_call, eval_true, same x e]; congr
theorem answer_false : (host ρ W T).answer false = idealHost := by funext c s; cases c <;> rfl

/-! ## The set is hidden -/
def isKey : Side ρ W T → Bool | .key .. => true | _ => false
/-- A key is sent exactly if its cell was read. -/
def Kept (s : Sent ρ × Tab (Side.Ans (ρ := ρ) (W := W) (T := T))) : Prop := ∀ p i ap, s.1 (p, i, ap) = s.2 (.key p i ap)
theorem kept_step (c : Call ρ W T) (s : Sent ρ) (t) (h : Kept (T := T) (W := W) (s, t)) :
    ∀ r ∈ (lazyT Side.law (idealHost c s) t).support, Kept (r.1.2, r.2) := by
  have quiet {β : Type} {p : Code ρ W T β} (hp : p.Calls isKey 0) {f : β → Reply c × Sent ρ} (hf : ∀ b, (f b).2 = s) :
      ∀ r ∈ (lazyT Side.law (f <$> p) t).support, Kept (r.1.2, r.2) := by
    intro r hr p' i ap
    rw [lazyT_map, PMF.mem_support_map_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    show (f y.1).2 _ = _
    rw [hf, cells_same hp y hy _ rfl]; exact h p' i ap
  have point (y : Pt ρ W T) : (idealAt s y).Calls isKey 0 := by
    cases y with
    | ap => exact ⟨le_rfl, fun _ => trivial⟩
    | gate x => exact ⟨le_rfl, fun _ => by show Prog.Calls _ (ite _ _ _) _; split_ifs <;> exact ⟨le_rfl, fun _ => trivial⟩⟩
    | test x => exact ⟨le_rfl, fun _ => trivial⟩
  rcases c with (_ | ⟨p, i, ap⟩ | x) | y | y
  · exact quiet (p := call (Side.ap _ _)) ⟨le_rfl, fun _ => trivial⟩ fun _ => rfl
  · intro r hr p' i' ap'
    obtain ⟨v, t₁, e, ext, hr'⟩ := path_ask hr
    have hs : r.2 = t₁ ∧ r.1.2 = update s (p, i, ap) (some v) := by
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr'; exact ⟨rfl, rfl⟩
    show r.1.2 (p', i', ap') = r.2 (.key p' i' ap')
    by_cases q : (p', i', ap') = (p, i, ap)
    · cases q; rw [hs.2, hs.1, update_self, e]
    · rw [hs.2, update_of_ne q]
      refine (h p' i' ap').trans ?_
      cases e₀ : t (.key p i ap) with
      | some v₀ =>
        have : r ∈ (lazyT Side.law (.ask (Side.key p i ap) fun k => .ret (k, update s (p, i, ap) (some k))) t).support := hr
        rw [lazyT_ask_some _ e₀, lazyT_ret, PMF.mem_support_pure_iff] at this; rw [this]
      | none =>
        have : r ∈ (lazyT Side.law (.ask (Side.key p i ap) fun k => .ret (k, update s (p, i, ap) (some k))) t).support := hr
        rw [lazyT_ask_none _ e₀, PMF.mem_support_bind_iff] at this
        obtain ⟨v', -, this⟩ := this
        rw [lazyT_ret, PMF.mem_support_pure_iff] at this; rw [this]
        exact (update_of_ne (fun u => q (by cases u; rfl)) _ _).symm
  · exact quiet (by split_ifs <;> exact ⟨le_rfl, fun _ => trivial⟩) fun _ => rfl
  · exact quiet (point y) fun _ => rfl
  · exact quiet (point y) fun _ => rfl
theorem key_mass (k : Key) : unif Key k = .ofReal (1 / 2 ^ 256) := by
  rw [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, one_div,
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
  refine congrArg _ ?_
  rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul, Nat.cast_pow, ENNReal.ofReal_ofNat]; rfl
theorem differ_read {s : Sent ρ} {t} (h : Kept (T := T) (W := W) (s, t)) (x : Gate ρ W T) {a : Dig} (e : t (.ap x.gid x.mu) = some a) :
    lazy Side.law (differ s x) t true ≤ .ofReal (1 / 2 ^ 256) := by
  by_cases u : ∃ p : ↥(x.S.1 \ x.Wk.1), p.1 ∈ x.needs ∧ s (p.1, x.i, a) = none
  · obtain ⟨p, hp, u⟩ := u
    have c : t (.key p.1 x.i a) = none := (h _ _ _).symm.trans u
    rw [← fill _ c, bind_true]
    refine (avg_le_avg (F' := fun v => if v = x.keys p then 1 else 0) fun v _ => ?_).trans (le_of_eq ?_)
    · split_ifs with q
      · exact PMF.coe_le_one _ _
      · refine (lazy_zero _ (noDraw_differ s x) fun g hg => ?_).le
        have ga : g (.ap x.gid x.mu) = a := hg _ _ (by rw [update_of_ne (by simp), e])
        have gk : g (.key p.1 x.i a) = v := hg _ _ (update_self ..)
        rw [eval_differ, ga, decide_eq_false_iff_not, not_not]
        refine iff_of_false (fun m => q ?_) fun m => ?_
        · have := (x.fill_eq _).1 m p hp; rw [ga, gk] at this; exact this
        · have := m p hp; rw [u] at this; cases this
    · unfold avg
      rw [tsum_eq_single (x.keys p) fun v q => by simp [q]]; simp only [if_true, mul_one]; exact key_mass _
  · push Not at u
    refine (lazy_zero _ (noDraw_differ s x) fun g hg => ?_).le.trans zero_le
    have ga : g (.ap x.gid x.mu) = a := hg _ _ e
    rw [eval_differ, ga, decide_eq_false_iff_not, not_not, trueAt, x.fill_eq, ga]
    refine forall_congr' fun p => forall_congr' fun hp => ?_
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (u p hp)
    rw [hv, hg _ v ((h _ _ _).symm.trans hv), Option.some.injEq]
theorem differ_le {s : Sent ρ} {t} (h : Kept (T := T) (W := W) (s, t)) (x : Gate ρ W T) :
    lazy Side.law (differ s x) t true ≤ .ofReal (1 / 2 ^ 256) := by
  cases e : t (.ap x.gid x.mu) with
  | some a => exact differ_read h x e
  | none =>
    rw [← fill _ e, bind_true]
    refine (avg_le_avg fun a _ => differ_read (fun p i ap => ?_) x (update_self ..)).trans (avg_const ..).le
    exact (h p i ap).trans (update_of_ne (by simp) _ _).symm
theorem hidden : Hide.Hidden (host ρ W T) (1 / 2 ^ 256) := fun P => by
  unfold Hide.names Hide.chance
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [answer_false]
  refine (lazy_run Side.law idealHost (fun o s => o.elim (pure false) (hit s)) P _ _).trans_le ?_
  refine val_le_falls (fun s => if Kept s then .ofReal (1 / 2 ^ 256) else ⊤) (fun o s => ?_) (fun c s => ?_) P _ |>.trans ?_
  · split_ifs with k
    · rcases o with _ | _ | x | x
      · simp [lazy_pure]
      · simp [hit, lazy_pure]
      · exact differ_le k x
      · exact differ_le k x
    · exact le_top
  · split_ifs with k
    · rw [avg_map]
      exact (avg_le_avg fun r hr => (if_pos (kept_step c s.1 s.2 k r hr)).le).trans (avg_const ..).le
    · exact le_top
  · exact (if_pos fun _ _ _ => rfl).le

/-! ## The real box is world true -/
abbrev Cells (ρ : Row) (W : World ρ.n) (T : ℕ) : Side ρ W T ⊕ Bool × Gate ρ W T → Type := Two Side.Ans fun _ => Seed
def place : Side ρ W T → Side ρ W T ⊕ Bool × Gate ρ W T
  | .gate x => .inr (false, x) | .shade x => .inr (true, x) | .ap gid mu => .inl (.ap gid mu) | .key p i ap => .inl (.key p i ap)
def back : (z : Side ρ W T) → Cells ρ W T (place z) → z.Ans | .gate _, v | .shade _, v | .ap .., v | .key .., v => v
variable (t : Table ρ W T)
/-- The cells at a table of labels and keys. -/
def cellAt : (z : Side ρ W T) → Prog (Bool × Gate ρ W T) (fun _ => Seed) z.Ans
  | .gate x => call (false, x) | .shade x => call (true, x) | .ap gid mu => pure (t (.ap gid mu)) | .key p i ap => pure (t (.key p i ap))
/-- The answers of the real box, on one table of gates. -/
def answers : (c : Call ρ W T) → Prog (Gate ρ W T) (fun _ => Seed) (Reply c)
  | .ask (.gate x) | .look (.gate x) => call x
  | .ask (.ap gid mu) | .look (.ap gid mu) | .send (.ap gid mu) => pure (t (.ap gid mu))
  | .ask (.test x) | .look (.test x) => pure (decide (trueAt t x = x))
  | .send (.give p i ap) => pure (t (.key p i ap))
  | .send (.shut x) => call (trueAt t x)
def moveTo (x : Gate ρ W T) : Bool × Gate ρ W T := if x.needs ≠ ∅ ∧ trueAt t x = x then (true, x.fill 0) else (false, x)
theorem trueAt_fill (x : Gate ρ W T) (k) : trueAt t (x.fill k) = trueAt t x := x.fill_fill _ _
theorem moveTo_inj : Injective (moveTo t) := fun x y h => by
  unfold moveTo at h
  split_ifs at h with a b b
  · rw [← a.2, ← b.2, ← trueAt_fill t x 0, ← trueAt_fill t y 0, (Prod.mk.inj h).2]
  · cases h
  · cases h
  · exact (Prod.mk.inj h).2
theorem via_true (x : Gate ρ W T) : (true_ x).via (cellAt t) = pure (trueAt t x) := by
  have e : (each ρ.n fun p => if p ∈ x.needs then call (Side.key p x.i (t (.ap x.gid x.mu))) else pure 0 : Code ρ W T _).via (cellAt t) =
      pure fun p => if p ∈ x.needs then t (.key p x.i (t (.ap x.gid x.mu))) else 0 := by
    rw [Common.via_each]
    refine Eq.trans (congrArg _ (funext fun p => ?_)) (Common.each_pure _)
    split_ifs <;> rfl
  unfold true_
  rw [Common.via_bind, Common.via_call, cellAt, pure_bind, Common.via_map, e, map_pure]
  exact congrArg pure (x.fill_congr _ _ fun p hp => if_pos hp)
/-- A host whose answers do not read its state answers as a route. -/
theorem serve_route {Q Z σ : Type} {R : Q → Type} {V : Z → Type} {h : (c : Q) → σ → Prog Z V (R c × σ)} {k : (c : Q) → Prog Z V (R c)}
    (e : ∀ c s, ∃ u : R c → σ, h c s = (fun r => (r, u r)) <$> k c) (p : Prog Q R α) (s : σ) : Prod.fst <$> p.serve h s = p.via k := by
  induction p generalizing s with
  | ret a => rfl
  | draw q f ih => exact congrArg _ (funext fun b => ih b s)
  | ask c f ih =>
    obtain ⟨u, e⟩ := e c s
    show Prod.fst <$> (h c s >>= fun r => (f r.1).serve h r.2) = k c >>= fun r => (f r).via k
    rw [e]; simp only [_root_.map_bind, _root_.bind_map_left]
    exact congrArg _ (funext fun r => ih r _)
theorem real_via (c : Call ρ W T) (s : Unit) :
    (realHost c s).via (cellAt t) = (fun r => (r, ())) <$> (answers t c).via fun x => call (false, x) := by
  rcases c with (_ | _ | x) | (_ | _ | x) | (_ | _ | x) <;> try rfl
  all_goals simp only [realHost, realAt, Common.via_map, Common.via_bind, via_true, pure_bind, map_pure]; rfl
theorem true_via (c : Call ρ W T) (s : Sent ρ) : ∃ u : Reply c → Sent ρ,
    ((host ρ W T).answer true c s).via (cellAt t) = (fun r => (r, u r)) <$> (answers t c).via fun x => call (moveTo t x) := by
  have gate (x : Gate ρ W T) : (trueRead (.gate x)).via (cellAt t) = call (moveTo t x) := by
    simp only [trueRead, Common.via_bind, via_true, pure_bind, moveTo]; split_ifs <;> rfl
  have test (x : Gate ρ W T) : (trueRead (.test x)).via (cellAt t) = pure (decide (trueAt t x = x)) := by
    simp only [trueRead, realAt, Common.via_map, via_true, map_pure]
  rcases c with (_ | ⟨p, i, ap⟩ | x) | (_ | x | x) | (_ | x | x)
  · exact ⟨fun _ => s, rfl⟩
  · exact ⟨fun k => update s (p, i, ap) (some k), rfl⟩
  · refine ⟨fun _ => s, ?_⟩
    show ((·, s) <$> if x.needs = ∅ then call (Side.gate x) else call (Side.shade (x.fill 0)) : Code ρ W T _).via (cellAt t) =
      (·, s) <$> call (moveTo t (trueAt t x))
    have n : (trueAt t x).needs = x.needs := rfl
    have i : trueAt t (trueAt t x) = trueAt t x := trueAt_fill t x _
    unfold moveTo; rw [n, i]
    split_ifs with a b b
    · exact (b.1 a).elim
    · rw [show trueAt t x = x from x.fill_none _ a]; rfl
    · rw [show (trueAt t x).fill 0 = x.fill 0 from x.fill_fill _ _]; rfl
    · exact (b ⟨a, rfl⟩).elim
  · exact ⟨fun _ => s, rfl⟩
  · exact ⟨fun _ => s, (Common.via_map ..).trans (congrArg _ (gate x))⟩
  · exact ⟨fun _ => s, (Common.via_map ..).trans (congrArg _ (test x))⟩
  · exact ⟨fun _ => s, rfl⟩
  · exact ⟨fun _ => s, (Common.via_map ..).trans (congrArg _ (gate x))⟩
  · exact ⟨fun _ => s, (Common.via_map ..).trans (congrArg _ (test x))⟩
theorem box_chance {σ : Type} (h : (c : Call ρ W T) → σ → Code ρ W T (Reply c × σ)) (s : σ) (B : Caller (Reply (ρ := ρ) (W := W) (T := T))) :
    (box Side.law s h fun _ => True).chance B = (lazy Side.law (Prod.fst <$> (B ()).serve h s) (fun _ => none) true).toReal := by
  rw [Hop.box, chance_on, play, pure_bind]
  simp only [decide_true, Bool.and_true]; rfl
theorem real_le (B : Caller (Reply (ρ := ρ) (W := W) (T := T))) :
    real.chance B ≤ Hide.chance (host ρ W T) true (B ()) fun a _ => pure a := by
  rw [real, box_chance]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  let h : (c : Call ρ W T) → Sent ρ → Code ρ W T (Reply c × Sent ρ) := (host ρ W T).answer true
  change _ ≤ lazy Side.law (Prod.fst <$> (B ()).serve h fun _ => none) (fun _ => none) true
  have route (p : Code ρ W T Bool) := Hop.tables.1 _ _ _ _ _ Side.law (laws Side.law fun _ : Bool × Gate ρ W T => unif Seed) place back p
    (fun a b h => by cases a <;> cases b <;> simp_all [place]) fun z => by cases z <;> exact PMF.map_id _
  rw [← route, ← route]
  refine split_le _ _ fun t => le_of_eq ?_
  have e : (fun z => (back z <$> call (place z) : Prog _ (Cells ρ W T) _).via (fixL t)) = cellAt t := by funext z; cases z <;> rfl
  rw [Common.via_via, Common.via_via, e, Common.via_map, Common.via_map, Common.via_serve, Common.via_serve,
    serve_route (fun c s => ⟨_, real_via t c s⟩), serve_route (h := fun c s => (h c s).via (cellAt t)) (true_via t), ← Common.via_via, ← Common.via_via]
  have one (f : Gate ρ W T → Bool × Gate ρ W T) (hf : Injective f) := Hop.tables.1 _ _ _ (fun _ => Seed) (fun _ => Seed)
    (fun _ => unif Seed) (fun _ => unif Seed) f (fun _ v => v) ((B ()).via (answers t)) hf fun _ => PMF.map_id _
  exact congrArg (· true) ((one _ fun _ _ h => (Prod.mk.inj h).2).trans (one _ (moveTo_inj t)).symm)
theorem hides : Hides := fun ρ W T B v n b l => by
  have near := Hop.hides _ _ _ _ B v n (1 / 2 ^ 256) (by positivity)
    (by refine cast (congrArg (Gains.Bounds _ · _) ?_) b; funext x; cases x <;> rfl)
    (by refine cast (congrArg (Law.Calls · _ _) ?_) l; funext x; cases x <;> rfl) _ _ (host ρ W T) (fun a _ => pure a) host_ok hidden
  have e : Hide.chance (host ρ W T) false (B ()) (fun a _ => pure a) = ideal.chance B := by
    rw [ideal, box_chance, Hide.chance, answer_false]; rfl
  rw [e] at near
  exact (Real.sqrt_le_sqrt (real_le B)).trans near
end Rime.Turns.Gates
