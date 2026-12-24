import Frm.SumBad
namespace Frm.Late.Twice
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Sum Arith Unif
variable {Pt K A' C' τ : Type}

/-- A one-time key with two halves. -/
abbrev Key (K : Type) := Bool → K
def half (a b : K) : Key K := fun m => if m then b else a
def ans (s : Key K × Bool) (g : Nat) : Option (Option (Key K) × Key K) × (Key K × Bool) :=
  if g = 0 then (if s.2 then none else some (some s.1, s.1), (s.1, true)) else (some (none, s.1), s)
def srcH (Pt K : Type) : Step (Key K × Bool) (Pt × Nat) (Option (Option (Key K) × Key K)) := fun s q => .pure (ans s q.2)
/-- Record 1 holds a uniform key. Record 0 has the key as public data, and only its first read succeeds. -/
noncomputable abbrev src (Pt K : Type) [FinT K] : Src Pt (Option (Key K)) (Key K) Empty Empty where
  σ := Key K × Bool
  init := (unifT K).bind fun a => (unifT K).map fun b => (half a b, false)
  hon := srcH Pt K
  adv _ q := q.elim
/-- One one-time slot with the holders H. The input m opens the half m of the key. -/
def prg (H : List Pt) (z : K) : Prg Pt (Option (Key K)) Bool Unit (Key K) K Empty Empty where
  once := true
  G _ := [1]
  W _ _ := some H
  next _ _ m vs := .ret (match vs with | [] => some fun v => v 1 m | _ => none)
  o0 := z
/-- Ask party i for the public data of record 0 and compare them with the guess. -/
noncomputable def check (i : Pt) (g : Key K) : Prog (SH Pt Bool Empty ⊕ A') (SB (Option (Key K)) Empty ⊕ C') Bool :=
  .ask (.inl (.key i)) fun a => .ret (match a with | .inl (.key (some (some y))) => decide (y = g) | _ => false)

variable [FinT K] (H : List Pt) (z : K) (P : Pol Pt)
abbrev IS (Pt K : Type) := ES Pt (Option (Key K)) Bool Unit (Key K) K Empty Empty (Key K × Bool)
abbrev LS (K : Type) := (Key K × Bool) × Table Empty Empty
noncomputable def lo (Pt K : Type) [FinT K] : Step (LS K) ((Pt × Nat) ⊕ Empty) (Option (Option (Key K) × Key K) ⊕ Empty) := low (src Pt K) []
noncomputable def ad : Step (IS Pt K) (IA Pt Bool Unit Empty Empty) (IC Pt (Option (Key K)) Bool K Empty Empty) :=
  idl (src Pt K) [] (prg H z) P fun _ => z
noncomputable def ho : Step (IS Pt K) (SH Pt Bool Empty) (SB (Option (Key K)) Empty) := idH (src Pt K) [] (prg H z) P fun _ => z
theorem ad_net (e) (w : LS K) (q G) : (ad H z P (e, w) (.inl q)).E G =
    ((exN (prg H z) P (fun _ => z) e q).run (lo Pt K) w).E fun r => G (.inl r.1.1, (r.1.2, r.2)) := idl_net (src Pt K) [] e w q G
theorem ad_hold (e) (s : Key K × Bool) (t i g G) : (ad H z P (e, (s, t)) (.inl (.hold i g))).E G =
    G (.inl (.pub (after e.c g (ans s g).1).1), (heldE e i g (ans s g).1, ((ans s g).2, t))) :=
  (idl_hold (src Pt K) [] e s t i g G).trans (E_pure _ _)
theorem ho_appr (e) (w : LS K) (x G) : (ho H z P (e, w) (.approve x)).E G = G (.unit, ({ e with appr := x :: e.appr }, w)) :=
  idH_appr (src Pt K) [] e x w G
theorem ho_key (e) (s : Key K × Bool) (t i G) : (ho H z P (e, (s, t)) (.key i)).E G =
    G (.key (after e.c 0 (ans s 0).1).1, ({ e with c := (after e.c 0 (ans s 0).1).2 }, ((ans s 0).2, t))) :=
  (idH_key (src Pt K) [] e s t i G).trans (E_pure _ _)

def bound (e : ESt Pt (Option (Key K)) Bool Unit (Key K) K) : Option Bool := (e.ph ((), none)).map (·.1)
def Dead (b : Bool) (s : IS Pt K) : Prop := s.2.1.2 = true ∨ bound s.1 = some (!b)
def Shape (x : Key K) (c : Cache (Option (Key K)) (Key K)) (h : Nat → Bool) : Prop :=
  ∀ g, c g = if h g then some (none, x) else none
def Rel (b : Bool) (x x' : Key K) (s s' : IS Pt K) : Prop := s.2 = ((x, false), []) ∧ s'.2 = ((x', false), []) ∧ s.1.appr = s'.1.appr ∧
  s.1.held = s'.1.held ∧ s.1.ph = s'.1.ph ∧ bound s.1 ≠ some (!b) ∧ ∃ h, h 0 = false ∧ Shape x s.1.c h ∧ Shape x' s'.1.c h
omit [FinT K] in
theorem Shape.keep {x : Key K} {c h} (s : Shape x c h) (g : Nat) : Shape x (c.keep g (none, x)) (put h g true) := fun k => by
  unfold Cache.keep put
  have := s g; have := s k
  by_cases e : k = g <;> cases a : h g <;> simp_all
omit [FinT K] in
theorem Shape.pubs {x : Key K} {c h} (s : Shape x c h) : pubs c [1] = if h 1 then some [none] else none := by
  simp only [Frm.pubs, s 1]; cases h 1 <;> rfl

theorem ad_step (b : Bool) {x x' : Key K} (hx : x b = x' b) : StepD (ad H z P) (Rel b x x') (Dead b) := by
  have nm : ∀ m, (prg H z).name () m = ((), none) := fun _ => rfl
  have g1 : (prg H z).G () = [1] := rfl
  refine ⟨fun ⟨e, s, t⟩ q d f k => ?_, fun ⟨e, _⟩ ⟨e', _⟩ q ⟨h1, h2, h3, h4, h5, h6, h, h0, s1, s2⟩ f f' a k c => ?_⟩
  · rcases q with (_ | ⟨i, g⟩ | ⟨⟨⟩, m⟩ | ⟨⟨⟩, m⟩) | (q | q)
    · simp only [ad_net, exN, exec, E_ret]; exact k _ _ d
    · rw [ad_hold]; refine k _ _ (d.imp (fun y => ?_) id); unfold ans; split; rfl; exact y
    · simp only [ad_net, exN, exec, nm]; split
      · next y =>
        rw [E_ret]; refine k _ _ (.inl (d.resolve_right fun w => ?_))
        unfold bound at w; rw [y.1] at w; cases w
      · rw [E_ret]; exact k _ _ d
    · simp only [ad_net, exN, exec, nm]; split
      · next m' V p y _ =>
        simp only [prg, HP.prog, inR, E_run_map, E_ret]
        refine k _ _ (d.imp id fun w => ?_)
        cases V with
        | nil => unfold bound at w ⊢; rw [y] at w; simpa [put_self] using w
        | cons _ _ => exact w
      · rw [E_ret]; exact k _ _ d
    · exact q.elim
    · exact q.elim
  · dsimp only at h1 h2 h3 h4 h5 h6 s1 s2; subst h1 h2
    have same : Rel b x x' (e, ((x, false), [])) (e', ((x', false), [])) := ⟨rfl, rfl, h3, h4, h5, h6, h, h0, s1, s2⟩
    rcases q with (_ | ⟨i, g⟩ | ⟨⟨⟩, m⟩ | ⟨⟨⟩, m⟩) | (q | q)
    · simp only [ad_net, exN, exec, E_ret, h3]; exact a _ _ _ same
    · simp only [ad_hold, ans]
      by_cases g0 : g = 0
      · simp only [g0, if_true]; exact Rat.le_trans (k _ _ (.inl rfl)) (c _)
      · simp only [g0, if_false, after, heldE, s1.keep g g, s2.keep g g, put_self, h4, if_true, Option.map_some]
        exact a _ _ _ ⟨rfl, rfl, h3, rfl, h5, h6, _, (put_ne _ _ (Ne.symm g0)).trans h0, s1.keep g, s2.keep g⟩
    · have : e.Ready (prg H z) P () m ↔ e'.Ready (prg H z) P () m := by
        unfold ESt.Ready; rw [h3, h4, g1, s1.pubs, s2.pubs]
      simp only [ad_net, exN, exec, this, ← h5, nm]; split
      · simp only [E_ret]
        by_cases w : m = b
        · exact a _ _ _ ⟨rfl, rfl, h3, h4, rfl, by simp [bound, put_self, w], h, h0, s1, s2⟩
        · exact Rat.le_trans (k _ _ (.inr (by cases m <;> cases b <;> simp_all [bound, put_self]))) (c _)
      · simp only [E_ret]; exact a _ _ _ same
    · simp only [ad_net, exN, exec, ← h5, nm, g1, s1.pubs, s2.pubs]; split
      · next m' V p y y' =>
        have w : m' = b := by unfold bound at h6; rw [y] at h6; cases m' <;> cases b <;> simp_all
        have o : h 1 = true := by cases u : h 1 <;> simp_all
        simp only [prg, HP.prog, inR, E_run_map, E_ret]
        cases V with
        | nil =>
          simp only [Cache.val, s1 1, s2 1, o, if_true, Option.map_some, Option.getD_some, w, hx]
          exact a _ _ _ ⟨rfl, rfl, h3, h4, rfl, by simp [bound, put_self], h, h0, s1, s2⟩
        | cons _ _ => exact a _ _ _ same
      · simp only [E_ret]; exact a _ _ _ same
    · exact q.elim
    · exact q.elim

variable (sim : τ → A' → Prog (IA Pt Bool Unit Empty Empty) (IC Pt (Option (Key K)) Bool K Empty Empty) (C' × τ))
noncomputable def st : Step (τ × IS Pt K) (SH Pt Bool Empty ⊕ A') (SB (Option (Key K)) Empty ⊕ C') := fun s q => match q with
  | .inl h => ((ho H z P s.2 h).map fun r => (r.1, (s.1, r.2))).map fun r => (.inl r.1, r.2)
  | .inr a => (wrap sim (ad H z P) s a).map fun r => (.inr r.1, r.2)
theorem st_step (b : Bool) {x x' : Key K} (hx : x b = x' b) :
    StepD (st H z P sim) (fun s s' => s.1 = s'.1 ∧ Rel b x x' s.2 s'.2) fun s => Dead b s.2 := by
  refine ⟨fun ⟨t, e, s, u⟩ q d f k => ?_, fun ⟨t, e, _⟩ ⟨_, e', _⟩ q ⟨h0, h1, h2, h⟩ f f' a k c => ?_⟩
  · rcases q with (q | q | i) | q
    · exact q.elim
    · simp only [st, E_map, ho_appr]; exact k _ _ d
    · simp only [st, E_map, ho_key]; exact k _ _ (.inl rfl)
    · simp only [st, E_map, E_wrap]; exact run_dead (ad_step H z P b hx) _ (e, s, u) d _ fun _ _ w => k _ _ w
  · dsimp only at h0 h1 h2; subst h0 h1 h2
    rcases q with (q | q | i) | q
    · exact q.elim
    · simp only [st, E_map, ho_appr]; exact a _ _ _ ⟨rfl, rfl, rfl, congrArg (q :: ·) h.1, h.2⟩
    · simp only [st, E_map, ho_key]; exact Rat.le_trans (k _ _ (.inl rfl)) (c _)
    · simp only [st, E_map, E_wrap]
      exact run_rel (ad_step H z P b hx) _ _ _ ⟨rfl, rfl, h⟩ _ _ (fun _ _ _ w => a _ _ _ ⟨rfl, w⟩) (fun _ _ w => k _ _ w) fun _ => c _
/-- The half that the ideal execution may have opened. -/
def side (s : τ × IS Pt K) : Bool := (bound s.2.1).getD false
variable (i : Pt) (T : Prog (SH Pt Bool Empty ⊕ A') (SB (Option (Key K)) Empty ⊕ C') (Key K)) (t0 : τ)
noncomputable def wt (x : Key K) (f : Key K × (τ × IS Pt K) → Rat) : Rat := (T.run (st H z P sim) (t0, {}, (x, false), [])).E f
theorem move (b : Bool) {x x' : Key K} (hx : x b = x' b) :
    wt H z P sim T t0 x (fun r => ind (decide (side r.2 = b)) * ((check i r.1).run (st H z P sim) r.2).E fun r => ind r.1) ≤
      wt H z P sim T t0 x' fun r => ind (decide (side r.2 = b)) * ind (decide (x (!b) = r.1 (!b))) := by
  refine run_rel (st_step H z P sim b hx) T (t0, {}, (x, false), []) (t0, {}, (x', false), [])
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp [bound], fun _ => false, rfl, fun _ => rfl, fun _ => rfl⟩ _ _
    (fun y ⟨_, e, _⟩ ⟨_, e', _⟩ ⟨_, h1, _, _, _, h5, _, h, h0, s1, _⟩ => ?_) (fun y ⟨t, e, ⟨x, r⟩, u⟩ d => ?_)
    fun r => Rat.mul_nonneg (ind_nonneg _) (ind_nonneg _)
  · dsimp only at h1 h5 s1; subst h1
    have c0 : e.c 0 = none := by rw [s1 0, h0]; rfl
    simp only [check, E_ask, st, E_map, ho_key, E_ret, ans, if_true, after, side, bound, h5, Cache.keep, c0, put_self,
      Bool.false_eq_true, if_false, Option.isSome_none, Option.map_some]
    refine Rat.mul_le_mul_of_nonneg_left ?_ (ind_nonneg _)
    by_cases w : x = y
    · simp [w]
    · simp only [w, decide_false, ind_false]; exact ind_nonneg _
  · rcases d with d | d
    · cases d; simp [check, E_ask, st, ho_key, E_ret, ans, after]
    · have : side (t, e, ⟨x, r⟩, u) ≠ b := by unfold side; rw [d]; cases b <;> simp
      simp [this]
theorem guess [Nonempty K] (x : Key K) (b : Bool) :
    (unifT K).E (fun y => wt H z P sim T t0 x fun r => ind (decide (side r.2 = b)) * ind (decide (y = r.1 (!b)))) =
      wt H z P sim T t0 x fun r => ind (decide (side r.2 = b)) * (1 / (card K : Nat)) := by
  unfold wt; rw [E_comm]; exact E_congr _ fun r => by rw [E_mul_left, Comp.Mac.unif_point]
theorem ideal_le [Nonempty K] : ((unifT K).E fun a => (unifT K).E fun b =>
    ((T.bind (check i)).run (st H z P sim) (t0, {}, (half a b, false), [])).E fun r => ind r.1) ≤ 1 / (card K : Nat) := by
  let U := unifT K
  let F := fun (c : Bool) (x : Key K) => wt H z P sim T t0 x fun r => ind (decide (side r.2 = c)) * ((check i r.1).run (st H z P sim) r.2).E fun r => ind r.1
  let F' := fun (c : Bool) (x : Key K) => wt H z P sim T t0 x fun r => ind (decide (side r.2 = c)) * (1 / (card K : Nat))
  have k : ∀ c : Rat, U.E (fun _ => c) = c := fun c => by rw [E_const, unifT_mass, Rat.one_mul]
  have sp : ∀ x, (((T.bind (check i)).run (st H z P sim) (t0, {}, (x, false), [])).E fun r => ind r.1) = F false x + F true x := fun x => by
    simp only [F, wt, E_run_bind, ← E_add]
    exact E_congr _ fun r => by cases side r.2 <;> simp [ind]
  have a0 : (U.E fun a => U.E fun b => F false (half a b)) ≤ U.E fun a => U.E fun b => F' false (half a b) := E_mono _ fun a => by
    refine Rat.le_trans (E_mono _ fun b => ?_) (le_of_eq' ((E_comm U U _).trans (E_congr _ fun c => guess H z P sim T t0 (half a c) false)))
    rw [← k (F false _)]; exact E_mono _ fun c => move H z P sim i T t0 false (x := half a b) (x' := half a c) rfl
  have a1 : (U.E fun a => U.E fun b => F true (half a b)) ≤ U.E fun a => U.E fun b => F' true (half a b) := by
    rw [E_comm U U, E_comm U U fun a b => F' true (half a b)]
    refine E_mono _ fun b => ?_
    refine Rat.le_trans (E_mono _ fun a => ?_) (le_of_eq' ((E_comm U U _).trans (E_congr _ fun c => guess H z P sim T t0 (half c b) true)))
    rw [← k (F true _)]; exact E_mono _ fun c => move H z P sim i T t0 true (x := half a b) (x' := half c b) rfl
  have p : (0 : Rat) ≤ 1 / (card K : Nat) := div_nonneg' (by decide) (by exact_mod_cast Nat.zero_le _)
  have b : (U.E fun a => U.E fun b => F' false (half a b) + F' true (half a b)) ≤ 1 / (card K : Nat) :=
    E_le_const _ p fun a _ => E_le_const _ p fun b _ => by
      simp only [F', wt, ← E_add]
      exact E_le_const _ p fun r _ => by cases side r.2 <;> simp [ind]
  simp only [E_add] at b
  simp only [sp, E_add]
  exact Rat.le_trans (Rat.le_trans (Rat.add_le_add_right.2 a0) (Rat.add_le_add_left.2 a1)) b

/-- **The ideal execution hides one half of the key**: with any simulator, a guess of the key is right with probability at most 1/|K|. -/
theorem hides [Nonempty K] (σ : Simu A' C' (IA Pt Bool Unit Empty Empty) (IC Pt (Option (Key K)) Bool K Empty Empty)) :
    ((T.bind (check i)).out (σ.on (ideal (prg H z) P (fun _ => z) [] (src Pt K))).sys).Pr id ≤ 1 / (card K : Nat) := by
  refine Rat.le_trans (le_of_eq' ((Comp.E_out _ _ _).trans ?_)) (ideal_le H z P σ.step i T σ.t0)
  rw [show (σ.on (ideal (prg H z) P (fun _ => z) [] (src Pt K))).sys.step = st H z P σ.step from
    funext fun _ => funext fun q => by cases q <;> rfl]
  show ((((((unifT K).bind fun a => (unifT K).map fun b => (half a b, false)).bind fun s =>
    (Dist.pure ([] : Table Empty Empty)).map fun s₂ => (s, s₂)).map
      fun s => (({} : ESt Pt (Option (Key K)) Bool Unit (Key K) K), s)).map fun s => (σ.t0, s)).E
        fun s => ((T.bind (check i)).run (st H z P σ.step) s).E fun r => ind r.1) = _
  simp only [E_bind, E_map, E_pure]

end Frm.Late.Twice
