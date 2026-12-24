import Seed.Proof.EpochRealSteadyFront
/-! # The tails that the session leaves stay true -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Game
open Classical Finset
variable {F : Type} [Field F] {A : Kinds} {K G Col I V Dg Tl Root : Type} {k f : ℕ}
  {w : Game F A K G Col I V Dg Tl Root k f} [Fintype V] [Fintype Col] [Fintype F] [Fintype K] [Fintype G] [Nonempty G]
  [Fintype I] [Fintype Tl]
theorem newly {d : w.Draws} {τ : w.State} (x : w.Call) {j} (hj : j ∈ (step d τ false x).exposed) :
    j ∈ τ.exposed ∨ (x = .corrupt j ∧ j ∉ τ.wiped ∧ j ∉ w.first) := by
  cases x <;> simp only [step] at hj <;> (try split_ifs at hj) <;> (try exact .inl hj)
  · rename_i a _
    simp only [mem_insert, mem_union, not_or] at a hj
    rcases hj with rfl | hj
    exacts [.inr ⟨rfl, a.1.1, a.2⟩, .inl hj]
  · rw [(record_same _ _).2.1, (le_before false _ _).2.1] at hj
    exact .inl hj
end Seed.Phase.Game
namespace Seed.EpochReal.World.Drift
open Classical Finset Seed.Keys Seed.KeysSim Seed.Go Seed.Go.Drift
open Common hiding mean ind mean_mono mean_le mean_add mean_comm le_mean mean_const
open Session.Real (XCall xAnswer Steady Grows Off)
open scoped ENNReal
variable {w : World} {c : Phase.Real.Code w.keys.keys w.Dg} {N B B' L : ℕ} {ε η η' γ : ℝ}
section Steps
variable {y : w.Seeds} {x : w.Fixed} {z : (sim x).Draws w.Lb} {g : Option (w.Run → w.U → w.Y)} {β : Type} {r : w.Run}
  {σ : (sim x).State w.Lb}
variable (y) in
/-- A run with a tested tail has points off each polynomial of degree f, or two records. -/
def Bad (t : StB x) : Prop := ∃ r v, (r, v) ∈ (st y t.2.2).book.tailTests ∧ Off (st y t.2.2) r
theorem grows_two (q : Both x β) (s) : Grows (st y s.2) (st y (ev (two y x z g) q s).2.2) := by
  induction q generalizing s with
  | ret a => exact .refl _
  | draw p k ih => exact ih _ _
  | ask u k ih =>
    refine .trans ?_ (ih _ _)
    cases u
    exacts [grows_st _, .refl _]
theorem grows_hB (u) (t : StB x) : Grows (st y t.2.2) (st y (hB c y x z g u t).2.2.2) := grows_two _ _
theorem bad_keeps (u) (t : StB x) (h : Bad y t) : Bad y (hB c y x z g u t).2 :=
  let ⟨r, v, a, b⟩ := h
  ⟨r, v, (grows_hB u t).tests a, b.grows (steady_st _) (steady_st _) (grows_hB u t)⟩
theorem exposed_host (T v) {j} (h : j ∈ (Frame.host false z (.keys T v) σ).2.keys.exposed) : j ∈ σ.keys.exposed ∨
    (v = .corrupt j ∧ j ∉ σ.keys.wiped ∧ ∀ n ∈ σ.named, j ∉ n.1) := by
  simp only [Frame.host] at h
  split at h
  swap
  · exact .inl h
  rename_i a b u e
  by_cases k : Frame.Taken σ v
  swap
  · rw [if_neg k] at h; exact .inl h
  rw [if_pos k] at h
  exact (Phase.Game.newly (w := (sim x).game (a, if false then Frame.withTail T u z.2.2 else T, b)) v h).imp_right
    fun n => ⟨n.1, n.2.1, fun m hm => by cases e.symm.trans hm; exact n.2.2⟩

variable (y) in
/-- The game under down and the game under middle hold tails that agree where the simulator has read them. -/
structure Rel (s : StA x) (t : StB x) : Prop where
  eqv : Eqv y s.1 t.2.2
  state : s.2.2 = t.2.1
  hashed : s.2.1.2 = t.1.2
  calm : Phase.Game.Calm t.2.1.keys
  tails : (s.2.1.1 = none ∧ t.1.1 = none) ∨ ∃ r T v xs₀, s.2.1.1 = some (trueAt y xs₀ r) ∧ t.1.1 = some (r, T) ∧
    Grows (st y xs₀) (st y t.2.2) ∧ w.p.f r.1 < #(holders y xs₀ r) ∧ (r, v) ∈ (st y t.2.2).book.tailTests ∧
    ∀ j, j = 0 ∨ j ∈ t.2.1.keys.exposed → T j = trueAt y xs₀ r j
theorem left_congr {xs xs'} (e : st y xs = st y xs') :
    left r (phaseKeys y.1) y.2 xs = left r (phaseKeys y.1) y.2 xs' := by
  rw [left_eq, left_eq]
  unfold trueAt holders
  rw [e]
theorem rel_step (hw : w.Ok N B B' L ε η η' γ) (u) (s : StA x) (t : StB x) (h : Rel y s t) (pre : Pre y u t)
    (n : ¬ Bad y (hB c y x z g u t).2) :
    (hA c y x z g u s).1 = (hB c y x z g u t).1 ∧ Rel y (hA c y x z g u s).2 (hB c y x z g u t).2 := by
  obtain ⟨xs', ⟨θ, L'⟩, σ'⟩ := s
  obtain ⟨⟨m, L⟩, σ, xs⟩ := t
  obtain ⟨e1, rfl, rfl, calm, tl⟩ := h
  dsimp only at e1 calm tl
  cases u with
  | seed u =>
    refine ⟨congrArg (relay g u) (e1.cons u).1, (e1.cons u).2, rfl, rfl, calm, tl.imp_right ?_⟩
    exact fun ⟨r, T, v, xs₀, a1, a2, a3, a4, a5, a6⟩ =>
      ⟨r, T, v, xs₀, a1, a2, a3.trans (grows_st u), a4, (grows_st u).tests a5, a6⟩
  | sign => exact ⟨rfl, e1, rfl, rfl, calm, tl⟩
  | secret => exact ⟨rfl, e1, rfl, rfl, calm, tl⟩
  | «seal» u => exact ⟨rfl, e1, rfl, rfl, calm, tl⟩
  | begin r u a =>
    obtain ⟨rfl, p2, p3, rfl, p5, p6, p7⟩ := pre
    obtain rfl : θ = none := tl.elim And.left fun ⟨_, _, _, _, _, a, _⟩ => nomatch a
    obtain ⟨T, xs₁, a1, a2, e⟩ := hB_begin (c := c) (z := z) (g := g) (σ := σ') (a := holders y xs r) (s := (none, L'))
      p6 p7
    rw [e] at n ⊢
    have off : ¬ Off (st y xs) r := fun k => n ⟨r, _, a1.1 ▸ p6, a1.1 ▸ k⟩
    have eA : hA c y x z g (.begin r u (holders y xs r)) (xs', (none, L'), σ') = ((), xs',
        (some (left r (phaseKeys y.1) y.2 xs').2.1, L'), Frame.begin σ' (left r (phaseKeys y.1) y.2 xs').1
          (left r (phaseKeys y.1) y.2 xs').2.2 u) := rfl
    rw [eA, left_congr e1.1, left_true hw off]
    refine ⟨rfl, ⟨e1.1.trans a1.1, e1.2.trans a1.2⟩, rfl, rfl, Frame.calm_begin calm _ _ _,
      .inr ⟨r, T, _, xs, rfl, rfl, a1.1 ▸ .refl _, p3 ▸ p5, a1.1 ▸ p6, fun j hj => ?_⟩⟩
    rcases hj with rfl | hj
    · exact a2
    · rw [Frame.begin, if_pos p2] at hj
      exact absurd hj (notMem_empty _)
  | keys u =>
    rcases tl with ⟨rfl, rfl⟩ | ⟨r, T, v, xs₀, rfl, rfl, a3, a4, a5, a6⟩
    · exact ⟨rfl, e1, rfl, rfl, calm, .inl ⟨rfl, rfl⟩⟩
    rw [hB_keys] at n ⊢
    rw [hA_keys]
    have ep := eqv_point (y := y) (r := r) (T := T) (xs := xs) u
    have now : trueAt y xs r = trueAt y xs₀ r := true_stays hw a3 (fun k => n ⟨r, v, ep.1 ▸ a5, ep.1 ▸ k⟩) a4
    have old : ∀ j, j = 0 ∨ j ∈ σ'.keys.exposed → (point y r T xs u).1 j = trueAt y xs₀ r j := fun j hj => by
      rcases u with (i | _ | _ | _) | _ | _ | _ | _ <;> try exact a6 j hj
      simp only [point]
      split_ifs
      · by_cases k : j = i
        · rw [k, Function.update_self, now]
        · rw [Function.update_of_ne k, a6 j hj]
      · exact a6 j hj
    have new : ∀ j, u = .act (.corrupt j) → j ∉ σ'.keys.wiped → (∀ n ∈ σ'.named, j ∉ n.1) →
        (point y r T xs u).1 j = trueAt y xs₀ r j := fun j e b1 b2 => by
      subst e
      have k := ((pre r T rfl).resolve_right fun k => k.elim b1 fun ⟨n, k1, k2⟩ => b2 n k1 k2)
      obtain ⟨i, hi⟩ := card_pos.1 (Nat.zero_lt_of_lt a4)
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (mem_filter.1 hi).2
      obtain ⟨D, hD⟩ := Option.ne_none_iff_exists'.1 (Session.Real.kept_mem (steady_st xs₀) ho).2
      simp only [point]
      rw [if_pos ⟨by rw [a3.record r D hD]; nofun, k⟩, Function.update_self, now]
    generalize point y r T xs u = pt at ep old new ⊢
    rcases dn_shape c x u L' with ⟨a, e⟩ | ⟨v', k, e, e'⟩ <;> simp only [e]
    · exact ⟨trivial, ⟨e1.1.trans ep.1, e1.2.trans ep.2⟩, rfl, rfl, calm,
        .inr ⟨r, _, v, xs₀, rfl, rfl, ep.1 ▸ a3, a4, ep.1 ▸ a5, old⟩⟩
    have same : Frame.host false z (.keys (trueAt y xs₀ r) v') σ' = Frame.host false z (.keys pt.1 v') σ' :=
      Frame.host_tails false z calm v' fun j hj =>
        (hj.elim (fun a => old j a.2) fun a => new j (e' j a.1) a.2.1 a.2.2.2).symm
    simp only [ev, same]
    refine ⟨trivial, ⟨e1.1.trans ep.1, e1.2.trans ep.2⟩, rfl, rfl, Frame.calm_host false z calm _,
      .inr ⟨r, _, v, xs₀, rfl, rfl, ep.1 ▸ a3, a4, ep.1 ▸ a5, fun j hj => ?_⟩⟩
    rcases hj with rfl | hj
    · exact old 0 (.inl rfl)
    · exact (exposed_host _ _ hj).elim (fun a => old j (.inr a)) fun a => new j (e' j a.1) a.2.1 a.2.2

variable (y g) (e : w.KeysDraws)
def hL := join (KeysOpen.serve w.kem e) (openH y g)
variable {y g e}
theorem named_keeps (u) (s : w.State) (h : ∃ n ∈ s.2.named, Phase.Low w.f n.1.2.1) :
    ∃ n ∈ (hL y g e u s).2.2.named, Phase.Low w.f n.1.2.1 := by
  obtain ⟨n, a, b⟩ := h
  refine ⟨n, ?_, b⟩
  cases u with
  | begin r v =>
    change n ∈ (KeysOpen.serve w.kem e (.begin _ v) s.2).2.named
    simp only [KeysOpen.serve]
    rw [if_neg (by rw [a]; nofun)]
    exact a
  | keys u =>
    change n ∈ (KeysOpen.serve w.kem e (.play u) s.2).2.named
    simp only [KeysOpen.serve, Option.mem_def.1 a]
    cases u <;> first | rfl | exact a
  | _ => exact a
theorem loose_step (hw : w.Ok N B B' L ε η η' γ) (es : e.2 = z.2.1) (u) (s : w.State) (t : StB x)
    (h : Eqv y s.1 t.2.2 ∧ s.2.named = none ∧ t.1.1 = none ∧ t.2.1.named = none ∧ s.2.held = t.2.1.held)
    (pre : Pre y u t) (n : ¬ Bad y (hB c y x z g u t).2) : let s' := (hL y g e u s).2; let t' := (hB c y x z g u t).2
    (∃ n ∈ s'.2.named, Phase.Low w.f n.1.2.1) ∨ ((hL y g e u s).1 = (hB c y x z g u t).1 ∧
      Eqv y s'.1 t'.2.2 ∧ s'.2.named = none ∧ t'.1.1 = none ∧ t'.2.1.named = none ∧ s'.2.held = t'.2.1.held) := by
  obtain ⟨xs', o⟩ := s
  obtain ⟨⟨m, L⟩, σ, xs⟩ := t
  obtain ⟨e1, h2, rfl, h4, h5⟩ := h
  dsimp only at e1 h2 h4 h5
  cases u with
  | seed u => exact .inr ⟨congrArg (relay g u) (e1.cons u).1, (e1.cons u).2, h2, rfl, h4, h5⟩
  | sign => exact .inr ⟨rfl, e1, h2, rfl, h4, h5⟩
  | secret => exact .inr ⟨rfl, e1, h2, rfl, h4, h5⟩
  | «seal» u =>
    have : sealAt w.keys.kem e.2 (o.named.bind fun n => o.keys.secret.join.map (Phase.valsOf · n.2)) o.held u =
        sealAt w.keys.kem z.2.1 (Frame.values σ) σ.held u := by rw [Frame.values, h2, h4, es, h5]; rfl
    exact .inr ⟨congrArg Prod.fst this, e1, h2, rfl, h4, congrArg Prod.snd this⟩
  | keys u =>
    have : KeysOpen.serve w.kem e (.play u) o = (none, o) := by simp only [KeysOpen.serve, h2]
    exact .inr ⟨congrArg Prod.fst this, e1, (congrArg (·.2.named) this).trans h2, rfl, h4,
      (congrArg (·.2.held) this).trans h5⟩
  | begin r u a =>
    obtain ⟨-, p2, p3, rfl, p5, p6, p7⟩ := pre
    obtain ⟨T, xs₁, a1, -, k⟩ := hB_begin (c := c) (z := z) (g := g) (σ := σ) (a := holders y xs r)
      (s := (none, L)) p6 p7
    rw [k] at n
    refine .inl ⟨(left r (phaseKeys y.1) y.2 xs', u), congrArg KeysOpen.State.named (if_pos h2), ?_⟩
    rw [left_congr e1.1, left_true hw fun k => n ⟨r, _, a1.1 ▸ p6, a1.1 ▸ k⟩]
    exact low_true p3
end Steps

/-! ## The games as means -/
abbrev pick (own : Bool) (g : w.Run → w.U → w.Y) := if own then some g else none
abbrev first (w : World) : Hashed w := {.part none, .slice none}
variable (c) in
/-- The mean over all draws of the simulated games. -/
def overAll (G : w.Seeds → (x : w.Fixed) → (sim x).Draws w.Lb → (w.Run → w.U → w.Y) → ℝ≥0∞) : ℝ≥0∞ :=
  mean _ fun y => mean _ fun x => mean _ fun z => mean _ (G y x z)
theorem go_open {St : Type} (H : (u : KeysOpen.Call w.Lb w.keys w.Dg) → St → u.Reply w.Sd w.Cn × St)
    (G : Bool × Bool → St → ℝ≥0∞) (own : Bool) (𝒜 : w.Adversary) (s : St) : go H G (toOpenBy own 𝒜) s =
    mean _ fun y => mean _ fun g => go (join H (openH y (pick own g))) (fun a t => G a t.2) (inner 𝒜) ([], s) := by
  refine (go_unif _ _ _).trans (congrArg (mean _) (funext fun y => (go_unif _ _ _).trans (congrArg (mean _)
    (funext fun g => (go_map _ _ _ _).trans ?_))))
  refine Eq.trans (congrArg (fun h => go H _ (Prog.serve h _ _) s) (funext₂ fun u _ => ?_))
    (go_join (nd_openH y (pick own g)) (fun a => G a.1) _ _ _)
  cases u <;> rfl
theorem x_mean (own : Bool) (𝒜 : w.Adversary) (E : (Bool × Bool) × Bool → (w' : Session.Frame w.p w.Pr
      (Session.Real.kinds (w.VK × w.VK) w.Sd w.Cn w.EK w.Ct) w.K w.G w.Col w.k) → Session.Real.Draws w' w.Dg w.Y →
      Session.Real.State w' w.Dg → Prop) :
    (∑ ψ, Session.Real.xPlay (signing (phaseKeys ψ)) true w.kem (toSession c ψ own 𝒜) E) /
      Fintype.card (w.Pr → w.Ss) = (overAll fun y x z g => go (hB c y x z (pick own g))
        (fun a t => ind (E (a, z.2.1.2.1) _ (zz y) (st y t.2.2))) (inner 𝒜) ((none, first w), {}, [])).toReal := by
  simp only [Session.Real.xPlay, chance_mean]
  rw [toReal_mean fun ψ => mean_le fun _ => go_ind_le _ _ _, overAll, mean_inst _ (instFintypeProd _ _), mean_prod]
  refine congrArg ENNReal.toReal ((mean_inst _ _ _).trans (congrArg (mean _) (funext fun ψ => (mean_inst _ _ _).trans
    (congrArg (mean _) (funext fun d => ?_)))))
  refine (go_unif _ _ _).trans (congrArg (mean _) (funext fun x => (go_unif _ _ _).trans (congrArg (mean _)
    (funext fun z => (go_unif _ _ _).trans (congrArg (mean _) (funext fun g => (go_map _ _ _ _).trans ?_))))))
  rw [go_join fun u _ => by cases u <;> first | exact nd_map _ (nd_call _) | trivial]
  have : join (fun u xs => (xAnswer (signing (phaseKeys ψ)) true w.kem d xs u, u :: xs))
      (fun u (σ : (sim x).State w.Lb) => match u with
        | .inl y => (fun a => (relay (if own then some g else none) y a, σ)) <$> call y
        | .inr y => pure (Frame.host false z y σ)) = two (ψ, d) x z (pick own g) :=
    funext₂ fun u _ => by cases u <;> rfl
  refine (congrArg (go · _ _ _) this).trans ((go_map _ _ _ _).trans ?_)
  exact go_join (nd_middle c x ψ) (fun a (t : _ × List w.SeedCall) =>
    ind (E (a.1, z.2.1.2.1) _ (zz (ψ, d)) (st (ψ, d) t.2))) _ _ _
theorem sim_mean (own : Bool) (𝒜 : w.Adversary) (D : Bool × Bool → Bool → Prop) :
    KeysOpen.simulated w.kem c (toOpenBy own 𝒜) D = (overAll fun y x z g => go (hA c y x z (pick own g))
      (fun a _ => ind (D a z.2.1.2.1)) (inner 𝒜) ([], (none, first w), {})).toReal := by
  simp only [KeysOpen.simulated, Frame.play, chance_mean]
  refine (toReal_mean fun x => @mean_le _ (_) _ _ _ fun _ => go_ind_le _ _ _).trans ?_
  rw [overAll, mean_comm]
  refine congrArg ENNReal.toReal ((mean_inst _ _ _).trans (congrArg (mean _) (funext fun x => ?_)))
  rw [mean_comm]
  refine (mean_inst _ _ _).trans (congrArg (mean _) (funext fun z => (go_map _ _ _ _).trans ?_))
  refine Eq.trans (congrArg (fun h => go _ _ (Prog.serve h _ _) _) (funext₂ fun u s => ?_))
    ((go_join (nd_downH c x) (fun a _ => ind (D a.1 z.2.1.2.1)) _ _ _).trans (go_open _ _ own 𝒜 _))
  rcases s with ⟨_ | _, _⟩ <;> cases u <;> rfl
theorem overAll_mono {G G' : w.Seeds → (x : w.Fixed) → (sim x).Draws w.Lb → (w.Run → w.U → w.Y) → ℝ≥0∞}
    (h : ∀ y x z g, G y x z g ≤ G' y x z g) : overAll G ≤ overAll G' :=
  mean_mono fun y => mean_mono fun x => mean_mono fun z => mean_mono (h y x z)
theorem overAll_le {G : w.Seeds → (x : w.Fixed) → (sim x).Draws w.Lb → (w.Run → w.U → w.Y) → ℝ≥0∞}
    (h : ∀ y x z g, G y x z g ≤ 1) : overAll G ≤ 1 :=
  mean_le fun y => mean_le fun x => mean_le fun z => mean_le (h y x z)
theorem ind_le (P : Prop) : ind P ≤ 1 := by unfold ind; split_ifs <;> simp
variable (c) in
def badMean (own : Bool) (𝒜 : w.Adversary) : ℝ≥0∞ := overAll fun y x z g => go (hB c y x z (pick own g))
  (fun _ t => ind (Bad y t)) (inner 𝒜) ((none, first w), {}, [])
theorem bad_le (own : Bool) (𝒜 : w.Adversary) : badMean c own 𝒜 ≤ ENNReal.ofReal (untrue c own 𝒜) := by
  rw [untrue, x_mean own 𝒜 fun _ _ z σ => Session.Real.Untrue z σ, ENNReal.ofReal_toReal (ne_top_of_le_ne_top
    ENNReal.one_ne_top (overAll_le fun _ _ _ _ => go_le_one (fun _ _ => ind_le _) _ _))]
  refine overAll_mono fun y x z g => go_mono (fun _ t => ?_) _ _
  by_cases b : Bad y t
  · obtain ⟨r, v, b1, b2⟩ := b
    exact (ind_le _).trans (if_pos (b2.untrue (steady_st _) b1)).ge
  · exact (if_neg b).trans_le zero_le
theorem untrue_nonneg (own : Bool) (𝒜 : w.Adversary) : 0 ≤ untrue c own 𝒜 := by
  rw [untrue, x_mean own 𝒜 fun _ _ z σ => Session.Real.Untrue z σ]
  exact ENNReal.toReal_nonneg

theorem _root_.Seed.EpochReal.World.loose_le (hw : w.Ok N B B' L ε η η' γ) (own : Bool) (𝒜 : w.Adversary) :
    KeysOpen.play w.kem (toOpenBy own 𝒜) (fun _ _ σ => KeysOpen.Loose σ) ≤ untrue c own 𝒜 := by
  rw [KeysOpen.play, chance_mean]
  refine ENNReal.toReal_le_of_le_ofReal (untrue_nonneg own 𝒜) (le_trans ?_ (bad_le own 𝒜))
  simp only [go_open]
  rw [mean_comm]
  refine mean_mono fun y => le_mean fun x => ?_
  refine mean_share _ _ fun a s b o => mean_mono fun g => ?_
  exact go_part (h' := hL y (pick own g) (a, s)) (E := fun t => KeysOpen.Loose t.2) bad_keeps named_keeps
    (fun t ⟨n, a1, a2⟩ ⟨m, b1, b2⟩ => b2 (by cases a1.symm.trans b1; exact a2))
    (fun t _ k ⟨m, b1, _⟩ => by cases k.2.1.symm.trans b1) (loose_step (z := (b, s, o)) hw rfl) _
    ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ (wp_inner hw 𝒜 _)
theorem _root_.Seed.EpochReal.World.drift_close (hw : w.Ok N B B' L ε η η' γ) (own : Bool) (𝒜 : w.Adversary)
    (D : Bool × Bool → Bool → Prop) :
    |KeysOpen.simulated w.kem c (toOpenBy own 𝒜) D - xMean c true own 𝒜 D| ≤ untrue c own 𝒜 := by
  rw [sim_mean, xMean, x_mean own 𝒜 fun o _ _ _ => D o.1 o.2]
  have k := fun y x z g => go_alike (h' := hA c y x z (pick own g)) bad_keeps (rel_step hw)
    (g := fun a => ind (D a z.2.1.2.1)) (fun _ => ind_le _) (inner 𝒜) (t := ([], (none, first w), {}))
    ⟨⟨rfl, rfl⟩, rfl, rfl, Frame.calm_start, .inl ⟨rfl, rfl⟩⟩ (wp_inner hw 𝒜 _)
  refine abs_le_of (overAll_le fun _ _ _ _ => go_le_one (fun _ _ => ind_le _) _ _)
    (overAll_le fun _ _ _ _ => go_le_one (fun _ _ => ind_le _) _ _) (untrue_nonneg own 𝒜) (bad_le own 𝒜) ?_ ?_ <;>
    simp only [badMean, overAll, ← mean_add]
  · exact overAll_mono fun y x z g => (k y x z g).1
  · exact overAll_mono fun y x z g => (k y x z g).2
end Seed.EpochReal.World.Drift
