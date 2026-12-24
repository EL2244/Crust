import Ml87.Glaze.Centred.Proof.Runs.Late
-- A copy of `Glaze.Centred.Proof.Runs.Frame` at the constants of ML-DSA-87.
/-! # Honest key generation: the run up to round 3 beside its draws -/
noncomputable section
namespace Glaze.Game.Generated.Runs
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical OnEngine Named Keys
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {test : ℕ → Pair → Prop} {own binds : Prop} {u α β γ : Type} {L : PMF γ}
variable {R₀ Qa Qs Qr k : ℕ} {K : Crew Γ π} {st : Held₅ π D test own binds} {z : Conf π D test own binds} {g : Fn Γ π} {M : Model (scheme₅ π D test own binds)}

/-! ## The points that the rounds read -/
theorem fine_keygen {c a} : FineIn (Γ := Γ) (π := π) own binds 1 (.inl (.keygen c a)) := fun i r f => by
  rw [control_keygen]
  exact only_bind (only_call one_pos) fun _ => only_ite (only_map (only_bind (only_call one_pos) fun _ => only_bind only_sample fun _ => only_bind
    (only_each fun _ => only_ite (only_bind (only_call one_pos) fun _ => only_bind (only_call one_pos) fun _ => only_bind (only_call one_pos) fun _ => only_pure)
      only_pure) fun _ => only_pure)) only_pure
/-- A bound on the ranks that a reply reads. -/
def cost : In₅ π Γ → ℕ | .three .. => 5 | .five _ => 6 | _ => 1
theorem fine_later {x : In₅ π Γ} (late : Later x) (h : cost x ≤ k) : FineIn own binds k (.inr x) := fun i r f => by
  rw [control_later late]
  have one : 0 < k := by cases x <;> simp only [cost] at h <;> omega
  refine only_bind (only_call one) fun _ => only_elim only_pure fun r => ?_
  cases x <;> rw [advance] <;> simp only [cost] at h
  · refine only_ite (only_bind (only_each fun _ => only_ite (only_bind (only_call one) fun _ => only_bind (only_call one) fun _ =>
      only_ite (only_map (only_call one)) only_pure) only_pure) fun _ => only_ite ?_ only_pure) only_pure
    exact only_bind (only_call one) fun _ => only_bind (only_each fun _ => only_call one) fun _ => only_bind
      (only_each fun _ => only_ite (only_elim only_pure fun _ => only_call one) only_pure) fun _ => only_bind (only_call one) fun _ => only_pure
  · refine only_ite (only_bind (only_each fun _ => only_call one) fun _ => only_bind
      (only_each fun _ => only_ite (only_elim only_pure fun _ => only_map (only_call one)) only_pure) fun _ => only_ite ?_ only_pure) only_pure
    exact only_bind (only_call (show 1 < k by omega)) fun _ => only_bind (only_call (show 2 < k by omega)) fun _ => only_bind (only_call h) fun _ => only_ite
      (only_bind (only_call one) fun _ => only_bind (only_each fun _ => only_ite (only_call one) only_pure) fun _ => only_pure) only_pure
  · exact only_ite (only_bind (only_each fun _ => only_ite (only_call one) only_pure) fun _ => only_ite (only_bind (only_call one) fun _ => only_pure) only_pure) only_pure
  · refine only_ite (only_bind (only_each fun _ => only_call one) fun _ => ?_) only_pure
    split
    · exact only_bind (only_call one) fun _ => only_bind (only_call one) fun _ => only_bind (only_call h) fun _ => only_bind (only_call one) fun _ => only_pure
    · exact only_pure
  all_goals exact late.elim
theorem only_recorded {cms coins coms ops} (h : 2 < k) : Only (FineMove k) (recorded (π := π) (D := D) (test := test) (own := own) (binds := binds) cms coins coms ops) :=
  have one : 0 < k := by omega
  only_bind (only_call one) fun _ => only_bind (only_call (show 1 < k by omega)) fun _ => only_bind (only_call h) fun _ => only_bind (only_call one) fun _ =>
    only_bind (only_call one) fun _ => only_pure
variable [Inhabited π.kem.CT]
theorem later_reply (y i s) : Later (reply (π := π) (Γ := Γ) y i s) := by rcases s with _ | _ | _ | _ <;> trivial
theorem only_next {s} {r : Hist π D test own binds} (h : ∀ i, cost (reply (r.1 s) i s) ≤ k) : Only (FineMove k) (next s r) :=
  only_map (only_everyone (fun i => fine_later (later_reply ..) (h i)) _)

/-! ## The frame -/
omit [Inhabited π.kem.CT] in
theorem mean_summed (G : Drawn Γ.ρ → ℝ≥0∞) : mean (drawing (summed Γ.ρ Γ.ρ.N)) G = mean (Common.unif _) fun a => mean (deal Γ.ρ) fun d =>
    mean (each Γ.ρ.N fun _ => ownNoise Γ.ρ) fun ψ => mean (Common.unif _) fun K => G (a, widen d ψ, K) := by
  simp only [drawing, summed, mean_bind', mean_pure']; rfl
/-- Round 3 is over, and `y` holds the matrix, the deal with all noises, and the pair keys under the name that the openings give. -/
def Ready (g : Fn Γ π) (K : Crew Γ π) (y : Drawn Γ.ρ) (r : Hist π D test own binds) (z : Conf π D test own binds) : Prop :=
  ∃ b ψ, Three g K b ψ r z ∧ y.1 = (b.made g).a ∧ y.2.1 = widen (b.made g).d ψ ∧ ∀ p q, p ≤ q →
    y.2.2 p q = val g (.pair (noted g b.cms b.coins (firsts (r.1 2)) fun l => (runOf r.2 z l).2.op).2.1 {p, q} (b.root g {p, q}))
/-- **The frame.** Three rounds lie beside a draw of matrix, deal and pair keys. -/
theorem frame (s : Sizes Γ.ρ) (un : Unweighted Γ.Δ) (sure : K.Sure) (inj : K.Apart) (pos : 0 < R₀) (h : ∀ v, Calm K v st z)
    (quiet : ∀ i run x o n, .step i run x o n ∉ z.log.events) (blank : ∀ i, Blank (folder st z i))
    (F : Hist π D test own binds × Conf π D test own binds → OnHash Γ π β) (φ : β → ℝ≥0∞) (G : Drawn Γ.ρ → ℝ≥0∞)
    (e : ∀ y r z T, Ever T (Ready · K y r z) → mean (lawWith (ro laws₅) (F (r, z)) T) (fun a => φ a.1) ≤ G y) :
    mean (lawWith (ro laws₅) ((relayed st 2).serve (model₅ π D test own binds R₀ Qa Qs Qr).answer z >>= F) fun _ => none) (fun a => φ a.1) ≤
      mean (drawing (summed Γ.ρ Γ.ρ.N)) G := by
  rw [relayed_succ, serve_seq, LawfulMonad.bind_assoc, mean_lawWith_seq, mean_lawWith_serve, mean_summed]
  refine mean_le _ fun r hr => ?_
  have two := (net_ever (P := fun _ => True) (S := fun g r z => ∃ b, Opened g K b r z) (fun _ _ => trivial)
    (fun g _ => two_rounds s sure inj pos h quiet blank) r hr).2
  have fresh : Fresh 1 r.2.2 := fresh_net (only_bind (only_map (only_everyone (fun _ => fine_keygen) _)) fun _ => only_next fun _ => le_rfl) (fun _ _ => rfl) r hr
  obtain ⟨_, -, b, o⟩ := two.some laws₅
  replace two : Ever r.2.2 (Opened · K b r.1 r.2.1) := two.mono fun g ⟨_, _, c⟩ => o.unique s c ▸ c
  refine (early b.ahead _ φ r.2.2).trans_le ?_
  rw [← law_ahead (b := b) fresh]
  refine mean_mono _ fun a ha => ?_
  have made := (sat_ever (S := fun g m => b.made g = m) two (fun g _ => gives_ahead.sat rfl) a ha).2
  rw [mean_lawWith_seq, mean_lawWith_serve]
  refine ((third_round un made).and (fresh_net (k := 5) (only_next fun _ => le_rfl) (fresh_run only_ahead (fresh.mono (by omega)) a ha))) _ _
    fun ψ w ⟨⟨k, three⟩, fresh⟩ => ?_
  let p := (recorded b.cms b.coins (firsts (w.1.1 2)) fun l => (runOf w.1.2 w.2.1 l).2.op).serve (model₅ π D test own binds R₀ Qa Qs Qr).answer w.2.1
  refine (early (p >>= fun x => pairs x.1.2.1 a.1.root) _ φ w.2.2).trans_le (le_of_le_of_eq (mean_mono _ fun c hc => e (_, _, fun p q => c.1 (p, q)) _ _ _ ?_)
    (mean_sat (fresh_run (only_serve (only_recorded (by omega)) only_answer _) fresh) fun x T f => law_pairs _ _ f fun K => G (a.1.a, widen a.1.d ψ, K)))
  refine (sat_ever (S := fun g (x : Party Γ.ρ × Party Γ.ρ → B32) => ∀ p q, p ≤ q → x (p, q) = val g (.pair (noted g b.cms b.coins (firsts (w.1.1 2))
    fun l => (runOf w.1.2 w.2.1 l).2.op).2.1 {p, q} (a.1.root {p, q}))) (three.and (made.keep k))
    (fun g _ => sat_bind.2 (sat_serve.2 (gives_recorded.sat (sat_pairs _ _)))) c hc).2.mono fun g ⟨⟨t, _, m⟩, x⟩ => ⟨b, ψ, t, by rw [m], by rw [m], ?_⟩
  rwa [← m] at x

/-! ## The set-up -/
omit [Inhabited π.kem.CT]
def Crew.state (K : Crew Γ π) (D : Draws Γ.Δ Γ.R) (i : Party Γ.ρ) : State₅ π D := (K.secret i, fun _ => (none, {}), {}, fun _ => none)
def Crew.held (K : Crew Γ π) (C : Finset (Party Γ.ρ)) : Held₅ π D test own binds := fun i => if i ∈ C then some (K.state D i) else none
def Crew.start (K : Crew Γ π) (C : Finset (Party Γ.ρ)) : Conf π D test own binds := ⟨⟨(), C.toList.map .corrupt⟩, K.state D, { keys := K.listed }⟩
variable {C : Finset (Party Γ.ρ)}
theorem full_start (i) : full (test := test) (own := own) (binds := binds) (K.held C) (K.start C) i = K.state D i := by
  unfold full Crew.held; split <;> rfl
theorem quiet_start (i run x o n) : .step i run x o n ∉ (K.start C : Conf π D test own binds).log.events := by simp [Crew.start]
theorem calm_start (v) : Calm K v (K.held C) (K.start C : Conf π D test own binds) :=
  ⟨fun i => by simp [Crew.held, Crew.start, Log.Corrupt], rfl, fun i => by rw [full_start]; rfl,
    fun _ _ _ _ _ m => (quiet_start _ _ _ _ _ m).elim⟩
theorem mean_play (A : Adversary (scheme₅ π D test own binds) α) (W : α × Conf π D test own binds → OnHash Γ π β) (φ) :
    mean ((Env.random laws₅).law (M.play C A >>= W)) φ = mean (Env.closed.law (each Γ.ρ.N fun _ => π.sig.keygen)) fun id =>
      mean (Env.closed.law (each Γ.ρ.N fun _ => π.kem.keygen)) fun kem => let K : Crew Γ π := ⟨id, kem⟩
        mean (lawWith (ro laws₅) ((A ((), K.held C)).serve M.answer (K.start C) >>= W) fun _ => none) fun a => φ a.1 := by
  rw [Env.mean_law]
  refine (mean_pure ..).trans ?_
  simp only [Model.play, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, each_closed]
  exact (mean_closed_seq ..).trans (mean_congr _ fun id _ => mean_closed_seq ..)
theorem mean_apart (N) (G : Prop → ℝ≥0∞) : mean (apart π N) G = mean (Env.closed.law (each N fun _ => π.sig.keygen)) fun id =>
    mean (Env.closed.law (each N fun _ => π.kem.keygen)) fun kem => G (Injective (id · |>.1) ∧ Injective (kem · |>.1)) := by
  simp only [apart, closed_bind, mean_bind, Env.law_pure, mean_pure]
theorem sure_keys (sure : Sure π) (id : ∀ i, K.id i ∈ (Env.closed.law π.sig.keygen).support) (kem : ∀ i, K.kem i ∈ (Env.closed.law π.kem.keygen).support) :
    K.Sure := by
  refine ⟨fun i => sure.1 _ (id i), fun i c m => ?_⟩
  have zero := ((ENNReal.toReal_eq_zero_iff _).1 sure.2).resolve_right (PMF.apply_ne_top _ _)
  rw [← mean_ind_true] at zero
  refine not_not.1 ((mean_ind_eq_zero _ fun a => a).1 zero _ ?_)
  simp only [closed_bind, PMF.mem_support_bind_iff, Env.law_pure, PMF.mem_support_pure_iff]
  exact ⟨_, kem i, c, m, rfl⟩
variable [Inhabited π.kem.CT]
theorem idle_next {H : Host Γ π u} {t s l} {r : Hist π D test own binds} (h : Tied r.2 z ∧ Idle (full r.2 z l)) :
    Sat (net H (model₅ π D test own binds R₀ Qa Qs Qr)) (next s r) (z, t) fun a w => Tied a.2 w.1 ∧ Idle (full a.2 w.1 l) :=
  sat_map.2 (idle_round (v := fun l => match r.1 s l with | .one cm _ => cm | _ => 0) (fun _ => by rcases s with _ | _ | _ | _ <;> trivial) h)
/-- If two listed keys are equal, no party starts a run. -/
theorem idle_start {H : Host Γ π u} {t} (l) (clash : ¬ K.Apart) (pos : 0 < R₀) :
    Sat (net H (model₅ π D test own binds R₀ Qa Qs Qr)) (relayed (K.held C) 2) (K.start C, t) fun a w => Tied a.2 w.1 ∧ Idle (full a.2 w.1 l) := by
  refine Sat.bind (Sat.bind (sat_map.2 ?_) fun _ _ => idle_next) fun _ _ => idle_next
  refine ((calm_start 0).round_via (L := .pure ()) (x := fun _ => .inl (.keygen ⟨Γ.ρ.T, univ, 0⟩ 0)) (fun _ => trivial) (letting_keygen pos quiet_start)
    (fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial) _ (fun _ => control_keygen ..) (fun _ _ _ r f _ _ => r.1 = none ∧ Blank f)
    (fun _ _ _ _ _ _ _ _ _ => id) fun i bad reg _ _ => ?_).sat.mono fun _ _ ⟨_, c⟩ => ⟨c.1.tied, c.2.2 l⟩
  rw [if_neg clash]
  exact via_pure fun _ => ⟨rfl, trivial, rfl, by rw [folder, full_start]; exact ⟨rfl, rfl⟩⟩
/-- **The whole game.** A network that relays three rounds and goes on with `tail` runs beside the verdict on the keys and a draw of matrix, deal and pair keys. -/
theorem whole (s : Sizes Γ.ρ) (un : Unweighted Γ.Δ) (pos : 0 < R₀) (sure : Sure π) (tail : Hist π D test own binds → Net π D test own binds α)
    (W : α × Conf π D test own binds → OnHash Γ π β) (φ : β → ℝ≥0∞) (G : Prop → Drawn Γ.ρ → ℝ≥0∞)
    (good : ∀ (K : Crew Γ π) y r z T, K.Sure → Ever T (Ready · K y r z) →
      mean (lawWith (ro laws₅) ((tail r).serve (model₅ π D test own binds R₀ Qa Qs Qr).answer z >>= W) T) (fun a => φ a.1) ≤ G True y)
    (clash : ∀ y r z T l, Tied r.2 z ∧ Idle (full r.2 z l) →
      mean (lawWith (ro laws₅) ((tail r).serve (model₅ π D test own binds R₀ Qa Qs Qr).answer z >>= W) T) (fun a => φ a.1) ≤ G False y) :
    mean ((Env.random laws₅).law ((model₅ π D test own binds R₀ Qa Qs Qr).play C (fun x => relayed x.2 2 >>= tail) >>= W)) φ ≤
      mean (apart π Γ.ρ.N) fun ok => mean (drawing (summed Γ.ρ Γ.ρ.N)) (G ok) := by
  rw [mean_play, mean_apart]
  refine mean_mono _ fun id a => mean_mono _ fun kem b => ?_
  let K : Crew Γ π := ⟨id, kem⟩
  have sure : K.Sure := sure_keys sure (each_support a) (each_support b)
  dsimp only
  rw [serve_seq, LawfulMonad.bind_assoc]
  by_cases inj : K.Apart
  · rw [eq_true (show Injective (id · |>.1) ∧ Injective (kem · |>.1) from inj)]
    exact frame s un sure inj pos calm_start quiet_start (fun i => by rw [folder, full_start]; exact ⟨rfl, rfl⟩) _ φ _ fun y r z T => good K y r z T sure
  · rw [eq_false (show ¬ (Injective (id · |>.1) ∧ Injective (kem · |>.1)) from inj), mean_lawWith_seq, mean_lawWith_serve]
    exact mean_le _ fun r hr => le_mean _ fun y _ => clash y _ _ _ ⟨0, s.pos.trans_le s.le⟩ (idle_start _ inj pos r hr)

end Glaze.Game.Generated.Runs
