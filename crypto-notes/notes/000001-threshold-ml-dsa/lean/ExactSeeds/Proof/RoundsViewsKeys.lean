import ExactSeeds.Proof.RoundsViewsOne
/-! # The simulation of batches in rounds, on the views under many keys

A list of states of the simulation, one for each key, fixes a distribution on states of the game. The hidden values of different
keys are independent, so those of the key that a move names may be drawn first. -/
noncomputable section
namespace ExactSeeds.Proof.Batch
open Classical Finset Function ExactSeeds.Protocol ExactSeeds.Batch
open Common hiding law
open Keys (KeyAsk KeyAnswer KeyRec own)
open scoped ENNReal

variable {W : World} {Γ : Profile} {G : Program Γ.N} {Δ : Dealing G} {C : Finset (Fin Γ.N)} {cap : ℕ}
  {E : Type} {g : (x : W.Q) → E → PMF (W.R x × E)}

/-- A key with a state of the simulation. -/
structure KeyLate (Δ : Dealing G) where (a : Rho × Mat) (s : Pair) (fate : Option Bool) (t : Late Δ)
def KeyLate.real (y : KeyLate Δ) (v : Hid Δ) : KeyRun Γ Δ := ⟨y.a, y.s, y.fate, y.t.d, y.t.store v⟩
def KeyLate.seat (y : KeyLate Δ) : Seat Γ Δ := ⟨y.a.2, y.fate.getD false, y.t.d, y.t.os⟩
def KeyLate.record (y : KeyLate Δ) : KeyRec Γ Δ.rule := ⟨y.a, y.s, y.fate, y.t.st⟩
/-- The states of the game. -/
def reals : List (KeyLate Δ) → PMF (List (KeyRun Γ Δ))
  | [] => .pure []
  | y :: l => y.t.hid.bind fun v => (reals l).map (y.real v :: ·)
theorem reals_support {ts : List (KeyLate Δ)} {ks : List (KeyRun Γ Δ)} (h : ks ∈ (reals ts).support) :
    ks.length = ts.length ∧ ks.map (·.now.1) = (ts.map KeyLate.seat).map (·.now.1) ∧
      (ks.map fun y => (⟨y.a, y.s, y.fate, wires Γ Δ y.now.2⟩ : KeyRec Γ Δ.rule)) = ts.map KeyLate.record := by
  induction ts generalizing ks with
  | nil => obtain rfl := (PMF.mem_support_pure_iff _ _).1 h; exact ⟨rfl, rfl, rfl⟩
  | cons y l ih =>
    obtain ⟨v, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
    obtain ⟨a, b, c⟩ := ih hw
    exact ⟨congrArg (· + 1) a, congrArg (y.t.d :: ·) b, congrArg (y.record :: ·) c⟩
theorem mean_reals_set {ts : List (KeyLate Δ)} {k : ℕ} (hk : k < ts.length) (y : KeyLate Δ) (F : List (KeyRun Γ Δ) → ℝ≥0∞) :
    mean (reals (ts.set k y)) F = mean (reals ts) fun ks => mean y.t.hid fun v => F (ks.set k (y.real v)) := by
  induction ts generalizing k F with
  | nil => exact absurd hk (Nat.not_lt_zero _)
  | cons x l ih =>
    cases k with
    | zero => simp only [List.set_cons_zero, reals, mean_bind, mean_map, mean_const]; exact mean_comm ..
    | succ k =>
      simp only [List.set_cons_succ, reals, mean_bind, mean_map]
      exact congrArg _ (funext fun v => ih (Nat.lt_of_succ_lt_succ hk) _)
theorem mean_reals_new (ts : List (KeyLate Δ)) (a s) (F : List (KeyRun Γ Δ) → ℝ≥0∞) :
    mean (reals (ts ++ [⟨a, s, none, Late.first Δ⟩])) F = mean (reals ts) fun ks => F (ks ++ [⟨a, s, none, firstReal Γ Δ⟩]) := by
  induction ts generalizing F with
  | nil => simp only [List.nil_append, reals, mean_bind, mean_map, mean_pure]; exact mean_pure' (Late.first Δ).γ _
  | cons x l ih =>
    simp only [List.cons_append, reals, mean_bind, mean_map]
    exact congrArg _ (funext fun v => ih _)
/-- The hidden values of one key may be drawn last. -/
theorem mean_reals_at {ts : List (KeyLate Δ)} {k : ℕ} {y : KeyLate Δ} (h : ts[k]? = some y)
    {F F₁ : List (KeyRun Γ Δ) → ℝ≥0∞} (e : ∀ ks : List (KeyRun Γ Δ), k < ks.length →
      (mean y.t.hid fun v => F (ks.set k (y.real v))) = F₁ ks) : mean (reals ts) F = mean (reals ts) F₁ := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 h
  conv_lhs => rw [← List.set_getElem_self hk, mean_reals_set hk]
  exact mean_congr _ fun ks hs => e ks ((reals_support hs).1 ▸ hk)

variable (W C cap) in
/-- The simulator for many keys and the keys below it, as one host. -/
def keysServed (x : W.Q ⊕ KeyMove Γ Δ) (u : List (Seat Γ Δ) × List (KeyRec Γ Δ.rule)) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (keySimulator W Γ Δ x u.1).serve (own W Γ Δ.rule C cap) u.2
theorem keysServed_under (slots : G.slots = Γ.σ) {l : List (Seat Γ Δ)} {ks : List (KeyRec Γ Δ.rule)} {k : ℕ} {a s d os st}
    (hl : l[k]? = some ⟨a.2, true, d, os⟩) (hk : ks[k]? = some ⟨a, s, some true, st⟩) (x : Move Δ) :
    keysServed W C cap (.inr (.under k x)) (l, ks) =
      (fun r => (.inr r.1, l.set k ⟨a.2, true, r.2.1, r.2.2.1⟩, ks.set k ⟨a, s, some true, r.2.2.2⟩)) <$>
        steps a.2 (served W Γ Δ C cap (a, image a.2 s) s) (.inr x) (d, os, st) := by
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 hk
  have same : ks = ks.set k ⟨a, s, some true, st⟩ := by rw [← e, List.set_getElem_self]
  simp only [keysServed, keySimulator, hl, serve_map, serve_via, Functor.map_map]
  rw [same, ← serve_abs (fun st => ks.set k ⟨a, s, some true, st⟩) (h := parties W Γ Δ C cap (a, image a.2 s) s), steps_serve]
  · simp only [Functor.map_map, List.set_set]; rfl
  · rintro (y | y) st
    · simp [own, host, Functor.map_map]
    · simp only [askKeys, serve_map, serve_call, own, List.getElem?_set_self lt, ← slots, List.set_set, map_bind, map_pure]
      rfl

section Step
variable (hG : Suits Γ G) {ts : List (KeyLate Δ)} (h : ∀ y ∈ ts, Inv y.a.2 y.t)
include hG h
/-- Each step carries tests that agree to equal means. -/
theorem keys_step (x : W.Q ⊕ KeyMove Γ Δ) (F F') (hF : ∀ a ts e, (∀ y ∈ ts, Inv y.a.2 y.t) →
      (mean (reals ts) fun ks => F ((a, ks), e)) = F' ((a, ts.map KeyLate.seat, ts.map KeyLate.record), e)) (e : E) :
    (mean (reals ts) fun ks => mean (lawWith g (holders W Γ Δ C cap x ks) e) F) =
      mean (lawWith g (keysServed W C cap x (ts.map KeyLate.seat, ts.map KeyLate.record)) e) F' := by
  have set {k : ℕ} {y : KeyLate Δ} (hk : ts[k]? = some y) (fate t) (i : Inv y.a.2 t) (a e) :
      (mean (reals ts) fun ks => mean t.hid fun v => F ((a, ks.set k ⟨y.a, y.s, fate, t.d, t.store v⟩), e)) =
        F' ((a, (ts.map KeyLate.seat).set k ⟨y.a.2, fate.getD false, t.d, t.os⟩,
          (ts.map KeyLate.record).set k ⟨y.a, y.s, fate, t.st⟩), e) := by
    have := hF a (ts.set k ⟨y.a, y.s, fate, t⟩) e fun z hz => (List.mem_or_eq_of_mem_set hz).elim (h z) fun c => c ▸ i
    rwa [mean_reals_set (List.getElem?_eq_some_iff.1 hk).1, List.map_set, List.map_set] at this
  have none {k : ℕ} (hk : ts[k]? = none) {ks} (hs : ks ∈ (reals ts).support) : ks[k]? = none := by
    rwa [List.getElem?_eq_none_iff, (reals_support hs).1, ← List.getElem?_eq_none_iff]
  have keep {k : ℕ} {y : KeyLate Δ} (hk : ts[k]? = some y) {α : Type} (f : KeyLate Δ → α) : (ts.map f).set k (f y) = ts.map f := by
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hk
    rw [← List.map_set, List.set_getElem_self]
  rcases x with y | (_ | k | k | ⟨k, x⟩)
  · simp only [holders, keysServed, keySimulator, serve_map, serve_call, own, mean_lawWith_map]
    exact (mean_comm ..).trans (congrArg _ (funext fun r => hF _ ts _ h))
  · simp only [holders, keysServed, keySimulator, askKeys, serve_map, serve_call, own, mean_lawWith_map, mean_lawWith_seq,
      mean_lawWith_pure]
    refine (mean_comm ..).trans (congrArg _ (funext fun a => (mean_comm ..).trans (congrArg _ (funext fun s => ?_))))
    have := hF (.inl (.key (a.1, image a.1.2 s.1))) (ts ++ [⟨a.1, s.1, .none, Late.first Δ⟩]) s.2 fun y hy =>
      (List.mem_append.1 hy).elim (h y) fun c => List.mem_singleton.1 c ▸ inv_first _
    rwa [mean_reals_new, List.map_append, List.map_append] at this
  all_goals rcases hk : ts[k]? with _ | y
  · simp only [keysServed, keySimulator, askKeys, serve_map, serve_call, own, List.getElem?_map, hk, Option.map_none, map_pure,
      mean_lawWith_pure]
    exact (mean_congr _ fun ks hs => by simp only [holders, none hk hs, mean_lawWith_pure]).trans (hF _ ts e h)
  · have i := h y (List.mem_of_getElem? hk)
    have k₁ := keep hk KeyLate.seat
    have k₂ := keep hk KeyLate.record
    obtain ⟨a, s, _ | b, t⟩ := y
    all_goals simp only [keysServed, keySimulator, askKeys, serve_map, serve_call, own, List.getElem?_map, hk, Option.map_some,
      KeyLate.record, map_pure, mean_lawWith_pure]
    · refine (mean_reals_at hk fun ks lt => ?_).trans ((set hk (some false) t i (.inl (.secret s)) e).trans (by rw [← k₁]; simp; rfl))
      simp only [holders, List.getElem?_set_self lt, KeyLate.real, List.set_set, mean_lawWith_pure]
    · refine (mean_reals_at hk fun ks lt => ?_).trans ((set hk (some b) t i (.inl .refused) e).trans (by rw [← k₁, ← k₂]; simp; rfl))
      simp only [holders, List.getElem?_set_self lt, KeyLate.real, mean_lawWith_pure]
  · simp only [keysServed, keySimulator, askKeys, serve_map, serve_call, own, List.getElem?_map, hk, Option.map_none, map_pure,
      mean_lawWith_pure, reduceCtorEq, if_false]
    exact (mean_congr _ fun ks hs => by simp only [holders, none hk hs, mean_lawWith_pure]).trans (hF _ ts e h)
  · have i := h y (List.mem_of_getElem? hk)
    have k₁ := keep hk KeyLate.seat
    have k₂ := keep hk KeyLate.record
    obtain ⟨a, s, _ | b, t⟩ := y
    all_goals simp only [keysServed, keySimulator, askKeys, serve_map, serve_call, own, List.getElem?_map, hk, Option.map_some,
      KeyLate.record, map_pure, mean_lawWith_pure]
    · refine (mean_reals_at hk fun ks lt => ?_).trans ((set hk (some true) t i (.inl .done) e).trans ?_)
      · simp only [holders, List.getElem?_set_self lt, KeyLate.real, List.set_set, mean_lawWith_pure]
      · rw [if_pos trivial, List.modify_eq_set_getElem?, List.getElem?_map, hk]; rfl
    · refine (mean_reals_at hk fun ks lt => ?_).trans ((set hk (some b) t i (.inl .refused) e).trans (by rw [← k₁, ← k₂]; simp; rfl))
      simp only [holders, List.getElem?_set_self lt, KeyLate.real, mean_lawWith_pure]
  · simp only [keysServed, keySimulator, serve_pure, List.getElem?_map, hk, Option.map_none, map_pure, mean_lawWith_pure]
    exact (mean_congr _ fun ks hs => by simp only [holders, none hk hs, mean_lawWith_pure]).trans (hF _ ts e h)
  · have i := h y (List.mem_of_getElem? hk)
    have k₁ := keep hk KeyLate.seat
    have k₂ := keep hk KeyLate.record
    by_cases c : y.fate = some true
    · obtain ⟨a, s, _, t⟩ := y
      obtain rfl := c
      rw [keysServed_under hG.2.2.1 (by rw [List.getElem?_map, hk]; rfl) (by rw [List.getElem?_map, hk]; rfl), mean_lawWith_map]
      refine Eq.trans ?_ (tied_steps (g := g) (C := C) (cap := cap) (pk := (a, image a.2 s)) (s := s) hG.2.1 (small_of_suits hG) i (.inr x)
        (fun r => mean (reals ts) fun ks => F ((.inr r.1.1, ks.set k ⟨a, s, some true, r.1.2⟩), r.2)) _
        (fun x t' e i' => (mean_comm ..).trans (set hk (some true) t' i' (.inr x) e)) e)
      refine (mean_reals_at hk (F₁ := fun ks => mean t.hid fun v => mean (lawWith g (steps a.2 (circuits W Γ Δ C cap (a, image a.2 s) s)
        (.inr x) (t.d, t.store v)) e) fun r => F ((.inr r.1.1, ks.set k ⟨a, s, some true, r.1.2⟩), r.2)) fun ks lt => ?_).trans
        ((mean_comm ..).trans (congrArg _ (funext fun v => mean_comm ..)))
      simp only [holders, List.getElem?_set_self lt, KeyLate.real, List.set_set, mean_lawWith_seq, mean_lawWith_pure]
    · obtain ⟨a, s, _ | _ | _, t⟩ := y
      all_goals try exact (c rfl).elim
      all_goals
        simp only [keysServed, keySimulator, serve_pure, List.getElem?_map, hk, Option.map_some, KeyLate.seat, Option.getD, map_pure,
          mean_lawWith_pure]
        refine (mean_reals_at hk fun ks lt => ?_).trans ((set hk _ t i (.inl .refused) e).trans (by rw [← k₁, ← k₂]; simp; rfl))
        simp only [holders, List.getElem?_set_self lt, KeyLate.real, mean_lawWith_pure]
end Step
end ExactSeeds.Proof.Batch

namespace ExactSeeds.Proof
open Common ExactSeeds.Batch Batch
theorem keysViews : KeysViews := fun W Γ G Δ C cap α B h E g e => ext_mean fun φ => by
  have key := mean_kernel (under g (holders W Γ Δ C cap)) (under g (keysServed W C cap))
    (fun u : List (KeyLate Δ) × E => (reals u.1).map (·, u.2)) (fun u => ((u.1.map KeyLate.seat, u.1.map KeyLate.record), u.2))
    (fun u => ∀ y ∈ u.1, Inv y.a.2 y.t) (fun x F F' hF u hu => by
      simp only [under, mean_map] at hF ⊢
      exact keys_step h hu x _ _ (fun a ts e i => hF a (ts, e) i) u.2)
    (fun r => φ ((r.1, r.2.1.map (·.now.1), r.2.1.map fun y => ⟨y.a, y.s, y.fate, wires Γ Δ y.now.2⟩), r.2.2))
    (fun r => φ ((r.1, r.2.1.1.map (·.now.1), r.2.1.2), r.2.2))
    (fun a u _ => by
      rw [mean_map]
      exact (mean_congr _ fun ks hs => by rw [(reals_support hs).2.1, (reals_support hs).2.2]).trans (mean_const ..))
    B ([], e) nofun
  rw [keysInRounds, keysOverIdeal, serve_serve_pair, mean_lawWith_map, mean_lawWith_map, mean_lawWith_map, mean_lawWith_serve,
    mean_lawWith_serve]
  simp only [reals, mean_map, mean_pure] at key
  exact key
end ExactSeeds.Proof
