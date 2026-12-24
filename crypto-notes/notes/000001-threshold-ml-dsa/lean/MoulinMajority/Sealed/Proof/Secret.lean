import MoulinMajority.Sealed.Proof.SecretSilent
import MoulinMajority.Sealed.Proof.More
import MoulinMajority.Sealed.Proof.Joined
import MoulinMajority.Sealed.Proof.CoreTop
/-! # Keys and shares: the five steps that read the output, and the claims -/
noncomputable section
namespace MoulinMajority.Sealed
open Classical Function Common Common.Threshold Common.Hop Shared.Games Moulin Moulin.Proof
open MoulinMajority.Sessions (mine Room Shares)
open MoulinMajority.Approvals (pubs)
open Moulin.Proof.Box (Ora X Finds)
variable {G : Setup} {V : Type} {D : Form G V}

def sighted : Guess → Seats D → X Bool
  | .key no x, s => s.log.pub.1[no]?.elim (pure false) fun key => .ask (Ora.a key.rho) fun A => .ret (decide (Finds A key.t x ∧ Budget s.log))
  | .modP no x, s => pure (decide ((∃ y ∈ s.recs[no]?, x = both fun k => (y.2.2 k).1) ∧ Budget s.log))
  | .modQ no x, s => pure (decide ((∃ y ∈ s.recs[no]?, ∀ k, x k = (y.2.2 k).2) ∧ Budget s.log))
def naming (D : Form G V) : Pick D Guess Win := fun a l b => a.win (placeIn b.log.pub.1 l.2.2)
theorem pure_le {a b : Prop} {_ : Decidable a} {_ : Decidable b} (h : a → b) : (PMF.pure (decide a)) true ≤ (PMF.pure (decide b)) true := by
  by_cases u : a
  · simp [u, h u]
  · simp [u]
theorem Holds.kept {g : Config (layered D)} {l : Shares G} (e : ∀ i, (g.state i).1.1 = mine l i) {no P} (h : Holds g no P) : ∃ y ∈ l[no]?, P y.2.2 := by
  obtain ⟨i, -, y, m, ey, p⟩ := h
  rw [e, mine, Option.mem_def, List.getElem?_map, Option.map_eq_some_iff] at m
  obtain ⟨x, m, rfl⟩ := m
  refine ⟨x, m, ?_⟩
  by_cases c : x.1 = i
  · rwa [if_pos c] at p
  · rw [if_neg c] at ey; exact (c ey).elim
theorem sighted_opens (A) : exposure D A ≤ (keyed G).chance ((worldBy D sighted).run A) := by
  refine opens_by _ (fun g a c s e st => ?_) A
  cases a with
  | key no x =>
    simp only [found, sighted, ← e]
    cases c.log.pub.1[no]? with
    | none => exact (PMF.pure_apply_of_ne _ _ (by simp)).trans_le zero_le
    | some key => exact pure_le id
  | modP no x => exact pure_le fun u => ⟨u.1.kept fun i => (st i).1, e ▸ u.2⟩
  | modQ no x => exact pure_le fun u => ⟨u.1.kept fun i => (st i).1, e ▸ u.2⟩
theorem sighted_lost (o : (z : Ora) → z.Ans) (a : Guess) (s : Seats D) (b : ¬ Budget s.log) : fixed o (sighted a s) true = 0 := by
  cases a with
  | key no x =>
    simp only [sighted]
    cases s.log.pub.1[no]? with
    | none => exact PMF.pure_apply_of_ne _ _ (by simp)
    | some key => exact PMF.pure_apply_of_ne _ _ (by simp [b])
  | modP no x => exact PMF.pure_apply_of_ne _ _ (by simp [b])
  | modQ no x => exact PMF.pure_apply_of_ne _ _ (by simp [b])
/-- The kept share number no stands at its place among all stored shares. -/
theorem place_at {l : Shares G} {keep : KeyInfo → Bool} {no y} (h : (l.filter (keep ·.2.1))[no]? = some y) :
    l[placeIn ((l.filter (keep ·.2.1)).map (·.2.1)) (l.map fun y => (y.1, y.2.1)) no]? = some y := by
  have e : ((l.map fun y => (y.1, y.2.1)).zipIdx.filter (·.1.2 ∈ (l.filter (keep ·.2.1)).map (·.2.1))) =
      (l.zipIdx.filter (keep ·.1.2.1)).map (Prod.map (fun y => (y.1, y.2.1)) id) := by
    rw [List.zipIdx_map, List.filter_map]
    refine congrArg _ (List.filter_congr fun x m => ?_)
    have m := List.fst_mem_of_mem_zipIdx m
    rw [Bool.eq_iff_iff]
    simp only [comp, Prod.map, decide_eq_true_eq, List.mem_map, List.mem_filter]
    exact ⟨fun ⟨z, u, v⟩ => v ▸ u.2, fun u => ⟨x.1, ⟨m, u⟩, rfl⟩⟩
  have f : l.filter (keep ·.2.1) = (l.zipIdx.filter (keep ·.1.2.1)).map Prod.fst := by
    conv_lhs => rw [← List.zipIdx_map_fst 0 l, List.filter_map]
    rfl
  rw [placeIn, e, List.getElem?_map]
  rw [f, List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨x, hx, rfl⟩ := h
  rw [hx]
  exact List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 (List.mem_of_getElem? hx)).1
theorem sighted_ends (o : (z : Ora) → z.Ans) (a : Guess) (w : Core.Both D) (m) (J : w.Static m) (x y) :
    fixed o (sighted a w.S) true ≤ fixed o (KeyOnly.stock true true (naming D a (x, y, pubs w.z) w.B) w.z.2) true := by
  obtain ⟨keep, ek⟩ := J.keep
  have pub : w.B.log.pub.1 = w.S.recs.map (·.2.1) := by rw [J.pub, J.kept, List.map_map]; rfl
  have at' {no y} (h : w.S.recs[no]? = some y) : w.z.2.stored[placeIn w.B.log.pub.1 (pubs w.z) no]? = some y := by
    rw [pub, ek]; rw [ek] at h; exact place_at h
  cases a with
  | key no x =>
    simp only [sighted, J.log, pub, List.getElem?_map]
    cases h : w.S.recs[no]? with
    | none => exact (PMF.pure_apply_of_ne _ _ (by simp)).trans_le zero_le
    | some y =>
      simp only [naming, Guess.win, KeyOnly.stock, adversaryWins, at' h, Option.elim, Option.map, KeyOnly.Counts, decide_true, Bool.and_true]
      exact pure_le (·.1)
  | modP no x =>
    simp only [naming, Guess.win, KeyOnly.stock, adversaryWins, KeyOnly.Counts, decide_true, Bool.and_true]
    exact pure_le fun ⟨⟨y, h, u⟩, _⟩ => ⟨y, at' h, u⟩
  | modQ no x =>
    simp only [naming, Guess.win, KeyOnly.stock, adversaryWins, KeyOnly.Counts, decide_true, Bool.and_true]
    exact pure_le fun ⟨⟨y, h, u⟩, _⟩ => ⟨y, at' h, u⟩
theorem secret_ends (hG : G.Ok) {n₀ M₀ S₀ M A} (room : Room D.driver n₀ M₀ S₀ M) (hM : Common.Sends Threshold.Move.isOracle A M) :
    Ends (exposure D A) sighted (naming D) (KeyOnly.stock true true) A :=
  ⟨sighted_opens A, guarded_by _ A, Core.books_by sighted_lost (fun o a w m J _ _ => sighted_ends o a w m J.static _ _) Core.all_steps (fun _ _ h => h.mono (Nat.le_succ _)) hG room hM,
    Naming.names_by G _, game_by _ _ A⟩
theorem bound_once (A : Threshold.Adversary (layered D) Guess) (pre : Bytes) {e : ℝ} (e0 : 0 ≤ e) :
    KeyOnly.bound G true ((exposing D).run A) e ≤ loss G fun κ => resigned G ((exposing D).run A) pre κ + e := by
  unfold KeyOnly.bound loss
  refine add_le_add le_rfl (Finset.sum_le_sum fun κ _ => add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ?_ ?_ (by norm_num)) (by norm_num)) le_rfl)
  · exact add_nonneg (add_nonneg (KeyOnly.nma_nonneg _) (KeyOnly.recover_nonneg _)) e0
  · exact add_le_add ((add_le_add ((Forms.nma_eq _).trans (Silent.first_term_zero κ A)).le (Forms.recover_le _ pre)).trans_eq (zero_add _)) le_rfl
theorem secretCounted : SecretCounted := fun _ _ D _ _ _ _ _ _ hG room hA hM => counted_by (naming D) hG room hA hM
theorem secret_holds : Secret := fun G V D n₀ M₀ S₀ n M pre A ⟨ok, room, s, c⟩ a m => by
  intro _
  have k := secretCounted G V D n₀ M₀ S₀ n M A ok room a m
  refine (add_of_near (near_by (eight Core.toBooks) ok room (mono_counted n) (collide_counted _ _ (by positivity)) ((tools.meets _ _ _ _ _).1 A n a) m
    (secret_ends ok room m)) (chance_nonneg ..)).trans (add_le_add ?_ le_rfl)
  have e0 (a b : ℕ) : (0 : ℝ) ≤ fixedPoint a b := by unfold fixedPoint; positivity
  exact (KeyOnly.againstClassical G _ _ _ ok s c k.1 k.2 true).1.trans (bound_once (e := fixedPoint (n + n₀ + own G M) (moves M₀ M)) _ pre (e0 _ _))
theorem wins_on_mu {n₀ M₀ S₀ n d k M} {A : Threshold.Adversary (layered D) Guess} (f : Fits D n₀ M₀ S₀ (n + d + k) M)
    (hv : (Gains.quantum n d k).Bounds Threshold.Move.isOracle A) (m : Common.Sends Threshold.Move.isOracle A M) :
    (game (KeyOnly.stock true true)).chance ((exposing D).run A) ≤ KeyOnly.bound G true ((exposing D).run A)
      ((Gains.quantum n d k).search 1 (n₀ + own G M + 4096 * (moves M₀ M + 2)) (1 / 2 ^ 512)) := by
  obtain ⟨ok, room, hs, hn⟩ := f
  obtain ⟨hv', hS⟩ := unlayer_passes (pick := naming D) ok room m
  replace hv' : ((Gains.quantum n d k).under (max · 1) (n₀ + own G M)).Bounds Move.isOra _ := hv' _ hv
  replace hn : n + d + k + (n₀ + own G M) ≤ 2 ^ 258 := by omega
  generalize n₀ + own G M = c at hv' hn ⊢
  refine (KeyOnly.wins_of ok hs.1 hs.2.1 hs.2.2.1 (hs.2.2.2.trans (by norm_num)) _ _ hv' hS
    (e := (Gains.quantum n d k).search 1 (c + 4096 * (moves M₀ M + 2)) (1 / 2 ^ 512)) (fun j hj => ?_) (fun j hj => ⟨?_, ?_, ?_⟩) true).1
  · simp only [Gains.under, max_self, one_mul]
    exact search_le n d k (by positivity) (by omega)
  · simp only [Gains.under, max_self]; simp only [Gains.quantum]; unfold Moulin.Proof.Chain.eCell; positivity
  · have := KeyOnly.fresh_small (n := 1 * n + (j + c + 1 * k)) (by omega) hs.2.2.1
    simp only [Gains.under, max_self, one_mul c]; simp only [Gains.quantum]; exact_mod_cast this
  · simp only [Gains.under, max_self]; exact le_rfl
theorem secretQuantum : SecretQuantum := fun G V D n₀ M₀ S₀ n d k M pre A f caps m => by
  intro N v c
  have hv := (tools.meets _ _ _ _ Threshold.Move.isOracle).2 A n d k caps
  exact near_up (near_by (eight Core.toBooks) f.1 f.2.1 (mono_quantum n d k) (collide_quantum _ _ _ _ (by positivity)) hv m (secret_ends f.1 f.2.1 m)) le_rfl
    (add_le_add ((wins_on_mu f hv m).trans (bound_once _ pre (sq_nonneg _))) le_rfl)
theorem secretPointwise : SecretPointwise := fun G V D => ⟨(pointwise G V D).1, unlayer_profile (pick := naming D),
  fun n₀ M₀ S₀ M A hG room hM => unlayer_own (pick := naming D) (o := 1) (m := 0) hG _ (fun _ => le_rfl) (fun x w => by simpa using w) room.2.1 hM (by
    have := fee_le G M; have : fee G 1 0 0 * M ≤ fee G 1 0 1 * M := Nat.mul_le_mul_right _ (by unfold fee; omega); omega)⟩
def guessed (D : Form G V) : Goal (layered D) Guess := fun a g => do pure ((← found a g) ∧ Budget g.log)
theorem secretBorne : SecretBorne := fun G V D e A hG few => by
  have := countable_oracle (G := G)
  rw [adv_eq', show exposure D A = _ from adv_eq' (guessed D) A]
  refine on_le _ (fun _ c c' => c = c' ∧ Sound c) (fun g F F' h => avg_le_avg fun y m => h _ _ _ ⟨rfl, ?_⟩)
    (fun g x c c' F F' ⟨u, s⟩ h => u ▸ avg_le_avg fun y m => h _ _ _ ⟨rfl, (sound_step hG x s).support g y m⟩) (fun g f c c' ⟨u, s⟩ => ?_) A
  · refine Pay.support (w := fun _ => 0) (n := 0) (P := fun y : Start D × Config (layered D) => Sound y.2) (.map _ ?_) g y m
    exact Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ =>
      .ret ⟨fun j v => by obtain ⟨k, v, e⟩ := List.mem_map.1 v; cases e; exact Finset.mem_toList.1 v, fun _ _ _ v => (by cases v), fun _ _ _ _ _ _ _ _ v => by simp at v⟩
  · subst u
    simp only [guessed, _root_.map_bind, map_pure, fixed_bind, fixed_pure, PMF.bind_apply]
    refine ENNReal.tsum_le_tsum fun b => mul_le_mul' le_rfl ?_
    by_cases v : b ∧ Forked D c.log e
    · have : Budget c.log := fewHits G V D _ e hG s.1 fun i run x y t rid n l m =>
        have ok := s.2.2 _ _ _ _ _ _ _ _ m
        ⟨ok, v.2 _ _ _ _ _ _ _ _ m, few _ (ok.2.1.mono ok.1)⟩
      simp [v.1, v.2, this]
    · simp [v]
theorem secretLight : SecretLight := fun G κ B pre ok => (Forms.nma_same _ _ fun k =>
  ((((LightSimulator.claims G ok).2.2 κ).1 true).2.1 B _).bind fun _ => .refl _).symm
end MoulinMajority.Sealed
