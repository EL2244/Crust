import Common.OracleGames.Proof.Chains
import Rime.Estimates.Repair.Proof.KeyGeneration.CountTac
import Rime.Estimates.Repair.Proof.KeyGeneration.JoinIdle
import Rime.Estimates.Repair.Proof.KeyGeneration.Terms
open Common.Hop
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Repair.Still.Keygen.Join
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {w : ℕ}
theorem near_add {a b c x e d : ℝ} (h : Near a b x e) (l : b ≤ c + d) : Near a c x (e + d) := chains.2.2.1 _ _ _ _ _ _ _ (by linarith) le_rfl h
theorem near_near {a b c x x' e e' : ℝ} (h : Near a b x e) (h' : Near b c x' e') (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e) (he' : 0 ≤ e')
    (hx : 0 ≤ x') : Near a c (x + x') (e + e') := chains.2.1 _ _ _ _ _ _ _ hb (add_nonneg hc he') he hx h h'
theorem near_fin {a b x e y x' : ℝ} (ha : 0 ≤ a) (h : Near a b x e) (l : b + e ≤ y) (l' : x ≤ x') : a ≤ (√y + x') ^ 2 := by
  simpa using chains.2.2.2 _ _ _ _ ha (chains.2.2.1 a b y x x' e 0 (by linarith) l' h)
theorem hop_pos {v : Gains} (p : Pos v) (n b m s : ℕ) :
    0 ≤ v.hideX 1 n (b / 2 ^ s) ∧ 0 ≤ v.hideE 1 n (b / 2 ^ s) + m ^ 2 / (2 * 2 ^ s) :=
  ⟨((p 1 n).1 _ (by positivity)).1, add_nonneg ((p 1 n).1 _ (by positivity)).2.1 (by positivity)⟩
theorem near_hop {v : Gains} (p : Pos v) {n b m s : ℕ} {a l r x e : ℝ} (h : Near a l x e) (h' : Hop v n l r b m s) (hl : 0 ≤ l) (hr : 0 ≤ r)
    (he : 0 ≤ e) : Near a r (x + v.hideX 1 n (b / 2 ^ s)) (e + (v.hideE 1 n (b / 2 ^ s) + m ^ 2 / (2 * 2 ^ s))) ∧
    0 ≤ e + (v.hideE 1 n (b / 2 ^ s) + m ^ 2 / (2 * 2 ^ s)) :=
  ⟨near_near h h' hl hr he (hop_pos p ..).2 (hop_pos p n b m s).1, add_nonneg he (hop_pos p ..).2⟩
theorem pos_under {v : Gains} (p : Pos v) (c : ℕ → ℕ) (n : ℕ) : Pos (v.under c n) := fun _ _ => p _ _
theorem sq_le {a b x : ℝ} (h : a ≤ b) (hx : 0 ≤ x) : (√a + x) ^ 2 ≤ (√b + x) ^ 2 :=
  pow_le_pow_left₀ (by positivity) (by linarith [Real.sqrt_le_sqrt h]) 2
theorem hops_pos {v : Gains} (p : Pos v) (n : ℕ) : 0 ≤ ((hops G C').map fun x => v.hideX 1 n (x.1 / 2 ^ x.2.2)).sum :=
  List.sum_nonneg fun y hy => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy; exact (hop_pos p n x.1 0 x.2.2).1
theorem _root_.Rime.Estimates.Repair.Still.Keygen.grows (S : Solvers) : Grows S := by
  intro G T c C' ld w A v N x x' p h
  have := sum_le_sum (s := range G.W.qG) fun r hr => show S.run T c C' ld A (v.under id (calls G w N)) (calls G w N) (calls G w (calls G w N)) r (x r) ≤
    S.run T c C' ld A (v.under id (calls G w N)) (calls G w N) (calls G w (calls G w N)) r (x' r) from
      sq_le (by linarith [h r (mem_range.1 hr)]) (hops_pos (pos_under p _ _) _)
  simp only [Solvers.terms]
  linarith
theorem passed (tl : Tools) (h : Counts) (fit : Fit T C' ld w) {A : Attacker T} {v : Gains} {N : ℕ} (hv : v.Bounds Call.isOra A)
    (hN : Sends Call.isOra A N) (r : ℕ) : (v.under id (calls G w N)).Bounds Op.isOra ((upper C' ld T r).run A) ∧
      Sends Op.isOra ((upper C' ld T r).run A) (calls G w N) := by
  obtain ⟨pro, st⟩ := h G T C' ld w r fit
  have any (c) : (upper C' ld T r).Steps Call.isOra c (fun _ => True) (work G w) :=
    ⟨fun i => spends_of (Cost.any (Law.calls_iff.2 (st.first i)) c) (leaves_true _),
      fun x s o _ => spends_of (Cost.any (Law.calls_iff.2 (st.host x s o trivial)) c) (leaves_true _), fun a s _ => Cost.any (st.last a s trivial) c⟩
  have own (c) := (tl.owns _ _ _ _ _ _ _ _ (upper C' ld T r) _ c A N hN).1 _ _ (any c)
  have ne : Nonempty (upper C' ld T r).σ := ⟨(⟨fun _ => none, none, [], [], [], none, none, [], fun _ => T.empty, []⟩ : Up T)⟩
  have ps := tl.passes _ _ _ _ _ _ _ _ (upper C' ld T r) _ _ _ pro
  exact ⟨ps.1 ne A v _ (own _) hv, ps.2.1 A _ (own _)⟩
theorem no_star (tl : Tools) {A : Attacker T} {N : ℕ} (hN : Sends Call.isOra A N) (b : Op T → Bool) (hb : ∀ x, NoStar x → b x = false) :
    Law.Calls b ((upper C' ld T G.W.qG).run A ()) 0 := by
  have pro : (upper C' ld T G.W.qG).Profile Call.isOra (!b ·) id := by
    intro x s o
    cases x
    case ora z => exact ⟨call (Sum.inl (Op.pub z)), rfl, fun _ => weigh_below (by simp [hb (.pub z) nofun]) le_rfl⟩
    all_goals cases o
  have own := (tl.owns _ _ _ _ _ _ _ _ (upper C' ld T G.W.qG) _ _ A N hN).1 _ _ (idle_steps (fun x => !!b x) fun x h => by simp [hb x h])
  simpa using (tl.passes _ _ _ _ _ _ _ _ (upper C' ld T G.W.qG) _ _ _ pro).2.1 A _ own ()
theorem _root_.Rime.Estimates.Repair.Still.Keygen.closes_of {S : Solvers} (e : S.toll = toll) (tosses : Tosses) (opens : Opens) (ends : Ends S.bottom) :
    Closes S := by
  intro G T c C' ld w B v M fit hB hM
  have a := tosses G T c C' ld w B v M fit hB hM
  obtain ⟨b, b'⟩ := opens G T c C' ld w B v M fit hB hM
  have d := ends G T c C' ld w B v M fit hB hM
  simp only [e, toll] at a b b' d ⊢; linarith
theorem _root_.Rime.Estimates.Repair.Still.Keygen.joins : Joins := by
  intro S tl shell draws roles kems names pads lates randoms closes idles counts G T c C' ld w A v N fit p hv hN
  have p' := pos_under p id (calls G w N)
  have nn (lv B) : 0 ≤ (boxed C' ld lv T c).chance B := chance_nonneg ..
  have one (r) : (boxed C' ld 0 T c).chance ((upper C' ld T r).run A) ≤ S.run T c C' ld A (v.under id (calls G w N)) (calls G w N)
      (calls G w (calls G w N)) r ((dealtGame T c C').chance ((S.toDealt T C' ld r).run A)) := by
    obtain ⟨hB, hM⟩ := passed tl counts fit hv hN r
    obtain ⟨d₀, d₁⟩ := draws _ T c C' ld w _ _ _ fit hB hM
    obtain ⟨n₅, n₆⟩ := pads _ T c C' ld w _ _ _ fit hB hM
    obtain ⟨n₇, n₈⟩ := lates _ T c C' ld w _ _ _ fit hB hM
    have k₃ := kems _ T c C' ld w _ _ _ fit hB hM
    have cc : 0 ≤ ∑ j ∈ range (G.n ^ 2), ∑ i, cca G.W.kem ((toPair G.W.kem (G.n ^ 2) j i).run ((S.toKem T c C' ld).run ((upper C' ld T r).run A))) :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
    obtain ⟨a₂, e₂⟩ := near_hop p' (chains.1 _ _ _ d₀) d₁ (nn ..) (nn ..) (by positivity)
    obtain ⟨a₃, e₃⟩ := near_hop p' a₂ (roles _ T c C' ld w _ _ _ fit hB hM) (nn ..) (nn ..) e₂
    obtain ⟨a₅, e₅⟩ := near_hop p' (near_add a₃ k₃) (names _ T c C' ld w _ _ _ fit hB hM) (nn ..) (nn ..) (add_nonneg e₃ cc)
    obtain ⟨a₆, e₆⟩ := near_hop p' a₅ n₅ (nn ..) (nn ..) e₅
    have a₇ := near_add (d := 0) a₆ (n₆.trans (le_of_eq (add_zero _).symm))
    obtain ⟨a₈, e₈⟩ := near_hop p' a₇ n₇ (nn ..) (nn ..) (add_nonneg e₆ le_rfl)
    obtain ⟨a₉, -⟩ := near_hop p' a₈ n₈ (nn ..) (nn ..) e₈
    have a := near_add a₉ (randoms _ T c C' ld w _ _ _ fit hB hM)
    have z := closes _ T c C' ld w _ _ _ fit hB hM
    dsimp only at z a
    rw [← tl.composes] at z
    refine near_fin (nn ..) a ?_ ?_
    · simp only [hops, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Solvers.toDealt] at z ⊢; linarith
    · simp only [hops, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; linarith
  have last : (boxed C' ld 0 T c).chance ((upper C' ld T G.W.qG).run A) ≤
      (√((G.W.qRun * calls G w N : ℕ) / 2 ^ 256 + G.W.qRun ^ 2 / 2 ^ 257 + (v.under id (calls G w N)).hideE 1 (calls G w (calls G w N)) (G.W.qRun / 2 ^ 512)
        + G.W.qRun ^ 2 / (2 * 2 ^ 512)) + (v.under id (calls G w N)).hideX 1 (calls G w (calls G w N)) (G.W.qRun / 2 ^ 512)) ^ 2 := by
    obtain ⟨hB, hM⟩ := passed tl counts fit hv hN G.W.qG
    obtain ⟨d₀, d₁⟩ := draws _ T c C' ld w _ _ _ fit hB hM
    obtain ⟨a₂, -⟩ := near_hop p' (chains.1 _ _ _ d₀) d₁ (nn ..) (nn ..) (by positivity)
    have z := idles _ T c C' ld w _ _ _ fit hB hM (no_star tl hN _ fun x h => by cases x <;> first | rfl | exact (h _ rfl).elim)
    dsimp only at z a₂
    refine near_fin (nn ..) a₂ ?_ ?_
    · linarith
    · linarith
  have sh := shell _ T c C' ld w A v N fit hv hN
  dsimp only at sh
  rw [sum_range_succ] at sh
  have all := sum_le_sum (s := range G.W.qG) fun r _ => one r
  simp only [Solvers.terms]
  linarith
end Rime.Estimates.Repair.Still.Keygen.Join
