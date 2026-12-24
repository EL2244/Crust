import Gyre.Party.Quantum.Proof.SeedGames
import Gyre.Party.Proof.SeedGuess
import Gyre.Party.Proof.SeedLaw
/-! # Closes: in the last game a place is new unless secrets meet or a cell is used twice -/
noncomputable section
namespace Gyre.Party.Seeds.Lifted
open Common Classical Finset
open Gyre.Engine (Setup)
open Gyre.Party.Bridge Gyre.Party.Drawn
open scoped ENNReal

section Counted
variable {Q α σ : Type} {R : Q → Type} {o : Q → Bool} {h h' : (x : Q) → σ → PMF (R x × σ)} {J : ℕ → σ → Prop}
  (keep : ∀ x n s, (o x).toNat ≤ n → J n s → ∀ r ∈ (h x s).support, J (n - (o x).toNat) r.2)
include keep
theorem counted_inv {P : Prog Q R α} {n s} (hP : Law.Calls o P n) (j : J n s) : ∀ r ∈ (lawWith h P s).support, ∃ n', J n' r.2 := by
  induction P generalizing n s with
  | ret a => intro r hr; rw [(PMF.mem_support_pure_iff ..).1 hr]; exact ⟨n, j⟩
  | draw l f ih => intro r hr; obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (hP b hb) j r hr
  | ask x f ih => intro r hr; obtain ⟨w, hw, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih w.1 (hP.2 _) (keep x n s hP.1 j w hw) r hr
theorem counted_eq (agree : ∀ x n s, (o x).toNat ≤ n → J n s → h' x s = h x s) {P : Prog Q R α} {n s} (hP : Law.Calls o P n) (j : J n s)
    (F : α × σ → ℝ≥0∞) : mean (lawWith h' P s) F = mean (lawWith h P s) F := by
  induction P generalizing n s with
  | ret a => rfl
  | draw l f ih => simp only [lawWith, mean_bind]; exact mean_congr _ fun b hb => ih b (hP b hb) j
  | ask x f ih => simp only [lawWith, mean_bind, agree x n s hP.1 j]; exact mean_congr _ fun w hw => ih w.1 (hP.2 _) (keep x n s hP.1 j w hw)
end Counted

variable {p : Setup} (κ : Fixed) (g : Table) (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop) (wide : Bool) (ids links : Fin p.N → Seed) {a : ℕ}
/-- The step with no cap on moves. -/
def stepFree (x : Move) (u : St p) (w : Fresh p) := step κ g H E Ends wide ids links (u.m + 1) x u w
theorem step_of_lt {x} {u : St p} (h : u.m < a) (w) : step κ g H E Ends wide ids links a x u w = stepFree κ g H E Ends wide ids links x u w := by
  unfold stepFree step; rw [if_neg (by omega), if_neg (by omega)]
theorem free_eq (x) (u : St p) (w) : stepFree κ g H E Ends wide ids links x u w = ((apply κ g H E Ends wide ids x u.st w.2).1,
    ⟨(apply κ g H E Ends wide ids x u.st w.2).2, ghost u.st (apply κ g H E Ends wide ids x u.st w.2).2 u.gh w.2,
      u.τ ∪ {z | ∃ j, z ∈ at' κ g wide ids links x u w j}, u.m + 1, u.dead ∨ ¬ New u.τ (at' κ g wide ids links x u w) ∨
      (∃ c ∈ dealing κ g x u.st, c ∈ Dealt u.τ) ∨ ∃ j, ∃ z ∈ at' κ g wide ids links x u w (.sign j), z ∉ Signed ids⟩) := if_neg (by omega)
def reads (s : Tbl) : (x : Label × Input) → St p → PMF (x.1.Out × St p) := fun x u => .pure (seen g 3 s u x, u)
def free (s : Tbl) := both (reads g s) fun x u => (unif (Fresh p)).map (stepFree κ g H E Ends wide ids links x u)
def freeAt (s : Tbl) (k : Early p a) := both (reads g s) fun x u => (unif (Fresh p)).map fun w => stepFree κ g H E Ends wide ids links x u (timed k u.m w)
theorem both_cases {σ : Type} {f : (x : Label × Input) → σ → PMF (x.1.Out × σ)} {h : Move → σ → PMF (Except Abort Bytes × σ)} {u : σ} (P : ℕ → σ → Prop)
    (x : Move) {n : ℕ} (hn : (!(x matches .hash _)).toNat ≤ n) (e : ∀ y, ∀ r ∈ (f y u).support, P n r.2)
    (e' : 1 ≤ n → ∀ r ∈ (h x u).support, P (n - 1) r.2) : ∀ r ∈ (both f h x u).support, P (n - (!(x matches .hash _)).toNat) r.2 := by
  cases x with
  | hash y => exact e y
  | _ => exact e' hn
theorem capped_free (s : Tbl) {α : Type} {𝒜 : Run α} (hc : Law.Calls (fun y => !(y matches .hash _)) 𝒜 a) (kem F) :
    mean (lawWith (D κ g H E Ends wide ids links a 3 same s) 𝒜 (start links kem)) F = mean (lawWith (free κ g H E Ends wide ids links s) 𝒜 (start links kem)) F := by
  refine counted_eq (J := fun n u => u.m + n ≤ a) (fun x n u hn j => both_cases (fun n (u : St p) => u.m + n ≤ a) x hn (fun y r hr => ?_) fun e r hr => ?_) (fun x n u hn j => ?_) hc (by simp [start]) F
  · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact j
  · obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    rw [free_eq]; dsimp only; omega
  · have e (h : 1 ≤ n) (x : Move) : ((unif (Fresh p)).map fun w => step κ g H E Ends wide ids links a x u
        (above κ g wide ids links 3 s x u (same x u w))) = (unif (Fresh p)).map (stepFree κ g H E Ends wide ids links x u) :=
      congrArg (fun f => PMF.map f (unif (Fresh p))) (funext fun w => step_of_lt κ g H E Ends wide ids links (by omega) w)
    cases x with
    | hash y => simp only [D, host, free, both, reads]
    | _ => exact e hn _
/-- Until a clash, the places that were read are marked, and none was read twice. -/
def Alive (k : Early p a) (u : St p) : Prop := Sound k u.st u.gh u.m ∧ (u.st.Clash ∨ ¬ u.dead ∧ (∀ y ∈ u.τ, Mark ids links k u.st u.gh u.m y) ∧
  ∀ c ∈ Dealt u.τ, ∃ y ∈ u.st.procs, ¬ Waits y.member ∧ cellBy y = c)
theorem alive_step (hN : p.N ≤ 128) (ha : a < 2 ^ 64) {k : Early p a} (nt : ¬ Twice ids links k) {u : St p} (hm : u.m < a) (h : Alive ids links k u) (x : Move) :
    Alive ids links k (stepFree κ g H E Ends wide ids links x u (k ⟨u.m, hm⟩)).2 := by
  obtain ⟨inj, A⟩ := apart_of nt
  have S : Sound k u.st u.gh (⟨u.m, hm⟩ : Fin a) := h.1
  obtain ⟨-, g1, -, -⟩ := goes (x := x) (H := H) (E := E) (Ends := Ends) (wide := wide) (ids := ids) (κ := κ) (g := g) S ha rfl rfl
  rw [free_eq]
  refine ⟨sound_next (x := x) (H := H) (E := E) (Ends := Ends) (wide := wide) (ids := ids) (κ := κ) (g := g) S A ha rfl rfl, or_iff_not_imp_left.2 fun nc => ?_⟩
  dsimp only at nc ⊢
  obtain ⟨alive, marks, cells⟩ := h.2.resolve_left fun ⟨n, m, c, y, hy, y', hy', r⟩ => by
    obtain ⟨z, hz, G, -⟩ := g1 n y hy; obtain ⟨z', hz', G', -⟩ := g1 m y' hy'
    have a := G.dealt (not_waits.2 r.2.1); have b := G'.dealt (not_waits.2 r.2.2.1)
    exact nc ⟨n, m, c, z, hz, z', hz', by rw [G.party, G'.party, r.1], not_waits.1 a.1, not_waits.1 b.1, by rw [a.2.1, b.2.1, r.2.2.2]⟩
  have new {j y} (hy : y ∈ at' κ g wide ids links x u (k ⟨u.m, hm⟩) j) := mark_new (H := H) (E := E) (Ends := Ends) S A ha rfl rfl hy
  refine ⟨?_, fun y hy => hy.elim (fun hy => mark_keep (x := x) S A ha rfl rfl (marks y hy)) fun ⟨_, hy⟩ => new hy, ?_⟩
  swap
  · rintro _ ⟨y, hy | ⟨j, hy⟩, ty, rfl⟩
    · obtain ⟨z, hz, w, e⟩ := cells _ ⟨y, hy, ty, rfl⟩
      obtain ⟨n, hn⟩ := List.getElem?_of_mem hz
      obtain ⟨z', hz', G, -⟩ := g1 n z hn
      exact ⟨z', List.mem_of_getElem? hz', (G.dealt w).1, by rw [← e, cellBy, cellBy, (G.dealt w).2.1, G.party]⟩
    · cases kind_of S hy with
      | join _ _ _ o => rcases o with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> cases ty
      | key _ _ _ _ o => rcases o with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> cases ty
      | @session n b y B hx hb hn hB =>
        obtain ⟨z, -, hz, pz, -, f, -⟩ := delivered (H := H) (E := E) (Ends := Ends) (wide := wide) (ids := ids) S ha rfl hx hb hn
        obtain ⟨j, -, e⟩ := (S.procs n y hn).2.2.2
        have ls := (opens_some (digest_len κ g) hB).2
        have l₁ : (u.gh.getD n ([], [])).1.length = 64 := by rw [e]; exact bs_len _
        refine ⟨z, List.mem_of_getElem? hz, (f B hB).1, ?_⟩
        dsimp only
        rw [inp_val (by simp only [List.length_append, l₁, ls, word_len]; norm_num), cellBy, (f B hB).2.1, pz,
          List.drop_left' (by simp only [List.length_append, l₁, ls, word_len])]
      | _ => cases ty
  rintro (d | d | ⟨c, hc, hd⟩ | ⟨j, z, hz, d⟩)
  · exact alive d
  · exact d ⟨fun j y hy m => not_marked S A ha rfl rfl hN nc hy (marks y m), place_inj S hN inj⟩
  · obtain ⟨y', hy', w', e⟩ := cells c hd
    cases x
    case deliver n b =>
      simp only [dealing, Option.mem_def] at hc
      split at hc
      · cases hc
      rename_i hb
      obtain ⟨y, hy, hc⟩ := Option.bind_eq_some_iff.1 hc
      obtain ⟨B, hB, rfl⟩ := Option.map_eq_some_iff.1 hc
      obtain ⟨z, -, hz, pz, -, f, -⟩ := delivered (H := H) (E := E) (Ends := Ends) (wide := wide) (ids := ids) S ha rfl rfl hb hy
      obtain ⟨n', hn'⟩ := List.getElem?_of_mem hy'
      obtain ⟨z', hz', G, -⟩ := g1 n' y' hn'
      obtain ⟨wy, ls⟩ := opens_some (digest_len κ g) hB
      obtain ⟨e₁, e₂⟩ := List.append_inj e (by rw [ls, ((S.procs n' y' hn').1.dealt (not_waits.1 w')).2.2])
      obtain ⟨i, -, hi⟩ := (S.procs n y hy).2.1; obtain ⟨i', -, hi'⟩ := (S.procs n' y' hn').2.1
      refine nc ⟨n, n', fun e => ?_, z, hz, z', hz', ?_, not_waits.1 (f B hB).1, not_waits.1 (G.dealt w').1, ?_⟩
      · subst e; cases hy.symm.trans hn'; exact w' wy
      · rw [pz, G.party]; exact (word_inj (by omega) (by omega) e₂).symm
      · rw [(f B hB).2.1, (G.dealt w').2.1, e₁]
    all_goals cases hc
  · have t := (kind_of S hz).tag
    have M := new hz
    obtain ⟨t', b, v⟩ := z
    cases t
    exact d ⟨rfl, M.1⟩
theorem free_le (hN : p.N ≤ 128) (ha : a < 2 ^ 64) (s : Tbl) (k : Early p a) (NG N) {𝒜 : Run _} (hc : Law.Calls (fun y => !(y matches .hash _)) 𝒜 a) (kem) :
    mean (lawWith (freeAt κ g H E Ends wide ids links s k) 𝒜 (start links kem)) (fun r => ind (Over H E NG N r)) ≤
      mean (lawWith (freeAt κ g H E Ends wide ids links s k) 𝒜 (start links kem)) (fun r => ind (Won H E NG N r.1 r.2.st ∨ r.2.st.Clash)) +
        ind (Twice ids links k) := by
  by_cases nt : Twice ids links k
  · exact ((mean_ind_le_one ..).trans (ind_pos nt).ge).trans le_add_self
  refine le_trans (mean_ind_mono _ fun r hr o => ?_) le_self_add
  have := counted_inv (J := fun n u => u.m + n ≤ a ∧ Alive ids links k u)
    (fun x n u hn j => both_cases (fun n (u : St p) => u.m + n ≤ a ∧ Alive ids links k u) x hn (fun y r hr => ?_) fun e r hr => ?_) hc ⟨by simp [start], ?_⟩ r hr
  · obtain ⟨n, -, -, h⟩ := this
    exact o.imp_right fun o => h.elim id fun h => o.resolve_right h.1
  · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact j
  · obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    have hm : u.m < a := by have := j.1; omega
    rw [timed, dif_pos hm]
    exact ⟨by have := j.1; rw [free_eq]; dsimp only; omega, alive_step κ g H E Ends wide ids links hN ha nt hm j.2 x⟩
  · refine ⟨⟨rfl, by simp [start, blank], by simp [start], by simp [start, blank]⟩, .inr ⟨not_not.2 (apart_of nt).1, ?_, by rintro _ ⟨_, ⟨i, b, rfl⟩, e, -⟩; cases e⟩⟩
    rintro _ ⟨i, b, rfl⟩
    exact ⟨i, by rw [inp_val (by simp)]; exact List.take_of_length_le (by simp)⟩
theorem free_whole (s : Tbl) {α : Type} (𝒜 : Run α) (kem) (φ : α → Drawn.State p → Prop) :
    mean (lawWith (free κ g H E Ends wide ids links s) 𝒜 (start links kem)) (fun r => ind (φ r.1 r.2.st)) ≤
      mean (lawWith (whole' κ g H E Ends wide ids s) 𝒜 (blank kem)) fun r => ind (φ r.1 r.2) := by
  refine mean_le_of_coupled (runs_rel (Inv := fun (u : St p) (t : Drawn.State p) => u.st = t) (fun x u t h => ?_) 𝒜 rfl)
    (fun _ => ind_le_one _) fun r r' h => by rw [h.1, h.2]
  subst h
  cases x with
  | hash y => exact Coupled.pure ⟨rfl, rfl⟩
  | _ => exact coupled_maps fun w => by rw [free_eq]; exact ⟨rfl, rfl⟩
theorem twice_mean : (mean (unif (Fin p.N → Seed)) fun ids => mean (unif (Fin p.N → Seed)) fun links => mean (unif (Early p a)) fun k =>
    ind (Twice ids links k)) ≤ .ofReal (guessed p 0 a) := by
  rw [← mean_unif_congr ((Equiv.arrowProdEquivProdArrow _ _ _).symm.trans (Equiv.arrowCongr (.refl _) halves)), mean_unif_prod]
  refine mean_le _ fun low _ => le_trans (le_of_eq ?_) ((twice_le (a := a) (W := id) (fun _ _ _ _ => rfl) low).trans (le_of_eq ?_))
  · simp only [← mean_unif_congr toEarly]
    rw [mean_unif_prod, mean_comm (unif (Ix p a → Seed32)), mean_unif_prod]
    rfl
  · have h1 : μ₁ = ENNReal.ofReal (1 / 2 ^ 256) := by rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]; simp
    have h2 : μ₂ = ENNReal.ofReal (1 / 2 ^ 512) := by rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]; simp
    unfold twins guessed
    rw [div_eq_mul_one_div, div_eq_mul_one_div _ ((2 : ℝ) ^ 512), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ← h1, ← h2,
      show (((0 : ℕ) : ℝ) + p.N ^ 2) = ((p.N ^ 2 : ℕ) : ℝ) by push_cast; ring,
      show (((p.N : ℝ) + 4 * a) * (0 : ℕ) + p.N ^ 2 + 5 * a ^ 2) = ((p.N ^ 2 + 5 * a ^ 2 : ℕ) : ℝ) by push_cast; ring,
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    generalize μ₁ = x; generalize μ₂ = y; push_cast; ring
theorem closes : Closes := by
  intro p κ g H E Ends wide a s NG N 𝒜 kem hN ha hc
  refine le_trans ?_ (add_le_add le_rfl (twice_mean (p := p) (a := a)))
  rw [← mean_add]
  refine mean_mono _ fun ids _ => ?_
  rw [← mean_const (unif (Fin p.N → Seed)) (mean (unif (Fin p.N → Fin p.N → Seed32)) _), ← mean_add]
  refine mean_mono _ fun links _ => ?_
  have early := early_late (a := a) (reads g s) (stepFree κ g H E Ends wide ids links) St.m
    (fun y u r hr => by rw [(PMF.mem_support_pure_iff ..).1 hr]) (fun x u w => by rw [free_eq]) (𝒜 (keysOf κ ids)) (start links kem)
  rw [capped_free κ g H E Ends wide ids links s (hc _), free, early]
  refine (mean_mono _ fun k _ => free_le κ g H E Ends wide ids links hN ha s k NG N (hc _) kem).trans ?_
  rw [mean_add]
  refine add_le_add ?_ le_rfl
  exact ((early _).symm.trans_le (free_whole κ g H E Ends wide ids links s _ kem fun y t => Won H E NG N y t ∨ t.Clash)).trans
    (recorded p κ g H E Ends wide ids kem s NG N _)
end Gyre.Party.Seeds.Lifted
