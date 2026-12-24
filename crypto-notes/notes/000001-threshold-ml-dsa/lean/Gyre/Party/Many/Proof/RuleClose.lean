import Gyre.Party.Many.Proof.RuleGames
import Gyre.Party.Many.Proof.SeedProject
import Gyre.Party.Many.Proof.SeedLaw
/-! # Closes: in the last game a place is new unless secrets meet or a cell is used twice -/
noncomputable section
namespace Gyre.Party.Many.Seeds.Lifted
open Common Classical Finset Function
open Gyre.Party.Seeds hiding Fresh All Dealt
open Gyre.Party.Seeds.Lifted (real_ratio counted_eq level Tbl Fresh New only P₂ Hedged)
open Gyre.Engine (Setup)
open Gyre.Party.Bridge (Seed32)
open Gyre.Party.Drawn (Wallet inset)
open Gyre.Party.Many.Drawn (reply Clash guessed)
open scoped ENNReal

variable {p : Setup} {K : ℕ} (κ : Fixed) (g : Table) (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop) (dec : Decoder) (wide : Bool)
  (ids : Fin p.N → Seed) (links : Fin K → Seed) {a : ℕ}
/-- The step with no cap on moves. -/
def stepFree (x : Move p) (u : St p K) (w : Fresh p) := step κ g H E Ends dec wide ids links (u.m + 1) x u w
theorem step_of_lt {x} {u : St p K} (h : u.m < a) (w) : step κ g H E Ends dec wide ids links a x u w = stepFree κ g H E Ends dec wide ids links x u w := by
  unfold stepFree step; rw [if_neg (by omega), if_neg (by omega)]
theorem free_eq (x) (u : St p K) (w) : stepFree κ g H E Ends dec wide ids links x u w = ((apply κ K g H E Ends dec wide ids u.v x u.st w.2).1,
    ⟨(apply κ K g H E Ends dec wide ids u.v x u.st w.2).2, u.v, ghost u.st (apply κ K g H E Ends dec wide ids u.v x u.st w.2).2 u.gh w.2,
      u.τ ∪ {z | ∃ j, z ∈ at' κ g wide ids links x u w j}, u.m + 1, u.dead ∨ ¬ New u.τ (at' κ g wide ids links x u w) ∨
      ∃ c ∈ dealing κ g x u.st, c.1 ∈ Dealt u.τ⟩) := if_neg (by omega)
def reads (s : Tbl) : (x : Label × Input) → St p K → PMF (x.1.Out × St p K) := fun x u => .pure (seen κ g ids 3 s u x, u)
def free (s : Tbl) := both (reads κ g ids s) fun x u => (unif (Fresh p)).map (stepFree κ g H E Ends dec wide ids links x u)
def freeAt (s : Tbl) (k : Early p a) := both (reads κ g ids s) fun x u => (unif (Fresh p)).map fun w => stepFree κ g H E Ends dec wide ids links x u (timed k u.m w)
theorem both_cases {σ : Type} {f : (x : Label × Input) → σ → PMF (x.1.Out × σ)} {h : Move p → σ → PMF (Except Abort Bytes × σ)} {u : σ} (P : ℕ → σ → Prop)
    (x : Move p) {n : ℕ} (hn : (!(x matches .hash _)).toNat ≤ n) (e : ∀ y, ∀ r ∈ (f y u).support, P n r.2)
    (e' : 1 ≤ n → ∀ r ∈ (h x u).support, P (n - 1) r.2) : ∀ r ∈ (both f h x u).support, P (n - (!(x matches .hash _)).toNat) r.2 := by
  cases x with
  | hash y => exact e y
  | _ => exact e' hn
theorem capped_free (s : Tbl) {α : Type} {𝒜 : Run p α} (hc : Law.Calls (fun y => !(y matches .hash _)) 𝒜 a) (kem F) :
    mean (lawWith (D κ g H E Ends dec wide ids links a 3 same s) 𝒜 (start links kem)) F = mean (lawWith (free κ g H E Ends dec wide ids links s) 𝒜 (start links kem)) F := by
  refine counted_eq (J := fun n u => u.m + n ≤ a) (fun x n u hn j => both_cases (fun n (u : St p K) => u.m + n ≤ a) x hn (fun y r hr => ?_) fun e r hr => ?_) (fun x n u hn j => ?_) hc (by simp [start]) F
  · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact j
  · obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    rw [free_eq]; dsimp only; omega
  · have e (h : 1 ≤ n) (x : Move p) : ((unif (Fresh p)).map fun w => step κ g H E Ends dec wide ids links a x u
        (above κ g wide ids links 3 s x u (same x u w))) = (unif (Fresh p)).map (stepFree κ g H E Ends dec wide ids links x u) :=
      congrArg (fun f => PMF.map f (unif (Fresh p))) (funext fun w => step_of_lt κ g H E Ends dec wide ids links (by omega) w)
    cases x with
    | hash y => simp only [D, host, free, both, reads]
    | _ => exact e hn _
/-- Until a clash, the places that were read are marked, and none was read twice. -/
def Alive (k : Early p a) (u : St p K) : Prop := Sound k u.st u.gh u.m ∧ (Clash u.st ∨ ¬ u.dead ∧ (∀ y ∈ u.τ, Mark k u.st u.gh u.m y) ∧
  ∀ c ∈ Dealt u.τ, ∃ y ∈ u.st.procs, ¬ Waits y.member.1 ∧ (cellBy y).1 = c)
theorem alive_step {k : Early p a} (nt : ¬ Twice links k) {u : St p K} (hm : u.m < a) (h : Alive k u) (x : Move p) (ha : Seeds.Room x u.st) :
    Alive k (stepFree κ g H E Ends dec wide ids links x u (k ⟨u.m, hm⟩)).2 := by
  obtain ⟨inj, A⟩ := apart_of nt
  have S : Sound k u.st u.gh (⟨u.m, hm⟩ : Fin a) := h.1
  obtain ⟨g1, -, -⟩ := goes (x := x) (H := H) (E := E) (Ends := Ends) (dec := dec) (wide := wide) (ids := ids) (v := u.v) (κ := κ) (g := g) S ha rfl rfl
  rw [free_eq]
  refine ⟨sound_next (x := x) (H := H) (E := E) (Ends := Ends) (dec := dec) (wide := wide) (ids := ids) (v := u.v) (κ := κ) (g := g) S A ha rfl rfl, or_iff_not_imp_left.2 fun nc => ?_⟩
  dsimp only at nc ⊢
  obtain ⟨alive, marks, cells⟩ := h.2.resolve_left fun ⟨n, m, c, y, hy, y', hy', r⟩ => by
    obtain ⟨z, hz, G, -⟩ := g1 n y hy; obtain ⟨z', hz', G', -⟩ := g1 m y' hy'
    have a := G.dealt (not_waits.2 r.2.1); have b := G'.dealt (not_waits.2 r.2.2.1)
    exact nc ⟨n, m, c, z, hz, z', hz', by rw [G.me, G'.me, r.1], not_waits.1 a.1, not_waits.1 b.1, by rw [a.2.1, b.2.1, r.2.2.2]⟩
  have new {j y} (hy : y ∈ at' κ g wide ids links x u (k ⟨u.m, hm⟩) j) := mark_new (H := H) (E := E) (Ends := Ends) (dec := dec) (v := u.v) S A ha rfl rfl hy
  refine ⟨?_, fun y hy => hy.elim (fun hy => mark_keep (x := x) S A ha rfl rfl (marks y hy)) fun ⟨_, hy⟩ => new hy, ?_⟩
  swap
  · rintro _ ⟨y, hy | ⟨j, hy⟩, ty, rfl⟩
    · obtain ⟨z, hz, w, e⟩ := cells _ ⟨y, hy, ty, rfl⟩
      obtain ⟨n, hn⟩ := List.getElem?_of_mem hz
      obtain ⟨z', hz', G, -⟩ := g1 n z hn
      exact ⟨z', List.mem_of_getElem? hz', (G.dealt w).1, by rw [← e, cellBy, cellBy, (G.dealt w).2.1, G.me]⟩
    · cases kind_of hy with
      | join _ _ _ o => rcases o with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> cases ty
      | key _ _ _ _ _ o => rcases o with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> cases ty
      | @session n b y B hx hb hn hB =>
        obtain ⟨z, -, hz, pz, -, f, -⟩ := delivered (H := H) (E := E) (Ends := Ends) (dec := dec) (wide := wide) (ids := ids) (v := u.v) S ha rfl hx hb hn
        obtain ⟨j, -, e⟩ := (S.procs n y hn).2.2
        have ls := (opens_some (digest_len κ g) hB).2
        have l₁ : (u.gh.getD n ([], [])).1.length = 64 := by rw [e]; exact bs_len _
        refine ⟨z, List.mem_of_getElem? hz, (f B hB).1, ?_⟩
        dsimp only
        rw [inp_val (by simp only [List.length_append, l₁, ls, word_len]; norm_num), cellBy, (f B hB).2.1, pz.me,
          List.drop_left' (by simp only [List.length_append, l₁, ls, word_len])]
      | _ => cases ty
  rintro (d | d | ⟨c, hc, hd⟩)
  · exact alive d
  · exact d ⟨fun j y hy m => not_marked S A ha rfl rfl nc hy (marks y m), place_inj S.fine⟩
  · obtain ⟨y', hy', w', e⟩ := cells c.1 hd
    cases x
    case deliver n b =>
      simp only [dealing, Option.mem_def] at hc
      split at hc
      · cases hc
      rename_i hb
      obtain ⟨y, hy, hc⟩ := Option.bind_eq_some_iff.1 hc
      obtain ⟨B, hB, rfl⟩ := Option.map_eq_some_iff.1 hc
      obtain ⟨z, -, hz, pz, -, f, -⟩ := delivered (H := H) (E := E) (Ends := Ends) (dec := dec) (wide := wide) (ids := ids) (v := u.v) S ha rfl rfl hb hy
      obtain ⟨n', hn'⟩ := List.getElem?_of_mem hy'
      obtain ⟨z', hz', G, -⟩ := g1 n' y' hn'
      obtain ⟨wy, ls⟩ := opens_some (digest_len κ g) hB
      obtain ⟨e₁, e₂⟩ := List.append_inj e (by rw [ls, ((S.procs n' y' hn').1.fit.dealt (not_waits.1 w')).2.2])
      have := (S.procs n y hy).1.me; have := (S.procs n' y' hn').1.me
      refine nc ⟨n, n', fun e => ?_, z, hz, z', hz', ?_, not_waits.1 (f B hB).1, not_waits.1 (G.dealt w').1, ?_⟩
      · subst e; cases hy.symm.trans hn'; exact w' wy
      · rw [pz.me, G.me]; exact (word_inj (by omega) (by omega) e₂).symm
      · rw [(f B hB).2.1, (G.dealt w').2.1, e₁]
    all_goals cases hc
/-- An invariant that reads one count of calls and a family of other counts. -/
theorem counted_each {Q α σ ι : Type} {R : Q → Type} {o : Q → Bool} {c : ι → Q → Bool} {h : (x : Q) → σ → PMF (R x × σ)} {J : ℕ → (ι → ℕ) → σ → Prop}
    (keep : ∀ x n f s, (o x).toNat ≤ n → (∀ i, (c i x).toNat ≤ f i) → J n f s → ∀ r ∈ (h x s).support, J (n - (o x).toNat) (fun i => f i - (c i x).toNat) r.2)
    {P : Prog Q R α} {n f s} (hP : Law.Calls o P n) (hc : ∀ i, Law.Calls (c i) P (f i)) (j : J n f s) : ∀ r ∈ (lawWith h P s).support, ∃ n f, J n f r.2 := by
  induction P generalizing n f s with
  | ret a => intro r hr; rw [(PMF.mem_support_pure_iff ..).1 hr]; exact ⟨n, f, j⟩
  | draw l k ih => intro r hr; obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (hP b hb) (fun i => hc i b hb) j r hr
  | ask x k ih =>
    intro r hr; obtain ⟨w, hw, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih w.1 (hP.2 _) (fun i => (hc i).2 _) (keep x n f s hP.1 (fun i => (hc i).1) j w hw) r hr
/-- The calls of each process and the deliveries that it may still get stay below the end of its counter. -/
def Spare (f : ℕ → ℕ) (s : Drawn.State p) : Prop := (∀ i, f i < 2 ^ 64) ∧ ∀ i y, s.procs[i]? = some y → y.member.1.calls + f i < 2 ^ 64
theorem Spare.room {f : ℕ → ℕ} {s : Drawn.State p} {x : Move p} (h : Spare f s) (c : ∀ i, (x.feeds i).toNat ≤ f i) : Seeds.Room x s := by
  rintro n b y rfl hy
  have := h.2 n y hy; have := c n
  simp only [Move.feeds, decide_true, Bool.toNat_true] at this; omega
theorem Spare.step {f : ℕ → ℕ} {s : Drawn.State p} {x : Move p} (h : Spare f s) (c : ∀ i, (x.feeds i).toNat ≤ f i) (F : ∀ y ∈ s.procs, Fine y) (v d) :
    Spare (fun i => f i - (x.feeds i).toNat) (apply κ K g H E Ends dec wide ids v x s d).2 := by
  refine ⟨fun i => (Nat.sub_le ..).trans_lt (h.1 i), fun i z hz => ?_⟩
  dsimp only
  have old (hz : s.procs[i]? = some z) : z.member.1.calls + (f i - (x.feeds i).toNat) < 2 ^ 64 := by have := h.2 i z hz; omega
  rcases apply_effect (κ := κ) (g := g) (H := H) (E := E) (Ends := Ends) (dec := dec) (wide := wide) (ids := ids) (v := v) x d F with
    ⟨e, -⟩ | ⟨_, _, _, y, -, e, -, -, cl⟩ | ⟨n, _, _, y, z', -, hy, e, -, cl, -⟩ | ⟨n, b, y, z', rfl, -, hy, e, ⟨-, cl⟩, -⟩ <;> rw [e] at hz
  · exact old hz
  · by_cases lt : i < s.procs.length
    · exact old (List.getElem?_append_left lt ▸ hz)
    · rw [List.getElem?_append_right (by omega)] at hz
      obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? hz)
      have := h.1 i; omega
  all_goals
    by_cases e : n = i
    swap; exact old (List.getElem?_set_ne e ▸ hz)
    subst e; rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hy).1] at hz; cases hz
    have := h.2 n y hy; have := c n
  · omega
  · simp only [Move.feeds, decide_true, Bool.toNat_true] at this ⊢; omega
theorem free_le (s : Tbl) (k : Early p a) (NG N) {𝒜 : Run p _} (ha : ∀ n, Law.Calls (Move.feeds n) 𝒜 (2 ^ 64 - 1))
    (hc : Law.Calls (fun y => !(y matches .hash _)) 𝒜 a) (kem) :
    mean (lawWith (freeAt κ g H E Ends dec wide ids links s k) 𝒜 (start links kem)) (fun r => ind (Over κ g H E ids NG N r)) ≤
      mean (lawWith (freeAt κ g H E Ends dec wide ids links s k) 𝒜 (start links kem)) (fun r => ind (Won κ g H E ids NG N r.1 r.2.st ∨ Clash r.2.st)) +
        ind (Twice links k) := by
  by_cases nt : Twice links k
  · exact ((mean_ind_le_one ..).trans (ind_pos nt).ge).trans le_add_self
  refine le_trans (mean_ind_mono _ fun r hr o => ?_) le_self_add
  have := counted_each (J := fun n f u => u.m + n ≤ a ∧ Alive k u ∧ Spare f u.st)
    (fun x n f u hn hf j => both_cases (fun n (u : St p K) => u.m + n ≤ a ∧ Alive k u ∧ Spare (fun i => f i - (x.feeds i).toNat) u.st) x hn (fun y r hr => ?_)
      fun e r hr => ?_) hc ha ⟨by simp [start], ?_, fun _ => by norm_num, by simp [start, blank]⟩ r hr
  · obtain ⟨n, f, -, ⟨-, h⟩, -⟩ := this
    exact o.imp_right fun o => h.elim id fun h => o.resolve_right h.1
  · rw [(PMF.mem_support_pure_iff ..).1 hr]
    exact ⟨j.1, j.2.1, fun i => (Nat.sub_le ..).trans_lt (j.2.2.1 i), fun i y hy => by have := j.2.2.2 i y hy; dsimp only; omega⟩
  · obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    have hm : u.m < a := by have := j.1; omega
    rw [timed, dif_pos hm]
    exact ⟨by have := j.1; rw [free_eq]; dsimp only; omega, alive_step κ g H E Ends dec wide ids links nt hm j.2.1 x (j.2.2.room hf),
      by rw [free_eq]; exact j.2.2.step κ g H E Ends dec wide ids hf j.2.1.1.fine ..⟩
  · refine ⟨⟨rfl, by simp [start, blank], by simp [start]⟩, .inr ⟨not_not.2 (apart_of nt).1, ?_, ?_⟩⟩
    · rintro _ (⟨i, b, rfl⟩ | ⟨i, b, rfl⟩) <;> trivial
    · rintro _ ⟨_, ⟨i, b, rfl⟩ | ⟨i, b, rfl⟩, e, -⟩ <;> cases e
theorem free_whole (s : Tbl) {α : Type} (𝒜 : Run p α) (v) (φ : α → Drawn.State p → Prop) :
    mean (lawWith (free κ g H E Ends dec wide ids links s) 𝒜 (start links v)) (fun r => ind (φ r.1 r.2.st)) ≤
      mean (lawWith (fun x u => Env.closed.law (Drawn.answer κ K ids (merge g s) H E Ends dec wide v x u)) 𝒜 blank) fun r => ind (φ r.1 r.2) := by
  refine mean_le_of_coupled (runs_rel (Inv := fun (u : St p K) (t : Drawn.State p) => u.st = t ∧ u.v = v) (fun x u t h => ?_) 𝒜 ⟨rfl, rfl⟩)
    (fun _ => ind_le_one _) fun r r' h => by rw [h.1, h.2.1]
  obtain ⟨rfl, rfl⟩ := h
  rw [law_answer]
  cases x with
  | hash y => exact Coupled.pure ⟨rfl, rfl, rfl⟩
  | _ => exact coupled_maps fun w => by rw [free_eq]; exact ⟨rfl, rfl, rfl⟩
theorem twice_mean : (mean (unif (Fin K → Seed)) fun links => mean (unif (Early p a)) fun k => ind (Twice links k)) ≤ .ofReal (guessed p K 0 a) := by
  have h₁ : mean (unif (Fin K → Seed)) (fun f => ind (¬ Injective f)) ≤ K ^ 2 * μ₂ :=
    (mean_ind_mono (E' := fun f => ∃ i j, i ≠ j ∧ f i = f j) _ fun f _ c => by
      simp only [Injective, not_forall] at c; obtain ⟨i, j, e, n⟩ := c; exact ⟨i, j, n, e⟩).trans (pairs_le _ _ fun i j n =>
      coord_le (i := i) fun f => by simp only [update_self, update_of_ne n.symm]; exact one64 _ fun _ _ a b => a.trans b.symm)
  have h₂ : mean (unif (Early p a)) (fun k => ind (¬ Apart k)) ≤ .ofReal (Party.Drawn.guessed p 0 a) :=
    le_trans (le_mean _ fun ids _ => le_mean _ fun links _ => mean_ind_mono _ fun k _ c => not_not.1 fun n => c (Party.Seeds.apart_of n).2)
      Party.Seeds.Lifted.twice_mean
  refine (mean_mono _ fun _ _ => mean_ind_or_le ..).trans ?_
  simp only [mean_const, mean_add]
  refine (add_le_add h₁ h₂).trans ?_
  rw [← div_eq_mul_inv, real_ratio _ (K ^ 2) _ (by simp), ← ENNReal.ofReal_add (by positivity) (by unfold Party.Drawn.guessed; positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold guessed Party.Drawn.guessed
  have : (0 : ℝ) ≤ 2 * p.N * K / 2 ^ 512 := by positivity
  generalize (2 : ℝ) ^ 512 = x at *; generalize (2 : ℝ) ^ 256 = y
  push_cast; ring_nf at this ⊢; linarith
theorem closes : Closes := by
  intro p K κ g H E Ends dec wide a s NG N 𝒜 v hN ha hc
  refine le_trans ?_ (add_le_add le_rfl (twice_mean (p := p) (K := K) (a := a)))
  rw [← mean_add_const]
  refine mean_mono _ fun ids _ => ?_
  rw [← mean_const (unif (Fin K → Seed)) (mean (lawWith _ _ _) _), ← mean_add]
  refine mean_mono _ fun links _ => ?_
  have early := early_late (a := a) (reads κ g ids s) (stepFree κ g H E Ends dec wide ids links) St.m
    (fun y u r hr => by rw [(PMF.mem_support_pure_iff ..).1 hr]) (fun x u w => by rw [free_eq]) (𝒜 (keys κ ids)) (start links v)
  rw [capped_free κ g H E Ends dec wide ids links s (hc _), free, early]
  refine (mean_mono _ fun k _ => free_le κ g H E Ends dec wide ids links s k NG N (ha _) (hc _) v).trans ?_
  rw [mean_add]
  exact add_le_add ((early _).symm.trans_le (free_whole κ g H E Ends dec wide ids links s _ v fun y t => Won κ g H E ids NG N y t ∨ Clash t)) le_rfl
end Gyre.Party.Many.Seeds.Lifted
