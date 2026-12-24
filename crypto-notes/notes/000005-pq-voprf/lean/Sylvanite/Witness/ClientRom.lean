import Sylvanite.Witness.ClientWins
import Sylvanite.Proof.Math.Live.End
import Sylvanite.Proof.Math.Final.AverageRom
/-! Random-oracle facts behind the client witnesses: skipped entries, clashes and a fixed `rnd`. -/
open ENNReal
namespace Sylvanite.Witness
open Suite Seeding Privacy Seeds
open _root_.Sylvanite.Comp hiding pure bind

section generic
variable {Q α : Type} {R : Q → Type} [DecidableEq Q] (D : ∀ q, PMF (R q)) {w : Q → ℕ}

/-- The tables agree on the queries of weight zero. -/
def Alike (w : Q → ℕ) (L L' : Log Q R) : Prop := ∀ q, w q = 0 → L.get q = L'.get q

theorem ro_alike (q) (L L' : Log Q R) (h : Alike w L L') :
    Lift (fun o o' => o.1 = o'.1 ∧ Alike w o.2 o'.2) (w q * 1) (ro D q L) (ro D q L') := by
  by_cases hq : w q = 0
  swap; · exact Lift.mono (Lift.one _ _ _) (fun _ _ x => x) (by rw [mul_one]; exact_mod_cast Nat.pos_of_ne_zero hq)
  cases e : L'.get q with
  | some r => rw [ro_of_some _ e, ro_of_some _ ((h q hq).trans e)]; exact Lift.pure ⟨rfl, h⟩ _
  | none =>
    rw [ro_of_none _ e, ro_of_none _ ((h q hq).trans e)]
    refine Lift.of_map _ _ _ (fun r _ => ⟨rfl, fun q' hq' => ?_⟩) _
    by_cases e' : q' = q
    · subst e'; simp
    · exact (Log.get_cons_ne e' _ _).trans ((h q' hq').trans (Log.get_cons_ne e' _ _).symm)

theorem out_alike {c : Comp Q R α} (hc : c.Cost w 0) {L L'} (h : Alike w L L') : out D c L = out D c L' :=
  close_zero (by simpa [out] using (run_lift _ (ro_alike D) hc h).close fun _ _ x => x.1)

/-- A first query that is never asked again is a coin. -/
theorem out_fresh {q} (hq : w q ≠ 0) {k : R q → Comp Q R α} (hk : ∀ r, (k r).Cost w 0) :
    out D (ask q >>= k) [] = (D q).bind fun r => out D (k r) [] := by
  rw [ask_bind, out_query, ro_of_none _ rfl, PMF.bind_map]
  refine congrArg _ (funext fun r => out_alike D (hk r) fun q' h => Log.get_cons_ne ?_ _ _)
  rintro rfl; exact hq h

open Classical in
/-- `false` if `c` names two different queries whose answers have the same value. -/
noncomputable def noClash {V : Type} (val : ∀ q, R q → Option V) (c : Comp Q R (Option (Q × Q))) :
    Comp Q R Bool := c >>= fun o => o.elim (pure true) fun p => do
  let a ← ask p.1
  let b ← ask p.2
  pure (decide (p.1 = p.2 ∨ val _ a = none ∨ val _ a ≠ val _ b))

theorem pr_clash {V : Type} {val : ∀ q, R q → Option V} {ε : ℝ≥0∞}
    (hε : ∀ q v, Pr (D q) (fun r => val q r = some v) ≤ ε) {c T} (hc : c.QBound T) :
    Pr (out D (noClash val c) []) (· = false) ≤ (T + 2 : ℕ) * ((T + 2 : ℕ) * ε) := by
  classical
  let P : Log Q R → Prop := fun L => ∃ a ∈ L, ∃ b ∈ L, a.1 ≠ b.1 ∧ val _ a.2 ≠ none ∧ val _ a.2 = val _ b.2
  have hq : (noClash val c).QBound (T + 2) := hc.bind fun o => by
    cases o
    exacts [.pure _ _, .bind' (Cost.ask _) (fun _ => .bind' (Cost.ask _) (fun _ => .pure _ 0) (Nat.le_refl 1)) le_rfl]
  refine le_trans ?_ (hazard_nil D P _ (T + 2) (fun L q hL hP _ => ?_) hq (by simp [P]))
  · rw [out, Pr_map]
    refine Pr_mono _ fun o ho e => ⟨o.2, List.suffix_refl _, ?_⟩
    simp only [noClash, run_bind, PMF.mem_support_bind_iff] at ho
    obtain ⟨⟨_ | p, L⟩, -, ho⟩ := ho
    · simp at ho; simp [ho] at e
    simp only [Option.elim_some, run_bind, run_ask, PMF.mem_support_bind_iff, pure_def, run_pure,
      PMF.mem_support_pure_iff] at ho
    obtain ⟨a, ha, b, hb, rfl⟩ := ho
    simp only [decide_eq_false_iff_not, not_or, not_not] at e
    exact ⟨_, Log.mem_of_get (ro_le D hb _ _ (ro_get D ha)), _, Log.mem_of_get (ro_get D hb), e⟩
  · refine (Pr_mono _ (F := fun r => ∃ a ∈ L, ∃ v, val _ a.2 = some v ∧ val q r = some v) fun r _ h => ?_).trans
      ((Sylvanite.pr_exists_mem_le _ L _ ε fun a _ => ?_).trans (by gcongr))
    · obtain ⟨a, ha, b, hb, ne, h1, h2⟩ := h
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 h1
      rcases List.mem_cons.1 ha with rfl | ha <;> rcases List.mem_cons.1 hb with rfl | hb
      · exact absurd rfl ne
      · exact ⟨b, hb, v, h2 ▸ hv, hv⟩
      · exact ⟨a, ha, v, hv, h2 ▸ hv⟩
      · exact absurd ⟨a, ha, b, hb, ne, h1, h2⟩ hP
    · cases e : val _ a.2 with
      | none => exact (pr_eq_zero (by simp)).le.trans zero_le
      | some v => exact (Pr_mono _ fun r _ h => by simpa using h).trans (hε q v)

omit [DecidableEq Q] in
/-- A loop returns a value with property `E` at most `n` times as often as one attempt. -/
theorem pr_retryN_le {σ : Type} (h : ∀ q, σ → PMF (R q × σ)) {c : Comp Q R (Option α)} {E : α → Prop}
    {δ : ℝ≥0∞} (hc : ∀ s, Pr (c.run h s) (fun o => ∃ a, o.1 = some a ∧ E a) ≤ δ) (n : ℕ) (s : σ) :
    Pr ((retryN c n).run h s) (fun o => ∃ a, o.1.2 = some a ∧ E a) ≤ n * δ := by
  classical
  induction n generalizing s with
  | zero => exact (pr_eq_zero (by simp [retryN])).le.trans zero_le
  | succ n ih =>
    rw [retryN, run_bind, pr_bind_ex, Nat.cast_succ, add_mul, one_mul, add_comm]
    refine (ex_le_add _ (g := fun o => if ∃ a, o.1 = some a ∧ E a then 1 else 0) ?_).trans
      (add_le_add ((ex_ite_eq_pr _ _).trans_le (hc s)) le_rfl)
    rintro ⟨_ | a, t⟩ -
    · refine le_add_left ?_
      simp only [run_map, Pr_map]; exact ih t
    · refine le_add_right ?_
      simp only [pure_def, run_pure, Pr_pure]; split_ifs <;> simp_all
end generic

variable {S : Suite} {Z : Seeding S} {Dcl : PMF Z.CCl} {Dpk : PMF Z.CPk} {ε : ℝ≥0∞}

open Classical in
/-- Counts the hedge queries for the inputs `xs`. -/
noncomputable def wHedge (xs : S.Inputs) : Z.Q → ℕ
  | .inr (.hedge _ _ _ ys) => if ys = xs then 1 else 0
  | _ => 0

theorem rom_alike (w : Z.Q → ℕ) (q) (s t : Z.Logs) (h : s.1 = t.1 ∧ Alike (fun x => w (.inr x)) s.2 t.2) :
    Lift (fun o o' => o.1 = o'.1 ∧ o.2.1 = o'.2.1 ∧ Alike (fun x => w (.inr x)) o.2.2 o'.2.2) (w q * 1)
      (Z.rom q s) (Z.rom q t) := by
  rcases q with q | q <;> simp only [Seeding.rom, sumH]
  · rw [h.1]; exact Lift.of_map _ _ _ (fun _ _ => ⟨rfl, rfl, h.2⟩) _
  · exact Lift.map_iff ((ro_alike _ q _ _ h.2).mono (fun _ _ x => ⟨x.1, h.1, x.2⟩) le_rfl)

theorem hedge_lift {α} (xs) (c : S.M α) : (Z.lift c).Cost (wHedge xs) 0 :=
  (cost_lift_seed c).mono_weight (by
    rintro (q | _ | _ | _ | _ | _ | _ | _ | _) <;> simp [wHedge, wS, seedOf]
    split_ifs <;> simp)

theorem hedge_forFin {α n} {xs} {c : Fin n → Z.M α} (h : ∀ i, (c i).Cost (wHedge xs) 0) :
    (forFin c).Cost (wHedge xs) 0 := (cost_forFin h).mono (by simp)

theorem hedge_fullKey (xs) : (fullKey Z).Cost (wHedge xs) 0 :=
  .sample _ _ _ fun _ => Cost.map (.bind0 (.bind0 (hedge_forFin fun _ => Cost.ask _) fun _ =>
    hedge_forFin fun _ => Cost.ask _) fun _ => hedge_lift ..) _

theorem hedge_blindN {xs ys} (h : ys ≠ xs) (ck tag r) : (Z.blindN ck tag ys r).Cost (wHedge xs) 0 :=
  .bind0 (.bind0 ((Cost.ask _).mono (by simp [wHedge, h])) fun _ => .bind0 (hedge_forFin fun _ => Cost.ask _)
    fun _ => hedge_forFin fun _ => Cost.ask _) fun _ => hedge_lift ..

/-- No hedge for `xs` has been asked. -/
def Unhedged (xs : S.Inputs) (s : Z.Logs) : Prop := ∀ r κ t, s.2.get (.hedge r κ t xs) = none

theorem Unhedged.run {α xs} {c : Z.M α} (hc : c.Cost (wHedge xs) 0) :
    ∀ o ∈ (c.run Z.rom Z.noLogs).support, Unhedged xs o.2 := fun o ho r κ t => by
  have h := hc.run_measure (h := Z.rom) (fun s : Z.Logs => (s.2.map fun e => wHedge xs (.inr e.1)).sum)
    (fun q s => by
      rcases q with q | q <;> simp only [Seeding.rom, sumH, PMF.mem_support_map_iff]
      · rintro _ ⟨o, -, rfl⟩; simp
      · rintro _ ⟨o, ho, rfl⟩
        rcases mem_support_ro _ ho with ⟨-, e⟩ | ⟨-, -, e⟩ <;> simp [e, add_comm]) _ o ho
  cases e : o.2.2.get (.hedge r κ t xs) with
  | none => rfl
  | some g =>
    have := List.single_le_sum (l := o.2.2.map fun e => wHedge xs (.inr e.1)) (by simp) _
      (List.mem_map_of_mem (Log.mem_of_get e))
    simp [wHedge] at this h; omega

/-- Blind with a known `rnd` on inputs that nobody has hedged still has ideal coins. -/
theorem fixed_close (hZ : Z.Faithful Dcl Dpk ε) {T : ℕ} (ck tag xs r) {s : Z.Logs} (hs : Unhedged xs s)
    (hT : wt Z.seedOf s.2 ≤ T) :
    Close (Z.seedErr ε T) (((Z.blindN ck tag xs r).run Z.rom s).map Prod.fst)
      (((Z.lift (S.blindN ck tag xs)).run Z.rom s).map Prod.fst) := by
  let f := fun ts : Fin S.P.blindTries → Z.BT => Z.lift (Z.blindOn ck tag xs (List.ofFn ts))
  have h1 := (hedgeTapes_CC (Z := Z) T (0 + 0)).left (f := f) fun ts => cost_lift_seed _
  have h2 : CC S.rom Z.seedOf (S.P.blindTries * ε) T 0
      (coin (piPMF fun _ => PMF.uniformOfFintype Z.BT) >>= f) (Z.lift (S.blindN ck tag xs)) :=
    CC.of_RC ((blindOn_RC hZ ck tag xs).subst Z.base)
  have h3 := h1.trans h2 _ .pure (fun _ => .pure _ _) s hT
  rw [bind_pure', bind_pure'] at h3
  refine Close.mono (Close.trans (Close.of_eq (ε := 0) ?_) h3) ?_
  · have e : Z.blindN ck tag xs r = extra (.hedge r ck.kid tag xs) >>= fun g => hedgeTapes g >>= f := by
      simp only [Seeding.blindN, blindTapes, hedgeTapes, bind_assoc, f]
    rw [e, bind_assoc, coin_bind, run_sample, run_bind, extra, run_ask]
    simp only [Seeding.rom, sumH, ro_of_none _ (hs r ck.kid tag), PMF.map_comp, PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun g => close_zero ?_)
    have hc : (hedgeTapes g >>= f).Cost (wHedge xs) 0 := .bind0 (.bind0 (hedge_forFin fun _ => Cost.ask _)
      fun _ => hedge_forFin fun _ => Cost.ask _) fun _ => hedge_lift ..
    simpa [Seeding.rom] using (run_lift _ (rom_alike (wHedge xs)) hc (s := (s.1, ⟨.hedge r ck.kid tag xs, g⟩ :: s.2)) (t := s)
      ⟨rfl, fun q h => Log.get_cons_ne (by rintro rfl; simp [wHedge] at h) _ _⟩).close fun _ _ x => x.1
  · rw [seedErr, zero_add]; gcongr <;> omega

/-- No slot value is likelier than `δ`. -/
def Spreads (S : Suite) (δ : ℝ≥0∞) : Prop := ∀ j v, Pr S.Dw (fun w => S.P.slots w j = v) ≤ δ

theorem pr_blind_eq {δ} (hδ : Spreads S δ) (ck tag xs i v) (L : S.Logs) :
    Pr ((S.blindN ck tag xs).run S.rom L) (fun o => ∃ a, o.1.2 = some a ∧ a.2.blind (S.P.main i) = v)
      ≤ S.P.blindTries * δ := by
  classical
  simp only [Suite.blindN, run_bind, pr_bind_ex]
  refine ex_le_of_le _ fun a _ => ?_
  split
  swap; · exact (pr_eq_zero (by simp)).le.trans zero_le
  rename_i h _
  rw [run_bind, pr_bind_ex]
  refine ex_le_of_le _ fun x _ => ?_
  split_ifs with h0
  · exact (pr_eq_zero (by simp)).le.trans zero_le
  rw [Client.run_liftCl, Pr_map]
  refine pr_retryN_le S.cl.ro (E := fun a : S.Request × S.ClientState => a.2.blind (S.P.main i) = v)
    (fun s => ?_) _ _
  simp only [Suite.blindAttempt, coin_bind, run_sample, pr_bind_ex]
  refine ex_le_of_le _ fun sel _ => ?_
  refine le_trans (ex_mono _ (g := fun o => if ∃ c, o = some c ∧ S.P.slots c.w (S.P.main i) = v * x.1 i
    then 1 else 0) fun o _ => ?_) ?_
  · split_ifs with e
    · exact Pr_le_one _ _
    refine (pr_eq_zero ?_).le
    rintro p hp ⟨a, ha, rfl⟩
    rcases o with _ | c
    · simp at hp; simp [hp] at ha
    simp only [run_bind, PMF.mem_support_bind_iff] at hp
    obtain ⟨⟨_ | π, L'⟩, -, hp⟩ := hp
    · simp at hp; simp [hp] at ha
    dsimp only at hp
    split_ifs at hp <;> simp at hp <;> simp [hp] at ha
    subst ha
    refine e ⟨c, rfl, ?_⟩
    simp [blindOf, slotX, div_mul_cancel₀ _ (not_exists.1 h0 i)]
  · rw [ex_ite_eq_pr, encCoins]
    refine (Pr_bind_le_add (ε := 0) _ _ _ _ (hδ (S.P.main i) (v * x.1 i)) fun w hw => ?_).trans_eq (add_zero _)
    refine (pr_eq_zero ?_).le
    rintro o ho ⟨c, rfl, e⟩
    split_ifs at ho
    · simp [Pure.pure] at ho
    simp only [Bind.bind, Pure.pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Option.some.injEq] at ho
    obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := ho
    exact hw e

end Sylvanite.Witness
