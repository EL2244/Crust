import Meta.Num
import Sylvanite.Spec.Math.Tokens.MacRom
import Sylvanite.Proof.Math.Tokens.Records
import Sylvanite.Proof.Math.Oracle.Bets
import Sylvanite.Proof.Math.Oracle.Eager
import Sylvanite.Proof.Math.Oracle.Hidden
import Sylvanite.Proof.Math.Hash
/-!
Lemmas for the MAC in the classical random-oracle model: the oracle at a secret prefix replaced by a private table,
and the chance of guessing a tag.
-/
open ENNReal PMF
namespace Sylvanite.Tok.MacRom
open Final.Model Privacy Sylvanite.Comp

abbrev Q2 := Bytes ⊕ Bytes
abbrev R2 (_ : Q2) := Block
abbrev Key := Fin 32 → Byte
noncomputable abbrev D2 := unif R2
noncomputable abbrev D1 := unif R1

def pre (k : Key) (m : Bytes) : Bytes := List.replicate 8 0 ++ List.ofFn k ++ m

theorem pre_inj {k k' m m'} (h : pre k m = pre k' m') : k = k' ∧ m = m' := by
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
  exact ⟨List.ofFn_injective (List.append_cancel_left h1), h2⟩

/-! ### A private table in place of the oracle at a secret prefix -/

def keyed (k : Key) : ∀ x : Q2, Comp Bytes R1 (R2 x)
  | .inl q => ask (R := R1) q
  | .inr m => ask (R := R1) (pre k m)

def Hit (k : Key) (L : Log Q2 R2) : Prop := ∃ m, L.get (.inl (pre k m)) ≠ none

theorem keyed_le_at {α} (c : Comp Q2 R2 α) (k : Key) (E : α → Prop) :
    Pr (out D1 (c.subst (keyed k)) []) E ≤ Pr (c.run (ro D2) []) fun o => E o.1 ∨ Hit k o.2 := by
  let Φ (L : Log Bytes R1) (t : Log Q2 R2) :=
    (∀ q, (∀ m, q ≠ pre k m) → L.get q = t.get (.inl q)) ∧ ∀ m, L.get (pre k m) = t.get (.inr m)
  have hb : ∀ x t, Hit k t → ∀ o ∈ (ro D2 x t).support, Hit k o.2 := by
    rintro x t ⟨m, h⟩ o ho
    obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 h
    exact ⟨m, by simp [ro_le D2 ho _ _ hr]⟩
  have key := run_until_bad (h := fun x L => (keyed k x).run (ro D1) L) (h' := ro D2) Φ (fun _ => False) (Hit k)
    (by simp) hb ?_ c (s := []) (t := []) ⟨fun _ _ => rfl, fun _ => rfl⟩
  · rw [out, run_subst, Pr_map]
    simpa using key.pr_le (E := fun o => E o.1) (E' := fun o => E o.1 ∨ Hit k o.2) fun a b h ha => by
      rcases h with h | h | h; exacts [h.elim, .inr h, .inl (h.1 ▸ ha)]
  rintro x L t ⟨h1, h2⟩ - hn
  rcases x with q | j
  · by_cases hq : ∃ j, q = pre k j
    · obtain ⟨j, rfl⟩ := hq
      exact .of_forall fun a _ b hb => .inr (.inl ⟨j, by simp [ro_get D2 hb]⟩)
    · push Not at hq
      simp only [keyed, run_ask]
      cases e : L.get q with
      | some r =>
        rw [ro_of_some D1 e, ro_of_some D2 ((h1 q hq).symm.trans e)]
        exact .pure (.inr (.inr ⟨rfl, h1, h2⟩))
      | none =>
        rw [ro_of_none D1 e, ro_of_none D2 ((h1 q hq).symm.trans e)]
        refine .of_map _ _ _ fun r _ => .inr (.inr ⟨rfl, fun q' h' => ?_, fun j => ?_⟩)
        · by_cases e' : q' = q
          · subst e'; simp
          · exact (Log.get_cons_ne e' _ _).trans ((h1 q' h').trans (Log.get_cons_ne (by simpa using e') _ _).symm)
        · exact (Log.get_cons_ne (hq j).symm _ _).trans ((h2 j).trans (Log.get_cons_ne (by simp) _ _).symm)
  · simp only [keyed, run_ask]
    cases e : L.get (pre k j) with
    | some r =>
      rw [ro_of_some D1 e, ro_of_some D2 ((h2 j).symm.trans e)]
      exact .pure (.inr (.inr ⟨rfl, h1, h2⟩))
    | none =>
      rw [ro_of_none D1 e, ro_of_none D2 ((h2 j).symm.trans e)]
      refine .of_map _ _ _ fun r _ => .inr (.inr ⟨rfl, fun q' h' => ?_, fun j' => ?_⟩)
      · exact (Log.get_cons_ne (h' j) _ _).trans ((h1 q' h').trans (Log.get_cons_ne (by simp) _ _).symm)
      · by_cases e' : j' = j
        · subst e'; simp
        · exact (Log.get_cons_ne (fun h => e' (pre_inj h).2) _ _).trans
            ((h2 j').trans (Log.get_cons_ne (by simpa using e') _ _).symm)

/-! ### Guessing a tag of the private table -/

variable (tg : Block → Bytes)

/-- Returns true if one of the guesses is right, and otherwise runs `K`. -/
def guard : List (Bytes × Bytes) → Comp Q2 R2 Bool → Comp Q2 R2 Bool
  | [], K => K
  | g :: gs, K => ask (R := R2) (.inr g.1) >>= fun r => if tg r = g.2 then .pure true else guard gs K

theorem guard_snoc (gs g K) : guard tg (gs ++ [g]) K = guard tg gs (guard tg [g] K) := by
  induction gs with
  | nil => rfl
  | cons a gs ih => simp only [List.cons_append, guard, ih]

theorem guard_congr (gs) {K K' : Comp Q2 R2 Bool} (h : ∀ L, out D2 K L = out D2 K' L) (L) :
    out D2 (guard tg gs K) L = out D2 (guard tg gs K') L := by
  induction gs generalizing L with
  | nil => exact h L
  | cons a gs ih => exact out_congr D2 _ (fun r L => by split_ifs; exacts [rfl, ih L]) L

theorem guard_pull {β} (gs) (c : Comp Q2 R2 β) (K : β → Comp Q2 R2 Bool) (L) :
    out D2 (guard tg gs (c >>= K)) L = out D2 (c >>= fun b => guard tg gs (K b)) L := by
  induction gs generalizing L with
  | nil => rfl
  | cons a gs ih =>
    simp only [guard]
    rw [← out_comm]
    refine out_congr D2 _ (fun r L => ?_) L
    split_ifs
    · exact (out_drop D2 c _ L).symm
    · exact ih L

/-- The sum of the chances of the guesses. -/
noncomputable def pot (gs : List (Bytes × Bytes)) (L : Log Q2 R2) : ℝ≥0∞ :=
  (gs.map fun g => Pr (out D2 (ask (R := R2) (.inr g.1)) L) (tg · = g.2)).sum

theorem ex_pot {β} (gs) (c : Comp Q2 R2 β) (L) : Ex (c.run (ro D2) L) (fun o => pot tg gs o.2) = pot tg gs L := by
  induction gs with
  | nil => simp [pot, ex_const]
  | cons g gs ih =>
    simp only [pot, List.map_cons, List.sum_cons] at ih ⊢
    rw [ex_add, ih, ← pr_bind_ex, out_run]

theorem guard_false (gs L) : Pr (out D2 (guard tg gs (.pure false)) L) (· = true) ≤ pot tg gs L := by
  classical
  induction gs generalizing L with
  | nil => simp [guard]
  | cons g gs ih =>
    simp only [guard, pot, List.map_cons, List.sum_cons]
    rw [out_bind, pr_bind_ex, ← pot, ← ex_pot tg gs (ask (R := R2) (.inr g.1)), out, Pr_map, pr_eq_ex, ← ex_add]
    refine ex_mono _ fun o _ => ?_
    split_ifs
    · exact (Pr_le_one _ _).trans le_self_add
    · rw [zero_add]; exact ih _

noncomputable abbrev M1 := Final.rom Bytes R1
abbrev AQ := (M1.E ⊕ Bytes) ⊕ MacQ
abbrev AR : AQ → Type := SumR (SumR M1.RE R1) MacQ.Ans

def ideal : ∀ q : AQ, Sealed → Comp Q2 R2 (AR q × Sealed)
  | .inl (.inl e), _ => e.elim
  | .inl (.inr q), s => (·, s) <$> ask (R := R2) (.inl q)
  | .inr q, s => holder (fun _ m => tg <$> ask (R := R2) (.inr m)) [] q s

def forged {α} (A : Comp AQ AR α) (s : Sealed) : Comp Q2 R2 Bool := (·.2.forged) <$> A.sim (ideal tg) s

theorem forged_query {α} (q : AQ) (k : AR q → Comp AQ AR α) (s) :
    forged tg (.query q k) s = ideal tg q s >>= fun o => forged tg (k o.1) o.2 := by
  simp only [forged, sim_query, map_def]; exact bind_assoc' ..

theorem forged_stays {α} (A : Comp AQ AR α) (ms L) : out D2 (forged tg A ⟨ms, true⟩) L = PMF.pure true := by
  have h : (forged tg A ⟨ms, true⟩).Always (· = true) := by
    refine (Always.sim (fun s : Sealed => s.forged = true) ?_ A _ rfl).bind fun o ho => ho
    rintro ((e | q) | (m | ⟨m, t⟩)) s hs
    · exact e.elim
    · exact Always.map _ fun _ => hs
    · exact Always.map _ fun _ => hs
    · exact Always.map _ fun _ => by simp [hs]
  rw [out, map_congr_support _ (g := fun _ => true) (h.run _ _)]
  exact PMF.map_const ..

theorem guess_le {ε : ℝ≥0∞} (hε : ∀ t, Pr (uniformOfFintype Block) (tg · = t) ≤ ε) {α} {A : Comp AQ AR α} {n}
    (hA : A.Cost (Sum.elim (fun _ => 0) MacQ.wCheck) n) (gs ms) (L : Log Q2 R2)
    (hL : ∀ m, m ∉ ms → L.get (.inr m) = none) :
    Pr (out D2 (guard tg gs (forged tg A ⟨ms, false⟩)) L) (· = true) ≤ pot tg gs L + n * ε := by
  have pull : ∀ {β} (x : Q2) (gs) (K : Block → Comp Q2 R2 Bool) (L) (δ : ℝ≥0∞) (_ : β),
      (∀ o ∈ (ro D2 x L).support, Pr (out D2 (guard tg gs (K o.1)) o.2) (· = true) ≤ pot tg gs o.2 + δ) →
      Pr (out D2 (guard tg gs (ask (R := R2) x >>= K)) L) (· = true) ≤ pot tg gs L + δ := by
    intro _ x gs K L δ _ h
    rw [guard_pull, out_bind, pr_bind_ex, ← ex_pot tg gs (ask (R := R2) x)]
    exact ex_le_add _ (by simpa using h)
  have keep : ∀ {x L} {o : Block × Log Q2 R2} {m}, o ∈ (ro D2 x L).support → L.get (.inr m) = none →
      x ≠ .inr m → o.2.get (.inr m) = none := by
    intro x L o m ho h hx
    rcases mem_support_ro D2 ho with ⟨-, e⟩ | ⟨-, -, e⟩ <;> rw [e]
    exacts [h, (Log.get_cons_ne hx.symm _ _).trans h]
  induction hA generalizing gs ms L with
  | pure a n => exact (guard_false tg gs L).trans le_self_add
  | sample p k n _ ih =>
    have : forged tg (.sample p k) ⟨ms, false⟩ = coin p >>= fun b => forged tg (k b) ⟨ms, false⟩ := rfl
    rw [this, guard_pull, coin_bind, out_sample]
    exact Pr_bind_le _ _ _ fun b _ => ih b gs ms L hL
  | query q k n _ ih =>
    rw [forged_query]
    rcases q with (e | q) | (m | ⟨m, t⟩)
    · exact e.elim
    · simp only [ideal, map_def, bind_assoc', pure_bind', Sum.elim_inl, zero_add]
      exact pull _ _ _ _ _ () fun o ho => ih _ _ _ _ fun m hm => keep ho (hL m hm) (by simp)
    · simp only [ideal, holder, map_def, bind_assoc', pure_bind', Sum.elim_inr, MacQ.wCheck, zero_add]
      exact pull _ _ _ _ _ () fun o ho => ih _ _ _ _ fun m' hm => keep ho (hL m' fun h => hm (by simp [h]))
        (by rintro h; cases h; simp at hm)
    · simp only [ideal, holder, map_def, bind_assoc', pure_bind', Sum.elim_inr, MacQ.wCheck]
      by_cases hm : m ∈ ms
      · simp only [hm, not_true, decide_false, Bool.and_false, Bool.or_false]
        refine pull _ _ _ _ _ () fun o ho => (ih _ _ _ _ fun m' hm' => keep ho (hL m' hm') ?_).trans ?_
        · rintro h; cases h; exact hm' hm
        · gcongr; omega
      · rw [guard_congr tg gs (K' := guard tg [(m, t)] (forged tg (k false) ⟨ms, false⟩)), ← guard_snoc]
        · refine (ih _ _ _ _ hL).trans ?_
          have : Pr (out D2 (ask (R := R2) (.inr m)) L) (tg · = t) ≤ ε := by
            rw [out, run_ask, ro_of_none D2 (hL m hm), PMF.map_comp, Pr_map]; exact hε t
          simp only [pot, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            add_zero, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]
          gcongr
        · intro L
          refine out_congr D2 _ (fun r L => ?_) L
          by_cases h : tg r = t
          · simp [h, hm, forged_stays]
          · simp [h, guard]

theorem card_word : Fintype.card Word = 2 ^ 64 := by
  rw [← Fintype.card_fin (2 ^ 64)]; exact Fintype.card_congr BitVec.equivFin.toEquiv
theorem card_byte : Fintype.card Byte = 2 ^ 8 := by
  rw [← Fintype.card_fin (2 ^ 8)]; exact Fintype.card_congr BitVec.equivFin.toEquiv

theorem macTag_le (t : Bytes) : Pr (uniformOfFintype Block) (macTag · = t) ≤ (2 ^ num(digestBits) : ℝ≥0∞)⁻¹ := by
  classical
  let e : Block ≃ (Fin num(digestWords) → Word) × (Fin num(17 - digestWords) → Word) := (Fin.appendEquiv num(digestWords) num(17 - digestWords)).symm
  have h : uniformOfFintype Block = (uniformOfFintype (Fin num(17 - digestWords) → Word)).bind fun y =>
      (uniformOfFintype (Fin num(digestWords) → Word)).map fun x => e.symm (x, y) := by
    ext b
    obtain ⟨⟨x, y⟩, rfl⟩ := e.symm.surjective b
    simp only [PMF.bind_apply, PMF.map_apply, uniformOfFintype_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
    rw [tsum_eq_single y (by intro y' h; simp only [h.symm, and_false, if_false, tsum_zero, mul_zero]),
      tsum_eq_single x (by intro x' h; simp only [h.symm, false_and, if_false])]
    simp only [and_self, if_true, Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul]
    rw [ENNReal.mul_inv (.inr (natCast_ne_top _)) (.inl (natCast_ne_top _)), mul_comm]
  rw [h]
  refine Pr_bind_le _ _ _ fun y _ => ?_
  rw [Pr_map]
  have d : ∀ x, Hash.digest (e.symm (x, y)) = x := fun x => funext fun i => Fin.append_left x y i
  refine (Hidden.pr_unif_unique fun a b ha hb => ?_).trans_eq ?_
  · rw [macTag, d] at ha hb
    exact List.ofFn_injective (Hash.bytes_injective (ha.trans hb.symm))
  · rw [Fintype.card_fun, card_word, Fintype.card_fin, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat]

theorem real_eq {α} (k : Key) (A : Comp AQ AR α) (s) (L : Log Bytes R1) :
    (serve (M := M1) (holder roMac (List.ofFn k)) A s).run M1.step L =
      ((A.sim (ideal macTag) s).subst (keyed k)).run (ro D1) L := by
  rw [run_subst, run_sim]
  refine (run_sim _ M1.step A s L).trans ?_
  congr 2
  funext q t
  simp only [compose, ← run_subst]
  congr 1
  rcases q with (e | q) | (m | ⟨m, u⟩)
  · exact e.elim
  · simp only [ideal, subst_map, subst_ask, keyed, run_map, run_ask]; rfl
  all_goals simp only [ideal, keyed, holder, roMac, hon, pre, subst_map, subst_ask, run_map, run_ask]; rfl

end Sylvanite.Tok.MacRom
