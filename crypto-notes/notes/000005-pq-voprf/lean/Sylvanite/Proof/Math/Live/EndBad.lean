import Sylvanite.Proof.Math.Live.RateDefs
import Sylvanite.Proof.Math.Protocol.Client.Popriv1
import Sylvanite.Proof.Math.Protocol.Client.GameBad
import Sylvanite.Proof.Math.Protocol.Omu.KeyGen
/-! Why an honest run can fail over typed oracles: a loop gives up, or a hash value is unusable. -/
open ENNReal
namespace Sylvanite.Suite
open Privacy
open _root_.Sylvanite.Comp hiding pure bind
open PMF (mem_support_bind_iff mem_support_map_iff)
variable {S : Suite}

/-- A loop whose attempts each fail with probability at most `ρ`. -/
theorem pr_retry_none {Q : Type} {R : Q → Type} {σ α : Type} (h : ∀ q, σ → PMF (R q × σ))
    {c : Comp Q R (Option α)} (I : ℕ → σ → Prop) {ρ : ℝ≥0∞}
    (hI : ∀ i s, I (i + 1) s → ∀ o ∈ (c.run h s).support, o.1 = none → I i o.2)
    (hρ : ∀ i s, I (i + 1) s → Pr (c.run h s) (fun o => o.1 = none) ≤ ρ) (n : ℕ) (s : σ)
    (hs : I n s) : Pr ((retry c n).run h s) (fun o => o.1 = none) ≤ ρ ^ n := by
  classical
  induction n generalizing s with
  | zero => rw [pow_zero]; exact Pr_le_one _ _
  | succ n ih =>
    rw [run_retry_succ, pr_bind_ex]
    calc _ ≤ Ex (c.run h s) fun o => (if o.1 = none then 1 else 0) * ρ ^ n := by
          refine ex_mono _ fun o ho => ?_
          obtain ⟨_ | a, t⟩ := o
          · simpa using ih t (hI n s hs _ ho rfl)
          · exact (pr_eq_zero (by simp)).le.trans zero_le
      _ ≤ _ := by
          rw [ex_mul_const, ex_ite_eq_pr, pow_succ']
          gcongr
          exact hρ n s hs

theorem pr_keyGen_none {cp cv T : ℕ} {a : ℝ≥0∞} (hc : S.pk.Costs cp cv) (ha : S.KeyRate T a)
    (hT : S.P.keyTries * (cp + 1) ≤ T) :
    Pr (S.keyGen.run S.rom S.noLogs) (fun o => o.1 = none) ≤ (1 - a) ^ S.P.keyTries := by
  refine pr_retry_none S.rom (fun i L => ∃ t, t + i * (cp + 1) ≤ T ∧ S.Leftover t L) ?_ ?_ _ _
    ⟨0, by omega, leftover_nil 0⟩
  · rintro i L ⟨t, ht, hL⟩ o ho hn
    exact ⟨_, by rw [add_mul] at ht; omega, leftover_of_fail hc hL o ho hn⟩
  · rintro i L ⟨t, ht, hL⟩
    have h := Pr_add_not (S.keyAttempt.run S.rom L) fun o => o.1.isSome = true
    refine ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top one_ne_top
      ((ha _ (leftover_nil _)).trans (Pr_le_one _ _))) ?_
    rw [← h]
    exact add_le_add (ha L (hL.mono (by omega))) (Pr_mono _ fun o _ e => by simp [e])

theorem pr_blind_none {cp cv T : ℕ} {f : ℝ≥0∞} (hc : S.cl.Costs cp cv) (hf : S.BlindFails T f)
    (ck tag inputs) {h x} (hh : ∀ b, Neg.nsq (S.P.short (h b)) ≤ S.P.Fh2) (hx : ∀ i, x i ≠ 0)
    (n : ℕ) (L : S.cl.L) (hL : L.length + n * cp ≤ T) :
    Pr ((retryN (S.blindAttempt ck tag inputs h x) n).run S.cl.ro L) (fun o => o.1.2 = none)
      ≤ f ^ n := by
  have := pr_retry_none S.cl.ro (c := S.blindAttempt ck tag inputs h x)
    (fun i L => L.length + i * cp ≤ T) (fun i L hi o ho _ => by
      have := run_ro_length _ (blindAttempt_qbound hc ck tag inputs h x) _ _ ho
      rw [add_mul] at hi; omega)
    (fun i L hi => hf ck tag inputs h x hh hx L (by omega)) n L hL
  rwa [retry_eq_retryN, run_map, Pr_map] at this

/-- The table holds a tag with no short lift, a point 0, or a point that cancels the key. -/
def Stuck (k : S.P.Blk → S.P.F) (L : Log S.HQ S.HR) : Prop :=
  (∃ κ t r, L.get (.ht κ t) = some r ∧ S.H.toH r = none) ∨
  ∃ κ t i r, L.get (.h1 κ t i) = some r ∧ (S.H.toX r = 0 ∨ (Fin.tail k = 0 ∧ k 0 + S.H.toX r = 0) ∨
    ∃ r' h, L.get (.ht κ t) = some r' ∧ S.H.toH r' = some h ∧ S.P.tagKey k h + S.H.toX r = 0)

variable {k : S.P.Blk → S.P.F}

theorem Stuck.mono {L L' : Log S.HQ S.HR} (h : L.Le L') : Stuck k L → Stuck k L'
  | .inl ⟨κ, t, r, a, b⟩ => .inl ⟨κ, t, r, h _ _ a, b⟩
  | .inr ⟨κ, t, i, r, a, .inl b⟩ => .inr ⟨κ, t, i, r, h _ _ a, .inl b⟩
  | .inr ⟨κ, t, i, r, a, .inr (.inl b)⟩ => .inr ⟨κ, t, i, r, h _ _ a, .inr (.inl b)⟩
  | .inr ⟨κ, t, i, r, a, .inr (.inr ⟨r', e, b, c⟩)⟩ =>
    .inr ⟨κ, t, i, r, h _ _ a, .inr (.inr ⟨r', e, h _ _ b, c⟩)⟩

/-- Counts the hashes of tags and inputs. -/
def wPt : S.Q → ℕ
  | .inl (.ht ..) => 1
  | .inl (.h1 ..) => 1
  | _ => 0

/-- One more entry makes the table stuck with at most this probability. -/
theorem stuck_step {εt ε₁ εT : ℝ≥0∞} (ht : S.TagFails εt) (hs : S.H.Spread ε₁ εT) {T : ℕ}
    {L : Log S.HQ S.HR} (hL : L.length ≤ T) (hb : ¬ Stuck k L) (q : S.HQ) :
    Pr (ro (unif S.HR) q L) (fun o => Stuck k o.2)
      ≤ wPt (.inl q) * (εt + 3 * ε₁ + T * εT) := by
  classical
  cases hq : L.get q with
  | some r => rw [ro_of_some _ hq]; exact (pr_eq_zero (by simpa using hb)).le.trans zero_le
  | none =>
  rw [ro_of_none _ hq, Pr_map]
  have other : (∀ κ t, HQ.ht κ t ≠ q) → (∀ κ t i, HQ.h1 κ t i ≠ q) →
      Pr (unif S.HR q) (fun r => Stuck k (⟨q, r⟩ :: L))
        ≤ wPt (.inl q) * (εt + 3 * ε₁ + T * εT) := fun a b =>
    (pr_eq_zero fun r _ h => hb (by
      simpa only [Stuck, Log.get_cons_ne (a _ _), Log.get_cons_ne (b _ _ _)] using h)).le.trans
      zero_le
  cases q with
  | expA => exact other (by simp) (by simp)
  | kid => exact other (by simp) (by simp)
  | hc => exact other (by simp) (by simp)
  | h2 => exact other (by simp) (by simp)
  | h1 κ t i =>
    rw [wPt, Nat.cast_one, one_mul]
    let b : S.P.F := ((L.get (.ht κ t)).bind S.H.toH).elim 0 fun h => -S.P.tagKey k h
    refine le_trans (Pr_mono _ (F := fun r => S.H.toX r = 0 ∨ S.H.toX r = -k 0 ∨ S.H.toX r = b)
      fun r _ h => ?_) ?_
    · have e : ∀ κ' t', Log.get (⟨.h1 κ t i, r⟩ :: L) (HQ.ht κ' t') = L.get (.ht κ' t') :=
        fun _ _ => Log.get_cons_ne (by simp) _ _
      simp only [Stuck, e] at h
      rcases h with h | ⟨κ', t', i', r', a, h⟩
      · exact absurd (.inl h) hb
      by_cases c : HQ.h1 κ' t' i' = HQ.h1 (S := S) κ t i
      · cases c
        rw [Log.get_cons_self] at a
        cases a
        rcases h with h | h | ⟨r', h, a, c, d⟩
        · exact .inl h
        · exact .inr (.inl (eq_neg_of_add_eq_zero_right h.2))
        · refine .inr (.inr ?_)
          simp only [b, a, c, Option.bind_some, Option.elim_some]
          exact eq_neg_of_add_eq_zero_right d
      · rw [Log.get_cons_ne c] at a
        exact absurd (.inr ⟨_, _, _, _, a, h⟩) hb
    · refine ((Pr_or ..).trans (add_le_add (hs.x 0) ((Pr_or ..).trans
        (add_le_add (hs.x _) (hs.x b))))).trans ?_
      exact le_add_right (le_add_left (by
        rw [show (3 : ℝ≥0∞) = 1 + (1 + 1) by norm_num]; simp [add_mul]))
  | ht κ t =>
    rw [wPt, Nat.cast_one, one_mul]
    let pt : (Σ q, S.HR q) → S.P.F := fun
      | ⟨.h1 .., r⟩ => S.H.toX r
      | _ => 0
    refine le_trans (Pr_mono _ (F := fun r => S.H.toH r = none ∨ (Fin.tail k ≠ 0 ∧
      ∃ x ∈ L, ∃ h, S.H.toH r = some h ∧ h ⬝ᵥ Fin.tail k = -(k 0 + pt x))) fun r _ h => ?_) ?_
    · have e : ∀ κ' t' i', Log.get (⟨.ht κ t, r⟩ :: L) (HQ.h1 κ' t' i') = L.get (.h1 κ' t' i') :=
        fun _ _ _ => Log.get_cons_ne (by simp) _ _
      have e' : ∀ κ' t' r', Log.get (⟨.ht κ t, r⟩ :: L) (HQ.ht κ' t') = some r' →
          r' = r ∨ L.get (.ht κ' t') = some r' := fun κ' t' r' a => by
        by_cases c : HQ.ht κ' t' = HQ.ht (S := S) κ t
        · cases c; rw [Log.get_cons_self] at a; cases a; exact .inl rfl
        · exact .inr (Log.get_cons_ne c _ _ ▸ a)
      simp only [Stuck, e] at h
      rcases h with ⟨κ', t', r', a, h⟩ | ⟨κ', t', i', r', a, h | h | ⟨r'', h, b, c, d⟩⟩
      · rcases e' _ _ _ a with rfl | a
        exacts [.inl h, absurd (.inl ⟨_, _, _, a, h⟩) hb]
      · exact absurd (.inr ⟨_, _, _, _, a, .inl h⟩) hb
      · exact absurd (.inr ⟨_, _, _, _, a, .inr (.inl h)⟩) hb
      rcases e' _ _ _ b with rfl | b
      · rw [Bad.tagKey_eq] at d
        refine .inr ⟨fun z => hb (.inr ⟨_, _, _, _, a, .inr (.inl ⟨z, by simpa [z] using d⟩)⟩),
          _, Log.mem_of_get a, h, c, ?_⟩
        simp only [pt]; linear_combination d
      · exact absurd (.inr ⟨_, _, _, _, a, .inr (.inr ⟨_, _, b, c, d⟩)⟩) hb
    · rw [add_assoc]
      refine (Pr_or ..).trans (add_le_add ht (le_add_left ?_))
      by_cases hk : Fin.tail k = 0
      · exact (pr_eq_zero fun _ _ h => h.1 hk).le.trans zero_le
      refine (Pr_mono _ fun _ _ h => h.2).trans ((pr_exists_mem_le _ L _ εT
        fun x _ => hs.h _ _ hk).trans ?_)
      gcongr

theorem rom_step_le (q : S.Q) (L : S.Logs) : ∀ o ∈ (S.rom q L).support, L.1.Le o.2.1 := by
  rcases q with q | q <;> simp only [rom, sumH, mem_support_map_iff] <;> rintro _ ⟨o, ho, rfl⟩
  exacts [ro_le _ ho, .refl _]

theorem run_rom_le {α} (c : S.M α) (L : S.Logs) : ∀ o ∈ (c.run S.rom L).support, L.1.Le o.2.1 :=
  run_inv _ (fun L' : S.Logs => L.1.Le L'.1) (fun q s h o ho => h.trans (rom_step_le q s o ho)) c L
    (.refl _)

theorem mem_hash {q : S.HQ} {L : S.Logs} {o} (ho : o ∈ ((hash q).run S.rom L).support) :
    o.2.1.get q = some o.1 ∧ o.2.2 = L.2 := by
  rw [run_hash_rom, mem_support_map_iff] at ho
  obtain ⟨o, ho, rfl⟩ := ho
  exact ⟨ro_get _ ho, rfl⟩

theorem stuck_of_prf {kid tag input} {L : S.Logs} {o}
    (ho : o ∈ ((S.prf kid k tag input).run S.rom L).support) (hn : o.1 = none) : Stuck k o.2.1 := by
  simp only [prf, run_bind, mem_support_bind_iff] at ho
  obtain ⟨a, ha, ho⟩ := ho
  have h1 := (mem_hash ha).1
  split at ho
  · rename_i h hh
    simp only [run_bind, mem_support_bind_iff] at ho
    obtain ⟨b, hb, ho⟩ := ho
    have h2 := (mem_hash hb).1
    split_ifs at ho with hz
    · obtain rfl : o = (none, b.2) := by simpa using ho
      exact .inr ⟨_, _, _, _, h2, hz.imp_right fun z =>
        .inr ⟨_, _, run_rom_le _ _ _ hb _ _ h1, hh, z⟩⟩
    · rw [run_map, mem_support_map_iff] at ho
      obtain ⟨_, -, rfl⟩ := ho
      simp at hn
  · rename_i hh
    obtain rfl : o = (none, a.2) := by simpa using ho
    exact .inl ⟨_, _, _, h1, by
      cases e : S.H.toH a.1 with
      | none => rfl
      | some h => exact absurd e (hh h)⟩

/-- What holds after one call of a family still holds after all of them. -/
theorem forFin_stuck {α : Type} {n : ℕ} {c : Fin n → S.M α} {P : α → Prop}
    (hc : ∀ i L, ∀ o ∈ ((c i).run S.rom L).support, P o.1 → Stuck k o.2.1) (L : S.Logs) :
    ∀ o ∈ ((forFin c).run S.rom L).support, ∀ i, P (o.1 i) → Stuck k o.2.1 := by
  induction n generalizing L with
  | zero => exact fun _ _ i => i.elim0
  | succ n ih =>
    intro o ho i
    simp only [forFin_succ, run_bind, mem_support_bind_iff, run_pure, PMF.support_pure,
      Set.mem_singleton_iff] at ho
    obtain ⟨a, ha, b, hb, rfl⟩ := ho
    refine Fin.cases (fun h => ?_) (fun i h => ?_) i
    · exact (hc 0 L a ha h).mono (run_rom_le _ _ b hb)
    · exact ih (fun i => hc i.succ) _ b hb i h

theorem stuck_of_directAll {sk : S.ServerKey} {tag x} {L : S.Logs} {o}
    (ho : o ∈ ((directAll sk tag x).run S.rom L).support) (hn : o.1 = none) :
    Stuck sk.coins.k o.2.1 := by
  rw [directAll, run_map, mem_support_map_iff] at ho
  obtain ⟨v, hv, rfl⟩ := ho
  by_contra hb
  rw [if_pos fun i => ?_] at hn
  · cases hn
  · by_contra e
    exact hb (forFin_stuck (P := (· = none)) (fun i L o ho => stuck_of_prf ho) L v hv i
      (by simpa using e))

/-- Blind, then anything: either the table is stuck, or all attempts failed, or Blind returned. -/
theorem pr_blindN {cp cv T : ℕ} {f : ℝ≥0∞} (hc : S.cl.Costs cp cv) (hf : S.BlindFails T f)
    (ck tag inputs) {K : ℕ × Option (S.Request × S.ClientState) → S.M Bool}
    (hK : ∀ r L, r.2.isSome → ∀ o ∈ ((K r).run S.rom L).support, o.1 = false → Stuck k o.2.1)
    (L : S.Logs) (hL : L.2.1.length + S.P.blindTries * cp ≤ T) :
    Pr ((S.blindN ck tag inputs >>= K).run S.rom L) (fun o => o.1 = false ∧ ¬ Stuck k o.2.1)
      ≤ f ^ S.P.blindTries := by
  classical
  have dead : ∀ (c : S.M Bool) L, Stuck k L.1 →
      Pr (c.run S.rom L) (fun o => o.1 = false ∧ ¬ Stuck k o.2.1) ≤ f ^ S.P.blindTries :=
    fun c L h => (pr_eq_zero fun o ho e => e.2 (h.mono (run_rom_le c L o ho))).le.trans zero_le
  simp only [blindN, bind_assoc]
  rw [run_bind, pr_bind_ex]
  refine ex_le_of_le _ fun a ha => ?_
  cases hh : S.H.toH a.1 with
  | none => exact dead _ _ (.inl ⟨_, _, _, (mem_hash ha).1, hh⟩)
  | some h =>
  simp only [bind_assoc]
  rw [run_bind, pr_bind_ex]
  refine ex_le_of_le _ fun x hx => ?_
  split_ifs with h0
  · obtain ⟨i, hi⟩ := h0
    refine dead _ _ (forFin_stuck (P := (· = 0)) (fun i L o ho e => ?_) _ x hx i hi)
    rw [run_map, mem_support_map_iff] at ho
    obtain ⟨o, ho, rfl⟩ := ho
    exact .inr ⟨_, _, _, _, (mem_hash ho).1, .inl e⟩
  have hl : x.2.2.1.length ≤ L.2.1.length := by
    have := Client.run_clLen (Client.points_cl ck.kid tag inputs) _ _ hx
    rwa [(mem_hash ha).2] at this
  rw [run_bind, pr_bind_ex, Client.run_liftCl, ex_map]
  refine le_trans (ex_mono _ (g := fun o => if o.1.2 = none then 1 else 0) fun o _ => ?_) ?_
  · split_ifs with e
    · exact Pr_le_one _ _
    · exact (pr_eq_zero fun p hp c => c.2 (hK _ _ (Option.isSome_iff_ne_none.2 e) p hp c.1)).le
  · rw [ex_ite_eq_pr]
    exact pr_blind_none hc hf ck tag inputs (S.H.toH_short _ _ hh) (not_exists.1 h0) _ _ (by omega)

end Sylvanite.Suite
