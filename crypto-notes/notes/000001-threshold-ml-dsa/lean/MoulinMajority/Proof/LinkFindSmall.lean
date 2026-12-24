import MoulinMajority.Proof.CallJoinFlag
import MoulinMajority.Proof.LinkFindPlan
open Common Common.Hop Moulin.Proof.Box
noncomputable section
namespace MoulinMajority.ByteBlame.Finding
open Classical Finset Shared.Games Moulin.Proof Common MeasureTheory MoulinMajority.Linking MoulinMajority.Linking.Keep MoulinMajority.Linking.Mch MoulinMajority.ByteBlame.Road
open Common.Hop (val)
open Common.Hop (val_ret val_draw val_ask avg_le_avg)
open Common.Hop.Key (avg_bind' avg_comm avg_const avg_mono avg_map)
open scoped ENNReal
variable {G : Setup} {α β Q σ Z : Type} {R : Q → Type} {V : Z → Type} {F F' : Fix' → ℝ≥0∞} {δ δ' : ℝ≥0∞}

theorem Small.mono (h : Small F δ) (u : ∀ g, Lawful g → F' g ≤ F g) (e : δ ≤ δ') : Small F' δ' :=
  let ⟨ps, d, a, b⟩ := h; ⟨ps, d, a.trans e, fun g l => (u g l).trans (b g l)⟩
theorem Small.add (h : Small F δ) (h' : Small F' δ') : Small (fun g => F g + F' g) (δ + δ') := by
  obtain ⟨ps, d, a, b⟩ := h; obtain ⟨ps', d', a', b'⟩ := h'
  refine ⟨ps ++ ps', d + d', ?_, fun g l => ?_⟩ <;> rw [List.map_append, List.sum_append, add_add_add_comm]
  exacts [add_le_add a a', add_le_add (b g l) (b' g l)]
theorem Small.const (d : ℝ≥0∞) : Small (fun _ => d) d := ⟨[], d, by simp, by simp⟩
theorem Small.times (h : Small F δ) : ∀ n : ℕ, Small (fun g => n * F g) (n * δ)
  | 0 => by simpa using Small.const 0
  | n + 1 => by simpa [add_mul] using (h.times n).add h
theorem lazy_le_sum [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (p : Prog Z V Bool) (ps : List (Prog Z V Bool)) (d : ℝ≥0∞)
    (h : ∀ g, fixed g p true ≤ (ps.map fun q => fixed g q true).sum + d) :
    lazy ν p (fun _ => none) true ≤ (ps.map fun q => lazy ν q (fun _ => none) true).sum + d := by
  let : ∀ z, MeasurableSpace (V z) := fun _ => ⊤
  have : ∀ z, DiscreteMeasurableSpace (V z) := fun _ => ⟨fun _ => trivial⟩
  have e (g : (z : Z) → V z) : cover (fun _ => none) g = g := rfl
  simp only [← avg_true, lazy_eq_integral, e] at h ⊢
  refine (lintegral_mono h).trans (le_of_eq ?_)
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  congr 1; clear h
  induction ps with
  | nil => simp
  | cons q ps ih => simp only [List.map_cons, List.sum_cons]; rw [lintegral_add_left (measurable_fixed q indB), ih]
theorem Small.lazy {p : Mc Bool} (h : Small (fun g => fixed g p true) δ) : Common.lazy (laws Ora.law Cell.law) p (fun _ => none) true ≤ δ := by
  obtain ⟨ps, d, a, b⟩ := h
  let ν := laws Ora.law Cell.law
  let m (z) (v : Two Ora.Ans Cell.Ans z) := if v ∈ (ν z).support then v else (ν z).support_nonempty.some
  have law (z) : (ν z).map (m z) = ν z := by
    ext b
    rw [PMF.map_apply]
    refine (tsum_congr fun a => ?_).trans (tsum_ite_eq b (ν z))
    by_cases u : a ∈ (ν z).support
    · simp only [m, if_pos u, eq_comm]
    · have z0 : ν z a = 0 := by simpa using u
      rw [z0, ite_self, ite_self]
  have same (q : Mc Bool) := tools.tables.1 _ _ Bool _ _ ν ν id m q Function.injective_id law
  refine le_trans ?_ a
  rw [← same p, ← List.map_congr_left fun q _ => congrFun (congrArg _ (same q)) true]
  refine (lazy_le_sum ν _ (ps.map _) d fun g => ?_).trans_eq (by rw [List.map_map]; rfl)
  rw [List.map_map, fixed_via _ (fun z => m z (g z)) g fun _ => rfl]
  refine (b _ fun c => ?_).trans_eq (congrArg (· + d) (congrArg _ (List.map_congr_left fun q _ => ?_)))
  · simp only [m]; split_ifs with u
    exacts [u, (ν (.inr c)).support_nonempty.some_mem]
  · exact (congrFun (congrArg _ (fixed_via _ (fun z => m z (g z)) g (fun _ => rfl) q)) true).symm
theorem avg_add (p : PMF β) (f f' : β → ℝ≥0∞) : avg p (fun b => f b + f' b) = avg p f + avg p f' := by
  simp only [avg, mul_add, ENNReal.tsum_add]
theorem val_or {h : (x : Q) → σ → PMF (R x × σ)} {P P₁ P₂ : α → σ → Prop} (u : ∀ a s, P a s → P₁ a s ∨ P₂ a s) (p : Prog Q R α) : ∀ s,
    Hop.val h (fun a s => flag (P a s)) p s ≤ Hop.val h (fun a s => flag (P₁ a s)) p s + Hop.val h (fun a s => flag (P₂ a s)) p s := by
  induction p with
  | ret a =>
    intro s; simp only [val_ret, flag]
    by_cases c : P a s
    · rcases u a s c with v | v <;> simp [c, v]
    · simp [c]
  | draw q f ih => intro s; simp only [val_draw, ← avg_add]; exact avg_mono _ fun b => ih b s
  | ask x f ih => intro s; simp only [val_ask, ← avg_add]; exact avg_mono _ fun r => ih r.1 r.2
variable (k : Kit G) (g : Fix') (N : ℕ)
theorem oddsM_or (B : (Party G → Bytes) → Marked G α) {P P₁ P₂ : α → Flagged G × Ledger G → Prop} (u : ∀ a s, P a s → P₁ a s ∨ P₂ a s) :
    oddsM k g N B P ≤ oddsM k g N B P₁ + oddsM k g N B P₂ := by
  simp only [oddsM, ← avg_add]; exact avg_mono _ fun x => val_or u _ _
theorem few (ok : k.Ok) (p : Prog (Vault G) Vault.Reply α) : ∀ n τ, Law.Calls (!Vault.isOra ·) p n → (sh τ.1).names.length + n ≤ N →
    Hop.val (fun y τ => fixed g (hostW k y τ)) (fun _ τ => flag (N < (sh τ.1).names.length)) p τ = 0 := by
  induction p with
  | ret a => intro n τ _ e; rw [val_ret]; exact if_neg (by omega)
  | draw q f ih =>
    intro n τ c e; rw [val_draw]
    exact le_antisymm ((avg_le_avg fun b m => (ih b n τ (c b m) e).le).trans (Key.avg_const ..).le) zero_le
  | ask x f ih =>
    intro n τ c e; rw [val_ask]
    refine le_antisymm ((avg_le_avg fun r m => (ih r.1 _ r.2 (c.2 r.1) ?_).le).trans (Key.avg_const ..).le) zero_le
    rw [hostW, fixed_map, PMF.mem_support_map_iff] at m
    obtain ⟨r, m, rfl⟩ := m
    have d := (does k g ok x τ.1 r m).1; have c1 := c.1
    suffices u : (sh (view r.2)).names.length ≤ (sh (view τ.1)).names.length + (!Vault.isOra x).toNat by
      change (sh r.2).names.length ≤ (sh τ.1).names.length + _ at u
      revert c1 u; dsimp only; cases Vault.isOra x <;> simp <;> omega
    cases x with
    | sec y _ =>
      rcases names_grow k g d.2.1 with u | ⟨_, u⟩
      · exact u ▸ Nat.le_add_right ..
      · cases y <;> first | exact (congrArg (·.names.length) d.2.1.1).le.trans (Nat.le_add_right ..) | (rw [show (sh _).names = _ from u]; simp [Vault.isOra])
    | ora | audit => exact (congrArg (·.2.1.names.length) d).le.trans (Nat.le_add_right ..)
    | count | look => exact (congrArg (·.2.1.names.length) d.1).le.trans (Nat.le_add_right ..)
    | _ => exact (congrArg (·.1.names.length) d.1).le.trans (Nat.le_add_right ..)
theorem fixed_machW (fin : Account G → Bytes × Bytes → Flagged G → Prop) (D : Linking.Above G (Account G)) :
    fixed g (play (firstW k) (hostW k) (lastW fin) D) true =
      oddsW k g D fun a τ => fin a (encode (label "key" :: keyInput g a.1.1), hashOf g "key" (keyInput g a.1.1)) τ := by
  rw [play, fixed_bind, bind_true]
  simp only [fixed_run, firstW, firstM, begin, HiddenStore.first, fixed_map, Key.avg_map, fixed_lastW, oddsW]
  rw [show fixed g (sample (unif (Party G → Dig)) : Mc _) = unif _ from PMF.bind_pure _]
  congr 1; funext x; congr 1; funext a τ
  simp [flag, PMF.pure_apply]
end MoulinMajority.ByteBlame.Finding
