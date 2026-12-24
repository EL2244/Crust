import Fips204.Statement.FromKeyOnly
import Common.Ladder.Proof.Verify
import Common.Tools.Law
import Common.Tools.Prog
import Common.Hops.Proof.Basic
import Common.Tools.Encoding
/-! # A key-only forgery on any string gives one under the empty context -/
noncomputable section
namespace Fips204.Rename
open Common Common.Ladder Function Classical
open scoped ENNReal
variable {α : Type}

abbrev Table := Bytes → Option Out
/-- The chance of a true result from the table T. -/
def ev (p : P Prop) (T : Table) : ℝ≥0∞ := law p T True
abbrev ε : ℝ≥0∞ := .ofReal (1 / 2 ^ 512)
theorem take_mass (b : Bytes) : mean (unif Out) (fun y => ind (take 64 y = b)) ≤ ε := by
  refine (mean_take_set 64 (by omega) {b} 1 (by simp)).trans_eq ?_
  rw [ε, one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  simp only [Nat.cast_one, one_div]
theorem ev_le_one (p T) : ev p T ≤ 1 := PMF.coe_le_one _ _
theorem ev_draw {β : Type} (d : PMF β) (k : β → P Prop) (T) : ev (.draw d k) T = mean d fun b => ev (k b) T := by
  simp only [ev, law, PMF.bind_apply, mean]
theorem ev_old {x v} {T : Table} (k : Out → P Prop) (h : T x = some v) : ev (.ask x k) T = ev (k v) T := by
  simp only [ev, law, h]
theorem ev_new {x} {T : Table} (k : Out → P Prop) (h : T x = none) :
    ev (.ask x k) T = mean (unif Out) fun v => ev (k v) (update T x (some v)) := by
  simp only [ev, law, h, PMF.bind_apply, mean]
theorem ev_never {p : P Prop} (h : Leaves Not p) (T) : ev p T = 0 := by
  induction p generalizing T with
  | ret a => exact (PMF.pure_apply ..).trans (if_neg fun e : True = a => h (e ▸ trivial))
  | draw d k ih => simp only [ev_draw, fun b => ih b (h b), mean_const]
  | ask x k ih =>
    cases e : T x with
    | some v => rw [ev_old _ e, ih v (h v)]
    | none => simp only [ev_new _ e, fun v => ih v (h v), mean_const]
/-- A point may be read first. -/
theorem ev_early (x : Bytes) (p : P Prop) {T : Table} (h : T x = none) :
    ev p T = mean (unif Out) fun v => ev p (update T x (some v)) := by
  induction p generalizing T with
  | ret a => exact (mean_const ..).symm
  | draw d k ih => simp only [ev_draw, fun b => ih b h]; exact mean_comm ..
  | ask y k ih =>
    obtain rfl | ne := eq_or_ne y x
    · rw [ev_new _ h]; exact congrArg _ (funext fun v => (ev_old _ (update_self ..)).symm)
    · cases e : T y with
      | some w => rw [ev_old _ e, ih w h]; exact congrArg _ (funext fun v => (ev_old _ ((update_of_ne ne ..).trans e)).symm)
      | none =>
        rw [ev_new _ e]
        simp only [fun v => ev_new (T := update T x (some v)) k ((update_of_ne ne ..).trans e)]
        rw [mean_comm]
        refine congrArg _ (funext fun w => (ih w ((update_of_ne ne.symm ..).trans h)).trans ?_)
        simp only [update_comm ne]
/-- Inputs may be renamed one to one. -/
theorem ev_rename {σ : Bytes → Bytes} (inj : Injective σ) (p : P Prop) (T : Table) :
    ev p (T ∘ σ) = ev (p.via fun x => call (σ x)) T := by
  induction p generalizing T with
  | ret a => rfl
  | draw d k ih => exact (ev_draw ..).trans ((congrArg _ (funext fun b => ih b T)).trans (ev_draw ..).symm)
  | ask x k ih =>
    show _ = ev (.ask (σ x) fun v => (k v).via fun x => call (σ x)) T
    cases e : T (σ x) with
    | some v => rw [ev_old _ e, ev_old (T := T ∘ σ) _ e, ih]
    | none =>
      rw [ev_new _ e, ev_new (T := T ∘ σ) _ e]
      exact congrArg _ (funext fun v => by rw [← ih, update_comp_eq_of_injective _ inj])

variable (e : Bytes) (o : Out)
/-- The table holds tr at the public key, and at no other point. -/
def Once (T : Table) : Prop := T e = some o ∧ ∀ x ≠ e, ∀ v, T x = some v → take 64 v ≠ take 64 o
variable {e o}
theorem step {T} (h : Once e o T) (x : Bytes) {k k' : Out → P Prop} {c : ℝ≥0∞}
    (hk : ∀ v T', Once e o T' → (x ≠ e → take 64 v ≠ take 64 o) → ev (k v) T' ≤ ev (k' v) T' + c) :
    ev (.ask x k) T ≤ ev (.ask x k') T + (c + ε) := by
  cases t : T x with
  | some v => rw [ev_old _ t, ev_old _ t, ← add_assoc]; exact le_add_right (hk v T h fun ne => h.2 x ne v t)
  | none =>
    have ne : x ≠ e := fun q => by rw [q, h.1] at t; cases t
    rw [ev_new _ t, ev_new _ t, ← add_assoc, ← mean_add_const]
    refine le_trans (mean_mono _ fun v _ => ?_) ((mean_add ..).trans_le (add_le_add le_rfl (take_mass (take 64 o))))
    by_cases q : take 64 v = take 64 o
    · rw [ind_pos q]; exact le_add_left (ev_le_one ..)
    · refine le_add_right (hk v _ ⟨(update_of_ne ne.symm ..).trans h.1, fun y hy w hw => ?_⟩ fun _ => q)
      obtain rfl | n := eq_or_ne y x
      · rw [update_self] at hw; cases hw; exact q
      · exact h.2 y hy w ((update_of_ne n ..).symm.trans hw)
theorem steps {f g : α → P Prop} (hf : ∀ a T, Once e o T → ev (f a) T ≤ ev (g a) T + ε) {p : P α} {n : ℕ}
    (c : Law.Calls (fun _ => true) p n) {T} (h : Once e o T) : ev (p >>= f) T ≤ ev (p >>= g) T + (n + 1) * ε := by
  induction p generalizing n T with
  | ret a => exact (hf a T h).trans (add_le_add le_rfl (le_mul_of_one_le_left' le_add_self))
  | draw d k ih =>
    refine (ev_draw ..).trans_le ((mean_mono _ fun b hb => ih b (c b hb) h).trans_eq ?_)
    rw [mean_add_const]; exact congrArg (· + _) (ev_draw ..).symm
  | ask x k ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel c.1).symm⟩
    refine (step h x fun v T' h' _ => ih v (c.2 v) h').trans_eq (congrArg (_ + ·) ?_)
    show ((m + 1 - 1 : ℕ) + 1) * ε + ε = _
    rw [Nat.add_sub_cancel]; push_cast; ring

theorem after_of_ne {tr x : Bytes} (h : x.take 64 ≠ tr) : afterTr tr x = x := if_neg h
theorem take_tr (o : Out) (m : Bytes) : (take 64 o ++ m).take 64 = take 64 o := List.take_left' (length_take64 o)
theorem after_tr (o : Out) (m : Bytes) : afterTr (take 64 o) (take 64 o ++ m) = take 64 o ++ ([0, 0] ++ m) := by
  rw [afterTr, if_pos (take_tr o m), List.drop_left' (length_take64 o)]
theorem after_inj (o : Out) : Injective (afterTr (take 64 o)) := fun x y h => by
  unfold afterTr at h
  split_ifs at h with a b b
  · rw [← List.take_append_drop 64 x, ← List.take_append_drop 64 y, a, b,
      List.append_cancel_left (List.append_cancel_left h)]
  · exact absurd (h ▸ take_tr ..) b
  · exact absurd (h ▸ take_tr ..) a
  · exact h
/-- The verifier after μ, with inputs renamed by σ. -/
def tail (σ : Bytes → Bytes) (ω : ℕ) (K : PK) (s : Sig) (v : Out) : P Prop :=
  .ask (σ s.ct) fun u => .ask (σ (take 64 v ++ Common.w1Encode (w1At K s u))) fun o' =>
    .ret ((size (centred s.z) < 524288 - 196 ∧ s.ct = take 48 o') ∧ Common.weight s.h ≤ ω)
theorem accepts_tail (σ : Bytes → Bytes) (ω K m s) : accepts (fun x => call (σ x)) ω K m s =
    (.ask (σ K.encode) fun tr => .ask (σ (take 64 tr ++ m)) (tail σ ω K s) : P Prop) := accepts_eq ..
theorem last {K : PK} (ne : K.encode.take 64 ≠ take 64 o) (ω m s T) (h : Once K.encode o T) :
    ev (accepts (fun x => call (afterTr (take 64 o) x)) ω K m s) T ≤ ev (accepts call ω K ([0, 0] ++ m) s) T + ε := by
  rw [accepts_tail, after_of_ne ne, ev_old _ h.1, after_tr]
  refine le_trans ?_ (add_le_add ((congrArg (ev · T) (accepts_tail id ..)).trans (ev_old _ h.1)).ge le_rfl)
  refine (step (c := 0) (k' := tail id ω K s) h _ fun v T' _ hv => ?_).trans_eq (by rw [zero_add]; rfl)
  have q := hv fun q => ne (q ▸ take_tr ..)
  by_cases l : s.ct.length = 48
  · have a : afterTr (take 64 o) s.ct = s.ct := after_of_ne fun t => by
      have := congrArg List.length t
      rw [length_take64, List.length_take, l] at this; omega
    have b (w) : afterTr (take 64 o) (take 64 v ++ w) = take 64 v ++ w := after_of_ne (by rw [take_tr]; exact q)
    simp only [tail, a, b, id, add_zero, le_refl]
  · refine (ev_never ?_ _).trans_le zero_le
    exact fun _ u t => l (t.1.2 ▸ length_take48 u)
theorem calls_after (σ : Bytes → Bytes) {p : P α} {q : ℕ} (c : Law.Calls (fun _ => true) p q) :
    Law.Calls (fun _ => true) (p.via fun x => call (σ x) : P α) q := by
  induction p generalizing q with
  | ret a => trivial
  | draw d k ih => exact fun b hb => ih b (c b hb)
  | ask x k ih => exact ⟨c.1, fun r => ih r (c.2 r)⟩
theorem atKey (ω) (K : PK) (p : P (Bytes × Sig)) {q : ℕ} (c : Law.Calls (fun _ => true) p q) :
    ev (p >>= fun r => accepts call ω K r.1 r.2) (fun _ => none) ≤
      ev ((call K.encode >>= fun o : Out => (fun r => ([0, 0] ++ r.1, r.2)) <$> p.via fun x => call (afterTr (take 64 o) x)) >>=
        fun r => accepts call ω K r.1 r.2) (fun _ => none) + (q + 2) * ε := by
  refine le_trans ?_ (add_le_add ((congrArg (fun k => ev (.ask K.encode k) fun _ => none) (funext fun o => bind_map_left ..)).trans
    (ev_new (fun o => (p.via fun x => call (afterTr (take 64 o) x)) >>= fun r => accepts call ω K ([0, 0] ++ r.1) r.2) rfl)).ge le_rfl)
  rw [ev_early K.encode _ rfl, show ((q : ℝ≥0∞) + 2) * ε = (q + 1) * ε + ε by ring, ← add_assoc, ← mean_add_const]
  refine le_trans (mean_mono _ fun o _ => ?_) ((mean_add ..).trans_le (add_le_add le_rfl (take_mass (K.encode.take 64))))
  by_cases t : take 64 o = K.encode.take 64
  · rw [ind_pos t]; exact le_add_left (ev_le_one ..)
  · have ne := Ne.symm t
    have e : (update (fun _ => none) K.encode (some o) : Table) =
        update (fun _ => none) K.encode (some o) ∘ afterTr (take 64 o) := by
      conv_rhs => rw [← after_of_ne ne, update_comp_eq_of_injective _ (after_inj o)]
      rfl
    refine le_add_right ((congrArg _ e).trans_le ?_)
    rw [ev_rename (after_inj o), via_bind]
    simp only [via_accepts', via_call]
    refine steps (e := K.encode) (o := o) (fun a T h => last ne ω a.1 a.2 T h) (calls_after _ c) ⟨update_self .., fun x hx v hv => ?_⟩
    rw [update_of_ne hx] at hv; cases hv
end Rename
open Common Common.Ladder Rename in
theorem emptyContext_holds : EmptyContext := fun full χ ω B q c => by
  refine ⟨?_, fun k => Hop.calls_le (Hop.calls_one _) (fun o => Law.calls_map.2 (calls_after _ (c k))) (add_comm ..).le⟩
  have e (B : KeyOnly .rom) : World.rom.nma full χ ω B = (mean (unif (Rho × Mat)) fun a => mean χ fun s =>
      ev (B (a, shown full (image a.2 s)) >>= fun r => accepts call ω (.of a (shown full (image a.2 s))) r.1 r.2) fun _ => none).toReal := by
    refine (World.rom_pr _).trans (congrArg ENNReal.toReal ?_)
    exact (ev_draw ..).trans (congrArg _ (funext fun a => ev_draw ..))
  rw [e, e]
  refine toReal_le_add_ofReal (mean_ne_top _ fun _ => mean_le_one _ fun _ => ev_le_one ..) (by positivity) ?_
  have z : ENNReal.ofReal ((q + 2) / 2 ^ 512) = (q + 2) * ε := by
    rw [div_eq_mul_one_div, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) zero_le_two,
      ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  rw [z, ← mean_add_const]
  refine mean_mono _ fun a _ => ?_
  rw [← mean_add_const]
  exact mean_mono _ fun s _ => atKey ω _ _ (c (a, _))
end Fips204
