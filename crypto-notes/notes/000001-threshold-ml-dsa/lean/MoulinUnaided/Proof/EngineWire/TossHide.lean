import MoulinUnaided.Proof.EngineWire.TossBase
/-! # Late commitments hide their pieces -/
noncomputable section
namespace MoulinUnaided.EngineWire.Tosses
open Common Common.Channels Classical Function Finset
open scoped ENNReal
variable {P : Plan} {α β : Type} (s₀ : P.S) (j₀ : P.Id) (c₀ : P.Fp × P.W)

/-- The mean over the hidden opening. -/
def hidden (z : State P) (f : State P → ℝ≥0∞) : ℝ≥0∞ :=
  mean (unif P.Rnd) fun r => mean (unif P.W) fun pad => f (z.set s₀ j₀ c₀ r pad)
theorem hidden_le_one {z : State P} {f} (h : ∀ a, f a ≤ 1) : hidden s₀ j₀ c₀ z f ≤ 1 := mean_le_one _ fun _ => mean_le_one _ fun _ => h _
theorem hidden_mean (z : State P) (p : PMF α) (f : α → State P → ℝ≥0∞) :
    hidden s₀ j₀ c₀ z (fun a => mean p fun b => f b a) = mean p fun b => hidden s₀ j₀ c₀ z (f b) := by
  unfold hidden; rw [mean_comm p]; exact mean_congr _ fun _ _ => mean_comm ..
theorem hidden_add (z : State P) (f) (δ : ℝ≥0∞) : hidden s₀ j₀ c₀ z (fun a => f a + δ) = hidden s₀ j₀ c₀ z f + δ := by
  simp only [hidden, mean_add_const]
theorem hidden_mono {z : State P} {f g} (h : ∀ a, f a ≤ g a) : hidden s₀ j₀ c₀ z f ≤ hidden s₀ j₀ c₀ z g :=
  mean_mono _ fun _ _ => mean_mono _ fun _ _ => h _
theorem hidden_push (p : PMF (α × State P)) (F : α × State P → ℝ≥0∞) :
    mean p (fun y => hidden s₀ j₀ c₀ y.2 fun a => F (y.1, a)) =
      mean (unif P.Rnd) fun r => mean (unif P.W) fun pad => mean p fun y => F (y.1, y.2.set s₀ j₀ c₀ r pad) := by
  unfold hidden; rw [mean_comm p]; exact mean_congr _ fun _ _ => mean_comm ..
/-- The step commutes with the hidden opening, up to an error. -/
structure Comm (δ : ℝ≥0∞) (p : State P → PMF (α × State P)) : Prop where
  le : ∀ z (F : α × State P → ℝ≥0∞), (∀ y, F y ≤ 1) →
    hidden s₀ j₀ c₀ z (fun a => mean (p a) F) ≤ mean (p z) (fun y => hidden s₀ j₀ c₀ y.2 fun a => F (y.1, a)) + δ
variable {s₀ j₀ c₀}
theorem Comm.mono {δ δ'} {p : State P → PMF (α × State P)} (h : Comm s₀ j₀ c₀ δ p) (le : δ ≤ δ') : Comm s₀ j₀ c₀ δ' p :=
  ⟨fun z F hF => (h.le z F hF).trans (add_le_add_right le _)⟩
theorem Comm.pure (a : α) : Comm s₀ j₀ c₀ 0 fun z => .pure (a, z) := ⟨fun z F _ => by simp only [mean_pure, add_zero, le_refl]⟩
theorem Comm.bind {δ δ'} {p : State P → PMF (α × State P)} (f : α → State P → PMF (β × State P)) (hp : Comm s₀ j₀ c₀ δ p)
    (hf : ∀ a, Comm s₀ j₀ c₀ δ' (f a)) : Comm s₀ j₀ c₀ (δ + δ') fun z => (p z).bind fun y => f y.1 y.2 := ⟨fun z F hF => by
  simp only [mean_bind]
  refine (hp.le z (fun y => mean (f y.1 y.2) F) fun _ => mean_le_one _ hF).trans ?_
  rw [add_comm δ, ← add_assoc, ← mean_add_const _ _ δ']
  exact add_le_add_left (mean_mono _ fun y _ => (hf y.1).le y.2 F hF) _⟩
theorem Comm.draw {δ} (μ : PMF β) {f : β → State P → PMF (α × State P)} (hf : ∀ b, Comm s₀ j₀ c₀ δ (f b)) :
    Comm s₀ j₀ c₀ δ fun z => μ.bind fun b => f b z := ⟨fun z F hF => by
  simp only [mean_bind]
  rw [hidden_mean, ← mean_add_const]
  exact mean_mono _ fun b _ => (hf b).le z F hF⟩
/-- A change of the state that commutes with the opening. -/
theorem Comm.put (a : α) (g : State P → State P)
    (hg : ∀ z r pad, g (z.set s₀ j₀ c₀ r pad) = (g z).set s₀ j₀ c₀ r pad) : Comm s₀ j₀ c₀ 0 fun z => .pure (a, g z) :=
  ⟨fun z F _ => by simp only [mean_pure, add_zero, hidden, hg, le_refl]⟩
theorem Comm.congr {δ} {p q : State P → PMF (α × State P)} (h : Comm s₀ j₀ c₀ δ q) (e : ∀ z, p z = q z) : Comm s₀ j₀ c₀ δ p :=
  funext e ▸ h
theorem comm_com (s j r) : Comm s₀ j₀ c₀ (if (s, j) = (s₀, j₀) then (Fintype.card P.Rnd : ℝ≥0∞)⁻¹ else 0) (hash (.commit s j r)) :=
    ⟨fun z F hF => by
  have key (r' pad) (ne : (s, j, r) ≠ (s₀, j₀, r')) : mean (hash (.commit s j r) (z.set s₀ j₀ c₀ r' pad)) F =
      mean (hash (.commit s j r) z) fun y => F (y.1, y.2.set s₀ j₀ c₀ r' pad) := by
    simp only [hash, value_eq, State.set, mean_map, update_of_ne ne, update_comm ne.symm]
  rw [hidden_push]
  split_ifs with e
  · refine (mean_le_add_bad _ (B := (· = r)) (fun _ => mean_le_one _ fun _ => mean_le_one _ hF) fun r' _ ne => ?_).trans
      (add_le_add_right ((mean_ind_eq _ _).trans (unif_apply _)).le _)
    exact (mean_congr _ fun pad _ => key r' pad fun h => ne (by cases h; rfl)).le
  · rw [add_zero]
    exact (mean_congr _ fun r' _ => mean_congr _ fun pad _ => key r' pad fun h => e (by cases h; rfl)).le⟩
theorem comm_toss (s m) : Comm s₀ j₀ c₀ 0 (hash (.toss s m)) := ⟨fun z F hF => by
  rw [hidden_push, add_zero]; simp only [hidden, hash, State.set, mean_map, le_refl]⟩
theorem comm_crs (m) : Comm s₀ j₀ c₀ 0 (hash (.crs m)) := ⟨fun z F hF => by
  rw [hidden_push, add_zero]; simp only [hidden, hash, State.set, mean_map, le_refl]⟩
/-- The chance of one opening. -/
def eps (P : Plan) : ℝ≥0∞ := (Fintype.card P.Rnd : ℝ≥0∞)⁻¹
theorem comm_hash (x : Hash P) : Comm s₀ j₀ c₀ (eps P) (hash x) := by
  cases x with
  | commit s j r => exact (comm_com s j r).mono (by split_ifs; exacts [le_rfl, zero_le])
  | toss s m => exact (comm_toss s m).mono zero_le
  | crs m => exact (comm_crs m).mono zero_le
theorem comm_total (s k r) (l : List P.Id) (m) : Comm s₀ j₀ c₀ (l.length * eps P) (total s k r l m) := by
  induction l generalizing m with
  | nil => exact ((Comm.pure _).mono zero_le).congr fun _ => by rw [total]
  | cons j l ih =>
    refine ((Comm.bind (δ' := l.length * eps P) (fun (y : P.Fp × P.W) z => if y.1 = (P.list s k j).1 then
      total s k r l (m + P.enc.symm ((P.list s k j).2 - y.2)) z else .pure (none, z)) (comm_hash (.commit s j (r j)))
      fun y => ?_).mono ?_).congr fun _ => by rw [total]
    · by_cases h : y.1 = (P.list s k j).1
      · exact (ih _).congr fun _ => if_pos h
      · exact ((Comm.pure _).mono zero_le).congr fun _ => if_neg h
    · rw [List.length_cons]; push_cast; rw [add_mul, one_mul, add_comm]
theorem comm_expand (s m) : Comm s₀ j₀ c₀ 0 (expand s m) := by
  refine ((Comm.bind (δ' := 0) (fun (v : P.V) z => if P.seeded s then (hash (.crs m) z).map fun u => (some (v, u.1), u.2)
    else .pure (some (v, default), z)) (comm_toss s m) fun v => ?_).mono (add_zero _).le).congr fun _ => by rw [expand]
  by_cases h : P.seeded s
  · exact ((Comm.bind (fun (u : P.U) z => .pure (some (v, u), z)) (comm_crs m) fun _ => Comm.pure _).mono (add_zero _).le).congr
      fun _ => if_pos h
  · exact (Comm.pure _).congr fun _ => if_neg h
theorem comm_read (s k r) : Comm s₀ j₀ c₀ (P.N * eps P) (plainRead s k r) := by
  refine ((Comm.bind (δ' := 0) (fun (y : Option P.M) z => y.elim (.pure (none, z)) fun m => expand s m z) (comm_total s k r _ 0)
    fun y => ?_).mono ?_).congr fun _ => by rw [plainRead]
  · cases y; exacts [Comm.pure _, comm_expand ..]
  · rw [add_zero]; gcongr; exact_mod_cast length_who s
theorem vow_eq (s j) (z : State P) : vow s j z = (unif P.M).bind fun x => (unif P.Rnd).bind fun r =>
    (hash (.commit s j r) z).bind fun y => .pure ((y.1.1, y.1.2 + P.enc x),
      { y.2 with vowed := update y.2.vowed (s, j) (some ((y.1.1, y.1.2 + P.enc x), some r)) }) := by
  simp only [vow, hash, PMF.map_comp, PMF.bind_map]; rfl
theorem comm_vow {s j} (ne : (s, j) ≠ (s₀, j₀)) : Comm s₀ j₀ c₀ 0 (vow s j) := by
  refine Comm.congr ?_ (vow_eq s j)
  refine .draw _ fun x => .draw _ fun r => (Comm.bind (δ' := 0) (fun (y : P.Fp × P.W) z => .pure ((y.1, y.2 + P.enc x),
    { z with vowed := update z.vowed (s, j) (some ((y.1, y.2 + P.enc x), some r)) })) (comm_com s j r) fun y => ?_).mono
      (by rw [if_neg ne, add_zero])
  exact .put _ _ fun _ _ _ => by simp only [State.set, update_comm ne.symm]
theorem mem_vow {s j} {z : State P} {y} (hy : y ∈ (vow s j z).support) : ∃ r v, (∀ w, z.com (s, j, r) = some w → v = w) ∧
    y.2 = { z with com := update z.com (s, j, r) (some v), vowed := update z.vowed (s, j) (some (y.1, some r)) } := by
  obtain ⟨x, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  obtain ⟨r, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
  exact ⟨r, b.1, fun w e => (mem_value_t hb).2 w e, by rw [← (mem_value_t hb).1]⟩
theorem mem_read {s k r} {z : State P} {y} (hy : y ∈ (plainRead s k r z).support) :
    y.2.vowed = z.vowed ∧ y.2.done = z.done ∧ sz y.2.com ≤ sz z.com + P.N := by
  obtain ⟨a, ha, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  obtain ⟨h1, h2, -⟩ := mem_total ha
  have h2 := h2.trans (add_le_add_right (Nat.cast_le.2 (length_who s)) _)
  rcases a with ⟨_ | m, a⟩
  · cases (PMF.mem_support_pure_iff ..).1 hy; exact ⟨by rw [h1], by rw [h1], h2⟩
  · rw [(mem_expand hy).1]; exact ⟨by rw [h1], by rw [h1], h2⟩
theorem mem_hash {x : Hash P} {z : State P} {y} (hy : y ∈ (hash x z).support) :
    y.2.vowed = z.vowed ∧ y.2.done = z.done ∧ sz y.2.com ≤ sz z.com + 1 := by
  cases x <;> obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  exacts [⟨rfl, rfl, sz_value hb⟩, ⟨rfl, rfl, le_self_add⟩, ⟨rfl, rfl, le_self_add⟩]
/-- A late commitment that is not yet open is as good as an open one. -/
theorem hide (A : Prog (Call P) (Call.Ans P) Prop) {n : ℕ} (hA : A.Spent weight n) {z : State P} (hz : z.vowed (s₀, j₀) = some (c₀, none)) :
    hidden s₀ j₀ c₀ z (win hostA A) ≤ win hostA A z + n * eps P := by
  induction A generalizing n z with
  | ret a => simp only [win_ret, hidden, mean_const]; exact le_self_add
  | draw p k ih =>
    simp only [funext (win_draw hostA p k), win_draw]
    rw [hidden_mean, ← mean_add_const]
    exact mean_mono _ fun b _ => ih b (hA b) hz
  | ask x k ih =>
    simp only [funext (win_ask hostA x k), win_ask]
    have go {p : State P → PMF (Call.Ans P x × State P)} (hp : Comm s₀ j₀ c₀ (weight x * eps P) p)
        (e : ∀ r pad, hostA x (z.set s₀ j₀ c₀ r pad) = p (z.set s₀ j₀ c₀ r pad)) (e' : hostA x z = p z)
        (keep : ∀ y ∈ (p z).support, y.2.vowed (s₀, j₀) = some (c₀, none)) :
        hidden s₀ j₀ c₀ z (fun a => mean (hostA x a) fun r => win hostA (k r.1) r.2) ≤
          mean (hostA x z) (fun r => win hostA (k r.1) r.2) + n * eps P := by
      refine (le_of_eq (by simp only [hidden, e])).trans ((hp.le z (fun r => win hostA (k r.1) r.2) fun _ => win_le_one ..).trans ?_)
      rw [e', ← mean_add_const, ← mean_add_const]
      refine mean_mono _ fun y hy => (add_le_add_left (ih y.1 (hA.2 y.1) (keep y hy)) _).trans_eq ?_
      rw [add_assoc, ← add_mul, ← Nat.cast_add, Nat.sub_add_cancel hA.1]
    have ne_of {s j} (ne : (s, j) ≠ (s₀, j₀)) (r pad) : (z.set s₀ j₀ c₀ r pad).vowed (s, j) = z.vowed (s, j) := update_of_ne ne ..
    cases x with
    | G x => exact go ((comm_hash x).mono (by simp [weight])) (fun _ _ => rfl) rfl fun y hy => by rw [(mem_hash hy).1, hz]
    | read s k' r =>
      exact go ((comm_read s k' r).mono (by simp only [weight]; gcongr; omega)) (fun _ _ => rfl) rfl fun y hy => by rw [(mem_read hy).1, hz]
    | commit s j =>
      by_cases e : (s, j) = (s₀, j₀)
      · cases e
        refine go ((Comm.pure c₀).mono zero_le) (fun _ _ => ?_) ?_ fun y hy => ?_
        · simp only [hostA, host, State.set, update_self]
        · simp only [hostA, host, hz]
        · cases (PMF.mem_support_pure_iff ..).1 hy; exact hz
      cases hv : z.vowed (s, j) with
      | some c =>
        refine go ((Comm.pure c.1).mono zero_le) (fun _ _ => ?_) ?_ fun y hy => ?_
        · simp only [hostA, host, ne_of e, hv]
        · simp only [hostA, host, hv]
        · cases (PMF.mem_support_pure_iff ..).1 hy; exact hz
      | none =>
        by_cases l : j ∈ P.late s
        · refine go (p := fun z => (unif _).bind fun c => .pure (c, { z with vowed := update z.vowed (s, j) (some (c, none)) }))
            ((Comm.draw _ fun c => .put c _ fun _ _ _ => by simp only [State.set, update_comm (Ne.symm e)]).mono zero_le)
            (fun _ _ => ?_) ?_ fun y hy => ?_
          · simp only [hostA, host, ne_of e, hv, l]; rfl
          · simp only [hostA, host, hv, l]; rfl
          · obtain ⟨c, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
            exact (update_of_ne (Ne.symm e) ..).trans hz
        · refine go ((comm_vow e).mono zero_le) (fun _ _ => ?_) ?_ fun y hy => ?_
          · simp only [hostA, host, ne_of e, hv, l]; rfl
          · simp only [hostA, host, hv, l]; rfl
          · obtain ⟨r, v, -, h⟩ := mem_vow hy
            rw [h]; exact (update_of_ne (Ne.symm e) ..).trans hz
    | reveal s j k' =>
      by_cases e : (s, j) = (s₀, j₀)
      · cases e
        refine le_trans (le_of_eq ?_) le_self_add
        simp only [hidden, hostA, State.set, update_self, hz, mean_pure, mean_bind, mean_map]
      rcases hv : z.vowed (s, j) with _ | ⟨c, _ | r⟩
      · refine go ((Comm.pure default).mono zero_le) (fun _ _ => ?_) ?_ fun y hy => ?_
        · simp only [hostA, ne_of e, hv]
        · simp only [hostA, hv]
        · cases (PMF.mem_support_pure_iff ..).1 hy; exact hz
      · refine go (p := fun z => (unif _).bind fun r => (unif _).bind fun pad => .pure (r, z.set s j c r pad))
          ((Comm.draw _ fun r => .draw _ fun pad => .put r _ fun _ r' _ => ?_).mono zero_le)
          (fun _ _ => ?_) ?_ fun y hy => ?_
        · have e' : (s, j, r) ≠ (s₀, j₀, r') := fun h => e (by cases h; rfl)
          simp only [State.set, update_comm (Ne.symm e), update_comm e'.symm]
        · simp only [hostA, ne_of e, hv]; rfl
        · simp only [hostA, hv]; rfl
        · obtain ⟨r, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
          obtain ⟨pad, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
          exact (update_of_ne (Ne.symm e) ..).trans hz
      · refine go ((Comm.pure r).mono zero_le) (fun _ _ => ?_) ?_ fun y hy => ?_
        · simp only [hostA, ne_of e, hv]
        · simp only [hostA, hv]
        · cases (PMF.mem_support_pure_iff ..).1 hy; exact hz
theorem mean_vow {s j} {z : State P} {t : ℕ} (ht : sz z.com ≤ t) (F : (P.Fp × P.W) × State P → ℝ≥0∞) (hF : ∀ y, F y ≤ 1) :
    mean (vow s j z) F ≤ mean (unif (P.Fp × P.W)) (fun c =>
      hidden s j c { z with vowed := update z.vowed (s, j) (some (c, none)) } fun a => F (c, a)) + t * eps P := by
  have e : mean (unif (P.Fp × P.W)) (fun c => hidden s j c { z with vowed := update z.vowed (s, j) (some (c, none)) } fun a => F (c, a)) =
      mean (unif P.Rnd) fun r => mean (unif P.M) fun x => mean (unif (P.Fp × P.W)) fun y =>
        F ((y.1, y.2 + P.enc x), z.set s j (y.1, y.2 + P.enc x) r y.2) := by
    unfold hidden
    rw [mean_comm]
    refine mean_congr _ fun r _ => ?_
    rw [mean_comm (unif P.M), mean_unif_prod, mean_unif_prod]
    refine mean_congr _ fun f _ => ?_
    rw [mean_comm]
    refine mean_congr _ fun pad _ => ?_
    rw [← mean_unif_congr (P.enc.trans (Equiv.addLeft pad))]
    simp only [State.set, update_idem]; rfl
  rw [e, vow, mean_bind]
  simp only [mean_bind, mean_map]
  rw [mean_comm]
  refine (mean_le_add_bad _ (B := fun r => z.com (s, j, r) ≠ none) (fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => hF _)
    fun r _ fresh => le_of_eq ?_).trans (add_le_add_right ((mean_unif_set {r | z.com (s, j, r) ≠ none} t ?_).trans (div_eq_mul_inv ..).le) _)
  · simp only [hash, value_none_t (not_not.1 fresh), mean_map]; rfl
  · exact (Set.encard_le_encard_of_injOn (f := fun r => (s, j, r)) (t := {x | z.com x ≠ none}) (fun _ h => h)
      fun _ _ _ _ h => by cases h; rfl).trans ht
/-- No toss is settled and no commitment is late. -/
def Clean (z : State P) : Prop := (∀ s, z.done s = none) ∧ ∀ p c, z.vowed p ≠ some (c, none)
theorem read_eq (real : Bool) {s k r} {z : State P} (h : z.done s = none) : host real (.read s k r) z = plainRead s k r z := by
  simp only [host, plainRead]
  refine ext_mean fun g => ?_
  rw [mean_bind, mean_bind]
  refine mean_congr _ fun y hy => ?_
  have : y.2.done s = none := by rw [(mem_total hy).1]; exact h
  rw [this]; cases y.1 <;> rfl
theorem hopA (A : Prog (Call P) (Call.Ans P) Prop) {n t : ℕ} (hA : A.Spent weight n) {z : State P} (hz : Clean z)
    (ht : sz z.com + n ≤ t) : win (host true) A z ≤ win hostA A z + n * (2 * t * eps P) := by
  induction A generalizing n z with
  | ret a => simp only [win_ret]; exact le_self_add
  | draw p k ih =>
    simp only [win_draw]
    rw [← mean_add_const]
    exact mean_mono _ fun b _ => ih b (hA b) hz ht
  | ask x k ih =>
    simp only [win_ask]
    have split : (n : ℕ∞) = weight x + (n - weight x : ℕ) := by rw [← Nat.cast_add, Nat.add_sub_cancel' hA.1]
    have first (keep : ∀ y ∈ (host true x z).support, Clean y.2 ∧ sz y.2.com ≤ sz z.com + weight x) :
        mean (host true x z) (fun r => win (host true) (k r.1) r.2) ≤
          mean (host true x z) (fun r => win hostA (k r.1) r.2) + (n - weight x : ℕ) * (2 * t * eps P) := by
      rw [← mean_add_const]
      exact mean_mono _ fun y hy => ih y.1 (hA.2 y.1) (keep y hy).1
        (le_trans (by rw [split, ← add_assoc]; exact add_le_add_left (keep y hy).2 _) ht)
    have go (e : host true x z = hostA x z) (keep : ∀ y ∈ (host true x z).support, Clean y.2 ∧ sz y.2.com ≤ sz z.com + weight x) :
        mean (host true x z) (fun r => win (host true) (k r.1) r.2) ≤
          mean (hostA x z) (fun r => win hostA (k r.1) r.2) + n * (2 * t * eps P) :=
      (first keep).trans (by rw [e]; gcongr; exact Nat.sub_le ..)
    have vows {s j y} (hy : y ∈ (vow s j z).support) : Clean y.2 ∧ sz y.2.com ≤ sz z.com + (P.N + 2 : ℕ) := by
      obtain ⟨r, v, -, h⟩ := mem_vow hy
      rw [h]
      refine ⟨⟨hz.1, fun p c => ?_⟩, (sz_update ..).trans (by gcongr; exact_mod_cast Nat.le_add_left 1 _)⟩
      by_cases e : p = (s, j)
      · subst e; simp
      · exact (update_of_ne e ..).trans_ne (hz.2 p c)
    have still {a} : ∀ y ∈ (PMF.pure (a, z) : PMF (Call.Ans P x × State P)).support, Clean y.2 ∧ sz y.2.com ≤ sz z.com + weight x :=
      fun y hy => by cases (PMF.mem_support_pure_iff ..).1 hy; exact ⟨hz, le_self_add⟩
    cases x with
    | G x =>
      refine go rfl fun y hy => ?_
      obtain ⟨h1, h2, h3⟩ := mem_hash hy
      exact ⟨⟨h2 ▸ hz.1, h1 ▸ hz.2⟩, h3⟩
    | read s k' r =>
      refine go (read_eq true (hz.1 s)) fun y hy => ?_
      rw [read_eq true (hz.1 s)] at hy
      obtain ⟨h1, h2, h3⟩ := mem_read hy
      exact ⟨⟨h2 ▸ hz.1, h1 ▸ hz.2⟩, h3.trans (by simp only [weight]; gcongr; omega)⟩
    | reveal s j k' =>
      rcases hv : z.vowed (s, j) with _ | ⟨c, _ | r⟩
      · exact go (by simp only [host, hostA, hv]) (by simp only [host, hv]; exact still)
      · exact absurd hv (hz.2 _ c)
      · exact go (by simp only [host, hostA, hv]) (by simp only [host, hv]; exact still)
    | commit s j =>
      rcases hv : z.vowed (s, j) with _ | c
      swap
      · exact go (by simp only [host, hostA, hv]) (by simp only [host, hv]; exact still)
      have e : host true (.commit s j) z = vow s j z := by simp only [host, hv, true_or, if_true]
      by_cases l : j ∈ P.late s
      swap
      · exact go (by simp only [host, hostA, hv, l, not_false_eq_true, or_true, if_true]) (e ▸ fun y => vows)
      refine (first (e ▸ fun y => vows)).trans ?_
      have e' : hostA (.commit s j) z = (unif _).map fun c => (c, { z with vowed := update z.vowed (s, j) (some (c, none)) }) := by
        simp only [hostA, host, hv, l]; rfl
      have hn : n ≤ t := by exact_mod_cast le_add_self.trans ht
      rw [e, e', mean_map]
      have h2 := mean_vow (s := s) (j := j) (le_self_add.trans ht) (fun r => win hostA (k r.1) r.2) fun _ => win_le_one ..
      have h3 := mean_mono (unif (P.Fp × P.W)) fun c _ =>
        hide (z := { z with vowed := update z.vowed (s, j) (some (c, none)) }) (k c) (hA.2 c) (update_self ..)
      rw [mean_add_const] at h3
      refine (add_le_add_left (h2.trans (add_le_add_left h3 _)) _).trans ?_
      rw [add_assoc, add_assoc]
      refine add_le_add_right ?_ _
      have h1 : 1 + (n - weight (Call.commit s j)) ≤ n := by have := hA.1; have := one_le_weight (Call.commit s j); omega
      calc _ ≤ t * eps P + (t * eps P + (n - weight (Call.commit s j) : ℕ) * (2 * t * eps P)) := by gcongr; omega
        _ = (1 + (n - weight (Call.commit s j)) : ℕ) * (2 * t * eps P) := by push_cast; ring
        _ ≤ _ := by gcongr
end MoulinUnaided.EngineWire.Tosses
