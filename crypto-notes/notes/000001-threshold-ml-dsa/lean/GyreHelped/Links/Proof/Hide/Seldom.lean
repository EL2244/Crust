import GyreHelped.Links.Proof.Hide.Base
/-! # Seeds of nonces rarely repeat -/
noncomputable section
namespace GyreHelped.Links.Hide
open Classical Finset Function Common Common.Channels Net
open scoped BigOperators ENNReal
variable [Slots] {N : Net} {κ : Capsule Key} {α β : Type}

theorem key_apply (k : Key) : unif Key k = ε := by
  rw [unif_apply]; simp only [Fintype.card_pi, ZMod.card, prod_const, card_univ, Fintype.card_fin]; norm_num
theorem eps_two : ε = 2 * (2 ^ 257)⁻¹ := by
  rw [show (257 : ℕ) = 256 + 1 from rfl, pow_succ, ENNReal.mul_inv (by simp) (by simp), mul_comm, mul_assoc,
    ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]
def isNonce : Ask N κ → Bool | .nonce .. => true | _ => false
/-- Only honest parties have begun their links. -/
def Hon (b : Ends N κ) : Prop := ∀ r a, b r a ≠ .idle → a ∈ N.honest
theorem Hon.put {b : Ends N κ} (h : Hon b) {r a} (ha : a ∈ N.honest) (e) : Hon (b.put r a e) := fun r' a' h' => by
  unfold Ends.put at h'
  by_cases e1 : r' = r
  · subst e1
    by_cases e2 : a' = a
    · exact e2 ▸ ha
    · rw [update_self, update_of_ne e2] at h'; exact h _ _ h'
  · rw [update_of_ne e1] at h'; exact h _ _ h'
theorem lv_seq {Q : Type} {R : Q → Type} {P : β → Prop} (c : Prog Q R α) {f : α → Prog Q R β} (h : ∀ a, Leaves P (f a)) :
    Leaves P (c >>= f) := leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun a _ => h a
theorem lv_map {Q : Type} {R : Q → Type} {P : β → Prop} (c : Prog Q R α) {f : α → β} (h : ∀ a, P (f a)) : Leaves P (f <$> c) :=
  lv_seq c h
variable (z : Kem.Seeds κ (N.Pair Slots.n) (N.Link Slots.n)) (f : Bool)
theorem sym_keeps (x : Ask N κ) (hx : ¬ isNonce x) (b : Book N κ) (l) (h : Hon b.ends) :
    Leaves (fun y => y.2.2 = l ∧ Hon y.2.1.ends) (sym z f x (b, l)) := by
  cases x with
  | first r a keys =>
    simp only [sym]; split
    · split
      · exact lv_seq _ fun _ => ⟨rfl, h.put ‹_› _⟩
      · exact ⟨rfl, h⟩
    · exact ⟨rfl, h⟩
  | second r a fresh cts =>
    simp only [sym]; split
    · next e _ => exact lv_seq _ fun _ => ⟨rfl, h.put (h r a (by simp [e])) _⟩
    · exact ⟨rfl, h⟩
  | third r a cts tags =>
    simp only [sym]; split
    · next e _ =>
      refine lv_seq _ fun _ => ?_
      split
      · exact lv_seq _ fun _ => ⟨rfl, h.put (h r a (by simp [e])) _⟩
      · exact ⟨rfl, h.put (h r a (by simp [e])) _⟩
    · exact ⟨rfl, h⟩
  | raw x => exact lv_map _ fun _ => ⟨rfl, h⟩
  | use r me p out y =>
    simp only [sym]
    cases b.ends.key r me p (.inl y) with
    | none => exact ⟨rfl, h⟩
    | some k =>
      simp only [Option.elim]; split
      · split <;> exact lv_map _ fun _ => ⟨rfl, h⟩
      · exact lv_map _ fun _ => ⟨rfl, h⟩
  | tag r me p t =>
    simp only [sym]
    cases b.ends.key r me p (.inr t) with
    | none => exact ⟨rfl, h⟩
    | some k => simp only [Option.elim]; split <;> exact lv_map _ fun _ => ⟨rfl, h⟩
  | test r me S t τ =>
    simp only [sym]; split
    · exact lv_seq _ fun _ => ⟨rfl, h⟩
    · exact ⟨rfl, h⟩
  | nonce => simp [isNonce] at hx
abbrev hostS := under (host₃ (N := N) (κ := κ)) (sym z f)
theorem step_other (x : Ask N κ) (hx : ¬ isNonce x) (u : State₃ N κ) (h : Hon u.1.1.ends) :
    ∀ y ∈ (hostS z f x u).support, y.2.1.2 = u.1.2 ∧ Hon y.2.1.1.ends := fun y hy => by
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  exact lawWith_leaves (sym_keeps z f x hx u.1.1 u.1.2 h) _ w hw
theorem mean_nonce (r me x) (u : State₃ N κ) (φ : SBook N κ → ℝ≥0∞) : mean (hostS z f (.nonce r me x) u) (fun y => φ y.2.1) =
    if u.1.1.ends r me matches .linked .. then
      mean (unif Key) fun s => φ ({ u.1.1 with nonces := u.1.1.nonces + 1 }, (r, me, s) :: u.1.2) else φ u.1 := by
  obtain ⟨⟨b, l⟩, h⟩ := u
  simp only [hostS, under, sym, mean_map]
  cases b.ends r me
  case linked => simp only [if_true, mean_lawWith_sample_seq, mean_lawWith_map, mean_const]
  all_goals exact mean_pure ..
/-- The seeds of party `a`. -/
def seedsOf (a : N.P) (l : List (N.R × N.P × Key)) : List Key := (l.filter (·.2.1 = a)).map (·.2.2)
theorem seldom_at (a : N.P) (c : Prog (Ask N κ) Ask.Reply α) {m : ℕ} (hc : c.Calls (Ask.draws a) m) (u : State₃ N κ)
    (h : Hon u.1.1.ends) : mean (lawWith (hostS z f) c u) (fun y => ind ¬ (seedsOf a y.2.1.2).Nodup) ≤
      ind (¬ (seedsOf a u.1.2).Nodup) + (2 * (seedsOf a u.1.2).length * m + m ^ 2 : ℕ) * (2 ^ 257)⁻¹ := by
  induction c generalizing m u with
  | ret y => exact (mean_pure ..).le.trans le_self_add
  | draw l k ih => exact (mean_bind ..).le.trans (mean_le _ fun b _ => ih b (hc b) u h)
  | ask x k ih =>
    refine (mean_bind ..).le.trans ?_
    have mono {n n' : ℕ} (e : n ≤ n') (c : ℝ≥0∞) : c + n * (2 ^ 257)⁻¹ ≤ c + n' * (2 ^ 257 : ℝ≥0∞)⁻¹ := by gcongr
    by_cases hx : isNonce x
    swap
    · refine mean_le _ fun y hy => ?_
      obtain ⟨e, h'⟩ := step_other z f x hx u h y hy
      refine (ih y.1 (hc.2 _) y.2 h').trans ?_
      rw [e]; exact mono (by gcongr <;> omega) _
    cases x <;> simp only [isNonce, Bool.false_eq_true] at hx
    rename_i r me x
    let Φ (t : SBook N κ) : ℝ≥0∞ := if Hon t.1.ends then ind (¬ (seedsOf a t.2).Nodup) +
      (2 * (seedsOf a t.2).length * (m - (Ask.draws a (.nonce r me x : Ask N κ)).toNat) +
        (m - (Ask.draws a (.nonce r me x : Ask N κ)).toNat) ^ 2 : ℕ) * (2 ^ 257)⁻¹ else ⊤
    refine (mean_mono _ (g' := fun y => Φ y.2.1) fun y _ => ?_).trans ?_
    · simp only [Φ]; split
      · exact ih y.1 (hc.2 _) y.2 ‹_›
      · exact le_top
    rw [mean_nonce]
    split_ifs
    swap
    · simp only [Φ, if_pos h]; exact mono (by gcongr <;> omega) _
    simp only [Φ, if_pos h]
    by_cases e : me = a
    swap
    · simp only [seedsOf, List.filter_cons, e, decide_false, Bool.false_eq_true, if_false, mean_const]
      exact mono (by gcongr <;> omega) _
    subst e
    have one : (Ask.draws me (.nonce r me x : Ask N κ)).toNat = 1 := by simp [Ask.draws]
    have le := hc.1
    rw [one] at le ⊢
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have cons (s : Key) : seedsOf me ((r, me, s) :: u.1.2) = s :: seedsOf me u.1.2 := by simp [seedsOf]
    simp only [cons, List.length_cons, Nat.add_sub_cancel, List.nodup_cons, mean_add_const]
    have g : mean (unif Key) (fun s => ind ¬ (s ∉ seedsOf me u.1.2 ∧ (seedsOf me u.1.2).Nodup)) ≤
        ind (¬ (seedsOf me u.1.2).Nodup) + (2 * (seedsOf me u.1.2).length : ℕ) * (2 ^ 257)⁻¹ := by
      refine (mean_mono _ (g' := fun s => ind (¬ (seedsOf me u.1.2).Nodup) + ind (s ∈ {s | s ∈ seedsOf me u.1.2})) fun s _ =>
        (ind_mono fun h => (not_and_or.1 h).elim (fun h => .inr (not_not.1 h)) .inl).trans (ind_or_le _ _)).trans ?_
      rw [mean_add, mean_const]
      gcongr
      refine (mean_ind_mem_le _ (fun s => (key_apply s).le) _ (seedsOf me u.1.2).length ?_).trans (le_of_eq ?_)
      · rw [← List.coe_toFinset, Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast List.toFinset_card_le _
      · rw [eps_two, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc, mul_comm _ 2]
    refine (add_le_add g le_rfl).trans ?_
    rw [add_assoc, ← add_mul, ← Nat.cast_add]
    exact mono (by nlinarith) _
theorem seldom : Seldom := fun N κ B Nn z hB => by
  have inv := lawWith_inv (h := hostS z true) (Inv := fun u => Hon u.1.1.ends ∧ ∀ y ∈ u.1.2, y.2.1 ∈ N.honest)
    (fun x u hu y hy => by
      by_cases hx : isNonce x
      · cases x <;> simp only [isNonce, Bool.false_eq_true] at hx
        rename_i r me x
        by_contra bad
        have := mean_nonce z true r me x u fun t => ind ¬ (Hon t.1.ends ∧ ∀ y ∈ t.2, y.2.1 ∈ N.honest)
        refine (mean_ind_eq_zero _ _).1 (this.trans ?_) y hy bad
        split_ifs with e
        · refine (mean_congr _ fun s _ => ind_neg (not_not.2 ⟨hu.1, ?_⟩)).trans (mean_const ..)
          simp only [List.mem_cons, forall_eq_or_imp]
          exact ⟨hu.1 r me fun i => by simp [i] at e, hu.2⟩
        · exact ind_neg (not_not.2 hu)
      · obtain ⟨e, h'⟩ := step_other z true x hx u hu.1 y hy
        exact ⟨h', e ▸ hu.2⟩) (B fun a => (z.keys (none, a)).1) (s := start₃) ⟨fun _ _ h => (h rfl).elim, by simp [start₃]⟩
  refine (mean_ind_mono _ (E' := fun y => ∃ a ∈ N.honest, ¬ (seedsOf a y.2.1.2).Nodup) fun y hy rep => ?_).trans
    ((mean_ind_exists_le ..).trans ((sum_le_card_nsmul _ _ ((Nn : ℝ≥0∞) ^ 2 * (2 ^ 257)⁻¹) fun a _ =>
      (seldom_at z true a (B fun a => (z.keys (none, a)).1) (hB _ a) start₃ fun _ _ h => (h rfl).elim).trans
        (by simp [start₃, seedsOf])).trans (le_of_eq ?_)))
  · by_contra no
    push_neg at no
    have hon := (inv y hy).2
    refine rep ?_
    clear rep
    generalize y.2.1.2 = l at no hon
    induction l with
    | nil => simp
    | cons t l ih =>
      have := no t.2.1 (hon t (by simp))
      simp only [seedsOf, List.filter_cons, decide_true, if_true, List.map_cons, List.nodup_cons] at this
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun m => this.1 ?_, ih (fun a ha => (no a ha).sublist ((List.Sublist.filter _ (List.sublist_cons_self ..)).map _))
        fun y hy => hon y (by simp [hy])⟩
      obtain ⟨w, hw, e⟩ := List.mem_map.1 m
      exact List.mem_map.2 ⟨w, List.mem_filter.2 ⟨hw, by simp [e]⟩, by rw [e]⟩
  · rw [nsmul_eq_mul, div_eq_mul_inv, mul_assoc]
end GyreHelped.Links.Hide
