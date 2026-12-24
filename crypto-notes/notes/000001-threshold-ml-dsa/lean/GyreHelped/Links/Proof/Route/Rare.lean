import GyreHelped.Links.Proof.Route.Relabel
/-! # A new digest or nonce rarely meets one that was made or named before

After `k` reads of cells that name a digest, give a digest or give a nonce, a new value has at most `2 k + 1` values to meet.
Over `Q` such reads these add up to `Q²`. -/
noncomputable section
namespace GyreHelped.Links
open Classical Finset Function Common Common.Channels GyreHelped.Engine
open scoped ENNReal

section General
variable {Q α β σ : Type} {R : Q → Type}
/-- A potential with a budget of marked calls. -/
theorem mean_le_budget {h : (x : Q) → σ → PMF (R x × σ)} {Φ : ℕ → σ → ℝ≥0∞} {Inv : σ → Prop} {o : Q → Bool}
    (mono : ∀ m m' s, m ≤ m' → Φ m s ≤ Φ m' s) (keep : ∀ x s, Inv s → ∀ r ∈ (h x s).support, Inv r.2)
    (step : ∀ x s m, Inv s → mean (h x s) (fun r => Φ m r.2) ≤ Φ (m + (o x).toNat) s) {c : Prog Q R α} {n : ℕ}
    (hc : c.Calls o n) (m : ℕ) {s : σ} (hs : Inv s) : mean (lawWith h c s) (fun r => Φ m r.2) ≤ Φ (m + n) s := by
  induction c generalizing s n with
  | ret a => exact (mean_pure ..).le.trans (mono _ _ _ (Nat.le_add_right ..))
  | draw l k ih => exact (mean_bind ..).le.trans (mean_le _ fun b _ => ih b (hc b) hs)
  | ask x k ih =>
    refine (mean_bind ..).le.trans ((mean_mono _ fun r hr => ih r.1 (hc.2 _) (keep x s hs r hr)).trans ((step x s _ hs).trans ?_))
    exact mono _ _ _ (by have := hc.1; omega)
theorem encard_list (l : List α) : {a | a ∈ l}.encard ≤ l.length := by
  rw [← List.coe_toFinset, Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast List.toFinset_card_le l
theorem length_filterMap_le (f : α → Option β) (P : α → Bool) (h : ∀ a b, f a = some b → P a) (l : List α) :
    (l.filterMap f).length ≤ l.countP P := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.filterMap_cons, List.countP_cons]
    cases e : f a with
    | none => exact ih.trans (Nat.le_add_right ..)
    | some b => simp only [List.length_cons, h a b e, if_true]; omega
end General

variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {cap : Cap p}
/-- The cells that name a digest, or give a digest or a nonce. -/
def Own.heavy : Own p L κ → Bool
  | .inl _ | .inr (.inr (.use ..)) | .inr (.inr (.nonce ..)) => true
  | _ => false
theorem Own.heavy_of_names (w : Own p L κ) (e : Digest) (h : w.names = some e) : w.heavy := by
  rcases w with _ | _ | _ | _ | _ | _ | _ <;> first | rfl | cases h
theorem Own.heavy_of_fresh {w : Own p L κ} (h : w.Fresh) : w.heavy := by
  rcases w with _ | _ | _ | _ | _ | _ | _ <;> first | rfl | exact h.elim
/-- The value that a cell names as a nonce of party `a`. -/
def Own.nonceAt (a : Party p) (w : Own p L κ) : Option Digest := if h : ∃ v, w.Nonced a v then some h.choose else none
theorem Own.Nonced.unique {a : Party p} {v v' : Digest} {w : Own p L κ} (h : w.Nonced a v) (h' : w.Nonced a v') : v = v' := by
  rcases w with ((_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _) | _ <;> try exact h.elim
  · obtain ⟨j, e, rfl⟩ := h; obtain ⟨j', e', rfl⟩ := h'; rw [inl_of_party (e.trans e'.symm)]
  · obtain ⟨j, e, rfl⟩ := h; obtain ⟨j', e', rfl⟩ := h'; rw [inr_of_party (e.trans e'.symm)]
theorem Own.Nonced.at {a : Party p} {v : Digest} {w : Own p L κ} (h : w.Nonced a v) : w.nonceAt a = some v := by
  have e : ∃ v, w.Nonced a v := ⟨v, h⟩
  rw [nonceAt, dif_pos e]; exact congrArg some (Own.Nonced.unique e.choose_spec h)
theorem Own.heavy_of_nonceAt (a : Party p) (w : Own p L κ) (v : Digest) (h : w.nonceAt a = some v) : w.heavy := by
  unfold nonceAt at h; split at h
  · next e => obtain ⟨v, e⟩ := e; rcases w with _ | _ <;> first | rfl | exact e.elim
  · cases h

namespace Ghost
variable {u : Ghost p L κ}
/-- The count of heavy cells read. -/
def load (u : Ghost p L κ) : ℕ := u.seen.countP Own.heavy
def Few (u : Ghost p L κ) : Prop := u.made.length ≤ u.load ∧ u.drawn.length ≤ u.load
theorem load_step (x : Own p L κ) (v : x.Out) : (u.step cap x v).load ≤ u.load + x.heavy.toNat := by
  have new : List.countP Own.heavy (x :: u.seen) ≤ u.load + x.heavy.toNat := by
    rw [List.countP_cons, load]; cases x.heavy <;> simp
  rcases x.kinds with ⟨y, rfl⟩ | ⟨a, n, rfl⟩ | h
  · rw [step_hash]; split; exacts [Nat.le_add_right .., new]
  · rw [step_nonce]; split; exacts [Nat.le_add_right .., new]
  · rw [step_other h]; exact new
theorem Few.step (f : u.Few) (x : Own p L κ) (v : x.Out) : (u.step cap x v).Few := by
  obtain ⟨f1, f2⟩ := f
  unfold load at f1 f2
  rcases x.kinds with ⟨y, rfl⟩ | ⟨a, n, rfl⟩ | h
  · rw [step_hash]; split
    · exact ⟨f1, f2⟩
    · simp only [Few, load, List.countP_cons, List.length_cons, Own.heavy, if_true]; omega
  · rw [step_nonce]; split
    · exact ⟨f1, f2⟩
    · simp only [Few, load, List.countP_cons, List.length_cons, Own.heavy, if_true]; omega
  · rw [step_other h]; simp only [Few, load, List.countP_cons]; omega
theorem bad_same {x : Own p L κ} (h : ¬ x.Fresh ∨ x ∈ u.seen) (v : x.Out) : (u.step cap x v).bad = u.bad := by
  rcases x.kinds with ⟨y, rfl⟩ | ⟨a, n, rfl⟩ | hx
  · rw [step_hash, if_pos (h.resolve_left (not_not.2 trivial))]
  · rw [step_nonce, if_pos (h.resolve_left (not_not.2 trivial))]
  · rw [step_other hx]
theorem digest_hit (S : Set Digest) (k : ℕ) (h : S.encard ≤ k) : mean (unif Digest) (fun v => ind (v ∈ S)) ≤ k * (2 ^ 512)⁻¹ := by
  refine mean_ind_mem_le _ (fun v => le_of_eq ?_) S k h
  rw [unif_apply, Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
/-- A new value meets at most `2 k + 1` others. -/
theorem bad_le (f : u.Few) {x : Own p L κ} (hx : x.Fresh) (h : x ∉ u.seen) :
    mean x.law (fun v => ind (u.step cap x v).bad) ≤ ind u.bad + (2 * u.load + 1 : ℕ) * (2 ^ 512)⁻¹ := by
  have fin (A B : List Digest) (hA : A.length ≤ u.load) (hB : B.length ≤ u.load + 1) (F : Digest → Prop)
      (hF : ∀ v, F v → u.bad ∨ v ∈ A ∨ v ∈ B) : mean (unif Digest) (fun v => ind (F v)) ≤
        ind u.bad + (2 * u.load + 1 : ℕ) * (2 ^ 512)⁻¹ := by
    refine (mean_mono _ fun v _ => (ind_mono (p' := u.bad ∨ v ∈ {a | a ∈ A ++ B}) fun e => ?_).trans (ind_or_le _ _)).trans ?_
    · exact (hF v e).imp id fun e => List.mem_append.2 e
    · rw [mean_add, mean_const]
      gcongr
      refine digest_hit _ _ ((encard_list _).trans ?_)
      rw [List.length_append]; exact_mod_cast (by omega)
  rcases x.kinds with ⟨y, rfl⟩ | ⟨a, n, rfl⟩ | hx'
  · refine fin (u.made.map (·.2)) ((.inl (.hash y) :: u.seen).filterMap Own.names) (by rw [List.length_map]; exact f.1)
      ((length_filterMap_le _ _ Own.heavy_of_names _).trans ?_) _ fun v e => ?_
    · rw [List.countP_cons, load]; split <;> omega
    · rw [step_hash, if_neg h] at e
      exact e.imp id (Or.imp (fun ⟨e, h1, h2⟩ => List.mem_map.2 ⟨e, h1, h2⟩) List.mem_filterMap.2)
  · refine fin (u.drawn.map (·.2)) (u.seen.filterMap (Own.nonceAt a)) (by rw [List.length_map]; exact f.2)
      ((length_filterMap_le _ _ (Own.heavy_of_nonceAt a) _).trans (Nat.le_succ _)) _ fun v e => ?_
    rw [step_nonce, if_neg h] at e
    exact e.imp id (Or.imp (fun h1 => List.mem_map.2 ⟨_, h1, rfl⟩) fun ⟨w, h1, h2⟩ => List.mem_filterMap.2 ⟨w, h1, h2.at⟩)
  · exact (hx' hx).elim
end Ghost

/-- The chance of a bad end, with `m` heavy reads to come. -/
def risk (m : ℕ) (u : Ghost p L κ) : ℝ≥0∞ := ind u.bad + (m * (2 * u.load + m) : ℕ) * (2 ^ 512)⁻¹
theorem risk_mono (m m' : ℕ) (u : Ghost p L κ) (h : m ≤ m') : risk m u ≤ risk m' u := by
  unfold risk; gcongr
/-- The counts hold, and the table holds a cell at its own place only if it was seen. -/
def Kept (t : Ghost p L κ × Tab (Far.Out (p := p) (L := L) (κ := κ))) : Prop := t.1.Few ∧ ∀ x, t.2 (.inl x) ≠ none → x ∈ t.1.seen
theorem kept_watch (x : Own p L κ) (t) (h : Kept t) : ∀ r ∈ (watching cap x t).support, Kept r.2 := by
  obtain ⟨u, U⟩ := t
  intro r hr
  rw [watching_eq] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  refine ⟨h.1.step x _, fun w hw => Ghost.mem_step.2 ?_⟩
  by_cases e : (u.core.place x).1 = .inl w
  · exact .inl (Core.place_inl e).symm
  · refine .inr (h.2 w ?_)
    have := (mem_ro _ hy).1
    dsimp only at hw
    rw [this] at hw
    simpa [Ne.symm e] using hw
theorem risk_watch (x : Own p L κ) (t) (m : ℕ) (h : Kept t) :
    mean (watching cap x t) (fun r => risk m r.2.1) ≤ risk (m + x.heavy.toNat) t.1 := by
  obtain ⟨u, U⟩ := t
  rw [watching_eq, mean_map]
  have grow (v) : ((m * (2 * (u.step cap x v).load + m) : ℕ) : ℝ≥0∞) ≤ (m * (2 * (u.load + x.heavy.toNat) + m) : ℕ) := by
    have := Ghost.load_step (cap := cap) (u := u) x v
    gcongr
  by_cases hx : ¬ x.Fresh ∨ x ∈ u.seen
  · refine mean_le _ fun r _ => ?_
    unfold risk
    dsimp only
    rw [Ghost.bad_same hx]
    refine add_le_add le_rfl (mul_le_mul_left ((grow _).trans (Nat.cast_le.2 ?_)) _)
    cases x.heavy <;> simp <;> nlinarith
  · push Not at hx
    have e : U (u.core.place x).1 = none := by
      rw [Core.place_fresh hx.1]; by_contra e; exact hx.2 (h.2 x e)
    rw [ro_none _ e, mean_map]
    have := Ghost.bad_le (cap := cap) h.1 hx.1 hx.2
    rw [← u.core.place_law x, mean_map] at this
    refine (mean_mono _ fun v _ => add_le_add le_rfl (mul_le_mul_left (grow _) _)).trans ?_
    rw [mean_add_const]
    refine (add_le_add this le_rfl).trans (le_of_eq ?_)
    rw [risk, Own.heavy_of_fresh hx.1, add_assoc, ← add_mul, ← Nat.cast_add]
    congr 3
    simp only [Bool.toNat_true]; ring

/-! ## The heavy reads of a call -/

namespace Net
variable {N : Net} {α β : Type}
/-- The cells of values of honest pairs and of nonces. -/
def Cell.heavy : N.Cell κ → Bool | .inr (.use ..) | .inr (.nonce ..) => true | _ => false
/-- A program that reads none of them. -/
abbrev Light (c : N.Tables κ α) : Prop := c.Calls Cell.heavy 0
theorem Light.bind {c : N.Tables κ α} {f : α → N.Tables κ β} (h : Light c) (hf : ∀ a, Light (f a)) : Light (c >>= f) :=
  Prog.Calls.bind h hf
theorem light_eachOf {ι : Type} [Fintype ι] {f : ι → N.Tables κ α} (h : ∀ i, Light (f i)) : Light (eachOf f) :=
  ((Prog.Calls.each fun _ => h _).mono (by simp)).map
theorem light_peers {a : N.P} {f : N.P → N.Tables κ α} (h : ∀ i, Light (f i)) : Light (peers a f) :=
  light_eachOf fun i => Prog.Calls.ite (h i).map trivial
theorem light_pub (x : N.Raw κ) : Light (pub x) := Prog.Calls.call_zero rfl 0
theorem light_priv {x : N.Hidden κ} (h : Cell.heavy (.inr x) = false) : Light (priv x) := Prog.Calls.call_zero h 0
variable {S : ℕ} (z : Kem.Seeds κ (N.Pair S) (N.Link S))
theorem light_enclose (x e) : Light (enclose z x e) := by cases x <;> first | trivial | exact fun _ => trivial
theorem light_keyWith (f r s a b m c) : Light (keyWith z f r s a b m c) :=
  Prog.Calls.ite trivial (Prog.Calls.ite (light_priv rfl) (light_pub _))
/-- Only a read of a value or a nonce reads such a cell, and then one. -/
theorem ideal_calls (x : N.Ask κ) (b : N.Book κ) : (ideal z x b).Calls Cell.heavy (if x matches .use .. | .nonce .. then 1 else 0) := by
  cases x with
  | first r a keys =>
    simp only [ideal]; split
    · exact Prog.Calls.ite ((light_peers fun _ => light_enclose ..).bind fun _ => trivial) trivial
    · trivial
  | second r a fresh cts =>
    simp only [ideal]; split
    · refine Light.bind (light_peers fun _ => (light_keyWith ..).bind fun _ => (light_enclose ..).bind fun _ => ?_) fun _ => trivial
      split
      · exact (light_priv rfl).bind fun _ => trivial
      · exact (light_pub _).bind fun _ => trivial
    · trivial
  | third r a cts tags =>
    simp only [ideal]; split
    · refine Light.bind (light_peers fun _ => Prog.Calls.ite (Prog.Calls.ite (light_priv rfl).map trivial) (light_pub _).map) fun _ => ?_
      exact Prog.Calls.ite ((light_peers fun _ => light_keyWith ..).bind fun _ => trivial) trivial
    · trivial
  | raw x => exact (light_pub x).map
  | use r me q out y =>
    simp only [ideal]
    cases b.ends.key r me q (.inl y) with
    | none => trivial
    | some k =>
      refine Prog.Calls.ite (Prog.Calls.ite (Prog.Calls.call_one _).map (Prog.Calls.call_one _).map) (Prog.Calls.map ?_)
      exact Prog.Calls.ite (Prog.Calls.call_one _) (Prog.Calls.call_one _)
  | tag r me q t =>
    simp only [ideal]
    cases b.ends.key r me q (.inr t) with
    | none => trivial
    | some k => exact Prog.Calls.ite (light_priv rfl).map (light_pub _).map
  | test r me S t τ =>
    simp only [ideal]
    refine Prog.Calls.ite (Light.bind (light_eachOf fun q => Prog.Calls.ite ?_ trivial) fun _ => trivial) trivial
    cases b.ends.key r me q (.inr (t q)) with
    | none => trivial
    | some k => exact Prog.Calls.ite (Prog.Calls.ite (light_priv rfl) trivial) (light_pub _)
  | nonce r me => exact Prog.Calls.ite (Prog.Calls.call_one _).map trivial
end Net
theorem host₂_calls {S : ℕ} (z : Seeds p L κ S) (x : Call p L κ) (b) : (host₂ z x b).Calls Own.heavy x.isOracle.toNat := by
  rcases x with x | x | x
  · have := Prog.Calls.via (o' := Own.heavy) (k := 1) (g := fun w => call (R := Own.Out) (.inr w)) (fun w => by
      refine (Prog.Calls.call _).mono (le_of_eq ?_)
      rcases w with _ | _ | _ | _ | _ | _ <;> rfl) (Net.ideal_calls z x b)
    exact this.mono (by cases x <;> simp [Call.isOracle])
  · exact (Prog.Calls.call_one _).map
  · trivial

theorem rare : Rare := fun p L sl κ cap H E 𝒜 _ _ Q _ _ _ _ _ _ hc z => by
  have cells (x : Call p L κ) (hx : ∀ y, x ≠ .inr (.inr y)) (b u U) (h : Kept (u, U)) :=
    lawWith_inv (h := watching cap) (Inv := Kept) kept_watch (host₂ z x b) h
  have key := mean_le_budget (h := servingA cap z) (Φ := fun m t => risk m t.1.2) (Inv := fun t => Kept (t.1.2, t.2))
    (o := Call.isOracle) (fun m m' t => risk_mono m m' _) ?_ ?_ (hc z.keys₀).1 0
    (s := ((.empty, .empty), fun _ => none)) ⟨⟨le_rfl, le_rfl⟩, fun _ h => (h rfl).elim⟩
  · rw [runA, mean_lazy_serve]
    refine (mean_mono _ fun r _ => ?_).trans (key.trans (le_of_eq ?_))
    · exact le_self_add
    · simp [risk, Ghost.load, Ghost.empty, div_eq_mul_inv, sq]
  · rintro x ⟨⟨b, u⟩, U⟩ h r hr
    by_cases hx : ∃ y, x = .inr (.inr y)
    · obtain ⟨y, rfl⟩ := hx
      rw [servingA_signal, PMF.mem_support_pure_iff] at hr; subst hr; exact h
    · rw [servingA_cells z (not_exists.1 hx)] at hr
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact cells x (not_exists.1 hx) b u U h y hy
  · rintro x ⟨⟨b, u⟩, U⟩ m h
    by_cases hx : ∃ y, x = .inr (.inr y)
    · obtain ⟨y, rfl⟩ := hx
      rw [servingA_signal, mean_pure]; exact risk_mono _ _ _ (Nat.le_add_right ..)
    · rw [servingA_cells z (not_exists.1 hx), mean_map]
      exact mean_le_budget (h := watching cap) (Φ := fun m t => risk m t.1) (Inv := Kept) (fun m m' t => risk_mono m m' _)
        kept_watch risk_watch (host₂_calls z x b) m h
end GyreHelped.Links
