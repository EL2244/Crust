import Pingo.Seeds.Statement.Responses
import Pingo.Seeds.Proof.Forms
import Pingo.Seeds.Proof.Redraw

/-! # Lemma 6 (e): responses under masks and locks

Given the responses and locks so far, the masks and locks fit them, and each shift that keeps them keeps the distribution.
A shift of the lock of one honest keeper, passed on along a mask, moves the next response by any amount. -/
noncomputable section
namespace Pingo.Seeds.Proof.Responses
open Finset Function Classical Common Pingo Pingo.Seeds Pingo.Seeds.Responses
open scoped ENNReal

section Shifts
variable {Ω Γ α : Type} [AddCommGroup Ω] [AddCommGroup Γ] [Fintype Γ] {μ : PMF Ω}

lemma fresh_shift (obs : Ω → Γ) (d : Γ → Ω) (inv : ∀ t, μ.map (· + d t) = μ) (mv : ∀ ω t, obs (ω + d t) = obs ω + t)
    (Φ : Γ → Ω → PMF α) :
    (μ.bind fun ω => Φ (obs ω) ω) = (unif Γ).bind fun a => (μ.map fun ω => ω + d (a - obs ω)).bind (Φ a) := by
  calc (μ.bind fun ω => Φ (obs ω) ω)
      = (unif Γ).bind fun t => (μ.map (· + d t)).bind fun ω => Φ (obs ω) ω := by simp only [inv, PMF.bind_const]
    _ = μ.bind fun ω => (unif Γ).bind fun t => Φ (obs ω + t) (ω + d t) := by
        rw [PMF.bind_comm]
        simp only [PMF.bind_map, Function.comp_def, mv]
    _ = μ.bind fun ω => (unif Γ).bind fun a => Φ a (ω + d (a - obs ω)) := by
        congr 1
        funext ω
        conv_rhs => rw [← unif_map_add (obs ω), PMF.bind_map]
        simp only [Function.comp_def, add_sub_cancel_left]
    _ = _ := by
        rw [PMF.bind_comm]
        simp only [PMF.bind_map, Function.comp_def]

omit [Fintype Γ] in
lemma shift_keep (obs : Ω → Γ) (d : Γ → Ω) (a : Γ) {e : Ω} (h : μ.map (· + e) = μ) (he : ∀ ω, obs (ω + e) = obs ω) :
    (μ.map fun ω => ω + d (a - obs ω)).map (· + e) = μ.map fun ω => ω + d (a - obs ω) := by
  conv_rhs => rw [← h]
  simp only [PMF.map_comp, Function.comp_def, he, add_right_comm]
end Shifts

variable {V Γ β : Type} {T : ℕ} [AddCommGroup Γ]

/-- The shift by `t` along the mask of `i` and `j` under the view `v`. -/
def along (v : V) (i j : Fin T) (t : Γ) : V → Fin T → Fin T → Γ := fun v' a b =>
  (if v' = v ∧ a = i ∧ b = j then t else 0) - if v' = v ∧ a = j ∧ b = i then t else 0

/-- The shift by `t` of the lock of `i` under the view `v`. -/
def atLock (v : V) (i : Fin T) (t : Γ) : V → Fin T → Γ := fun v' k => if v' = v ∧ k = i then t else 0

lemma pads_along (c : Crew T Γ) {v v' : V} {i j : Fin T} (h : v' = v → i ∈ c.honest ∧ j ∈ c.honest) (t : Γ) (k : Fin T) :
    pads c.active (mixPairs c.corrupt 0 (along v i j t v')) k = atLock v i t v' k - atLock v j t v' k := by
  by_cases q : v' = v
  swap
  · simp [pads, mixPairs, along, atLock, q]
  obtain ⟨hi, hj⟩ := h q
  rw [Crew.honest, mem_sdiff] at hi hj
  have e : mixPairs c.corrupt 0 (along v i j t v') = along v i j t v' := by
    funext a b
    unfold mixPairs
    split_ifs with o
    · rfl
    · rw [along, if_neg (by rintro ⟨-, rfl, rfl⟩; exact o ⟨hi.2, hj.2⟩), if_neg (by rintro ⟨-, rfl, rfl⟩; exact o ⟨hj.2, hi.2⟩)]
      simp
  have e' : ∀ l, (if k < l then along v i j t v' k l else if l < k then -along v i j t v' l k else 0) =
      along v i j t v' k l := fun l => by
    rcases lt_trichotomy k l with o | rfl | o
    · rw [if_pos o]
    · simp only [lt_irrefl, if_false, along, and_comm (a := k = i), sub_self]
    · simp only [if_neg o.not_gt, if_pos o, along, neg_sub, and_comm (a := l = j), and_comm (a := l = i)]
  simp only [e, pads, e']
  simp only [along, atLock, q, true_and, sum_sub_distrib, ite_and, sum_ite_irrel, sum_ite_eq', hi.1, hj.1, if_true,
    sum_const_zero]

/-- What signer `i` adds to its value. -/
def cover (c : Crew T Γ) (known : Fin T → Fin T → Γ) (ω : Tape V T Γ) (v : V) (i : Fin T) : Γ :=
  pads c.active (mixPairs c.corrupt known (ω.1 v)) i + if i ∈ c.keepers then ω.2 v i else 0

lemma cover_add (c : Crew T Γ) (known : Fin T → Fin T → Γ) (ω e : Tape V T Γ) (v : V) (i : Fin T) :
    cover c known (ω + e) v i = cover c known ω v i + cover c 0 e v i := by
  simp only [cover, Prod.fst_add, Prod.snd_add, Pi.add_apply, mixPairs_add, pads_add]
  split_ifs <;> abel

lemma sum_cover (c : Crew T Γ) (ω : Tape V T Γ) (v : V) :
    ∑ i ∈ c.honest, cover c c.mask ω v i = c.term + ∑ i ∈ c.locked, ω.2 v i := by
  have e : ∀ i ∈ c.honest, pads c.active (mixPairs c.corrupt c.mask (ω.1 v)) i =
      pads (c.active ∩ c.corrupt) c.mask i + pads c.honest (mixPairs c.corrupt c.mask (ω.1 v)) i := fun i _ => by
    rw [← pads_congr (c.active ∩ c.corrupt) (m := mixPairs c.corrupt c.mask (ω.1 v)) fun l hl =>
      ⟨if_neg fun o => o.2 (mem_inter.1 hl).2, if_neg fun o => o.1 (mem_inter.1 hl).2⟩]
    exact (sum_inter_add_sum_sdiff _ _ _).symm
  simp only [cover, sum_add_distrib]
  rw [sum_congr rfl e, sum_add_distrib, sum_pads, add_zero, ← sum_filter, Crew.term]
  congr 2
  ext i
  simp only [Crew.honest, Crew.locked, mem_filter, mem_sdiff]
  exact ⟨fun o => ⟨o.2, o.1.2⟩, fun o => ⟨⟨c.keepers_active o.1, o.2⟩, o.1⟩⟩

lemma locked_honest {c : Crew T Γ} {i : Fin T} (h : i ∈ c.locked) : i ∈ c.honest :=
  mem_sdiff.2 ⟨c.keepers_active (mem_sdiff.1 h).1, (mem_sdiff.1 h).2⟩

/-- The shift keeps all responses and locks that were shown. -/
def Keeps (b : Book V T Γ) (e : Tape V T Γ) : Prop :=
  ∀ v c, b.crew v = some c → (∀ i ∈ b.sent v, cover c 0 e v i = 0) ∧ ∀ i, b.locks v i ≠ none → e.2 v i = 0

structure Fit (r : Record V T Γ) (b : Book V T Γ) (μ : PMF (Tape V T Γ)) : Prop where
  same : r = ⟨b.crew, b.sent⟩
  unnamed : ∀ v, b.crew v = none → b.sent v = ∅ ∧ b.responses v = 0 ∧ b.values v = 0 ∧ ∀ i, b.locks v i = none
  honest : ∀ v c, b.crew v = some c → b.sent v ⊆ c.honest
  late : ∀ v c, b.crew v = some c → ∀ i, b.locks v i ≠ none → i ∈ c.locked ∧ c.honest ⊆ b.sent v
  fits : ∀ ω ∈ μ.support, ∀ v c, b.crew v = some c →
    b.responses v = b.values v + ∑ i ∈ b.sent v, cover c c.mask ω v i ∧ ∀ i a, b.locks v i = some a → ω.2 v i = a
  shift : ∀ e, Keeps b e → μ.map (· + e) = μ

variable {r : Record V T Γ} {b : Book V T Γ} {μ : PMF (Tape V T Γ)} {v : V} {c : Crew T Γ} {i : Fin T}

lemma Fit.moved (h : Fit r b μ) {ω e : Tape V T Γ} (hω : ω ∈ μ.support) (he : Keeps b e) (v : V) (c : Crew T Γ)
    (hc : b.crew v = some c) : b.responses v = b.values v + ∑ i ∈ b.sent v, cover c c.mask (ω + e) v i ∧
      ∀ i a, b.locks v i = some a → (ω + e).2 v i = a := by
  refine ⟨(h.fits ω hω v c hc).1.trans ?_, fun i a m => ?_⟩
  · congr 1
    exact sum_congr rfl fun i m => by rw [cover_add, (he v c hc).1 i m, add_zero]
  · rw [Prod.snd_add, Pi.add_apply, Pi.add_apply, (he v c hc).2 i (by simp [m]), add_zero]
    exact (h.fits ω hω v c hc).2 i a m

omit [AddCommGroup Γ] in
lemma shown_locks {v' : V} {l : Fin T} {a : Γ} :
    (b.shown v i a).locks v' l = if v' = v ∧ l = i then some a else b.locks v' l := by
  by_cases e : v' = v
  · subst e; simp [Book.shown, update_apply]
  · simp [Book.shown, e]

lemma keeps_shown {a : Γ} {e : Tape V T Γ} (h : Keeps (b.shown v i a) e) : Keeps b e := fun v' c' m =>
  ⟨(h v' c' m).1, fun l o => (h v' c' m).2 l (by rw [shown_locks]; split_ifs <;> simp [o])⟩

/-- What stays true when a lock is shown. -/
lemma Fit.shown (h : Fit r b μ) (hc : b.crew v = some c) (ha : i ∈ c.locked ∧ c.honest ⊆ b.sent v) {a : Γ}
    {μ' : PMF (Tape V T Γ)} (new : ∀ ω ∈ μ'.support, ω.2 v i = a)
    (old : ∀ ω ∈ μ'.support, ∀ v c, b.crew v = some c →
      b.responses v = b.values v + ∑ i ∈ b.sent v, cover c c.mask ω v i ∧ ∀ i a, b.locks v i = some a → ω.2 v i = a)
    (shift : ∀ e, Keeps (b.shown v i a) e → μ'.map (· + e) = μ') : Fit r (b.shown v i a) μ' := by
  refine ⟨h.same, fun v' m => ⟨(h.unnamed v' m).1, (h.unnamed v' m).2.1, (h.unnamed v' m).2.2.1, fun l => ?_⟩, h.honest,
    fun v' c' m l o => ?_, fun ω hω v' c' m => ⟨(old ω hω v' c' m).1, fun l a' o => ?_⟩, shift⟩
  · rw [shown_locks, if_neg (by rintro ⟨rfl, -⟩; exact Option.some_ne_none _ (hc.symm.trans m)), (h.unnamed v' m).2.2.2]
  · rw [shown_locks] at o
    split_ifs at o with q
    · obtain ⟨rfl, rfl⟩ := q
      obtain rfl := Option.some.inj (hc.symm.trans m)
      exact ha
    · exact h.late v' c' m l o
  · rw [shown_locks] at o
    split_ifs at o with q
    · obtain ⟨rfl, rfl⟩ := q
      exact (new ω hω).trans (Option.some.inj o)
    · exact (old ω hω v' c' m).2 l a' o

variable [Fintype Γ]

lemma step_lock (h : Fit r b μ) (v : V) (i : Fin T) :
    Step (fun x ω r => step ω r x) simulate Fit β (.lock v i) r b μ 0 := by
  obtain rfl := h.same
  cases hc : b.crew v with
  | none => exact Step.same (a := none) (fun ω _ => by simp [step, hc]) (by simp [simulate, hc]) h
  | some c =>
    by_cases ha : i ∈ c.locked ∧ c.honest ⊆ b.sent v
    swap
    · exact Step.same (a := none) (fun ω _ => by simp only [step, hc, Option.bind_some, if_neg ha])
        (by simp only [simulate, hc, Option.elim_some, if_neg ha]) h
    have real : ∀ ω, step ω ⟨b.crew, b.sent⟩ (.lock v i) = (some (ω.2 v i), ⟨b.crew, b.sent⟩) := fun ω => by
      simp only [step, hc, Option.bind_some, if_pos ha]
    have known : ∀ a, (∀ ω ∈ μ.support, ω.2 v i = a) → simulate (.lock v i) b = .pure (some a, b.shown v i a) →
        Step (fun x ω r => step ω r x) simulate Fit β (.lock v i) ⟨b.crew, b.sent⟩ b μ 0 := fun a e e' =>
      Step.same (fun ω hω => by rw [real, e ω hω]) e' (h.shown hc ha e h.fits fun e k => h.shift e (keeps_shown k))
    cases hi : b.locks v i with
    | some a =>
      exact known a (fun ω hω => (h.fits ω hω v c hc).2 i a hi)
        (by simp only [simulate, hc, Option.elim_some, if_pos ha, hi, PMF.pure_map])
    | none =>
      by_cases hl : ∀ l ∈ c.locked, l ≠ i → b.locks v l ≠ none
      · refine known (b.last v c) (fun ω hω => ?_)
          (by simp only [simulate, hc, Option.elim_some, if_pos ha, hi, Option.elim_none, if_pos hl, PMF.pure_map])
        obtain ⟨e₁, e₂⟩ := h.fits ω hω v c hc
        have e₃ : ∑ l, (b.locks v l).getD 0 = ∑ l ∈ c.locked.erase i, ω.2 v l := by
          rw [← sum_subset (subset_univ (c.locked.erase i)) fun l _ o => by
            rw [not_not.1 fun q : b.locks v l ≠ none =>
              o (mem_erase.2 ⟨by rintro rfl; exact q hi, (h.late v c hc l q).1⟩)]
            rfl]
          refine sum_congr rfl fun l o => ?_
          obtain ⟨a, q⟩ := Option.ne_none_iff_exists'.1 (hl l (mem_of_mem_erase o) (ne_of_mem_erase o))
          rw [q, e₂ l a q]
          rfl
        rw [Book.last, e₃, e₁, subset_antisymm (h.honest v c hc) ha.2, sum_cover, ← add_sum_erase _ _ ha.1]
        abel
      · obtain ⟨l, m, n, o⟩ : ∃ l ∈ c.locked, l ≠ i ∧ b.locks v l = none := by
          by_contra q
          exact hl fun l m n o => q ⟨l, m, n, o⟩
        let d : Γ → Tape V T Γ := fun t => (along v l i t, atLock v i t - atLock v l t)
        have keeps : ∀ t, Keeps b (d t) := fun t v' c' q => by
          have q' : v' = v → c' = c := by
            rintro rfl
            exact Option.some.inj (q.symm.trans hc)
          refine ⟨fun k _ => ?_, fun k p => ?_⟩
          · rw [cover, pads_along c' fun e => q' e ▸ ⟨locked_honest m, locked_honest ha.1⟩]
            split_ifs with p
            · simp [d]
            · rw [atLock, atLock, if_neg, if_neg, sub_self, add_zero]
              · rintro ⟨e, rfl⟩
                exact p (q' e ▸ (mem_sdiff.1 ha.1).1)
              · rintro ⟨e, rfl⟩
                exact p (q' e ▸ (mem_sdiff.1 m).1)
          · change atLock v i t v' k - atLock v l t v' k = 0
            rw [atLock, atLock, if_neg (by rintro ⟨rfl, rfl⟩; exact p hi), if_neg (by rintro ⟨rfl, rfl⟩; exact p o), sub_self]
        have mv : ∀ (ω : Tape V T Γ) t, (ω + d t).2 v i = ω.2 v i + t := fun ω t => by simp [d, atLock, n.symm]
        refine Step.fresh (fun ω => ω.2 v i) (unif Γ) (fun a => μ.map fun ω => ω + d (a - ω.2 v i)) some (fun _ => _)
          (b.shown v i) (fun Φ => by
            rw [fresh_shift (fun ω : Tape V T Γ => ω.2 v i) d (fun t => h.shift _ (keeps t)) mv, excess_self])
          (fun ω _ => real ω)
          (by simp only [simulate, hc, Option.elim_some, if_pos ha, hi, Option.elim_none, if_neg hl]) fun a =>
          h.shown hc ha (fun ω hω => ?_) (fun ω hω => ?_) fun e k => ?_
        · obtain ⟨ω₀, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hω
          rw [mv, add_sub_cancel]
        · obtain ⟨ω₀, h₀, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hω
          exact h.moved h₀ (keeps _)
        · refine shift_keep (fun ω : Tape V T Γ => ω.2 v i) d a (h.shift e (keeps_shown k)) fun ω => ?_
          rw [Prod.snd_add, Pi.add_apply, Pi.add_apply, (k v c hc).2 i (by simp [shown_locks]), add_zero]

lemma step_respond (h : Fit r b μ) (v : V) (i : Fin T) (y : Γ) :
    Step (fun x ω r => step ω r x) simulate Fit β (.respond v i y) r b μ 0 := by
  obtain rfl := h.same
  cases hc : b.crew v with
  | none => exact Step.same (a := none) (fun ω _ => by simp [step, hc]) (by simp [simulate, hc]) h
  | some c =>
    by_cases ha : i ∈ c.honest ∧ i ∉ b.sent v
    swap
    · exact Step.same (a := none) (fun ω _ => by simp only [step, hc, Option.elim_some, if_neg ha])
        (by simp only [simulate, hc, Option.elim_some, if_neg ha]) h
    obtain ⟨l, m⟩ := c.one_honest
    have shut : ∀ k, b.locks v k = none := fun k => not_not.1 fun q => ha.2 ((h.late v c hc k q).2 ha.1)
    let d : Γ → Tape V T Γ := fun t => (along v i l t, atLock v l t)
    have one : ∀ {v' c'}, b.crew v' = some c' → v' = v → c' = c := by
      rintro _ _ q rfl
      exact Option.some.inj (q.symm.trans hc)
    have cd : ∀ t v' c', b.crew v' = some c' → ∀ k, cover c' 0 (d t) v' k = atLock v i t v' k := fun t v' c' q k => by
      rw [cover, pads_along c' fun e => one q e ▸ ⟨ha.1, locked_honest m⟩]
      split_ifs with p
      · simp [d]
      · rw [add_zero, atLock, atLock, if_neg (c := v' = v ∧ k = l), sub_zero]
        rintro ⟨e, rfl⟩
        exact p (one q e ▸ (mem_sdiff.1 m).1)
    have keeps : ∀ t, Keeps b (d t) := fun t v' c' q =>
      ⟨fun k p => (cd t v' c' q k).trans (if_neg (by rintro ⟨rfl, rfl⟩; exact ha.2 p)),
        fun k p => if_neg (by rintro ⟨rfl, rfl⟩; exact p (shut _))⟩
    have mv : ∀ (ω : Tape V T Γ) t, y + cover c c.mask (ω + d t) v i = y + cover c c.mask ω v i + t := fun ω t => by
      rw [cover_add, cd t v c hc, atLock, if_pos ⟨rfl, rfl⟩, add_assoc]
    refine Step.fresh (fun ω => y + cover c c.mask ω v i) (unif Γ)
      (fun a => μ.map fun ω => ω + d (a - (y + cover c c.mask ω v i))) some
      (fun _ => ⟨b.crew, update b.sent v (insert i (b.sent v))⟩) (fun a => { b with
          sent := update b.sent v (insert i (b.sent v))
          responses := update b.responses v (b.responses v + a)
          values := update b.values v (b.values v + y) }) (fun Φ => by
        rw [fresh_shift (fun ω : Tape V T Γ => y + cover c c.mask ω v i) d (fun t => h.shift _ (keeps t)) mv, excess_self])
      (fun ω _ => by simp only [step, hc, Option.elim_some, if_pos ha, response, cover, add_assoc])
      (by simp only [simulate, hc, Option.elim_some, if_pos ha]) fun a =>
      ⟨rfl, fun v' q => ?_, fun v' c' q => ?_, fun v' c' q k p => ?_, fun ω hω v' c' q => ?_, fun e k => ?_⟩
    · have : v' ≠ v := by
        rintro rfl
        exact Option.some_ne_none _ (hc.symm.trans q)
      simpa only [update_of_ne this] using h.unnamed v' q
    · by_cases e : v' = v
      · obtain rfl := one q e
        subst e
        simpa only [update_self] using insert_subset ha.1 (h.honest v' c' q)
      · simpa only [update_of_ne e] using h.honest v' c' q
    · have : v' ≠ v := by
        rintro rfl
        exact p (shut k)
      simpa only [update_of_ne this] using h.late v' c' q k p
    · obtain ⟨ω₀, h₀, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hω
      have o := h.moved h₀ (keeps (a - (y + cover c c.mask ω₀ v i))) v' c' q
      refine ⟨?_, o.2⟩
      by_cases e : v' = v
      · obtain rfl := one q e
        subst e
        have := mv ω₀ (a - (y + cover c' c'.mask ω₀ v' i))
        simp only [update_self, sum_insert ha.2]
        rw [o.1, add_assoc _ y, ← add_assoc y, this, add_sub_cancel]
        abel
      · simpa only [update_of_ne e] using o.1
    · refine shift_keep (fun ω : Tape V T Γ => y + cover c c.mask ω v i) d a (h.shift e fun v' c' q =>
        ⟨fun j p => (k v' c' q).1 j ?_, (k v' c' q).2⟩) fun ω => ?_
      · by_cases e : v' = v
        · subst e
          simpa only [update_self] using mem_insert_of_mem p
        · simpa only [update_of_ne e] using p
      · rw [cover_add, (k v c hc).1 i (by simp), add_zero]

lemma step_name (h : Fit r b μ) (v : V) (c : Crew T Γ) :
    Step (fun x ω r => step ω r x) simulate Fit β (.name v c) r b μ 0 := by
  obtain rfl := h.same
  by_cases hv : b.crew v = none
  swap
  · exact Step.same (a := none) (fun ω _ => by simp only [step, if_neg hv]) (by simp only [simulate, if_neg hv]) h
  obtain ⟨u₁, u₂, u₃, u₄⟩ := h.unnamed v hv
  refine Step.same (a := none) (r' := ⟨update b.crew v (some c), b.sent⟩) (fun ω _ => by simp only [step, if_pos hv])
    (by simp only [simulate, if_pos hv]; rfl)
    ⟨rfl, fun v' q => ?_, fun v' c' q => ?_, fun v' c' q k p => ?_, fun ω hω v' c' q => ?_, fun e k => h.shift e fun v' c' q => ?_⟩
  · have : v' ≠ v := by
      rintro rfl
      simp at q
    exact h.unnamed v' (by simpa only [update_of_ne this] using q)
  · by_cases e : v' = v
    · simp [e, u₁]
    · exact h.honest v' c' (by simpa only [update_of_ne e] using q)
  · have : v' ≠ v := by
      rintro rfl
      exact p (u₄ k)
    exact h.late v' c' (by simpa only [update_of_ne this] using q) k p
  · by_cases e : v' = v
    · simp [e, u₁, u₂, u₃, u₄]
    · exact h.fits ω hω v' c' (by simpa only [update_of_ne e] using q)
  · exact k v' c' ((update_of_ne (by rintro rfl; simp [hv] at q) _ _).trans q)

theorem exact : Responses.Exact := by
  intro V Γ α T _ _ _ A
  have start : Fit (V := V) (T := T) (Γ := Γ) ⟨fun _ => none, fun _ => ∅⟩ ⟨fun _ => none, fun _ => ∅, 0, 0, fun _ _ => none⟩
      (unif (Tape V T Γ)) :=
    ⟨rfl, fun _ _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩, nofun, nofun, nofun, fun e _ => by
      simpa only [add_comm] using unif_map_add (α := Tape V T Γ) e⟩
  have := excess_run (h := fun x ω r => step ω r x) (h' := simulate) (Fit := Fit) (p := fun _ => false)
    (q := fun _ => false) (δ := 0) (γ := 0) (fun x r b μ h => by
      cases x with
      | name v c => exact (step_name h v c).mono zero_le
      | respond v i y => exact (step_respond h v i y).mono zero_le
      | lock v i => exact (step_lock h v i).mono zero_le)
    (fun a _ => a) (fun a _ => a) (fun _ _ _ _ _ => rfl) A 0 0 (calls_false A) (calls_false A) _ _ _ start
  refine ((PMF.bind_map _ _ _).trans ?_).trans ((eq_of_excess (this.trans (by simp))).trans (PMF.pure_bind _ fun s =>
    (lawWith (simulated V T Γ).answer A s).map Prod.fst).symm)
  congr 1
  funext ω
  exact law_tape (h := fun x ω r => step ω r x) ω A _

end Pingo.Seeds.Proof.Responses
