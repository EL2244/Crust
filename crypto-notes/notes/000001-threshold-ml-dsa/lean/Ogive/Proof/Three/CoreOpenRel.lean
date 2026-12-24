import Ogive.Proof.Three.CoreOpenLaw
/-! # The completion of a content: the relation after it -/
noncomputable section
namespace Ogive.Three.Proof.CoreTie
open Classical Common Common.Hop Three.Front
open Function hiding eval
open Finset hiding image
variable {Γ : Setting} {g : Table Γ} {A : Mat} {x : Pair} {β : Books Γ} {e : Extra Γ} {w : Written Γ} {T T' : Lazy Γ} {σ σ' : CoreState Γ}
  {pid : Hash} {b K : ℕ} {P : Pool Γ} {v : Fin 64 → Vec 6 Fq}

/-- The notes after the completion. -/
def planned (e : Extra Γ) (pid : Hash) (b K : ℕ) (v : Fin 64 → Vec 6 Fq) : Extra Γ := { e with plan := update e.plan (pid, b) (some (K, v)) }
/-- The cells of the coins of a block. -/
def BlockAt (A : Mat) (P : Pool Γ) (pid : Hash) (b K : ℕ) (z : Cell Γ) : Prop := ∃ t : Fin 64, t.val < K ∧ CoinsAt A P.S pid P.toss (b + t) z
theorem planned_plan : (planned e pid b K v).plan = update e.plan (pid, b) (some (K, v)) := by simp only [planned]
theorem planned_placed : (planned e pid b K v).placed = e.placed := by simp only [planned]
theorem plan_self : (planned e pid b K v).plan (pid, b) = some (K, v) := by rw [planned_plan, update_self]
theorem plan_ne {y} (h : y ≠ (pid, b)) : (planned e pid b K v).plan y = e.plan y := by rw [planned_plan, update_of_ne h]
theorem InPlan.grows (n : e.plan (pid, b) = none) {p j} (h : InPlan e p j) : InPlan (planned e pid b K v) p j := by
  obtain ⟨a, K', u, h, r⟩ := h
  refine ⟨a, K', u, (plan_ne fun k => ?_).trans h, r⟩
  rw [k, n] at h; cases h
theorem inPlan_new {t : Fin 64} (h : t.val < K) : InPlan (planned e pid b K v) pid (b + t) := ⟨b, K, v, plan_self, by omega, by omega⟩
theorem nonces_off (off : Off (BlockAt A P pid b K) T T') {S : Seats Γ} {p toss j} (n : ∀ t : Fin 64, t.val < K → p = pid → j ≠ b + t) (c : Fin 3) :
    T' (.coins A (p, S.group c, toss, j)) = T (.coins A (p, S.group c, toss, j)) := off _ fun ⟨t, ht, c', k⟩ => by
  injection k with _ k
  exact n t ht (congrArg (·.1) k) (congrArg (·.2.2.2) k)
theorem Tied.completes (h : Tied g A x β e w T σ) (tb : TidyBlocks β e) (hP : β.pools pid = some P) (room : b + K ≤ P.J)
    (fresh : ∀ t < K, ¬ InPlan e pid (b + t)) (n : e.plan (pid, b) = none) {s : Seated .three P.S} {kn : Fin 64 → Known Γ} {y : Fin 64 → Fin 3 → Pair}
    (old : ∀ t : Fin 64, t.val < K → σ.attempts[β.base pid + (b + t)]? = some (⟨P.S, s⟩, kn t, .tossed))
    (sets : Sets (fun t : Fin 64 => β.base pid + (b + t)) (·.val < K) (fun t => (⟨P.S, s⟩, kn t, .complete (y t) (v t))) σ σ')
    (off : Off (BlockAt A P pid b K) T T') (fill : ∀ t : Fin 64, t.val < K → Filled A P.S pid P.toss (b + t) (y t) T') :
    Tied g A x β (planned e pid b K v) w T' σ' := by
  refine ⟨⟨sets.key.trans h.key.1, h.key.2⟩, sets.length.trans h.count, fun p P' j hP' hj => ?_, fun z hz => ?_, fun z hz => InPlan.grows n (h.inPlan z (by simpa only [planned] using hz)),
    fun mu hm => h.placed mu (sets.placed ▸ hm), h.sound, h.coined, h.picked, fun i d l k u m hl hk hu hm => ?_⟩
  · obtain ⟨s', kn', st, a1, a2, a3⟩ := h.tossed p P' j hP' hj
    by_cases here : ∃ t : Fin 64, t.val < K ∧ p = pid ∧ j = b + t
    · obtain ⟨t, ht, rfl, rfl⟩ := here
      cases hP.symm.trans hP'
      cases (old t ht).symm.trans a1
      refine ⟨s, _, _, sets.here t ht, a2, fun k => (k (inPlan_new ht)).elim, fun a K' u t' pl ht' ej => ?_⟩
      by_cases ab : a = b
      · subst ab
        cases plan_self.symm.trans pl
        cases (Fin.ext (by omega) : t = t')
        exact ⟨(fill t ht).1, fun _ => by rw [(fill t ht).2]⟩
      · exact (fresh t ht ⟨a, K', u, (plan_ne fun k => ab (congrArg (·.2) k)).symm.trans pl, by omega, by omega⟩).elim
    · have nb : ∀ t : Fin 64, t.val < K → p = pid → j ≠ b + t := fun t ht ep ej => here ⟨t, ht, ep, ej⟩
      refine ⟨s', kn', st, (sets.there _ fun t ht k => ?_).trans a1, a2, fun k => a3.1 fun k' => k (k'.grows n), fun a K' u t' pl ht' ej => ?_⟩
      · by_cases ep : p = pid
        · subst ep; exact nb t ht rfl (by omega)
        · rcases tb.bases p pid P' P hP' hP ep with r | r <;> omega
      · have ne : (p, a) ≠ (pid, b) := fun k => by
          cases k; cases plan_self.symm.trans pl; exact nb t' ht' rfl ej
        have := a3.2 a K' u t' ((plan_ne ne).symm.trans pl) ht' ej
        exact ⟨fun c hc => by rw [nonces_off off nb]; exact this.1 c hc, fun k => (this.2 (by rw [planned_placed] at k; exact k)).trans (congrArg (Core.Stage.complete · _)
          (funext fun c => by rw [nonces, nonces, nonces_off off nb]))⟩
  · by_cases k : BlockAt A P pid b K z
    · obtain ⟨t, ht, c, rfl⟩ := k; exact inPlan_new ht
    · have := h.read z (off z k ▸ hz)
      cases z <;> simp only [Used, planned_placed] at this ⊢ <;> first | exact InPlan.grows n this | exact this
  · obtain ⟨z, pk, kd, kn', a1, a2⟩ := h.passed i d l k u m hl hk hu hm
    have ne : ∀ t : Fin 64, t.val < K → β.base pid + (b + t) ≠ β.base z.pid + z.j := fun t ht k => by
      have := old t ht; rw [k, a2] at this; cases this
    refine ⟨z, pk, kd, kn', a1, ((sets.there _ ne).trans a2).trans ?_⟩
    have : nonces A T' l.more.S z.pid z.toss z.j = nonces A T l.more.S z.pid z.toss z.j :=
      funext fun c => by rw [nonces, nonces, nonces_off off fun t ht ep ej => ne t ht (by rw [ep, ej])]
    rw [this]
/-- No attempt of a block that the party has not opened lies in a complete content. -/
theorem fresh_block (tb : TidyBlocks β e) {i y} (hP : β.pools pid = some P) (s : Sits i P) (hs : β.sent (i, pid, b) = some (K, y)) (no : β.opens (i, pid, b) = none) :
    e.plan (pid, b) = none ∧ ∀ t < K, ¬ InPlan e pid (b + t) := by
  have key (a K' u) (pl : e.plan (pid, a) = some (K', u)) : a ≠ b ∧ ∃ y', β.sent (i, pid, a) = some (K', y') := by
    obtain ⟨-, P', hP', cm, sum, c⟩ := tb.plan pid a K' u pl
    cases hP.symm.trans hP'
    obtain ⟨p, rfl⟩ := s.2
    obtain ⟨o, ho, rfl, -⟩ := c p s.1
    obtain ⟨y', -, k, -⟩ := tb.opens _ pid a o ho
    exact ⟨fun k => (by subst k; rw [no] at ho; cases ho), y', k⟩
  refine ⟨?_, fun t ht ⟨a, K', u, pl, r1, r2⟩ => ?_⟩
  · cases pl : e.plan (pid, b) with
    | none => rfl
    | some z => exact ((key b z.1 z.2 pl).1 rfl).elim
  · obtain ⟨ne, y', k⟩ := key a K' u pl
    rcases Nat.lt_or_gt_of_ne ne with lt | lt
    · have := tb.ranges i pid a b K' y' k (by rw [hs]; rfl) lt; omega
    · have := tb.ranges i pid b a K y hs (by rw [k]; rfl) lt; omega
/-- The sum of the core is the sum that the pads open. -/
theorem core_sum {S : Seats Γ} (s : Seated .three S) (kn : Known Γ) (sum : Γ.ρ.Wrap) (str : Fin 3 → Γ.ρ.Half) (y : Fin 3 → Pair) (a : Fin 3 → Γ.ρ.Value)
    (hid : ∀ c, Hidden S c → a c = Γ.ρ.value (image A (y c))) (kno : ∀ c, ¬ Hidden S c → a c = Γ.ρ.value (image A ((Γ.D.nonce A (kn c).1).getD 0))) :
    (model Γ).sum A ⟨S, s⟩ kn (sum - Form.three.add str) (fun c => if c ∈ hiddenSet S then Γ.ρ.value (image A (y c)) else 0) =
      Γ.ρ.opened (sum - Form.three.add fun l => str l - if S l = Γ.u then 0 else Γ.ρ.part .three a l) := by
  have e : (fun c => if Hidden S c then (if c ∈ hiddenSet S then Γ.ρ.value (image A (y c)) else 0) else Γ.ρ.value (image A ((Γ.D.nonce A (kn c).1).getD 0))) = a :=
    funext fun c => by
      by_cases h : Hidden S c
      exacts [by rw [if_pos h, if_pos (mem_hiddenSet.2 h), hid c h], by rw [if_neg h, kno c h]]
  simp only [Core.Model.sum, model]
  rw [e]
  refine congrArg Γ.ρ.opened ?_
  simp only [Form.add, Prod.ext_iff, Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub]
  constructor <;> abel
end Ogive.Three.Proof.CoreTie
