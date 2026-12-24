import GyreHelped.Engine.Proof.Luck.Parts
import GyreHelped.Engine.Proof.Luck.EarlyBatch
/-! # Signing batches and key generations as seen batches

The facts of `Seen.Ok` and `Seen.Grown` for the batches of a reached state. -/
noncomputable section
namespace GyreHelped.Engine.Luck
open Classical Finset Function Common Polynomial

variable {p : Setup} {L : Layer.LockField} {κ : ℕ}

theorem throughPts_eval' {M : ℕ} (hM : Injective (helperPt : Fin M → Fq)) (v : Fin M → Fq) (c : Fin M) :
    (throughPts v).eval (helperPt c) = v c := by
  unfold throughPts
  rw [Polynomial.eval_finset_sum, Finset.sum_eq_single c]
  · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    rw [Finset.prod_congr rfl fun b hb => inv_mul_cancel₀ (sub_ne_zero.2 fun e => (Finset.mem_erase.1 hb).1 (hM e).symm)]
    simp
  · intro a _ hac
    have : (∏ b ∈ univ.erase a, (X - C (helperPt b))).eval (helperPt c) = 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hac, Finset.mem_univ c⟩) (by simp)
    rw [Polynomial.eval_mul, this, mul_zero]
  · simp
theorem throughPts_natDegree_le' {M : ℕ} (hM : Injective (helperPt : Fin M → Fq)) (b : Fin M) {d : ℕ} {v : Fin M → Fq}
    (h : FitsOn univ d v) : (throughPts v).natDegree ≤ d := by
  have hlt : (throughPts v).natDegree < M := by
    have := b.pos
    unfold throughPts
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := M - 1) fun a _ => ?_) (by omega)
    refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
    have h1 : ∀ b ∈ (univ : Finset (Fin M)).erase a, (X - C (helperPt b)).natDegree ≤ 1 :=
      fun b _ => Polynomial.natDegree_X_sub_C_le _
    refine (Finset.sum_le_sum h1).trans ?_
    simp [Finset.card_erase_of_mem]
  by_cases hd : d < M
  · obtain ⟨P, hP, hv⟩ := h
    have e : throughPts v = P := Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ hM
      (fun c => by rw [throughPts_eval' hM, hv c (mem_univ c)]) (by rw [Fintype.card_fin]; exact max_lt hlt (by omega))
    exact e ▸ hP
  · omega
/-- An accepted list goes through the helper's own values at the listed degrees. -/
theorem through_of_opens (hp : p.Ok) {b : Fin p.M} {v : List (Fq × ℕ)} {Ls : Fin p.M → List Fq} (h : Opens b v Ls) :
    Batch.Through b v (polysOf p.M v.length Ls) := by
  refine ⟨by simp [polysOf], fun i hi => ?_⟩
  have e : (polysOf p.M v.length Ls).getD i 0 = throughPts fun a => (Ls a).getD i 0 := by
    unfold polysOf
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
  rw [e, throughPts_eval' hp.helperPt_injective, h.2.1]
  refine ⟨throughPts_natDegree_le' hp.helperPt_injective b (h.2.2 i hi), ?_⟩
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi, List.getElem_map]

theorem takesIn_replicate (n : ℕ) : takesIn (List.replicate n (.taken : Input κ)) = n := by simp [takesIn]
theorem held_takes (ω : Table p L) (x : Proc p κ) (d : Dealing p) {V V' : List (Input κ)} (h : takesIn V = takesIn V') (k : ℕ) :
    x.held ω d V k = x.held ω d V' k := by unfold Proc.held; rw [h]
theorem signPlan_takes (E : Rho → Mat) (ω : Table p L) (x : Proc p p.κ) {V V' : List (Input p.κ)} (h : takesIn V = takesIn V') :
    x.signPlan E ω V = x.signPlan E ω V' := by
  unfold Proc.signPlan
  simp only [held_takes ω x _ h]
theorem keyPlan_takes (E : Rho → Mat) (sl : Key.Slots L) (ω : Table p L) (x : Proc p 1) {V V' : List (Input 1)}
    (h : takesIn V = takesIn V') : x.keyPlan E sl ω V = x.keyPlan E sl ω V' := by
  have : x.forms sl ω V = x.forms sl ω V' := by unfold Proc.forms; rw [h]
  unfold Proc.keyPlan
  simp only [held_takes ω x _ h, this]
theorem map_unit_list {α : Type} {c : Plan κ Fq α} {v : List (Fq × ℕ)} {k} (h : c = .list v k) :
    ∃ k', c.map id (fun _ => ()) = .list v k' :=
  ⟨fun ps => (k ps).map id fun _ => (), by rw [h, Plan.map]; simp⟩
theorem list_of_map_unit {α : Type} {c : Plan κ Fq α} {v : List (Fq × ℕ)} {k} (h : c.map id (fun _ => ()) = .list v k) :
    ∃ k', c = .list v k' := by
  obtain ⟨v₀, k₀, h1, h2, -⟩ := Plan.map_eq_list h
  exact ⟨k₀, by rw [h1, h2]; simp⟩
theorem Setup.Ok.exists_honest (hp : p.Ok) : ∃ b, b ∉ p.Ch := by
  obtain ⟨b, hb⟩ := Finset.card_pos.1 ((Nat.zero_le _).trans_lt hp.h_lt_honest)
  exact ⟨b, Setup.mem_honest.1 hb⟩

variable (E : Rho → Mat) (sl : Key.Slots L) (ω : Table p L) (s : State p L)
/-- A signing batch with its members' views. -/
def signSeen (rid : Rid p) : Seen p p.κ :=
  { signBatch E ω s rid with view := fun b => ((s.member rid b).map (·.view)).getD [] }
/-- A key generation with its helpers' views. -/
def keySeen (r : Run p) : Seen p 1 :=
  { keyBatch E sl ω s r with view := fun b => ((s.keyProc (.inl b) r).map (·.view)).getD [] }

variable {E sl ω s} {H : Bytes → Out}
theorem signSeen_plan {rid : Rid p} {b : Fin p.M} {f} (h : f ∈ (signSeen E ω s rid).plan b) : ∃ y, s.member rid b = some y ∧
    (f = fun V => (y.signAt E ω V).map id fun _ => ()) ∧ (signSeen E ω s rid).view b = y.view := by
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_def.1 h)
  exact ⟨y, hy, rfl, by simp [signSeen, hy]⟩
theorem signSeen_mem {rid : Rid p} {b : Fin p.M} {y} (h : s.member rid b = some y) :
    (fun V => (y.signAt E ω V).map id fun _ => ()) ∈ (signSeen E ω s rid).plan b ∧ (signSeen E ω s rid).view b = y.view :=
  ⟨by simp [signSeen, signBatch, h], by simp [signSeen, h]⟩
theorem keySeen_plan {r : Run p} {b : Fin p.M} {f} (h : f ∈ (keySeen E sl ω s r).plan b) : ∃ y, s.keyProc (.inl b) r = some y ∧
    (f = fun V => (y.keyAt E sl ω V).map id fun _ => ()) ∧ (keySeen E sl ω s r).view b = y.view := by
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_def.1 h)
  exact ⟨y, hy, rfl, by simp [keySeen, hy]⟩
theorem keySeen_mem {r : Run p} {b : Fin p.M} {y} (h : s.keyProc (.inl b) r = some y) :
    (fun V => (y.keyAt E sl ω V).map id fun _ => ()) ∈ (keySeen E sl ω s r).plan b ∧ (keySeen E sl ω s r).view b = y.view :=
  ⟨by simp [keySeen, keyBatch, h], by simp [keySeen, h]⟩

theorem signSeen_ok (hp : p.Ok) (h : Reached H E sl ω s) (rid : Rid p) : (signSeen E ω s rid).Ok := by
  have hb := Engine.Reached.basic h
  refine ⟨Setup.Ok.exists_honest hp, fun W hW b hb' => ?_, fun b f W hb' hf hv => ?_, fun b f V ps hb' hf hv => ?_,
    fun b f hb' hf => ?_, fun b f V t k hf hk => ?_, fun b f hf => ?_⟩
  · obtain ⟨x, hx, hv, k, hk⟩ := (hb.said b _ (hW b hb')).2
    exact ⟨_, (signSeen_mem hx).1, (signSeen_mem (E := E) (ω := ω) hx).2 ▸ hv, _, by rw [hk]; rfl⟩
  · obtain ⟨y, hy, -, e⟩ := signSeen_plan hf
    exact hb.echoed rid b y W hy (e ▸ hv)
  · obtain ⟨y, hy, rfl, e⟩ := signSeen_plan hf
    obtain ⟨v, k, Ls, hk, ho, rfl⟩ := hb.listed rid b y V ps hy (e ▸ hv)
    obtain ⟨k', hk'⟩ := map_unit_list hk
    exact ⟨v, k', hk', through_of_opens hp ho⟩
  · obtain ⟨y, hy, rfl, e⟩ := signSeen_plan hf
    exact e ▸ (reached_echoNext h).1 _ y (member_iff.1 hy).1
  · obtain ⟨y, hy, rfl, -⟩ := signSeen_plan hf
    obtain ⟨k₀, hk₀, -⟩ := Plan.map_eq_coin hk
    exact signAt_pre E ω y hk₀
  · obtain ⟨y, hy, rfl, -⟩ := signSeen_plan hf
    refine ⟨fun n => (y.signPlan E ω (List.replicate n .taken)).map id fun _ => (), fun V => ?_⟩
    rw [Plan.run_map, ← signPlan_takes E ω y (takesIn_replicate _).symm]
    rfl
theorem keySeen_ok (hp : p.Ok) (h : Reached H E sl ω s) (r : Run p) : (keySeen E sl ω s r).Ok := by
  have hb := Engine.Reached.basic h
  refine ⟨Setup.Ok.exists_honest hp, fun W hW b hb' => ?_, fun b f W hb' hf hv => ?_, fun b f V ps hb' hf hv => ?_,
    fun b f hb' hf => ?_, fun b f V t k hf hk => ?_, fun b f hf => ?_⟩
  · obtain ⟨x, hx, hv, k, hk⟩ := (hb.said b _ (hW b hb')).2
    exact ⟨_, (keySeen_mem hx).1, (keySeen_mem (E := E) (sl := sl) (ω := ω) hx).2 ▸ hv, _, by rw [hk]; rfl⟩
  · obtain ⟨y, hy, -, e⟩ := keySeen_plan hf
    exact hb.keyEchoed r b y W hy (e ▸ hv)
  · obtain ⟨y, hy, rfl, e⟩ := keySeen_plan hf
    obtain ⟨v, k, Ls, hk, ho, rfl⟩ := hb.keyListed r b y V ps hy (e ▸ hv)
    obtain ⟨k', hk'⟩ := map_unit_list hk
    exact ⟨v, k', hk', through_of_opens hp ho⟩
  · obtain ⟨y, hy, rfl, e⟩ := keySeen_plan hf
    obtain ⟨n, hn⟩ := List.getElem?_of_mem (keyProc_mem hy).1
    rw [e]
    intro V i k hV hk
    obtain ⟨k₀, hk₀, -⟩ := Plan.map_eq_echo hk
    exact (reached_echoNext h).2 n y hn V i k₀ hV hk₀
  · obtain ⟨y, hy, rfl, -⟩ := keySeen_plan hf
    obtain ⟨k₀, hk₀, -⟩ := Plan.map_eq_coin hk
    exact keyAt_pre E sl ω y hk₀
  · obtain ⟨y, hy, rfl, -⟩ := keySeen_plan hf
    refine ⟨fun n => (y.keyPlan E sl ω (List.replicate n .taken)).map id fun _ => (), fun V => ?_⟩
    rw [Plan.run_map, ← keyPlan_takes E sl ω y (takesIn_replicate _).symm]
    rfl

theorem signSeen_grown {s' : State p L} (h : Reached H E sl ω s) (e : Extends s s') (rid : Rid p) :
    (signSeen E ω s rid).Grown (signSeen E ω s' rid) := by
  refine ⟨fun W hW b hb => e.said.subset (hW b hb), fun b f _ hf => ?_⟩
  obtain ⟨y, hy, rfl, hv⟩ := signSeen_plan hf
  obtain ⟨y', hy', g, hn⟩ := e.member hy
  refine ⟨_, (signSeen_mem hy').1, ?_, fun V hV => ?_⟩
  · rw [hv, (signSeen_mem hy').2]; exact g.view
  · exact signAt_grows g hn ((Engine.Reached.core h).member hy).counted (hv ▸ hV)
theorem keySeen_grown {s' : State p L} (h : Reached H E sl ω s) (e : Extends s s') (r : Run p) :
    (keySeen E sl ω s r).Grown (keySeen E sl ω s' r) := by
  refine ⟨fun W hW b hb => e.said.subset (hW b hb), fun b f _ hf => ?_⟩
  obtain ⟨y, hy, rfl, hv⟩ := keySeen_plan hf
  obtain ⟨y', hy', g⟩ := e.keyProc hy
  refine ⟨_, (keySeen_mem hy').1, ?_, fun V hV => ?_⟩
  · rw [hv, (keySeen_mem hy').2]; exact g.view
  · show (y'.keyAt E sl ω V).map _ _ = _
    rw [keyAt_stable E sl ω g ((Engine.Reached.core h).keyProc hy).counted (hv ▸ hV)]
end GyreHelped.Engine.Luck
