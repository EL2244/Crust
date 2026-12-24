import Leaky.JoinFacts
/-! Many keys against one key, and the split of collisions and of streams that run out. -/
namespace MlDsa.Signer.Leaky.J
open Skel Skel.Q Skel.Dist Classical Spec Join
open Problems (Y)
open Cover (Rets)

/-- w is the world of all keys, u the state of the wrapper, and v the world of key g alone. -/
structure Apart (O : XQ → Problems.Y) (g : Nat) (w : World) (u : World × Ans) (v : World) : Prop where
  len : u.1.keys.length = w.keys.length
  rest : ∀ j, j ≠ g → u.1.keys[j]? = w.keys[j]?
  slen : u.1.seeds.length = w.keys.length ∧ w.seeds.length = w.keys.length
  srest : ∀ j, j ≠ g → u.1.seeds[j]? = w.seeds[j]?
  shown : ∃ l, u.2 = .seen (l.map outside) ∧ w.seeds[g]?.elim (l = []) fun ξ => Gives O (keygen ξ) l
  key : v.keys = w.keys[g]?.toList
  log : v.log = (w.log.filter (·.1 = g)).map Join.zero
  calm : w.fault = false ∧ v.fault = false
  kept : g ∉ w.exposed
  none : v.exposed = []
attribute [local irreducible] keygen sign
theorem step1_xof (v : World) (p : XQ) : step1 v (.xof p) = .ask p fun y => .ret (.y y, v) := rfl
theorem apart_step (g : Nat) (O : XQ → Problems.Y) (w : World) (u : World × Ans) (v : World) (c : Cmd) (f f') (h : Apart O g w u v)
    (hz : ∀ a w', g ∈ w'.exposed ∧ w'.fault = false → f (a, w') ≤ 0)
    (hf : ∀ a w' u' v', Apart O g w' u' v' → f (a, w') ≤ f' ((a, u'), v')) :
    pv O f (step exec w c) ≤ pv O f' ((absorb g u c).via step1 v) := by
  have own : pv O f' (((lift (step exec u.1 c)).map fun r => (r.1, r.2, u.2)).via step1 v) =
      pv O (fun r => f' ((r.1, r.2, u.2), v)) (step exec u.1 c) := by
    rw [pvia_map, lift_via _ (step1_xof v), Quant.Sd.pv_map, Quant.Sd.pv_map]
  have kg : ∀ ξ, exec .keygen [[], [], [], ξ] = keygen ξ := fun _ => rfl
  have nf : ∀ {l : Events} {b : Bool}, b = false → Calm l → (b || l.any (·.isFault)) = false := fun a b => by rw [a, b.1]; rfl
  cases c with
  | xof p => exact hf _ _ _ _ h
  | expose n =>
    simp only [absorb]
    split
    · next e => exact hz _ _ ⟨e ▸ List.mem_cons_self, h.calm.1⟩
    · next e =>
      rw [own]
      simp only [step, pv, List.getD_eq_getElem?_getD, h.rest n e, h.srest n e]
      exact hf _ _ _ _ { h with kept := fun a => (List.mem_cons.1 a).elim (fun b => e b.symm) h.kept }
  | again n =>
    simp only [absorb]
    split
    · next e =>
      subst e
      obtain ⟨l, e, hl⟩ := h.shown
      simp only [step, Prog.via, pv, e]
      split
      · next ξ k =>
        rw [k] at hl
        rw [kg, Quant.Sd.pv_map, pv_gives O hl]
        exact hf _ _ _ _ { h with calm := ⟨nf h.calm.1 ((keygen_fine ξ).gives hl).1, h.calm.2⟩ }
      · next k =>
        rw [k] at hl
        cases hl
        exact hf _ _ _ _ h
    · next e =>
      rw [own]
      simp only [step, h.srest n e]
      split
      · simp only [Quant.Sd.pv_map, kg]
        exact Quant.pv_rets (keygen_fine _) O _ _ fun l hl => hf _ _ _ _ { h with calm := ⟨nf h.calm.1 hl.1, h.calm.2⟩ }
      · exact hf _ _ _ _ h
  | make =>
    simp only [absorb]
    split
    · next e =>
      have e' : w.keys.length = g := h.len ▸ e
      have k : v.keys = [] := by rw [h.key, List.getElem?_eq_none (by omega)]; rfl
      have := h.slen
      simp only [Prog.via, step1, k, if_true, step, Prog.bind, pv, pv_bind, Quant.Sd.pv_map, kg]
      refine E_mono _ fun ξ => ?_
      obtain ⟨l, hl⟩ := (keygen_noCoin (Problems.bytesOf ξ)).gives O
      have cl := ((keygen_fine _).gives hl).1
      rw [pv_gives O hl, pv_gives O hl]
      refine hf _ _ _ _ ⟨?_, fun j hj => ?_, ?_, fun j hj => ?_, ⟨l, rfl, ?_⟩, ?_, h.log, ⟨nf h.calm.1 cl, nf h.calm.2 cl⟩, h.kept, h.none⟩
      · simp only [List.length_append, List.length_singleton, h.len]
      · rw [push_ne _ _ (e ▸ hj), push_ne _ _ (e' ▸ hj)]; exact h.rest j hj
      · simp only [List.length_append, List.length_singleton, h.slen.1, h.slen.2, and_self]
      · rw [push_ne _ _ (by omega), push_ne _ _ (by omega)]; exact h.srest j hj
      · rw [← e', ← h.slen.2, List.getElem?_concat_length]; exact hl
      · rw [← e', List.getElem?_concat_length]; rfl
    · next e =>
      have e' : g ≠ w.keys.length := fun a => e (h.len.trans a.symm)
      rw [own]
      simp only [step, pv, Quant.Sd.pv_map, kg]
      refine E_mono _ fun ξ => Quant.pv_rets (keygen_fine _) O _ _ fun l hl => hf _ _ _ _
        ⟨?_, fun j hj => push_both _ h.len (h.rest j hj), ?_, fun j hj => push_both _ (h.slen.1.trans h.slen.2.symm) (h.srest j hj),
          ?_, ?_, h.log, ⟨nf h.calm.1 hl.1, h.calm.2⟩, h.kept, h.none⟩
      · simp only [List.length_append, List.length_singleton, h.len]
      · simp only [List.length_append, List.length_singleton, h.slen.1, h.slen.2, and_self]
      · rw [push_ne _ _ (h.slen.2 ▸ e')]; exact h.shown
      · rw [push_ne _ _ e']; exact h.key
  | sign n q x msg rnd =>
    have sg : ∀ M sk r, exec (.sign q x) [[], M, sk, r] = sign x sk M r := fun _ _ _ => rfl
    simp only [absorb]
    split
    · next e =>
      subst e
      have k : v.keys[0]? = w.keys[n]? := by rw [h.key]; cases w.keys[n]? <;> rfl
      simp only [Prog.via, step1, step, k, sg]
      split
      · simp only [pv_bind, Quant.Sd.pv_map, pv]
        refine Quant.pv_rets (sign_calm ..) O _ _ fun l hl => hf _ _ _ _ { h with log := ?_, calm := ⟨nf h.calm.1 hl, nf h.calm.2 hl⟩ }
        simp only [List.filter_cons, decide_true, if_true, List.map_cons, h.log]; rfl
      · exact hf _ _ _ _ h
    · next e =>
      rw [own]
      simp only [step, h.rest n e, sg]
      split
      · simp only [Quant.Sd.pv_map]
        refine Quant.pv_rets (sign_calm ..) O _ _ fun l hl => hf _ _ _ _ { h with log := ?_, calm := ⟨nf h.calm.1 hl, h.calm.2⟩ }
        simp only [List.filter_cons, e, decide_false, Bool.false_eq_true, if_false, h.log]
      · exact hf _ _ _ _ h
theorem won_apart {O w u v} (s : Bool) (o : Forgery) (h : Apart O o.1 w u v) : won s (0, o.2) v = won s o w := by
  have k : v.keys.getD 0 ([], []) = w.keys.getD o.1 ([], []) := by
    rw [h.key, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]; cases w.keys[o.1]? <;> rfl
  simp only [won, k, h.calm.1, h.calm.2, h.log, List.any_map, List.any_filter, h.none, h.kept, List.not_mem_nil, false_or]
  refine congrArg _ (funext fun tr => congrArg _ (funext fun μ => ?_))
  congr 4
  funext e
  simp [Join.zero]
  rfl
theorem keys_le {F : Type} (A : Prog Cmd Ans F) {k : Nat} (hk : A.Budget Cmd.isMake k) (w : World) :
    Rets (fun r => r.2.fault = w.fault ∧ r.2.keys.length ≤ w.keys.length + k) (A.via (step exec) w) := by
  induction A generalizing k w with
  | ret x => exact ⟨rfl, Nat.le_add_right ..⟩
  | ask c f ih =>
    have := hk.1
    exact (step_rets w c).bind fun r hr => (ih r.1 (hk.2 r.1) r.2).mono fun z hz => ⟨hz.1.trans hr.1, by omega⟩
  | coin d f ih => exact fun b hb => ih b (hk b hb) w
theorem to_one (s : Bool) (A : Adv) {k : Nat} (hk : A.Budget Cmd.isMake k) : Processor.wins (step exec) {} (won s) A ≤
    lsum (List.range k) fun g => Processor.wins step1 {} (won s) ((A.via (absorb g) ({}, .seen [])).map (only g)) := by
  simp only [wins_eq]
  refine V_le_sum _ _ _ fun O => ?_
  rw [pv_bind]
  refine Rat.le_trans (Quant.pv_rets (keys_le A hk {}) O _
    (fun r => lsum (List.range k) fun g => if g = r.1.1 then pv O ind (won s r.1 r.2) else 0) fun r hr => ?_) ?_
  · by_cases c : r.1.1 < k
    · refine le_of_eq' (Eq.symm ((lsum_congr fun g _ => ?_).trans
        (lsum_ite_eq List.nodup_range (List.mem_range.2 c) fun _ => pv O ind (won s r.1 r.2))))
      by_cases e : g = r.1.1
      · rw [if_pos e, if_pos e.symm]
      · rw [if_neg e, if_neg fun a => e a.symm]
    · refine Rat.le_trans (le_of_eq' (won_none O s _ hr.1 (.inl (by have := hr.2; simp only [List.length_nil] at this; omega))))
        (lsum_nonneg fun g _ => ?_)
      split
      · exact pv_nonneg O ind_nonneg _
      · exact Rat.le_refl
  rw [pv_lsum]
  refine lsum_le fun g _ => ?_
  rw [pvia_map, Orc.map_bind', pv_bind]
  refine pv_via_le O (fun _ => 0) (Apart O g) (fun w => g ∈ w.exposed ∧ w.fault = false)
    (fun w c h => (step_rets w c).mono fun _ a => ⟨a.2.2.2 g h.1, a.1.trans h.2⟩)
    (fun w u v c f f' _ h hz hf => apart_step g O w u v c f f' h hz hf) (fun o w h => ?_) (fun o w u v h => ?_) A (budget_zero A)
    ⟨rfl, fun _ _ => rfl, ⟨rfl, rfl⟩, fun _ _ => rfl, ⟨[], rfl, rfl⟩, rfl, rfl, ⟨rfl, rfl⟩, nofun, rfl⟩
  · dsimp only
    split
    · next e => exact le_of_eq' (won_none O s o h.2 (.inr (e ▸ h.1)))
    · exact Rat.le_refl
  · dsimp only
    split
    · next e =>
      subst e
      rw [only, if_pos rfl, won_apart s o h]
    · exact pv_nonneg O ind_nonneg _
theorem fault_stays {F : Type} (A : Prog Cmd Ans F) (w : World) : Rets (fun r => r.2.fault = w.fault) (A.via step1 w) :=
  (Rets.via (I := fun v => v.fault = w.fault) (fun t q h => (step1_rets t q).mono fun _ a => a.1.trans h) (Cover.rets_true A) rfl).mono
    fun _ a => a.2
theorem split (s : Bool) (A : Adv) : Processor.wins step1 {} (won s) A ≤ Processor.wins step1 {} (wonMu s) A +
    V ((A.via step1 {}).bind fun r => Quant.runsOut (tested r)) + V ((A.via step1 {}).bind fun r => (twins r).bind (collF id)) := by
  simp only [wins_eq]
  refine V_le₃ fun O => ?_
  simp only [pv_bind O ind (A.via step1 {}), ← pv_add]
  exact Quant.pv_rets (fault_stays A {}) O _ _ fun r hr => won_split O s r.1 r.2 hr
/-- The queries of a game and of a last program whose length grows with the log. -/
theorem game_budget {G : Reg XQ Y} {F β : Type} {cq : Nat} (k : F × World → Orc β) (m : Nat)
    (hk : ∀ r, (k r).Budget (fun _ => 1) (r.2.log.length + m)) (A : QP G Cmd Ans F) {n : Nat}
    (hA : A.Budget (fun c => work c + c.isSign) cq n) (w : World) :
    ((A.via step1 (fun _ => []) w).bind fun r => .ofProg (k r)).Budget (fun _ => 1) cq (n + w.log.length + m) := by
  induction A generalizing n w with
  | ret x => exact (QP.Budget.ofProg (hk _)).mono (by dsimp only; omega)
  | ask c f ih =>
    have := hA.1
    rw [QP.via, QP.bind_assoc]
    exact (Quant.budget_bind_rets (step1_budget w c) (step1_rets w c) (m := n - (work c + c.isSign) + (w.log.length + c.isSign) + m)
      fun r hr => (ih r.1 (n := n - (work c + c.isSign)) (hA.2 r.1) r.2).mono (by omega)).mono (by dsimp only at this; omega)
  | coin d f ih => exact fun b hb => ih b (hA b hb) w
  | meas I f ih => exact fun o => ih o (hA o) w
  | qry u f ih => have := hA.1; exact ⟨by omega, (ih hA.2 w).mono (by omega)⟩
end MlDsa.Signer.Leaky.J
