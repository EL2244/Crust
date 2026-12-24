import Ml87.Glaze.Centred.Game.Proof.Pool.LayeredPool
-- A copy of `Glaze.Centred.Game.Proof.Pool.LayeredOp` at the constants of ML-DSA-87.
/-! # The operations of a step -/
noncomputable section
namespace Glaze.Game.Hybrid.Lay
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} (C : Finset (Party Γ.ρ)) (K : Keys Γ) (Qa Qr : ℕ)

abbrev TopSt (Γ : Setting) := (Bytes → Option Out) × Up Γ × CoinSt Γ × BaseSt Γ
/-- What answers the caller. -/
def top : Host _ (Two (Mid.Ans (Γ := Γ)) fun _ : Bytes => Out) (TopSt Γ) :=
  under (flat C Qa Qr false false false) (keeps fun _ => Common.unif Out)
abbrev pairs (i l : Party Γ.ρ) : B32 := K (min i l) (max i l)
/-- What answers the calls of a step over the check. -/
def adapted (i : Party Γ.ρ) (sent : Party Γ.ρ → Option Four) := under (bot C (some i)) (adapt i (pairs K i) sent)
def paired (i : Party Γ.ρ) (v : Vault Γ) : Vault Γ := { v with pair := pairs K i }
def Both (k : Public) (J : List (B32 × Order Γ)) (rs : Party Γ.ρ → Rounds Γ) (s : Ideal Γ × Table Γ) (w : TopSt Γ) : Prop :=
  Rel C K k J rs s w.1 w.2.1 w.2.2
def route (i : Party Γ.ρ) (sent : Party Γ.ρ → Option Four) : (x : (Bytes ⊕ Ora Γ) ⊕ Ask Γ) → Top Γ (Two (Hashes Γ) Ask.Ans x)
  | .inl (.inl y) => hash y | .inl (.inr z) => mid (.ora z) | .inr a => mid (.ask i sent a)
variable {C K Qa Qr} {k : Public} {J : List (B32 × Order Γ)} {rs : Party Γ.ρ → Rounds Γ} {s : Ideal Γ × Table Γ} {w : TopSt Γ} {i : Party Γ.ρ}
  {sent : Party Γ.ρ → Option Four}
theorem top_mid (x : Mid Γ) (w : TopSt Γ) : lawWith (top C Qa Qr) (mid x) w =
    (lawWith (low C) (upper C Qa Qr x w.2.1) w.2.2).map fun r => (r.1.1, w.1, r.1.2, r.2) := by
  refine (law_under (Sum.inl x) w.1 w.2).trans ?_
  simp only [keeps, lawWith_map, lawWith_call, flat, under, PMF.map_comp]; rfl
theorem top_hash (x : Bytes) (w : TopSt Γ) : lawWith (top C Qa Qr) (hash x) w =
    ((w.1 x).elim (Common.unif Out) .pure).map fun v => (v, put (V := fun _ => Out) w.1 x v, w.2) := by
  refine (law_under (Sum.inr x) w.1 w.2).trans ?_
  simp only [keeps]
  rcases e : w.1 x with _ | v
  · simp only [lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  · simp only [lawWith_pure, PMF.pure_map, Option.elim_some, put_eq (V := fun _ => Out) e]
theorem Sim.mid {Q σ α : Type} {R : Q → Type} {h : Host Q R σ} {p : Prog Q R α} {s : σ} {x : Mid Γ} {P}
    (c : Sim h (low C) p s (upper C Qa Qr x w.2.1) w.2.2 fun a s b t => P a s b.1 (w.1, b.2, t)) : Sim h (top C Qa Qr) p s (mid x) w P := by
  unfold Sim; rw [top_mid]; exact Cp.map_right c
theorem sim_oracles' (h : Both C K k J rs s w) (c) (y : Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) :
    Sim (bot C c) (top C Qa Qr) (call (.inl y)) s (oracles y) w fun a s b w => a = b ∧ Both C K k J rs s w := by
  rcases y with x | z | z
  · have a := top_hash (C := C) (Qa := Qa) (Qr := Qr) x w
    rw [← h.tabs.hash] at a
    exact .of_laws (bot_ora C c (.inl x) s.1 s.2) a (Cp.maps _ fun v hv => ⟨rfl, h.hash hv⟩)
  · exact .mid (.map_right ((sim_ora z h.start).mono fun _ _ _ _ e => ⟨e.1, h.still e.2⟩))
  · exact .mid (.map_right ((sim_oracle z h.start).mono fun _ _ _ _ e => ⟨e.1, h.still e.2⟩))
/-- The rounds stay. -/
def Stay (C : Finset (Party Γ.ρ)) (K : Keys Γ) (k : Public) (J : List (B32 × Order Γ)) (rs : Party Γ.ρ → Rounds Γ) (i : Party Γ.ρ)
    (s : Rounds Γ × Ideal Γ × Table Γ) (w : TopSt Γ) : Prop := s.1 = rs i ∧ Both C K k J rs s.2 w
def FineCall (r : Rounds Γ) : (Bytes ⊕ Ora Γ) ⊕ Ask Γ → Prop | .inl _ => True | .inr x => Fine r x
theorem sim_call (hi : i ∉ C) (x) (s w) (ok : FineCall (rs i) x) (h : Stay C K k J rs i s w) :
    Sim (adapted C K i sent) (top C Qa Qr) (call x) s (route i sent x) w fun a s b w => a = b ∧ Stay C K k J rs i s w := by
  obtain ⟨r, s⟩ := s; obtain ⟨rfl, h⟩ := h
  refine .under_left ?_
  rcases x with (y | z) | x
  · exact .map_left ((sim_oracles' h _ (.inl y)).mono fun _ _ _ _ e => ⟨e.1, rfl, e.2⟩)
  · exact .map_left ((sim_oracles' h _ (.inr (.inl z))).mono fun _ _ _ _ e => ⟨e.1, rfl, e.2⟩)
  · refine .mid ?_
    rw [upper, if_pos hi]
    exact (sim_ask h hi Qa Qr _ sent x ok).mono fun _ _ _ _ e => e.1 ▸ ⟨rfl, rfl, e.2⟩
/-- The operations that change no round. -/
def FineOp (r : Rounds Γ) : Op Γ → Prop
  | .join .. => False
  | .commit id .. | .score id .. | .prove id .. | .check id _ => Rdy r id
  | _ => True
def Op.masks : Op Γ → Prop | .respond .. => True | _ => False
theorem operating_eq (x : Op Γ) (hx : ¬ Op.masks x) (v) : operating k i sent x v = (operate k i x v).via (route i sent) := by
  cases x <;> first | rfl | exact absurd trivial hx
theorem operate_paired (x : Op Γ) (hx : ¬ Op.masks x) (v) :
    operate k i x (paired K i v) = (fun r => (r.1, paired K i r.2)) <$> operate k i x v := by
  cases x <;> simp only [operate, paired, map_bind, map_pure, Functor.map_map, apply_ite (Functor.map _)]
  case score => congr 1; funext E; split <;> simp only [map_pure, Functor.map_map]
  case respond => exact absurd trivial hx
theorem runs_operate {r : Rounds Γ} (x : Op Γ) (ok : FineOp r x) (v) : Runs (FineCall r) (fun _ => True) (operate k i x v) := by
  cases x <;> simp only [operate]
  case join => exact ok.elim
  case hash | ora | tag => exact .map (.call trivial)
  case prove | check => exact .map (.call ok)
  case «open» => trivial
  case commit =>
    refine .seq (.sample _) fun _ => .seq (.call trivial) fun _ => .seq (.each fun n => .seq (.call ok) fun _ => ?_) fun _ => trivial
    split
    · exact .seq (.sample _) fun _ => .seq (.call trivial) fun _ => trivial
    · trivial
  case score =>
    refine .seq (.call ok) fun _ => ?_
    split
    · exact .map (.sample _)
    · trivial
  case respond => exact .seq (.seq (.each fun _ => .ite (fun _ => .call trivial) fun _ => trivial) fun _ => trivial) fun _ => trivial
theorem sim_operate (hi : i ∉ C) (x : Op Γ) (ok : FineOp (rs i) x) (v s w) (h : Stay C K k J rs i s w) :
    Sim (adapted C K i sent) (top C Qa Qr) (operate k i x (paired K i v)) s (operating k i sent x v) w
      fun a s b w => a = (b.1, paired K i b.2) ∧ Stay C K k J rs i s w := by
  by_cases hx : Op.masks x
  · cases x <;> try exact hx.elim
    rename_i id S n ct c os
    simp only [operate, operating, masks, bind_assoc, map_bind]
    refine .seq (Sim.each_eq (Inv := Stay C K k J rs i) (fun l s w h => .ite Iff.rfl (fun m => ?_) fun _ => .pure ⟨rfl, h⟩) h) ?_
    · refine .congr_right ?_ (sim_call hi (.inl (.inr (.mask (pairs K i l) ct n))) s w trivial h)
      refine (top_mid (.mask i l ct n) w).trans (Eq.trans ?_ (top_mid (.ora (.mask (pairs K i l) ct n)) w).symm)
      simp only [upper, lawWith_map, low_mask (ne_of_mem_erase m).symm _ _ h.2.tabs.key]
    · rintro a s _ w ⟨rfl, h⟩; exact .pure ⟨rfl, h⟩
  · rw [operating_eq x hx, operate_paired x hx]
    exact .map_left ((Sim.via_right (sim_call hi) (runs_operate x ok v) h).mono fun _ _ _ _ e => ⟨e.1 ▸ rfl, e.2.2⟩)
theorem sim_operate_join (hi : i ∉ C) (id S B v) (h : Both C K k J rs s w)
    (caps : ∑ p ∈ insert (id, B) J.toFinset, p.2.size ≤ Qa ∧ J.length < Qr) :
    Sim (adapted C K i sent) (top C Qa Qr) (operate k i (.join id S B) (paired K i v)) (rs i, s) (operating k i sent (.join id S B) v) w
      fun a s b w => a = (b.1, paired K i b.2) ∧ Both C K k ((id, B) :: J) (update rs i s.1) s.2 w ∧ ∀ id' ≠ id, s.1 id' = rs i id' := by
  rw [operating_eq (.join id S B) not_false, operate_paired (.join id S B) not_false]
  refine .map_left ?_
  simp only [operate, via_bind, ask, via_call]
  refine .seq (P := fun a s b w => a = b ∧ Both C K k ((id, B) :: J) (update rs i s.1) s.2 w ∧ (∀ id' ≠ id, s.1 id' = rs i id') ∧
    (a = true → ∃ r ∈ s.1 id, r.step = 0)) (.under_left (.mid ?_)) ?_
  · rw [upper, if_pos hi]; exact sim_join h hi sent id S B caps
  rintro ok ⟨r, s⟩ _ w ⟨rfl, h, off, new⟩
  rw [via_ite]
  refine .ite Iff.rfl (fun y => ?_) fun _ => .pure ⟨rfl, h, off⟩
  rw [via_bind, via_sample]
  refine .draw _ fun d _ => ?_
  rw [via_ite]
  refine .ite Iff.rfl (fun _ => ?_) fun _ => .pure ⟨rfl, h, off⟩
  rw [via_bind, via_call]
  refine .seq (P := fun a s b w => Both C K k ((id, B) :: J) (update rs i s.1) s.2 w ∧ ∀ id' ≠ id, s.1 id' = rs i id') (.under_left (.mid ?_))
    fun _ _ _ _ e => .pure ⟨rfl, e⟩
  rw [upper, if_pos hi]
  have := fun e => sim_enter h hi Qa Qr (pairs K i) sent id e (by rw [update_self]; exact new y)
  simp only [update_self, update_idem] at this
  exact (this _).mono fun _ _ _ _ e => ⟨e.1, fun id' ne => (e.2 id' ne).trans (off id' ne)⟩

end Glaze.Game.Hybrid.Lay
