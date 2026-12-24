import Ml87.Glaze.Groups.Proof.Pool.LayeredPool
-- A copy of `Ml87.Glaze.Joined.Proof.Pool.LayeredOp` for keys on small groups.
/-! # The operations of a step -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid.Lay
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix Glaze.Game.Hybrid.Lay
open Finset hiding image
variable {Γ : Setting} (ν : PMF (Option Trial)) (C : Finset (Party Γ.ρ)) (K : Keys Γ) (Qa : ℕ)

abbrev TopSt (Γ : Setting) := (Bytes → Option Out) × Up Γ × CoinSt Γ × BaseSt Γ
/-- What answers the caller. -/
def top : Host _ (Two (Mid.Ans (Γ := Γ)) fun _ : Bytes => Out) (TopSt Γ) :=
  under (flat ν C Qa false false false) (Common.keeps fun _ => Common.unif Out)
abbrev pairs (i l : Party Γ.ρ) : B32 := K (min i l) (max i l)
/-- What answers the calls of a step over the check. -/
def adapted (i : Party Γ.ρ) (marked : Party Γ.ρ → Bool) := under (bot ν C (some i)) (adapt true i (pairs K i) marked)
def paired (i : Party Γ.ρ) (v : Vault Γ) : Vault Γ := { v with pair := pairs K i }
def Both (k : Public) (J : List (Sid × Order Γ)) (rs : Party Γ.ρ → Rounds Γ) (s : Shared Γ × Table Γ) (w : TopSt Γ) : Prop :=
  Rel C K k J rs s w.1 w.2.1 w.2.2
def route (i : Party Γ.ρ) (marked : Party Γ.ρ → Bool) : (x : (Bytes ⊕ Ora Γ) ⊕ Ask Γ) → Top Γ (Two (Hashes Γ) Ask.Ans x)
  | .inl (.inl y) => hash y | .inl (.inr z) => mid (.ora z) | .inr a => mid (.ask i marked a)
variable {ν C K Qa} {k : Public} {J : List (Sid × Order Γ)} {rs : Party Γ.ρ → Rounds Γ} {s : Shared Γ × Table Γ} {w : TopSt Γ} {i : Party Γ.ρ}
  {marked : Party Γ.ρ → Bool} {o : Outline Γ}
theorem top_mid (x : Mid Γ) (w : TopSt Γ) : lawWith (top ν C Qa) (mid x) w =
    (lawWith (low C) (upper ν C Qa x w.2.1) w.2.2).map fun r => (r.1.1, w.1, r.1.2, r.2) := by
  refine (law_under (Sum.inl x) w.1 w.2).trans ?_
  simp only [Common.keeps, lawWith_map, lawWith_call, flat, under, PMF.map_comp]; rfl
theorem top_hash (x : Bytes) (w : TopSt Γ) : lawWith (top ν C Qa) (hash x) w =
    ((w.1 x).elim (Common.unif Out) .pure).map fun v => (v, put (V := fun _ => Out) w.1 x v, w.2) := by
  refine (law_under (Sum.inr x) w.1 w.2).trans ?_
  simp only [Common.keeps]
  rcases e : w.1 x with _ | v
  · simp only [lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  · simp only [lawWith_pure, PMF.pure_map, Option.elim_some, put_eq (V := fun _ => Out) e]
theorem sim_mid {Q σ α : Type} {R : Q → Type} {h : Host Q R σ} {p : Prog Q R α} {s : σ} {x : Mid Γ} {P}
    (c : Sim h (low C) p s (upper ν C Qa x w.2.1) w.2.2 fun a s b t => P a s b.1 (w.1, b.2, t)) : Sim h (top ν C Qa) p s (mid x) w P := by
  unfold Sim; rw [top_mid]; exact Cp.map_right c
theorem sim_oracles' (h : Both C K k J rs s w) (c) (y : Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) :
    Sim (bot ν C c) (top ν C Qa) (call (.inl y)) s (oracles y) w fun a s b w => a = b ∧ Both C K k J rs s w := by
  rcases y with x | z | z
  · have a := top_hash (ν := ν) (C := C) (Qa := Qa) x w
    rw [← h.tabs.hash] at a
    exact .of_laws (bot_ora ν C c (.inl x) s.1 s.2) a (Cp.maps _ fun v hv => ⟨rfl, h.hash hv⟩)
  · exact sim_mid (.map_right ((sim_ora z h.start).mono fun _ _ _ _ e => ⟨e.1, h.still e.2⟩))
  · exact sim_mid (.map_right ((sim_oracle z h.start).mono fun _ _ _ _ e => ⟨e.1, h.still e.2⟩))
/-- The rounds keep their steps and orders. -/
def Stay (C : Finset (Party Γ.ρ)) (K : Keys Γ) (k : Public) (J : List (Sid × Order Γ)) (rs : Party Γ.ρ → Rounds Γ) (i : Party Γ.ρ) (o : Outline Γ)
    (s : Rounds Γ × Shared Γ × Table Γ) (w : TopSt Γ) : Prop := outline s.1 = o ∧ Both C K k J (update rs i s.1) s.2 w
def FineCall (i : Party Γ.ρ) (o : Outline Γ) : (Bytes ⊕ Ora Γ) ⊕ Ask Γ → Prop | .inl _ => True | .inr x => Fine i o x
theorem sim_call (hi : i ∉ C) (x) (s w) (ok : FineCall i o x) (h : Stay C K k J rs i o s w) :
    Sim (adapted ν C K i marked) (top ν C Qa) (call x) s (route i marked x) w fun a s b w => a = b ∧ Stay C K k J rs i o s w := by
  obtain ⟨r, s⟩ := s; obtain ⟨rfl, h⟩ := h
  refine .under_left ?_
  rcases x with (y | z) | x
  · exact .map_left ((sim_oracles' h _ (.inl y)).mono fun _ _ _ _ e => ⟨e.1, rfl, e.2⟩)
  · exact .map_left ((sim_oracles' h _ (.inr (.inl z))).mono fun _ _ _ _ e => ⟨e.1, rfl, e.2⟩)
  · refine sim_mid ?_
    rw [upper, if_pos hi]
    have := sim_ask (ν := ν) h hi Qa (pairs K i) marked x (by rwa [update_self])
    simp only [update_self, update_idem] at this
    exact this
/-- The operations that change no step. -/
def FineOp (o : Outline Γ) : Op Γ → Prop
  | .join .. => False
  | .commit id .. | .link id _ | .check id _ => Rdy o id
  | .score id _ _ n _ | .prove id n .. => Within o id n
  | _ => True
def Masking : Op Γ → Prop | .respond .. => True | _ => False
theorem operating_eq (x : Op Γ) (hx : ¬ Masking x) (v) : operating k i marked x v = (operate k i x v).via (route i marked) := by
  cases x <;> first | rfl | exact absurd trivial hx
theorem operate_paired (x : Op Γ) (hx : ¬ Masking x) (v) :
    operate k i x (paired K i v) = (fun r => (r.1, paired K i r.2)) <$> operate k i x v := by
  cases x <;> simp only [operate, paired, map_bind, map_pure, Functor.map_map, apply_ite (Functor.map _)]
  case score => congr 1; funext E; split <;> simp only [map_pure, Functor.map_map]
  case respond => exact absurd trivial hx
theorem runs_operate (x : Op Γ) (ok : FineOp o x) (v) : Runs (FineCall i o) (·.2.key = v.key) (operate k i x v) := by
  cases x <;> simp only [operate]
  case join => exact ok.elim
  case hash | ora | tag => exact .seq (.call trivial) fun _ => rfl
  case link | check => exact .seq (.call ok) fun _ => rfl
  case prove => exact .seq (.call ok.1) fun _ => .seq (.call ⟨ok, rfl⟩) fun _ => rfl
  case «open» => rfl
  case commit =>
    refine .seq (.sample _) fun _ => .seq (.call trivial) fun _ => .seq (.call ok) fun _ => .seq (.each fun n => ?_) fun _ => rfl
    split
    · exact .seq (.sample _) fun _ => .seq (.call trivial) fun _ => trivial
    · trivial
  case score =>
    refine .seq (.call ok) fun _ => ?_
    split
    · exact .seq (.sample _) fun _ => rfl
    · rfl
  case respond => exact .seq (.seq (.each fun _ => .ite (fun _ => .call trivial) fun _ => trivial) fun _ => trivial) fun _ => rfl
theorem sim_operate (hi : i ∉ C) (x : Op Γ) (ok : FineOp o x) (v s w) (h : Stay C K k J rs i o s w) :
    Sim (adapted ν C K i marked) (top ν C Qa) (operate k i x (paired K i v)) s (operating k i marked x v) w
      fun a s b w => a = (b.1, paired K i b.2) ∧ b.2.key = v.key ∧ Stay C K k J rs i o s w := by
  by_cases hx : Masking x
  · cases x <;> try exact hx.elim
    rename_i id S n ct label c os ls
    simp only [operate, operating, masks, bind_map_left, Functor.map_map]
    rw [← bind_pure_comp]
    refine .seq (Sim.each_eq (Inv := Stay C K k J rs i o) (fun l s w h => .ite Iff.rfl (fun m => ?_) fun _ => .pure ⟨rfl, h⟩) h) ?_
    · refine .congr_right ?_ (sim_call hi (.inl (.inr (.mask (pairs K i l) label))) s w trivial h)
      refine (top_mid (.mask i l label) w).trans (Eq.trans ?_ (top_mid (.ora (.mask (pairs K i l) label)) w).symm)
      simp only [upper, lawWith_map, low_mask (ne_of_mem_erase m).symm _ h.2.tabs.key]
    · rintro a s _ w ⟨rfl, h⟩; exact .pure ⟨rfl, rfl, h⟩
  · rw [operating_eq x hx, operate_paired x hx]
    exact .map_left ((Sim.via_right (sim_call hi) (runs_operate x ok v) h).mono fun _ _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ e.2.1, e.2.2⟩)
theorem of_listed {κ p} (hp : p ∈ (listed κ).support) : p.1.d = 1 ∧ p.1.κ = κ := by
  obtain ⟨_, -, m⟩ := (PMF.mem_support_bind_iff ..).1 hp
  obtain ⟨_, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨_, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain rfl := (PMF.mem_support_pure_iff ..).1 m
  exact ⟨rfl, rfl⟩
theorem sim_operate_join (hi : i ∉ C) (id S B v) (h : Both C K k J rs s w) (caps : ∑ p ∈ insert (id, B) J.toFinset, p.2.size ≤ Qa ∧ B.blocks ≠ 0)
    (short : Short (Γ.Δ.shape B.row (Γ.Δ.rest v.key S i))) :
    Sim (adapted ν C K i marked) (top ν C Qa) (operate k i (.join id S B) (paired K i v)) (rs i, s) (operating k i marked (.join id S B) v) w
      fun a s b w => a = (b.1, paired K i b.2) ∧ b.2.key = v.key ∧ Both C K k ((id, B) :: J) (update rs i s.1) s.2 w ∧ (∀ id' ≠ id, s.1 id' = rs i id') ∧
        (b.1 = true → ∀ p ∈ s.1 id, p.order = B) := by
  rw [operating_eq (.join id S B) not_false, operate_paired (.join id S B) not_false]
  refine .map_left ?_
  simp only [operate, via_bind, ask, via_call]
  refine .seq (P := fun a s b w => a = b ∧ Both C K k ((id, B) :: J) (update rs i s.1) s.2 w ∧ (∀ id' ≠ id, s.1 id' = rs i id') ∧
    (a = true → ∃ r ∈ s.1 id, r.step = 0 ∧ r.order = B)) (.under_left (sim_mid ?_)) ?_
  · rw [upper, if_pos hi]; exact sim_join h hi marked id S B caps
  rintro ok ⟨r, s⟩ _ w ⟨rfl, h, off, new⟩
  rw [via_ite]
  refine .ite Iff.rfl (fun y => ?_) fun _ => .pure ⟨rfl, rfl, h, off, nofun⟩
  rw [via_bind, via_sample]
  refine .draw _ fun d hd => ?_
  rw [via_bind, via_call]
  refine .seq (P := fun a s b w => Both C K k ((id, B) :: J) (update rs i s.1) s.2 w ∧ (∀ id' ≠ id, s.1 id' = rs i id') ∧ ∀ p ∈ s.1 id, p.order = B)
    (.under_left (sim_mid ?_)) fun _ _ _ _ e => .pure ⟨rfl, rfl, e.1, e.2.1, fun _ => e.2.2⟩
  rw [upper, if_pos hi]
  obtain ⟨p, hp, st, rfl⟩ := new y
  have all (n) : (d n).1.d = 1 ∧ (d n).1.κ = _ := of_listed fun z => hd (by rw [each_apply]; exact prod_eq_zero (mem_univ n) z)
  have := sim_enter (ν := ν) h hi Qa (pairs K i) marked id (fun n => (padWith none (fun n => some (d n)) n).map fun e => ⟨e.1, 0, 0⟩) (by rw [update_self]; exact hp) st ?_ fun n x hx => ?_
  · simp only [update_self, update_idem] at this
    exact this.mono fun _ _ _ _ e => ⟨e.1, fun id' ne => (e.2.1 id' ne).trans (off id' ne), e.2.2⟩
  · rw [padWith]; split_ifs
    · exact (congrArg Short (all _).2).mpr short
    · exact short_zero
  · rw [padWith] at hx; split_ifs at hx with m <;> cases hx
    rw [padWith, dif_pos (by omega)]; exact ⟨(all _).1, (all _).2.trans (all _).2.symm⟩

end Glaze.Game.Joined.Hybrid.Lay
