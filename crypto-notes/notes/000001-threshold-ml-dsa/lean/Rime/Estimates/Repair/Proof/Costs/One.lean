import Rime.Estimates.Repair.Proof.Costs.OneDue
import Rime.Estimates.Repair.Proof.Costs.OneUnder
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Costs
open Rime.Estimates.Costs
variable [Caps]
open Classical Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {cost : T.Req → ℕ} {wd : ℕ} {α β : Type}
abbrev innerUp (C' : PieceSet G) (ld : Party G) (T : Signer G) := (Still.Keygen.upper C' ld T 0).inner (Moves.Spot.Ans (G := G))
theorem host_eq (x : Call T) (s : Moves.Over G × Still.Keygen.Up T) :
    (Keygen.upper C' ld T 0).host x s = (fun r => (r.1.1, r.1.2, r.2)) <$> ((Moves.moves 7 T).host x s.1).serve (innerUp C' ld T) s.2 := rfl
theorem leaves_right {P : α → Prop} {p : Prog (Keygen.Op T ⊕ Empty) (Two Keygen.Op.Reply Nothing) α} (h : Leaves P p) :
    Leaves P (right (V₀ := Moves.Spot.Ans (G := G)) p) := by
  induction p with
  | ret a => exact h
  | draw q f ih => exact fun b => ih b (h b)
  | ask y f ih =>
    rcases y with x | e
    · exact fun r => ih r (h r)
    · exact e.elim
theorem leaves_alone {P : α → Prop} {p : Still.Keygen.Mid T α} (h : Leaves P p) : Leaves P (Still.Keygen.alone p) := by
  induction p with
  | ret a => exact h
  | draw q f ih => exact fun b => ih b (h b)
  | ask y f ih => exact fun r => ih r (h r)
theorem leaves_inner {P : Still.Keygen.Up T → Prop} (y : Still.Call T) (u : Still.Keygen.Up T)
    (h : Leaves (fun z => P z.2) (Still.Keygen.serve C' ld 0 y u)) : Leaves (fun z => P z.2) (innerUp C' ld T (.inl y) u) :=
  leaves_right (leaves_alone h)
theorem leaves_served {Inv : Still.Keygen.Up T → Prop} (step : ∀ y u, Inv u → Leaves (fun z => Inv z.2) (Still.Keygen.serve C' ld 0 y u))
    (p : Moves.Mid T α) (u : Still.Keygen.Up T) (hu : Inv u) : Leaves (fun r => Inv r.2) (p.serve (innerUp C' ld T) u) := by
  induction p generalizing u with
  | ret a => exact hu
  | draw q f ih => exact fun b => ih b u hu
  | ask y f ih =>
    refine leaves_bind ?_ fun r hr => ih r.1 r.2 hr
    rcases y with y | z
    · exact leaves_inner y u (step y u hu)
    · exact fun _ => hu
theorem below_pure (y : Still.Call T) (f : y.Reply → β) {u : Still.Keygen.Up T} {v} (e : Still.Keygen.serve C' ld 0 y u = pure v) :
    (f <$> Moves.below y).serve (innerUp C' ld T) u = pure (f v.1, v.2) := by
  change (right (V₀ := Moves.Spot.Ans (G := G)) (Still.Keygen.alone (Still.Keygen.serve C' ld 0 y u))).bind _ = _
  rw [e]; rfl
theorem serve_below {P : Still.Keygen.Up T → Prop} (y : Still.Call T) (f : y.Reply → β) {u : Still.Keygen.Up T}
    (h : Leaves (fun z => P z.2) (Still.Keygen.serve C' ld 0 y u)) :
    Leaves (fun r => P r.2) ((f <$> Moves.below y).serve (innerUp C' ld T) u) := by
  change Leaves _ ((innerUp C' ld T (.inl y) u).bind _)
  exact leaves_bind (leaves_inner y u h) fun r hr => hr
variable {s : Moves.Over G × Still.Keygen.Up T}
theorem host_live (x : Call T) (hl : ¬ s.1.lost = true) : (Moves.moves 7 T).host x s.1 = Moves.act 7 x s.1 := if_neg hl
theorem act_start (lv : ℕ) (i : Party G) (o : Moves.Over G) :
    Moves.act lv (.start i) o = (·, o) <$> Moves.below (T := T) (.start i) := rfl
theorem act_step (lv m : ℕ) (r : Reply G) (o : Moves.Over G) :
    Moves.act lv (.step m r) o = (·, o) <$> Moves.below (T := T) (.step m r) := rfl
theorem name_served (lv : ℕ) (p : Description G) (o : Moves.Over G) (u : Still.Keygen.Up T) :
    ∃ v, (Moves.act lv (.name p) o).serve (innerUp C' ld T) u = pure v := by
  dsimp only [Moves.act]; split
  · exact ⟨_, below_pure (.name p) _ rfl⟩
  · exact ⟨_, rfl⟩
theorem free_of {x : Call T} {v} (e : ((Moves.moves 7 T).host x s.1).serve (innerUp C' ld T) s.2 = pure v) :
    ∃ y, (Keygen.upper C' ld T 0).host x s = pure y := ⟨(v.1.1, v.1.2, v.2), by rw [host_eq, e]; rfl⟩
theorem free_lost (x : Call T) (o : ¬ x.isOra) (hl : s.1.lost = true) : ∃ y, (Keygen.upper C' ld T 0).host x s = pure y := by
  have e : (Moves.moves 7 T).host x s.1 = (·, s.1) <$> Moves.refused x := if_pos hl
  cases x
  case ora => exact absurd rfl o
  all_goals exact free_of (v := ((_, s.1), s.2)) (by rw [e]; rfl)
theorem start_due (i : Party G) (u : Still.Keygen.Up T) :
    (∃ v, Still.Keygen.serve C' ld 0 (.start i) u = pure (v, u)) ∨ 1 ≤ due u.insts := by
  by_cases c : u.insts.length < G.W.qRun
  · exact .inr (by unfold due; omega)
  · refine .inl ⟨none, ?_⟩
    rw [Still.Keygen.serve]; split
    · exact if_neg fun a => c a.2.1
    · rfl
theorem step_due (m : ℕ) (r : Reply G) (u : Still.Keygen.Up T) :
    (∃ v, Still.Keygen.serve C' ld 0 (.step m r) u = pure (v, u)) ∨ 1 ≤ due u.insts := by
  by_cases c : ∃ i a, u.insts[m]? = some (i, some a)
  · obtain ⟨i, a, e⟩ := c
    exact .inr ((Nat.le_add_left ..).trans (due_set (o := none) e (by cases a <;> simp [stage])))
  · refine .inl ⟨none, ?_⟩
    rw [Still.Keygen.serve]; split
    · rename_i e; exact absurd ⟨_, _, e⟩ c
    · rfl
theorem keeps (hR : G.W.qG ≤ 1) (n : ℕ) (y : Still.Call T) (u : Still.Keygen.Up T) (h : Lone u ∧ due u.insts ≤ n) :
    Leaves (fun z => Lone z.2 ∧ due z.2.insts ≤ n) (Still.Keygen.serve C' ld 0 y u) := by
  by_cases a : ∃ i, y = .start i
  · obtain ⟨i, rfl⟩ := a
    rcases serve_start (C' := C') (ld := ld) hR i h.1 with ⟨v, e⟩ | e
    · rw [e]; exact h
    · exact lone_weaken e fun z w => ⟨w.1, by have := w.2; have := h.2; omega⟩
  by_cases b : ∃ m r, y = .step m r
  · obtain ⟨m, r, rfl⟩ := b
    rcases serve_step (C' := C') (ld := ld) m r h.1 with ⟨v, e⟩ | e
    · rw [e]; exact h
    · exact lone_weaken e fun z w => ⟨w.1, by have := w.2; have := h.2; omega⟩
  exact lone_weaken (lone_serve hR y (fun i e => a ⟨i, e⟩) (fun m r e => b ⟨m, r, e⟩) h.1) fun z w => ⟨w.1, by rw [w.2]; exact h.2⟩
theorem host_keeps (hR : G.W.qG ≤ 1) (x : Call T) (h : Lone s.2) :
    Leaves (fun y : x.Reply × Moves.Over G × Still.Keygen.Up T => Lone y.2.2 ∧ due y.2.2.insts ≤ due s.2.insts) ((Keygen.upper C' ld T 0).host x s) := by
  rw [host_eq]
  exact leaves_fmap (leaves_served (Inv := fun u => Lone u ∧ due u.insts ≤ due s.2.insts) (keeps hR _) _ _ ⟨h, le_rfl⟩)
def extra (G : Setting) (wd : ℕ) {T : Signer G} (x : Call T) : ℕ :=
  (Call.isLoad x).toNat * loadPrice G wd + (Call.isWork x).toNat * workPrice G wd + (Call.isTake x).toNat * takePrice G wd
theorem paid (hR : G.W.qG ≤ 1) (x : Call T) (o : ¬ x.isOra) (h : Lone s.2) :
    price wd C' ld 0 cost x s ≤ due s.2.insts * keyed G + extra G wd x ∧
    Leaves (fun y : x.Reply × Moves.Over G × Still.Keygen.Up T => Lone y.2.2 ∧
      due y.2.2.insts * keyed G + price wd C' ld 0 cost x s ≤ due s.2.insts * keyed G + extra G wd x) ((Keygen.upper C' ld T 0).host x s) := by
  generalize e : price wd C' ld 0 cost x s = k
  have cheap (v : k ≤ extra G wd x) : k ≤ due s.2.insts * keyed G + extra G wd x ∧
      Leaves (fun y : x.Reply × Moves.Over G × Still.Keygen.Up T => Lone y.2.2 ∧
        due y.2.2.insts * keyed G + k ≤ due s.2.insts * keyed G + extra G wd x) ((Keygen.upper C' ld T 0).host x s) :=
    ⟨v.trans (Nat.le_add_left ..), lone_weaken (host_keeps hR x h) fun y w => ⟨w.1, Nat.add_le_add (Nat.mul_le_mul_right _ w.2) v⟩⟩
  have dear (v : k = keyed G) (d : 1 ≤ due s.2.insts) (l : Leaves (fun y : x.Reply × Moves.Over G × Still.Keygen.Up T =>
      Lone y.2.2 ∧ due y.2.2.insts + 1 ≤ due s.2.insts) ((Keygen.upper C' ld T 0).host x s)) : k ≤ due s.2.insts * keyed G + extra G wd x ∧
      Leaves (fun y : x.Reply × Moves.Over G × Still.Keygen.Up T => Lone y.2.2 ∧
        due y.2.2.insts * keyed G + k ≤ due s.2.insts * keyed G + extra G wd x) ((Keygen.upper C' ld T 0).host x s) :=
    ⟨(v.le.trans (Nat.le_mul_of_pos_left _ d)).trans (Nat.le_add_right ..), lone_weaken l fun y w => ⟨w.1, by
      have := Nat.mul_le_mul_right (keyed G) w.2; rw [Nat.add_mul] at this; omega⟩⟩
  by_cases f : ∃ y, (Keygen.upper C' ld T 0).host x s = pure y
  · exact cheap ((e.symm.trans (if_pos f)).le.trans (Nat.zero_le _))
  have hl : ¬ s.1.lost = true := fun hl => f (free_lost x o hl)
  replace e := (if_neg f).symm.trans e
  cases x
  case ora => exact absurd rfl o
  case name p =>
    obtain ⟨v, w⟩ := name_served (C' := C') (ld := ld) 7 p s.1 s.2
    exact absurd (free_of (by rw [host_live _ hl]; exact w)) f
  case start i =>
    have a := (host_live (T := T) (.start i) hl).trans (act_start 7 i s.1)
    have no : ¬ ∃ v, Still.Keygen.serve C' ld 0 (.start i) s.2 = pure (v, s.2) :=
      fun ⟨v, w⟩ => f (free_of (by rw [a]; exact below_pure _ _ w))
    refine dear e.symm ((start_due i s.2).resolve_left no) ?_
    rw [host_eq, a]
    exact leaves_fmap (serve_below (P := fun u => Lone u ∧ due u.insts + 1 ≤ due s.2.insts) _ _ ((serve_start hR i h).resolve_left no))
  case step m r =>
    have a := (host_live (T := T) (.step m r) hl).trans (act_step 7 m r s.1)
    have no : ¬ ∃ v, Still.Keygen.serve C' ld 0 (.step m r) s.2 = pure (v, s.2) :=
      fun ⟨v, w⟩ => f (free_of (by rw [a]; exact below_pure _ _ w))
    refine dear e.symm ((step_due m r s.2).resolve_left no) ?_
    rw [host_eq, a]
    exact leaves_fmap (serve_below (P := fun u => Lone u ∧ due u.insts + 1 ≤ due s.2.insts) _ _ ((serve_step m r h).resolve_left no))
  case request n l y =>
    dsimp only at e
    rw [if_neg fun ⟨a, z, _, u⟩ => by cases h.1 _ (List.mem_of_getElem? u)] at e
    exact cheap (e.symm.le.trans (Nat.zero_le _))
  all_goals exact cheap (by rw [← e]; simp [extra, Call.isLoad, Call.isWork, Call.isTake])
theorem spends_left {Q : Type} {R : Q → Type} {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) :
    Law.Spends (fun _ => false) p 0 fun a _ => P a := by
  induction p with
  | ret a => exact h
  | draw q f ih => exact fun b _ => ih b (h b)
  | ask x f ih => exact ⟨le_rfl, fun r => ih r (h r)⟩
theorem billed_one (hR : G.W.qG ≤ 1) {p : Prog (Call T) Call.Reply (Forgery G)} {s : Moves.Over G × Still.Keygen.Up T} {b c d n : ℕ}
    (h : Lone s.2) (hb : Law.Calls Call.isLoad p b) (hc : Law.Calls Call.isWork p c) (hd : Law.Calls Call.isTake p d)
    (l : due s.2.insts * keyed G + b * loadPrice G wd + c * workPrice G wd + d * takePrice G wd ≤ n) :
    Billed (Keygen.upper C' ld T 0) Call.isOra (price wd C' ld 0 cost) p s n := by
  induction p generalizing s b c d n with
  | ret f => trivial
  | draw q k ih => exact fun a e => ih a h (hb a e) (hc a e) (hd a e) l
  | ask x k ih =>
    show if x.isOra then ∀ y, Billed (Keygen.upper C' ld T 0) Call.isOra (price wd C' ld 0 cost) (k y) s n else
      price wd C' ld 0 cost x s ≤ n ∧ Law.Spends (fun _ => false) ((Keygen.upper C' ld T 0).host x s) 0 fun y _ =>
        Billed (Keygen.upper C' ld T 0) Call.isOra (price wd C' ld 0 cost) (k y.1) y.2 (n - price wd C' ld 0 cost x s)
    have b₁ := hb.1; have c₁ := hc.1; have d₁ := hd.1; have b₂ := hb.2; have c₂ := hc.2; have d₂ := hd.2
    have e : extra G wd x = (Call.isLoad x).toNat * loadPrice G wd + (Call.isWork x).toNat * workPrice G wd +
      (Call.isTake x).toNat * takePrice G wd := rfl
    generalize (Call.isLoad x).toNat = u at b₁ b₂ e
    generalize (Call.isWork x).toNat = v at c₁ c₂ e
    generalize (Call.isTake x).toNat = w at d₁ d₂ e
    have s₁ := Nat.sub_mul b u (loadPrice G wd); have s₂ := Nat.sub_mul c v (workPrice G wd); have s₃ := Nat.sub_mul d w (takePrice G wd)
    have t₁ := Nat.mul_le_mul_right (loadPrice G wd) b₁; have t₂ := Nat.mul_le_mul_right (workPrice G wd) c₁
    have t₃ := Nat.mul_le_mul_right (takePrice G wd) d₁
    split_ifs with o
    · exact fun y => ih y h (b₂ y) (c₂ y) (d₂ y) (by omega)
    have a := paid (C' := C') (ld := ld) (cost := cost) (wd := wd) hR x o h
    exact ⟨by have := a.1; omega, (spends_left a.2).imp fun y _ z =>
      ih y.1 z.1 (b₂ y.1) (c₂ y.1) (d₂ y.1) (by have := z.2; have := a.1; omega)⟩
theorem one : One := fun G T _ C' ld cost b c d A hR hb hc hd i => by
  have first : Leaves (fun y : _ × Moves.Over G × Still.Keygen.Up T => y.2.2.insts = [] ∧ y.2.2.signers = [])
      ((Keygen.upper C' ld T 0).first i) := by
    refine leaves_bind (P := fun y : _ × Still.Keygen.Up T => y.2.insts = [] ∧ y.2.signers = [])
      (leaves_right (leaves_alone ?_)) fun _ e => ?_
    · refine leaves_bind (leaves_true _) fun _ _ => ?_
      exact And.intro rfl rfl
    · exact e
  exact (spends_left first).imp fun y _ e =>
    billed_one (s := y.2) hR ⟨by simp [e.2], by simp [e.1]⟩ (hb y.1) (hc y.1) (hd y.1) (by simp [e.1, due, single])
theorem oneThrough {π : Bound.Route} (hp : Weighed π) : OneThrough π := ⟨one, under' hp⟩
theorem oneClaims : OneClaims := oneThrough tested_weighed
end Rime.Estimates.Repair.Costs
