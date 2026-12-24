import Common.Channels.Proof.Layer
/-! # Commitments and pads become ideal, instance by instance -/
noncomputable section
namespace Common.Channels
open Classical Finset Function Common.Threshold Suite
open scoped ENNReal
variable {τ : Types} [LinearOrder τ.Id] {ρ : Rounds τ.Id} {Γ : Suite ρ} (bad : τ.Id → Prop) (Z : Prog (Core Γ) Core.Ans Prop)

theorem win_layered (late : Bool) (s : Lay Γ) (u : Ix Γ → Part Γ) :
    win (layered bad late) Z (s, u) = win (par part') (Prod.fst <$> Z.serve (layer bad late) s) u := by
  rw [win, win, mean_lawWith_map, mean_lawWith_serve]; rfl
theorem stepPads : StepPads bad Z := by
  rw [StepPads, win_layered, win_layered]
  have := par_switch part' (start (Γ := Γ) bad true false) (start bad false false) (fun _ => 0) 0 0 (fun _ _ _ => .inr rfl)
    (fun i A s n _ _ => ?_) (Prod.fst <$> Z.serve (layer bad true) .init) le_rfl (spent_zero _)
  · simpa using this
  rw [add_zero]
  cases i with
  | padV v =>
    let tr : (x : Op Γ) → Prog (Pads.Call τ.Id ρ.V) (fun _ => ρ.V) x.Ans := fun | .padV x => call x | x => pure x.idle
    simp only [start, if_true, Bool.false_eq_true, if_false]
    rw [win_alone part' _ tr (Pads.real (honest bad v.1.2)) (.realV _) fun x a => by cases x <;> simp [tr, part', lawWith_call, lawWith, PMF.pure_map],
      win_alone part' _ tr (Pads.ideal (honest bad v.1.2)) (.idealV _) fun x a => by cases x <;> simp [tr, part', lawWith_call, lawWith, PMF.pure_map],
      win, win, ← Pads.real_eager _ _ ind, Pads.starts, Pads.ideal_eager _ _ ind (by simp)]
  | padD v =>
    let tr : (x : Op Γ) → Prog (Pads.Call τ.Id ρ.D) (fun _ => ρ.D) x.Ans := fun | .padD x => call x | x => pure x.idle
    simp only [start, if_true, Bool.false_eq_true, if_false]
    rw [win_alone part' _ tr (Pads.real (honest bad v.1.2)) (.realD _) fun x a => by cases x <;> simp [tr, part', lawWith_call, lawWith, PMF.pure_map],
      win_alone part' _ tr (Pads.ideal (honest bad v.1.2)) (.idealD _) fun x a => by cases x <;> simp [tr, part', lawWith_call, lawWith, PMF.pure_map],
      win, win, ← Pads.real_eager _ _ ind, Pads.starts, Pads.ideal_eager _ _ ind (by simp)]
  | _ => rfl

/-- A call of an instance of the commitment counts 1. -/
def comCost : Ix Γ × Op Γ → ℕ | (.com .., _) => 1 | _ => 0
section Spent
variable {Q β γ : Type} {R : Q → Type} {c : Q → ℕ}
theorem spent_map {p : Prog Q R β} {n : ℕ} (f : β → γ) (hp : p.Spent c n) : (f <$> p).Spent c n :=
  spent_bind (n := 0) hp fun _ => trivial
theorem spent_mapM {f : β → Prog Q R γ} {m : ℕ} (hf : ∀ b, (f b).Spent c m) : ∀ l : List β, (l.mapM f).Spent c (m * l.length)
  | [] => trivial
  | b :: l => by
    rw [List.mapM_cons, List.length_cons, Nat.mul_succ, add_comm]
    exact spent_bind (hf b) fun _ => spent_bind (n := 0) (spent_mapM hf l) fun _ => trivial
theorem spent_via {Q' : Type} {R' : Q' → Type} {c' : Q' → ℕ} {h : (x : Q) → Prog Q' R' (R x)} (hh : ∀ x, (h x).Spent c' (c x))
    {p : Prog Q R β} {n : ℕ} (hp : p.Spent c n) : (p.via h).Spent c' n := by
  induction p generalizing n with
  | ret a => trivial
  | draw p k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact spent_mono (spent_bind (hh x) fun r => ih r (hp.2 r)) (by have := hp.1; omega)
theorem spent_serve {Q' σ : Type} {R' : Q' → Type} {c' : Q' → ℕ} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x s, (h x s).Spent c' (c x)) {p : Prog Q R β} {n : ℕ} (hp : p.Spent c n) (s : σ) : (p.serve h s).Spent c' n := by
  induction p generalizing n s with
  | ret a => trivial
  | draw p k ih => exact fun b => ih b (hp b) s
  | ask x k ih => exact spent_mono (spent_bind (hh x s) fun r => ih r.1 (hp.2 r.1) r.2) (by have := hp.1; omega)
end Spent
/-- A call of `G` counts 1. -/
def hashCost : Γ.Prim → ℕ | .G .. => 1 | _ => 0
theorem spent_streams {β : Type} (l : List τ.Id) (f : τ.Id → Γ.Stream → β) (x : τ.Id → Γ.Input) :
    (l.mapM fun j => f j <$> stream j (x j)).Spent hashCost 0 := by
  have := spent_mapM (c := hashCost) (m := 0) (f := fun j => f j <$> stream j (x j)) (fun j => ⟨le_rfl, fun _ => trivial⟩) l
  rwa [zero_mul] at this
theorem basis_size {i : τ.Id} {l : Γ.Local} {a r y} (h : l.basis i a r = some y) : #(a.2 ∪ ρ.watchers a.1) ≤ ρ.N := by
  rw [Local.basis] at h
  split_ifs at h with c
  all_goals exact not_lt.1 c
theorem spent_hear (i : τ.Id) (l : Γ.Local) (e : Γ.Proof) : (hear i l e).Spent hashCost ρ.N := by
  cases e with
  | none => trivial
  | commitments a L tags =>
    rw [hear]
    split
    · split_ifs
      · trivial
      · exact spent_mono (spent_bind (n := 0) (spent_map _ (spent_streams ..)) fun _ => trivial) (Nat.zero_le _)
    · trivial
  | passed a tags past =>
    rw [hear]
    split_ifs
    exacts [trivial, spent_mono (spent_map _ (spent_map _ (spent_streams ..))) (Nat.zero_le _)]
  | openings a r tags =>
    rw [hear]
    split
    · rename_i h L' e
      split_ifs
      · trivial
      · refine spent_mono (spent_bind (spent_map _ (spent_streams ..)) fun _ => spent_bind (n := 0)
          (spent_mapM (m := 1) (f := fun j => opened a j (L' j) (r j)) (fun j => ⟨le_rfl, fun _ => trivial⟩) _) fun _ => trivial) ?_
        have := (card_le_card subset_union_left).trans (basis_size e)
        simpa using this
    · trivial
theorem spent_prims (k : Named Γ) (i : τ.Id) (y : Γ.Prim) : (prims bad k i y).Spent comCost (hashCost y) := by
  cases y with
  | stream j x => rw [prims]; split_ifs; exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
  | G c j r => exact ⟨le_rfl, fun _ => trivial⟩
  | key => trivial
theorem spent_op (i : Ix Γ) (x : Op Γ) : (op i x).Spent comCost (comCost (i, x)) := ⟨le_rfl, fun _ => trivial⟩
theorem spent_layer (x : Core Γ) (s : Lay Γ) : (layer bad false x s).Spent comCost (cost x) := by
  have z {β : Type} {p : Γ.Code β} (i) (h : p.Spent hashCost 0) := spent_via (spent_prims bad s.named i) h
  cases x with
  | hear i e => rw [layer]; split_ifs; exacts [trivial, spent_map _ (spent_via (spent_prims bad _ _) (spent_hear ..))]
  | emit i n x =>
    rw [layer]
    split_ifs
    · trivial
    cases x with
    | send a y =>
      rw [Lay.emit]
      split_ifs
      · exact spent_mono (spent_bind (z i (spent_map _ (spent_streams ..))) fun _ => spent_bind (spent_op ..) fun _ =>
          spent_bind (n := 0) (spent_op ..) fun _ => trivial) (Nat.zero_le _)
      · trivial
    | commit a δ =>
      rw [Lay.emit]
      split_ifs with c
      · exact spent_bind (n := 1) (z i (spent_map _ (spent_streams ..))) fun _ => spent_bind (n := 1) (spent_op ..) fun _ =>
          spent_bind (m := 0) (n := 1) (spent_map _ (spent_op ..)) fun _ => spent_bind (n := 0) (spent_map _ (spent_op ..)) fun _ =>
          spent_bind (n := 0) (z i (spent_streams ..)) fun _ => trivial
      · trivial
    | release a =>
      rw [Lay.emit]
      split
      · exact spent_bind (n := 1) (spent_op ..) fun _ => spent_bind (n := 0) (spent_map _ (spent_op ..)) fun _ =>
          spent_bind (n := 0) (z i (spent_streams ..)) fun _ => trivial
      · trivial
    | passes a =>
      simp only [Lay.emit]
      split_ifs
      exacts [spent_mono (spent_map _ (z i (spent_streams ..))) (Nat.zero_le _), trivial]
    | follow => trivial
  | prim c y =>
    simp only [layer]
    split_ifs
    · cases y; exacts [trivial, ⟨le_rfl, fun _ => trivial⟩, trivial]
    · trivial
theorem stepCommit : StepCommit bad Z := fun t hZ => by
  rw [win_layered, win_layered]
  have := par_switch part' (start (Γ := Γ) bad true true) (start bad true false) comCost (2 * t / Fintype.card Γ.Rnd) t
    (fun i x h => .inl (by cases i <;> first | rfl | exact absurd rfl h)) (fun i A s n hn hA => ?_)
    (Prod.fst <$> Z.serve (layer bad false) .init) le_rfl (spent_map _ (spent_serve (spent_layer bad) hZ _))
  · refine this.trans_eq ?_
    rw [sq, mul_div_assoc, mul_div_assoc, mul_left_comm, mul_div_assoc]
  cases i with
  | com c j =>
    let tr : (x : Op Γ) → Prog (Commit.Call Γ.Rnd Γ.W) (fun _ => Γ.Com × Γ.Rnd) x.Ans := fun | .com x => call x | x => pure x.idle
    have he (b) (x a) : part' x (.com b a) = (lawWith (Commit.host b) (tr x) a).map fun r => (r.1, .com b r.2) := by
      cases x <;> simp [tr, part', lawWith_call, lawWith, PMF.pure_map]
    simp only [start]
    rw [win_alone part' _ tr _ _ (he true), win_alone part' _ tr _ _ (he false)]
    refine Commit.win_le _ (spent_mono (spent_alone part' _ tr (fun x => ?_) hA s) hn)
    cases x <;> first | trivial | exact ⟨le_rfl, fun _ => trivial⟩
  | _ => exact le_self_add
end Common.Channels
