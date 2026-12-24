import Refine.Graupel.Statement.Raw
import Refine.Graupel.Proof.Hash
import Common.Hops.Proof.Table
import Common.Hops.Proof.ExpandA.Exact
import Common.Ladder.Proof.Merge
/-! # Bytes and table are two readings of one table of pairs -/
noncomputable section
namespace Refine.Graupel.Raw
open Classical Function Common Common.Hop Common.Hop.Moment Rust _root_.Graupel
open Refine.Graupel.Hash

section
variable {Q C W β : Type} {R : Q → Type} {V : C → Type} {U : W → Type}
/-- Each call reads one cell, and the cell may be drawn at once in the other table. -/
theorem through (ρ : (c : C) → PMF (V c)) (ω : (w : W) → PMF (U w)) (Φ : Tab V → Tab U) (h : (q : Q) → Prog C V (R q))
    (h' : (q : Q) → Prog W U (R q))
    (early : ∀ T c, T c = none → ∀ p : Prog W U β, lazy ω p (Φ T) = (ρ c).bind fun y => lazy ω p (Φ (update T c (some y))))
    (one : ∀ q, ∃ (c : C) (f : V c → R q), h q = .ask c (fun y => .ret (f y)) ∧
      ∀ T y (k : R q → Prog W U β), T c = some y → lazy ω ((h' q).bind k) (Φ T) = lazy ω (k (f y)) (Φ T))
    (p : Prog Q R β) : ∀ T, lazy ω (p.via h') (Φ T) = lazy ρ (p.via h) T := by
  induction p with
  | ret a => exact fun _ => rfl
  | draw d k ih => exact fun T => congrArg d.bind (funext fun b => ih b T)
  | ask q k ih =>
    intro T
    obtain ⟨c, f, e, known⟩ := one q
    rw [Prog.via, Prog.via, e]
    show _ = lazy ρ (.ask c fun y => (k (f y)).via h) T
    cases t : T c with
    | some y => rw [known T y _ t, ih, lazy, t]
    | none =>
      rw [early T c t, lazy, t]
      exact congrArg _ (funext fun y => (known _ y _ (update_self ..)).trans (ih _ _))
theorem each_known {α : Type} (ω : (w : W) → PMF (U w)) (T : Tab U) : ∀ (n : ℕ) (f : Fin n → Prog W U α) (v : Fin n → α),
    (∀ i (k : α → Prog W U β), lazy ω ((f i).bind k) T = lazy ω (k (v i)) T) →
    ∀ k : (Fin n → α) → Prog W U β, lazy ω ((each n f).bind k) T = lazy ω (k v) T
  | 0, _, v, _, k => by rw [Subsingleton.elim v Fin.elim0]; rfl
  | n + 1, f, v, h, k => by
    show lazy ω ((f 0 >>= fun a => each n (fun i => f i.succ) >>= fun w => pure (Fin.cons a w)) >>= k) T = _
    simp only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
    refine (h 0 _).trans ((each_known ω T n _ (fun i => v i.succ) (fun i => h i.succ) _).trans ?_)
    exact congrArg (fun x => lazy ω (k x) T) (Fin.cons_self_tail v)
end

/-! ## Distinct inputs read distinct points -/
abbrev Spot := (z : Oracle) × Fin (width z)
theorem narrow {z : Oracle} (k : Fin (width z)) (h : ∀ id, z ≠ .streams id) :
    (∀ a ∈ Hash.fields z, a.length < 2 ^ 61) ∧ k.val < (oracleLabels z).length ∧
      spot z k = .inl (ascii ((oracleLabels z).getD k ""), parts (Hash.fields z)) := by
  have e : width z = if ∀ a ∈ Hash.fields z, a.length < 2 ^ 61 then (oracleLabels z).length else 0 := by
    cases z <;> first | rfl | exact (h _ rfl).elim
  have := k.2.trans_eq e
  split at this
  · refine ⟨‹_›, this, ?_⟩
    cases z <;> first | rfl | exact (h _ rfl).elim
  · omega
theorem wide {z : Oracle} (w : width z ≠ 0) (h : ∀ id, z ≠ .streams id) : width z = (oracleLabels z).length := by
  have e : width z = if ∀ a ∈ Hash.fields z, a.length < 2 ^ 61 then (oracleLabels z).length else 0 := by
    cases z <;> first | rfl | exact (h _ rfl).elim
  rw [e, if_pos (narrow ⟨0, Nat.pos_of_ne_zero w⟩ h).1]
theorem spot_inj : Injective fun y : Spot => spot y.1 y.2 := by
  rintro ⟨z, k⟩ ⟨z', k'⟩ e
  dsimp only at e
  by_cases s : ∃ id, z = .streams id <;> by_cases s' : ∃ id, z' = .streams id
  · obtain ⟨id, rfl⟩ := s; obtain ⟨id', rfl⟩ := s'
    obtain ⟨a, b⟩ := List.append_inj' (Sum.inr.inj e) rfl
    obtain rfl := ofFn_inj (List.append_cancel_left a)
    have h : k.val < 8 * 8 * 48 := k.2
    have h' : k'.val < 8 * 8 * 48 := k'.2
    simp only [List.cons.injEq, Fin.ext_iff, Fin.ofNat, and_true] at b
    exact congrArg _ (Fin.ext (by omega))
  · obtain ⟨id, rfl⟩ := s
    rw [(narrow k' fun i c => s' ⟨i, c⟩).2.2] at e; cases e
  · obtain ⟨id, rfl⟩ := s'
    rw [(narrow k fun i c => s ⟨i, c⟩).2.2] at e; cases e
  · obtain ⟨a, b, c⟩ := narrow k fun i c => s ⟨i, c⟩
    obtain ⟨a', b', c'⟩ := narrow k' fun i c => s' ⟨i, c⟩
    rw [c, c'] at e
    obtain ⟨e1, e2⟩ := Prod.mk.inj (Sum.inl.inj e)
    rw [List.getD_eq_getElem _ _ b, List.getD_eq_getElem _ _ b'] at e1
    have same : z.ctorIdx = z'.ctorIdx := by_contra fun n =>
      separatesOracles.2.1 z z' n _ (List.getElem_mem b) _ (List.getElem_mem b') e1
    have some : Hash.fields z ≠ [] := by cases z <;> first | exact (Nat.not_lt_zero _ b).elim | exact List.cons_ne_nil _ _
    obtain rfl := separatesOracles.2.2 z z' same some (fun x hx => (List.mem_append.1 hx).elim (a x) (a' x)) e2
    refine congrArg _ (Fin.ext ((List.Nodup.getElem_inj_iff (separatesOracles.1 z) (hi := by simpa) (hj := by simpa)).1 ?_))
    simpa using e1
theorem home (y : Spot) (h : ∃ y' : Spot, spot y'.1 y'.2 = spot y.1 y.2) : h.choose = y := spot_inj h.choose_spec

/-! ## The table of pairs -/
variable (σ : Reading) (L : ℕ) {β : Type}
abbrev Pairs := Two (fun z : Oracle => z.Ans × Blocks L z) fun _ : Point => Block L
/-- The calls on a table of pairs, where g gives the answer of an oracle. -/
def paired (g : (z : Oracle) → z.Ans × Blocks L z → z.Ans) : (c : Calls) → Prog Calls (Pairs L) (Replies L c)
  | .inl z => .ask (.inl z) fun y => .ret (g z y)
  | .inr x => if h : ∃ y : Spot, spot y.1 y.2 = x then .ask (.inl h.choose.1) fun y => .ret (y.2 h.choose.2)
    else .ask (.inr x) .ret
def both (z : Oracle) : PMF (z.Ans × Blocks L z) := (Oracle.dist z).bind fun a => (unif (Blocks L z)).map (a, ·)
variable {L}
/-- The table of answers and bytes. -/
def spreadOut (T : Tab (Pairs L)) : Tab (Replies L)
  | .inl z => (T (.inl z)).map (·.1)
  | .inr x => if h : ∃ y : Spot, spot y.1 y.2 = x then (T (.inl h.choose.1)).map (·.2 h.choose.2) else T (.inr x)
theorem spreadOut_spot (T : Tab (Pairs L)) (z : Oracle) (k : Fin (width z)) :
    spreadOut T (.inr (spot z k)) = (T (.inl z)).map (·.2 k) := by
  have h : ∃ y : Spot, spot y.1 y.2 = spot z k := ⟨⟨z, k⟩, rfl⟩
  rw [spreadOut, dif_pos h]
  have := home ⟨z, k⟩ h
  generalize h.choose = y at this
  subst this; rfl
theorem bytes_side (p : Prog Calls (Replies L) β) :
    lazy (laws Oracle.dist fun _ => unif _) (p.via (reading σ L)) (fun _ => none) =
      lazy (laws (both L) fun _ => unif _) (p.via (paired L fun z y => read σ z y.1 y.2)) fun _ => none := by
  have none' : spreadOut (L := L) (fun _ => none) = fun _ => none := funext fun c => by
    cases c; exacts [rfl, by rw [spreadOut]; split <;> rfl]
  rw [← none']
  refine through _ _ spreadOut _ _ (fun T c t p => ?_) (fun q => ?_) p _
  · rcases c with z | x
    · rw [Ladder.lazy_early _ p _ (.inl z) (by rw [spreadOut, t]; rfl)]
      refine Eq.trans ?_ (PMF.bind_bind ..).symm
      refine congrArg _ (funext fun a => Eq.trans ?_ (PMF.bind_map ..).symm)
      refine (fill_all (V := Replies L) (e := fun k : Fin (width z) => (.inr (spot z k) : Calls))
        (fun k k' e => by simpa using spot_inj (a₁ := ⟨z, k⟩) (a₂ := ⟨z, k'⟩) (Sum.inr.inj e)) (fun _ => rfl)
        (fun k => by rw [Moment.upd_ne (by simp), spreadOut_spot, t]; rfl) _ (fun B k => ?_) (fun B c n => ?_) p).symm
      · rw [spreadOut_spot, Moment.upd_self]; rfl
      · rcases c with y | x
        · by_cases d : y = z
          · subst d; rw [Moment.upd_self, spreadOut, Moment.upd_self]; rfl
          · rw [Moment.upd_ne (by simpa using d), spreadOut, spreadOut, Moment.upd_ne (by simpa using d)]
        · rw [Moment.upd_ne (by simp), spreadOut, spreadOut]
          split
          · rename_i h
            rw [Moment.upd_ne]
            intro d
            have s := h.choose_spec
            generalize h.choose = y at s d
            obtain ⟨y, k⟩ := y
            cases d
            exact n k (congrArg _ s)
          · rw [Moment.upd_ne (by simp)]
    · by_cases h : ∃ y : Spot, spot y.1 y.2 = x
      · refine Eq.trans ?_ (congrArg _ (funext fun v => congrArg _ (funext fun c => ?_))) (b := (laws (both L) (fun _ => unif _) (.inr x : Calls)).bind
          fun _ => lazy _ p (spreadOut T))
        · exact (PMF.bind_const ..).symm
        · rcases c with y | x'
          · rw [spreadOut, spreadOut, Moment.upd_ne (by simp)]
          · rw [spreadOut, spreadOut]
            split
            · rw [Moment.upd_ne (by simp)]
            · rw [Moment.upd_ne (by rintro ⟨⟩; contradiction)]
      · rw [Ladder.lazy_early _ p _ (.inr x) (by rw [spreadOut, dif_neg h, t])]
        refine congrArg _ (funext fun v => congrArg _ (funext fun c => ?_))
        rcases c with y | x'
        · rw [Moment.upd_ne (by simp), spreadOut, spreadOut, Moment.upd_ne (by simp)]
        · by_cases d : x' = x
          · subst d; rw [Moment.upd_self, spreadOut, dif_neg h, Moment.upd_self]
          · rw [Moment.upd_ne (by simpa using d), spreadOut, spreadOut]
            split
            · rw [Moment.upd_ne (by simp)]
            · rw [Moment.upd_ne (by simpa using d)]
  · rcases q with z | x
    · refine ⟨.inl z, _, rfl, fun T y k t => ?_⟩
      show lazy _ (Prog.ask (Sum.inl z) fun a => (each _ _ >>= fun B => pure (read σ z a B)) >>= k) _ = _
      rw [lazy, show spreadOut T (.inl z) = some y.1 by rw [spreadOut, t]; rfl]
      simp only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
      refine each_known _ _ _ _ y.2 (fun i k => ?_) _
      show lazy _ (Prog.ask (R := Replies L) (Sum.inr (spot z i)) k) _ = _
      rw [lazy, spreadOut_spot, t]; rfl
    · by_cases h : ∃ y : Spot, spot y.1 y.2 = x
      · refine ⟨.inl h.choose.1, _, dif_pos h, fun T y k t => ?_⟩
        show lazy _ (Prog.ask (Sum.inr x) k) _ = _
        rw [lazy, spreadOut, dif_pos h, t]; rfl
      · refine ⟨.inr x, id, dif_neg h, fun T y k t => ?_⟩
        show lazy _ (Prog.ask (Sum.inr x) k) _ = _
        rw [lazy, spreadOut, dif_neg h, t]; rfl

/-- The law of the answer that is read, and of this answer with its blocks. -/
def law (z : Oracle) : PMF z.Ans := (both L z).map fun y => read σ z y.1 y.2
def joint (z : Oracle) : PMF (z.Ans × Blocks L z) := (law σ (L := L) z).bind fun v => (held σ L (.inl ⟨z, v⟩)).map (v, ·)
theorem joint_eq (z : Oracle) : (both L z).map (fun y => (read σ z y.1 y.2, y.2)) = joint σ z := by
  conv_lhs => rw [← Ladder.map_bind_given (both L z) fun y => read σ z y.1 y.2, PMF.map_bind]
  refine Threshold.Witness.bind_congr_support _ _ _ fun v hv => ?_
  show _ = (PMF.map _ (given (both L z) _)).map _
  rw [PMF.map_comp]
  exact Threshold.Witness.bind_congr_support _ _ _ fun y hy => congrArg (fun v => PMF.pure (v, y.2)) (Ladder.given_spec _ _ hv hy)
theorem turn (p : Prog Calls (Replies L) β) :
    lazy (laws (both L) fun _ => unif _) (p.via (paired L fun z y => read σ z y.1 y.2)) (fun _ => none) =
      lazy (laws (joint σ) fun _ => unif _) (p.via (paired L fun _ y => y.1)) fun _ => none := by
  let m : (c : Calls) → Pairs L c → Pairs L c | .inl z => fun y => (read σ z y.1 y.2, y.2) | .inr _ => id
  rw [← Moment.tables.1 _ _ _ _ _ (laws (joint σ) fun _ => unif _) (laws (both L) fun _ => unif _) id m _ injective_id
    (by rintro (z | x); exacts [joint_eq σ z, PMF.map_id _]), via_via]
  refine congrArg (fun h => lazy _ (p.via h) _) (funext fun c => ?_)
  rcases c with z | x
  · rfl
  · simp only [paired]; split <;> rfl
/-- The table of answers, with the private tables. -/
def keptApart (T : Tab (Pairs L)) : Tab (Two Oracle.Ans (Held L))
  | .inl z => (T (.inl z)).map (·.1)
  | .inr (.inl y) => (T (.inl y.1)).bind fun x => if x.1 = y.2 then some x.2 else none
  | .inr (.inr x) => T (.inr x)
theorem table_side (p : Prog Calls (Replies L) β) :
    lazy (laws (law σ (L := L)) (held σ L)) (p.via (plain L)) (fun _ => none) =
      lazy (laws (joint σ) fun _ => unif _) (p.via (paired L fun _ y => y.1)) fun _ => none := by
  have none' : keptApart (L := L) (fun _ => none) = fun _ => none := funext fun c => by rcases c with _ | _ | _ <;> rfl
  rw [← none']
  refine through _ _ keptApart _ _ (fun T c t p => ?_) (fun q => ?_) p _
  · rcases c with z | x
    · rw [Ladder.lazy_early _ p _ (.inl z) (by rw [keptApart, t]; rfl)]
      refine Eq.trans ?_ (PMF.bind_bind ..).symm
      refine congrArg _ (funext fun v => Eq.trans ?_ (PMF.bind_map ..).symm)
      rw [Ladder.lazy_early _ p _ (.inr (.inl ⟨z, v⟩)) (by rw [Moment.upd_ne (by simp), keptApart, t]; rfl)]
      refine congrArg _ (funext fun B => congrArg _ (funext fun c => ?_))
      rcases c with y | ⟨y, u⟩ | x
      · rw [Moment.upd_ne (by simp)]
        by_cases d : y = z
        · subst d; rw [Moment.upd_self, keptApart, Moment.upd_self]; rfl
        · rw [Moment.upd_ne (by simpa using d), keptApart, keptApart, Moment.upd_ne (by simpa using d)]
      · by_cases d : y = z
        · subst d
          by_cases d' : u = v
          · subst d'; rw [Moment.upd_self, keptApart, Moment.upd_self]; exact (if_pos rfl).symm
          · rw [Moment.upd_ne (by simpa using d'), Moment.upd_ne (by simp), keptApart, keptApart, Moment.upd_self, t]
            exact (if_neg (Ne.symm d')).symm
        · rw [Moment.upd_ne (by simp [d]), Moment.upd_ne (by simp), keptApart, keptApart, Moment.upd_ne (by simpa using d)]
      · rw [Moment.upd_ne (by simp), Moment.upd_ne (by simp), keptApart, keptApart, Moment.upd_ne (by simp)]
    · rw [Ladder.lazy_early _ p _ (.inr (.inr x)) t]
      refine congrArg _ (funext fun v => congrArg _ (funext fun c => ?_))
      rcases c with y | y | y
      · rw [Moment.upd_ne (by simp), keptApart, keptApart, Moment.upd_ne (by simp)]
      · rw [Moment.upd_ne (by simp), keptApart, keptApart, Moment.upd_ne (by simp)]
      · by_cases d : y = x
        · subst d; rw [Moment.upd_self, keptApart, Moment.upd_self]
        · rw [Moment.upd_ne (by simpa using d), keptApart, keptApart, Moment.upd_ne (by simpa using d)]
  · rcases q with z | x
    · refine ⟨.inl z, _, rfl, fun T y k t => ?_⟩
      show lazy _ (Prog.ask (R := Two Oracle.Ans (Held L)) (Sum.inl z) k) _ = _
      rw [lazy, keptApart, t]; rfl
    · by_cases h : ∃ y : Spot, spot y.1 y.2 = x
      · refine ⟨.inl h.choose.1, _, dif_pos h, fun T y k t => ?_⟩
        rw [plain, dif_pos h]
        show lazy _ (Prog.ask (Sum.inl h.choose.1) fun v => .ask (.inr (.inl ⟨_, v⟩)) fun B => k (B h.choose.2)) _ = _
        rw [lazy, show keptApart T (.inl h.choose.1) = some y.1 by rw [keptApart, t]; rfl]
        dsimp only
        rw [lazy, show keptApart T (.inr (.inl ⟨_, y.1⟩)) = some y.2 by rw [keptApart, t]; exact if_pos rfl]
      · refine ⟨.inr x, id, dif_neg h, fun T y k t => ?_⟩
        rw [plain, dif_neg h]
        show lazy _ (Prog.ask (R := Two Oracle.Ans (Held L)) (Sum.inr (Sum.inr x)) k) _ = _
        rw [lazy, keptApart, t]; rfl
theorem exact (p : Prog Calls (Replies L) β) : lazy (laws Oracle.dist fun _ => unif _) (p.via (reading σ L)) (fun _ => none) =
    lazy (laws (law σ (L := L)) (held σ L)) (p.via (plain L)) fun _ => none :=
  (bytes_side σ p).trans ((turn σ p).trans (table_side σ p).symm)
theorem plain_calls (o : Oracle ⊕ Kept → Bool) (w : ℕ) (one : ∀ z x, (o (.inl z)).toNat ≤ w ∧ (o (.inr x)).toNat ≤ w ∧
    (o (.inl z)).toNat + (o (.inr x)).toNat ≤ w) {p : Prog Calls (Replies L) β} :
    ∀ n m, Asks p n → w * n ≤ m → Law.Calls o (p.via (plain L)) m := by
  induction p with
  | ret a => exact fun _ _ _ _ => trivial
  | draw d k ih => exact fun n m h le b hb => ih b n m (h b hb) le
  | ask c k ih =>
    intro n m h le
    obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by have : 1 ≤ n := h.1; omega⟩
    rw [Nat.mul_succ] at le
    rcases c with z | x
    · have := (one z (.inr (.inr []))).1
      exact ⟨by omega, fun r => ih r n _ (h.2 r) (by omega)⟩
    · rw [Prog.via, plain]
      split
      · rename_i e
        have := (one e.choose.1 (.inr x)).1
        refine ⟨by omega, fun v => ?_⟩
        have := (one e.choose.1 (.inl ⟨_, v⟩)).2.2
        exact ⟨by omega, fun r => ih _ n _ (h.2 _) (by omega)⟩
      · have := (one (.H []) (.inr x)).2.1
        exact ⟨by omega, fun r => ih r n _ (h.2 r) (by omega)⟩
end Refine.Graupel.Raw
