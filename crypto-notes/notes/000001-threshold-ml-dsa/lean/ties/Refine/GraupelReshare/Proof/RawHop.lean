import Refine.GraupelReshare.Statement.Raw
import Refine.GraupelReshare.Proof.Hash
import Refine.Graupel.Proof.RawHop
/-! # Bytes and table are two readings of one table of pairs, with the oracle of the weights -/
noncomputable section
namespace Refine.GraupelReshare.Raw
open Classical Function Common Common.Hop Common.Hop.Moment Rust _root_.Graupel Refine.Graupel
open Graupel.Reshare (Oracles)
open Refine.Graupel.Raw (Point Block through each_known narrow)
open Refine.Graupel.Hash (oracleLabels parts)

/-! ## Distinct inputs read distinct points -/
abbrev Spot := (z : Oracles) × Fin (width z)
theorem own_label (z : Oracle) : ∀ s ∈ oracleLabels z, ascii s ≠ ascii "graupel/reshare-weights" := by
  cases z <;> simp only [oracleLabels] <;> decide
theorem apart (z : Oracle) (k : Fin (Graupel.Raw.width z)) (x j) : spot (.inl z) k ≠ spot (.inr x) j := fun e => by
  by_cases s : ∃ id, z = .streams id
  · obtain ⟨id, rfl⟩ := s; cases e
  · obtain ⟨-, b, c⟩ := narrow k fun i c => s ⟨i, c⟩
    rw [spot, spot, c, List.getD_eq_getElem _ _ b] at e
    exact own_label z _ (List.getElem_mem b) (congrArg Prod.fst (Sum.inl.inj e))
theorem first_of {x} (k : Fin (width (.inr x))) : Hash.First x.2 ∧ k.val = 0 := by
  have := k.2
  simp only [width] at this
  split at this
  exacts [⟨‹_›, by omega⟩, by omega]
theorem spot_inj : Injective fun y : Spot => spot y.1 y.2 := by
  rintro ⟨z | ⟨rid, x⟩, k⟩ ⟨z' | ⟨rid', x'⟩, k'⟩ e
  · have := Graupel.Raw.spot_inj (a₁ := ⟨z, k⟩) (a₂ := ⟨z', k'⟩) e
    cases this; rfl
  · exact (apart z k _ _ e).elim
  · exact (apart z' k' _ _ e.symm).elim
  · have short (r : Digest) (y : ByParty Digest) : ∀ a ∈ [List.ofFn r, row (entries y)], a.length < 2 ^ 61 := by
      simp only [List.forall_mem_cons, List.length_ofFn]
      exact ⟨by decide, (Graupel.Hash.row_entries_le _).trans_lt (by decide), by simp⟩
    have same := Graupel.Hash.flat_inj (short rid x) (short rid' x') (congrArg Prod.snd (Sum.inl.inj e))
    simp only [List.cons.injEq, and_true] at same
    obtain rfl := Graupel.Hash.ofFn_inj same.1
    obtain rfl := Hash.first_inj (first_of k).1 (first_of k').1 (row_inj (by decide) same.2)
    exact congrArg _ (Fin.ext ((first_of k).2.trans (first_of k').2.symm))
theorem home (y : Spot) (h : ∃ y' : Spot, spot y'.1 y'.2 = spot y.1 y.2) : h.choose = y := spot_inj h.choose_spec

/-! ## The table of pairs -/
variable (σ : Reading) (L : ℕ) {β : Type}
abbrev Pairs := Two (fun z : Oracles => z.Ans × Blocks L z) fun _ : Point => Block L
/-- The calls on a table of pairs, where g gives the answer of an oracle. -/
def paired (g : (z : Oracles) → z.Ans × Blocks L z → z.Ans) : (c : Calls) → Prog Calls (Pairs L) (Replies L c)
  | .inl z => .ask (.inl z) fun y => .ret (g z y)
  | .inr x => if h : ∃ y : Spot, spot y.1 y.2 = x then .ask (.inl h.choose.1) fun y => .ret (y.2 h.choose.2)
    else .ask (.inr x) .ret
def both (z : Oracles) : PMF (z.Ans × Blocks L z) := (Oracles.dist z).bind fun a => (unif (Blocks L z)).map (a, ·)
variable {L}
/-- The table of answers and bytes. -/
def spreadOut (T : Tab (Pairs L)) : Tab (Replies L)
  | .inl z => (T (.inl z)).map (·.1)
  | .inr x => if h : ∃ y : Spot, spot y.1 y.2 = x then (T (.inl h.choose.1)).map (·.2 h.choose.2) else T (.inr x)
theorem spreadOut_spot (T : Tab (Pairs L)) (z : Oracles) (k : Fin (width z)) :
    spreadOut T (.inr (spot z k)) = (T (.inl z)).map (·.2 k) := by
  have h : ∃ y : Spot, spot y.1 y.2 = spot z k := ⟨⟨z, k⟩, rfl⟩
  rw [spreadOut, dif_pos h]
  have := home ⟨z, k⟩ h
  generalize h.choose = y at this
  subst this; rfl
theorem bytes_side (p : Prog Calls (Replies L) β) :
    lazy (laws Oracles.dist fun _ => unif _) (p.via (reading σ L)) (fun _ => none) =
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
def law (z : Oracles) : PMF z.Ans := (both L z).map fun y => read σ z y.1 y.2
def joint (z : Oracles) : PMF (z.Ans × Blocks L z) := (law σ (L := L) z).bind fun v => (held σ L (.inl ⟨z, v⟩)).map (v, ·)
theorem joint_eq (z : Oracles) : (both L z).map (fun y => (read σ z y.1 y.2, y.2)) = joint σ z := by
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
def keptApart (T : Tab (Pairs L)) : Tab (Two Oracles.Ans (Held L))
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
      show lazy _ (Prog.ask (R := Two Oracles.Ans (Held L)) (Sum.inl z) k) _ = _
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
        show lazy _ (Prog.ask (R := Two Oracles.Ans (Held L)) (Sum.inr (Sum.inr x)) k) _ = _
        rw [lazy, keptApart, t]; rfl
theorem exact (p : Prog Calls (Replies L) β) : lazy (laws Oracles.dist fun _ => unif _) (p.via (reading σ L)) (fun _ => none) =
    lazy (laws (law σ (L := L)) (held σ L)) (p.via (plain L)) fun _ => none :=
  (bytes_side σ p).trans ((turn σ p).trans (table_side σ p).symm)
theorem plain_calls (o : Oracles ⊕ Kept → Bool) (w : ℕ) (one : ∀ z x, (o (.inl z)).toNat ≤ w ∧ (o (.inr x)).toNat ≤ w ∧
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
      · have := (one (.inl (.H [])) (.inr x)).2.1
        exact ⟨by omega, fun r => ih r n _ (h.2 r) (by omega)⟩
end Refine.GraupelReshare.Raw
