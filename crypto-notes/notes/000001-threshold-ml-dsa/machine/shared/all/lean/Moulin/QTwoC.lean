import Moulin.QTwoB
/-! The store of the game with two oracles, under a fixed oracle of the model. -/
namespace Threshold.Moulin.Two
open Skel Skel.Prog Skel.Dist Skel.Q E2E E2E.RO Fields MM Classical Orc
open E2E.S2.Emb (run2 run2_some run2_none run2_kem via_mapP)
variable {α : Type} {st : S2.KStep K} {O : RCall → Big} {cd : Codec} {cm : Nat} {R : S2.OReg K}

/-- The noted calls have the answers of O. -/
def Tru (O : RCall → Big) (r : CT) : Prop := ∀ c b, look r c = some b → b = O c
theorem rec_le {Φ Φ' : (α × CT) × KSt K.toKem → Rat} (hΦ : ∀ x r k, Tru O r → Φ ((x, r), k) ≤ Φ' ((x, r), k)) (P : S2.OK K α) :
    ∀ r k, Tru O r → (under O (run2 st P r k)).E Φ ≤ (under O (run2 st P r k)).E Φ' := by
  induction P with
  | ret x => intro r k h; exact Rat.le_trans (le_of_eq' (under_ret ..)) (Rat.le_trans (hΦ x r k h) (le_of_eq' (under_ret ..).symm))
  | coin d g ih =>
    intro r k h
    exact Rat.le_trans (le_of_eq' (under_coin ..)) (Rat.le_trans (E_mono _ fun b => ih b r k h) (le_of_eq' (under_coin ..).symm))
  | ask q g ih =>
    intro r k h
    cases q with
    | inr q => rw [run2_kem, under_coin, under_coin]; exact E_mono _ fun z => ih _ r z.2 h
    | inl c =>
      cases m : look r c with
      | some b => rw [run2_some st g m]; exact ih _ r k h
      | none =>
        rw [run2_none st g m, under_ask, under_ask]
        refine ih _ _ k fun x z y => ?_
        by_cases e : c = x
        · subst e; simp only [look, if_true] at y; cases y; rfl
        · simp only [look, e, if_false] at y; exact h x z y
theorem real_le {Φ Φ' : (BA K × BSt K) × KSt K.toKem → Rat} (hΦ : ∀ x, Tru O x.1.2.ro → Φ x ≤ Φ' x) (q : BQ K) {s : BSt K} (k : KSt K.toKem)
    (h : Tru O s.ro) : (under O ((S2.realE (fun _ => True) cd cm s q).via (S2.kemIn st) k)).E Φ ≤
      (under O ((S2.realE (fun _ => True) cd cm s q).via (S2.kemIn st) k)).E Φ' := by
  rw [S2.realE, via_mapP, under_map, under_map]
  exact rec_le (fun x r k y => hΦ _ y) _ _ k h
theorem tru_via {Φ Φ' : (α × BSt K) × KSt K.toKem → Rat} (hΦ : ∀ x, Tru O x.1.2.ro → Φ x ≤ Φ' x) (T : BP K α) :
    ∀ s k, Tru O s.ro → (under O ((T.via (S2.realE (fun _ => True) cd cm) s).via (S2.kemIn st) k)).E Φ ≤
      (under O ((T.via (S2.realE (fun _ => True) cd cm) s).via (S2.kemIn st) k)).E Φ' := by
  induction T with
  | ret x => intro s k h; exact Rat.le_trans (le_of_eq' (under_ret ..)) (Rat.le_trans (hΦ ((x, s), k) h) (le_of_eq' (under_ret ..).symm))
  | coin d g ih =>
    intro s k h
    exact Rat.le_trans (le_of_eq' (under_coin ..)) (Rat.le_trans (E_mono _ fun b => ih b s k h) (le_of_eq' (under_coin ..).symm))
  | ask q g ih =>
    intro s k h
    rw [Prog.via, via_bind, under_bind, under_bind]
    exact real_le (fun x y => ih _ _ _ y) q k h
theorem born_real {g : RCall → Big} (hg : ∀ c ∈ R.pts, g c = O c) (Φ : (α × BSt K) × KSt K.toKem → Rat) (T : QP R (BQ K) (BA K) α) :
    ∀ s k v, Tru O s.ro → (under O (((T.via (S2.realE (fun _ => True) cd cm) (fun s => s.ro) s).born g v).via (S2.kemIn st) k)).E Φ =
      (under O (((T.born g v).via (S2.realE (fun _ => True) cd cm) s).via (S2.kemIn st) k)).E Φ := by
  induction T with
  | ret x => intro s k v _; rfl
  | coin d f ih => intro s k v h; exact (under_coin ..).trans ((E_congr _ fun b => ih b s k v h).trans (under_coin ..).symm)
  | meas I f ih => intro s k v h; exact (under_coin ..).trans ((E_congr _ fun o => ih o s k _ h).trans (under_coin ..).symm)
  | ask q f ih =>
    intro s k v h
    rw [QP.via, QP.born_ofProg_bind, QP.born, Prog.via, via_bind, via_bind, under_bind, under_bind]
    exact Rat.le_antisymm (real_le (fun x y => le_of_eq' (ih _ _ _ v y)) q k h) (real_le (fun x y => le_of_eq' (ih _ _ _ v y).symm) q k h)
  | qry u f ih =>
    intro s k v h
    have e : R.orc (Q.over (u ++ s.ro) g) v = R.orc (Q.over u g) v := funext fun b => by
      have m : R.pt b ∈ R.pts := List.mem_map.2 ⟨b, R.all b, rfl⟩
      have a : Q.over s.ro g (R.pt b) = g (R.pt b) := by
        cases c : look s.ro (R.pt b) with
        | none => exact Br.over_none c g
        | some z => rw [Br.over_some c, h _ _ c, hg _ m]
      show v (R.act (Q.over (u ++ s.ro) g (R.pt b)) b) = v (R.act (Q.over u g (R.pt b)) b)
      rw [over_append]
      exact congrArg (fun y => v (R.act ((look u (R.pt b)).getD y) b)) a
    rw [QP.via, QP.born, QP.born, e]
    exact ih s k _ h

theorem shut_map {β : Type} (G : QP R (RCall ⊕ KemQ K.toKem) (Big ⊕ KemA K.toKem) α) (f : α → β) (k : KSt K.toKem) :
    S2.shut st (G.map f) k = (S2.shut st G k).map f := by
  unfold S2.shut QP.map
  rw [QP.via_bind, QP.bind_assoc, QP.bind_assoc]; rfl
/-- The game T over the real store, with the store as a part of its result. -/
noncomputable def stored' (st : S2.KStep K) (cd : Codec) (cm : Nat) (T : QP R (BQ K) (BA K) α) (τ : Table Bytes Y) : QP R RCall Big (α × BSt K) :=
  S2.shut st (T.via (S2.realE (fun _ => True) cd cm) (fun s => s.ro) { τ := τ }) {}
theorem den_under (T : QP R (BQ K) (BA K) α) (τ : Table Bytes Y) (Φ : α × BSt K → Rat) :
    (under O ((stored' st cd cm T τ).den id)).E Φ =
      (under O (((T.born (Br.rd R.y0 O R.pts) R.v0).via (S2.realE (fun _ => True) cd cm) { τ := τ }).via (S2.kemIn st) {})).E fun r => Φ r.1 := by
  unfold QP.den stored' S2.shut
  rw [id, under_bind, gives_under (gives_readAll ..), born_map, QP.born_via, under_map]
  exact born_real (fun c m => Br.rd_mem _ _ m) _ T _ _ _ nofun
theorem den_map {X Z β : Type} [DecidableEq X] {R : Reg X Z} (T : QP R X Z α) (f : α → β) : (T.map f).den id = (T.den id).map f :=
  QP.den_bind_ofProg id T fun x => .ret (f x)
theorem big_ne : univ Big ≠ [] := E2E.PF.univ_ne (α := Big) (h := ⟨big0⟩)
/-- The table that is seen in superposition is read first, and the game runs on it. -/
theorem den_run (T : QP R (BQ K) (BA K) α) (τ : Table Bytes Y) (Φ : α × BSt K → Rat) :
    (((stored' st cd cm T τ).den id).run (lazy (univ Big)) []).E (fun r => Φ r.1) =
      (((readAll R.y0 R.pts).bind fun g => ((T.born g R.v0).via (S2.realE (fun _ => True) cd cm) { τ := τ }).via (S2.kemIn st) {}).run
        (lazy (univ Big)) []).E fun r => Φ r.1.1 := by
  refine lazy_eq_of_under big_ne _ _ [] Φ (fun r : (α × BSt K) × KSt K.toKem => Φ r.1) fun O _ => ?_
  rw [den_under, under_bind, gives_under (gives_readAll ..)]

theorem close_eq {γ τ σ : Type} {Ω : Pt → Big} {P P' : RC γ} (c : τ → RCmd K → BP K (RAns K × τ)) (t : τ) (fin : γ × τ → BP K Bool)
    (b : σ → BQ K → PP (BA K × σ)) (s : σ) (φ : Bool × σ → Rat)
    (h : ∀ (st : Step (τ × σ) (RCmd K) (RAns K)) x Φ, (P.run st x).E Φ = (P'.run st x).E Φ) :
    (under Ω (((P.via c t).bind fin).via b s)).E φ = (under Ω (((P'.via c t).bind fin).via b s)).E φ := by
  rw [via_bind, via_bind, under_bind, under_bind, under_via, under_via]
  exact (E_run_via c _ P t s fun z => (under Ω ((fin (z.1, z.2.1)).via b z.2.2)).E φ).trans ((h ..).trans
    (E_run_via c _ P' t s fun z => (under Ω ((fin (z.1, z.2.1)).via b z.2.2)).E φ).symm)
end Threshold.Moulin.Two
