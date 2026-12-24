import Refine.Nilas.Statement.GameU
import Refine.Nilas.Proof.Game.RowsU
import Refine.Nilas.Proof.Game.Win
import Refine.Nilas.Proof.Stock.Top
import Nilas.Proof.UFew
/-! # Theorem B of proofs/nilas.md passes through the reduction -/
noncomputable section
namespace Refine.Nilas.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust nilas ShortLived Classical Nilas.U.Dropped
variable {Y : Setting}

/-! ## Dropping a forgery -/
theorem empty_refused {X : nilas.Ext} {O : Oracles} (hX : Runs X O) (o : Output) :
    @verdict X { o with list := .from [] (by simp) } = some none := by
  obtain ⟨rv, ev, hv⟩ := spec_imp_exists (holds_of_decode hX (.from [] (by simp)))
  rcases rv with v | _
  · exact absurd hv.1.1 (by simp)
  · simp only [verdict, value_ok ev, Option.bind_some]
theorem wins_drop {X : nilas.Ext} {O : Oracles} (hX : Runs X O) (R : ℕ) (o : Output) (s : State) :
    @wins Y X (o.drop R) s ↔ (s.broke = true ∨ o.Few R ∧ @wins Y X o s) := by
  unfold Output.drop
  split_ifs with c
  · exact ⟨fun h => .inr ⟨c, h⟩, fun h => h.elim .inl (·.2)⟩
  · simp only [wins, empty_refused hX, c, false_and, and_false, or_false]
theorem game_few (R : ℕ) (C : Outside Y) (g : Y.Table) (n : ℕ) (A : Adversary Y) : game C g n (few R A) = gameFew R C g n A := by
  unfold game gameFew
  congr 1; funext a; congr 1; funext coins
  generalize (List.ofFn coins).mapM (@enrol (C.X (C.O g a)) Y.ids) = e
  rcases e with _ | ps
  · rfl
  · show Prog.bind (Prog.serve _ (Prog.bind _ fun o => .ret (Output.drop R o)) _) _ = Prog.bind _ _
    rw [Nilas.U.Dropped.serve_map, Nilas.U.Dropped.assoc]
    congr 1; funext r
    exact congrArg Prog.ret (propext (wins_drop (C.runs g a).1 R r.1 r.2))
theorem few_drop (R : ℕ) (o : Output) : (o.drop R).Few R := by
  unfold Output.drop
  split_ifs with c
  · exact c
  · intro _ k; simp [listOf]
def fewLayer (R : ℕ) : Layer (Input Y) (Move.Reply (Y := Y)) Output (Input Y) (Move.Reply (Y := Y)) Output :=
  ⟨Unit, Empty, Nothing, fun _ => .pure (), fun i => pure (i, ()), fun x s => up ((·, s) <$> call x), fun o _ => pure (o.drop R)⟩
theorem run_few (R : ℕ) (A : Adversary Y) : (fewLayer R).run A = few R A := by
  funext i
  have s (p : Prog (Move Y) Move.Reply Output) : (p.serve (fun x (s : Unit) => up ((·, s) <$> call x)) ()).bind
      (fun r => pure (r.1.drop R)) = up (Output.drop R <$> p) := by
    induction p with
    | ret a => rfl
    | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
    | ask x k ih => exact congrArg (Prog.ask (Sum.inl x)) (funext ih)
  have e : (fewLayer R).run A i = aside (fun _ => .pure ()) (up (Output.drop R <$> A i)) := by
    rw [← s]; rfl
  rw [e, aside, keeps_up, Functor.map_map]; exact id_map _
theorem bounds_few (R : ℕ) (A : Adversary Y) (v : Rules) (h : v.Bounds Move.isOracle A) : v.Bounds Move.isOracle (few R A) := by
  rw [← run_few]
  refine Hop.rulesPass _ _ _ _ _ _ _ _ (fewLayer R) Move.isOracle Move.isOracle id (fun x s hx => ?_) ⟨()⟩ A v 0 (fun i => ?_) h
  · cases x <;> cases hx
    next z => exact ⟨.ask (.inl (.point z)) .ret, rfl, fun k => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
  · show (fewLayer R).Mine _ _ (A i) () 0
    induction A i with
    | ret a => trivial
    | draw l k ih => exact fun b _ => ih b
    | ask x k ih =>
      show ite _ _ _
      split_ifs with hx
      · exact fun r => ih r
      · rw [Bool.not_eq_true] at hx
        refine ⟨?_, fun r => Hop.Pass.mine_mono (ih r) (Nat.zero_le _)⟩
        show (Move.isOracle x).toNat ≤ 0
        rw [hx]; rfl
theorem ending_eq {S : Quantum.Regs} {Q α : Type} {V : Q → Type} (f : α → α) (t : Quantum.Tree S Q V α) :
    ending f t = tmap f t := by
  induction t with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
  | act m op k ih => exact congrArg _ (funext ih)
  | layer l g k ih => exact congrArg _ ih
theorem fewLists : FewLists := fun Y R =>
  have sigs {A : Adversary Y} {w} (i) (h : Leaves (fun o : Output => o.sigs.length ≤ w) (A i)) :
      Leaves (fun o => o.sigs.length ≤ w) (few R A i) :=
    leaves_map' _ _ _ (fun o e => by unfold Output.drop; split_ifs <;> exact e) _ h
  ⟨fun A => ⟨fun C n => by simp only [chanceFew, chance, game_few], fun h => funext fun i => by
      rw [few, show Output.drop R = id from funext fun o => if_pos fun ok k =>
        (List.count_le_length.trans (ok.2.2.2.2.trans_le ok.2.2.1)).trans h, id_map],
    fun _ _ _ _ h i => ⟨calls_map _ _ _ _ (h i).1, calls_map _ _ _ _ (h i).2.1, calls_map _ _ _ _ (h i).2.2.1, sigs i (h i).2.2.2⟩,
    fun _ _ _ h i => ⟨calls_map _ _ _ _ (h i).1, calls_map _ _ _ _ (h i).2.1, sigs i (h i).2.2⟩, bounds_few R A⟩,
  fun A => by
    have e : fewQ R A = ⟨A.S, A.start, fun i => tmap (Output.drop R) (A.tree i)⟩ := by simp only [fewQ, ending_eq]
    rw [e]
    exact ⟨funext fun _ => tmap_shadow _ _ _, fun q d h c => ⟨c.1, fun i => tmap_caps _ _ _ _ _ _ _ (c.2 i)⟩⟩⟩

/-! ## Lists that hold a key twice -/
theorem wins_refused {X : nilas.Ext} {O : Oracles} (hX : Runs X O) {o : Output} (h : ¬ ListGood (bytes o.list.val)) (s : State) :
    @wins Y X o s ↔ s.broke = true := by
  refine or_iff_left fun ⟨sh, w⟩ => ?_
  have big := usize_big
  obtain ⟨rd, ed, hrd⟩ := spec_imp_exists (holds_of_decode hX o.list)
  simp only [verdict, value_ok ed, Option.bind_some] at w
  rcases rd with v | e
  swap; · exact w.elim
  obtain ⟨rc, ec, hrc⟩ := spec_imp_exists (check_spec hX v o.cert hrd.2 (by unfold Short at sh; omega) _ rfl)
  rw [if_neg fun c => h ⟨hrd.1, c⟩] at hrc
  subst hrc
  simp only [value_ok ec, Option.bind_some] at w
theorem listsTested : ListsTested := fun Y R C n A hR => by
  have e (g) : gameFew R C g n A = game C g n A := by
    unfold game gameFew
    congr 1; funext a; congr 1; funext coins
    generalize (List.ofFn coins).mapM (@enrol (C.X (C.O g a)) Y.ids) = e
    rcases e with _ | ps
    · rfl
    refine congrArg (Prog.bind _) (funext fun r => congrArg Prog.ret (propext ⟨fun h => h.elim .inl (·.2), fun w => ?_⟩))
    by_cases c : r.1.Few R
    · exact .inr ⟨c, w⟩
    · exact .inl ((wins_refused (C.runs g a).1 (fun d => c fun _ k => (List.nodup_iff_count_le_one.1 d.2 k).trans hR) _).1 w)
  simp only [chanceFew, chance, e]

/-! ## The bounds -/
theorem ranked_toModel (mat : Rho × Mat → Rho → Mat) (R : ℕ) (A : Adversary Y) : Nilas.U.Ranked R (toModel mat (few R A)) :=
  fun i => leaves_serve (P := Output.Few R) _ _ (fun r l ok k => by convert l ok k; rfl) _
    (leaves_map' (fun _ => True) _ _ (fun o _ => few_drop R o) _ (leaves_all _)) _
theorem secureU_of (hc : Carried) (hb : Nilas.U.Bound) (hv : Nilas.U.BoundRules) (hr : ShortLived.RowsFit)
    (hs : Many.RowsSplit) : SecureU := fun Y C n R qS U w qI A ok hI => by
  have row := List.mem_of_find?_eq_some ok
  obtain ⟨e, -, c, m, b⟩ := (fewLists Y R).1 A
  rw [e]
  exact ⟨fun q hA => (hc Y C n _ ok).2.1.trans (add_le_add_left (ENNReal.ofReal_le_ofReal (hb Y.P Y.I _ _ _ _ n R q qS U w qI _
      (hr Y.row row Y.row.cap).1 (hs Y.row row _ le_rfl).1 hI (counted _ _ (c _ _ _ _ hA)) (ranked_toModel _ R A))) _),
    fun v hA hB => (hc Y C n _ ok).2.1.trans (add_le_add_left (ENNReal.ofReal_le_ofReal (hv Y.P Y.I _ _ _ _ n R qS U w qI _ v
      (hr Y.row row Y.row.cap).1 (hs Y.row row _ le_rfl).1 hI (moves_toModel _ _ (m _ _ _ hA)) (ranked_toModel _ R A)
      (bounds_toModel _ _ v (b v hB)))) _)⟩
theorem secureStockU_of (h : SecureU) : SecureStockU := by
  intro Y G Λ S n R qS U w qI ok hK hI hU
  have row := List.mem_of_find?_eq_some ok
  have out (A : Adversary Y) : Nilas.outside Y.P Y.I n w (S.model A) ≤
      ∑ p ∈ Finset.range n, againstStandard G (Mldsa.par Y.ids) (forger Λ n p (S.model A)) +
        (if 1 < w then World.rom.msis65 (Nilas.toMsis Y.P Y.I n (S.model A)) else 0) := by
    simpa [Stock.model, mainTerms] using outside_le hK n U w 0 (fun a => Fips204.matrixOf (S.G' a) Mldsa.used) A
  refine ⟨fun A q hA hN => ((h Y (S.calls hK) n R qS U w qI A ok hI).1 q hA).trans
      (add_le_add_left (ENNReal.ofReal_le_ofReal ((AnyKeys.classical_le row Y.T Y.I n R U _ hN hU).trans ?_)) _),
    fun A q d hh C N caps hA hC hN hd hN' => ((h Y (S.calls hK) n R qS U w qI A.shadow ok hI).2 _ hA
      ((Hop.rulesMeet _ _ _ _ _).2 A q d hh caps)).trans
      (add_le_add_left (ENNReal.ofReal_le_ofReal ((AnyKeys.quantum_le row Y.T Y.I n R U _ hC hN hd hU hN').trans ?_)) _)⟩
  · exact add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left (out _) _) _) _) _
  · rw [((fewLists Y R).2 A).1]
    exact add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left (out _) _) _) _) _) _
end Refine.Nilas.Code
