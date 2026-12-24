import Adaptive.SeedRel
/-! A step on fixed coins of make. -/
namespace Threshold.Moulin
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AK E2E.AX E2E.AC E2E.AG E2E.AN Fields MM Spec Classical Orc

section
variable {Q σ : Type} (m : Machine Q σ) (W : Num → Com) (w : World σ) (x : Bytes)
theorem see_fixed : see (m.fix x) = see m := by funext e; cases e <;> rfl
theorem run_fixed (P : Proc σ) {c : Call} (h : c.e ≠ .make) (priv put) : w.run (m.fix x) P c priv put = w.run m P c priv put := by
  unfold World.run; rw [see_fixed]; simp only [Machine.fix, if_neg h]
/-- The command makes a key. -/
def Making (q : Cmd Q) : Prop := ∃ p, q = .make p ∧ Honest W p ∧ w.ek p = none
theorem step_fix {q : Cmd Q} (c : ¬ Making W w q) : step (m.fix x) W w q = step m W w q := by
  cases q with
  | make p => simp only [step, if_neg fun h => c ⟨p, rfl, h⟩]
  | hear p inp => simp only [step, see_fixed]; rfl
  | start p e other a b inp coins =>
    simp only [step]
    split
    · next ek y _ e2 =>
      split
      · exact run_fixed m w x _ (fun z : e = .make => by subst z; cases e2) ..
      · rfl
    · rfl
  | call h e inp msg =>
    simp only [step]
    split
    · split
      · next l => exact run_fixed m w x _ (fun z : e = .make => by subst z; simp at l) ..
      · rfl
    · rfl
  | _ => rfl
theorem step_same {q : Cmd Q} (c : ¬ Making W w q) : LazyTools.Rets (fun r => ∀ p, Honest W p → r.2.ek p = w.ek p) (step m W w q) := by
  cases q with
  | xof p => exact fun _ _ _ => rfl
  | make p => simp only [step, if_neg fun h => c ⟨p, rfl, h⟩]; exact fun _ _ => rfl
  | claim p ek =>
    simp only [step, LazyTools.Rets]
    split
    · next z => exact fun p' hp => if_neg fun (e : p' = p) => z.1 (e ▸ hp)
    · exact fun _ _ => rfl
  | copy h kg => exact fun _ _ => rfl
  | hear p inp => simp only [step]; split; exact LazyTools.rets_map _ fun _ _ _ => rfl; exact fun _ _ => rfl
  | start p e other a b inp coins =>
    simp only [step]
    split
    · split; exact LazyTools.rets_map _ fun _ _ _ => rfl; exact fun _ _ => rfl
    · exact fun _ _ => rfl
  | call h e inp msg =>
    simp only [step]
    split
    · split; exact LazyTools.rets_map _ fun _ _ _ => rfl; exact fun _ _ => rfl
    · exact fun _ _ => rfl
end
/-- The kept coins of a party stand in the table. -/
def Coined (W : Num → Com) (w : World Lang.Store) (tb : Id → Bytes) (τ : Table Pt Big) : Prop := ∀ p, Honest W p →
  (w.ek p = none → look τ (.key (party p)) = none ∧ look τ (.hedge (party p)) = none ∧ tb p = []) ∧
  (w.ek p ≠ none → ∃ x y, look τ (.key (party p)) = some x ∧ look τ (.hedge (party p)) = some y ∧ tb p = bytesOf x.y ++ bytesOf y.y)
theorem Coined.same {W W' w w' tb tb' τ τ'} (h : Coined W w tb τ) (e : ∀ p, Honest W' p → Honest W p ∧ w'.ek p = w.ek p ∧ tb' p = tb p ∧
    look τ' (.key (party p)) = look τ (.key (party p)) ∧ look τ' (.hedge (party p)) = look τ (.hedge (party p))) : Coined W' w' tb' τ' := fun p hp => by
  obtain ⟨a, b, c, d, f⟩ := e p hp
  rw [b, c, d, f]; exact h p a
theorem coins_stepS {code : Entry → Lang.Proc} {W : Num → Com} (hW : ∀ d, (W d).Fit) (E : Env) (pad : Orc.Pad) (q : Cmd XQ) (w : World Lang.Store)
    (tb : Id → Bytes) (τ τ' : Table Pt Big) (h : ∀ z, ¬ Blk.Own z → look τ z = look τ' z) (hf : Coined W w tb τ')
    (F : List Y → (Threshold.Ans × World Lang.Store) × Table Pt Big → Rat) (F' : (Threshold.Ans × World Lang.Store) × Table Pt Big → Rat) (nn : ∀ r, 0 ≤ F' r)
    (ih : ∀ ys a t t', (∀ z, ¬ Blk.Own z → look t z = look t' z) →
      Coined W a.2 (fun p => if q = .make p ∧ w.ek p = none then ys.flatMap bytesOf else tb p) t' → F ys (a, t) ≤ F' (a, t')) :
    ((iid (Dist.unif (univ Y)) 2).E fun ys =>
      ((onto (askE E pad) (step ((codeMachine code).fix (ys.flatMap bytesOf)) W w q)).run (lazy (univ Big)) τ).E (F ys)) ≤
      ((stepP code W E pad w q).run (lazy (univ Big)) τ').E F' := by
  by_cases c : Making W w q
  case neg =>
    have e : stepP code W E pad w q = onto (askE E pad) (step (codeMachine code) W w q) := by
      cases q with
      | make p => simp only [stepP, step, if_neg fun h => c ⟨p, rfl, h⟩, onto]
      | _ => rfl
    refine E_le_const _ (E_nonneg _ nn) fun ys _ => ?_
    rw [e, step_fix _ _ _ _ c]
    exact Blk.run_pub _ (Blk.asks_onto _ (Blk.asks_askE E pad) _) (Blk.rets_onto _ (step_same _ W w c)) τ τ' h _ _ fun a t t' pa h1 h2 =>
      ih ys a t t' h1 (hf.same fun p hp => ⟨hp, pa p hp, if_neg fun z => c ⟨p, z.1, hp, z.2⟩, h2 _ trivial, h2 _ trivial⟩)
  case pos =>
    obtain ⟨p, rfl, c⟩ := c
    obtain ⟨f1, f2, -⟩ := (hf p c.1).1 c.2
    have two : ∀ g : List Y → Rat, (iid (Dist.unif (univ Y)) 2).E g = (unif (univ Big)).E fun x => (unif (univ Big)).E fun y => g [x.y, y.y] := fun g => by
      simp only [iid, E_bind, E_map, E_pure]
      rw [← Blk.E_y]
      exact E_congr _ fun x => (Blk.E_y fun y => g [x.y, y]).symm
    rw [two]
    simp only [stepP, if_pos c, Prog.run, E_bind]
    rw [E_lazy_none f1]
    refine E_mono _ fun x => ?_
    rw [E_lazy_none (by simp only [look, reduceCtorEq, if_false]; exact f2)]
    refine E_mono _ fun y => ?_
    simp only [step, if_pos c, onto, Prog.run, E_bind, see_fixed, Blk.onto_map]
    refine E_le_const _ (E_nonneg _ nn) fun _ _ => ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine Blk.run_pub (p := fun r => ∃ e, r.2.ek = E2E.upd w.ek p (some e)) _ (LazyTools.asks_map (Blk.asks_onto _ (Blk.asks_askE E pad) _) _)
      (LazyTools.rets_map _ fun _ => ⟨_, rfl⟩) _ _ (fun z hz => ?_) _ _ fun a t t' ⟨e, pa⟩ h1 h2 => ih _ a t t' h1 fun p' hp => ?_
    · simp only [look]
      rw [if_neg fun (c : Pt.hedge _ = z) => hz (c ▸ trivial), if_neg fun (c : Pt.key _ = z) => hz (c ▸ trivial)]
      exact h z hz
    · rw [pa, h2 (.key _) trivial, h2 (.hedge _) trivial]
      by_cases ne : p' = p
      · subst ne
        exact ⟨fun z => by simp [E2E.upd] at z, fun _ => ⟨x, y, by simp [look], by simp [look], by simp [c.2]⟩⟩
      · have np : party p ≠ party p' := fun z => ne (Blk.party_inj hW c.1 hp z).symm
        have ne' : ¬ p = p' := fun z => ne z.symm
        simpa only [look, reduceCtorEq, if_false, Pt.key.injEq, Pt.hedge.injEq, np, E2E.upd, if_neg ne, Cmd.make.injEq, ne', false_and] using hf p' hp
end Threshold.Moulin
