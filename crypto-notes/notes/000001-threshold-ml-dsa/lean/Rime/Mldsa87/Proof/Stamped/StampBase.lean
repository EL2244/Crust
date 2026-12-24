import Common.Hops.Proof.BoxFill
import Rime.Mldsa87.Proof.Stamped.OpenCell
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Share.Stamp
open Classical Common Rime.Mldsa87.Share.Hop
open Function hiding eval
open Shared.Games Shared.GamesRime
open Rime.Mldsa87.Stamped (Batch)
variable {ρ : Row} {W : World ρ.n} {Q γ : Type} {R : Q → Type}

def dueBy (f : Plan ρ W → γ) (l : List (Plan ρ W)) (pads : Fin W.qC → Option Dig) (gid : Dig) (i : Fin ρ.n) (n : Fin W.qC) :
    List (Pt ρ W × γ) := l.filterMap fun P => if i ∈ P.S.1 ∧ P.slot i = .inl n then (P.point gid pads).map (·, f P) else none
theorem mem_dueBy {f : Plan ρ W → γ} {l pads gid i n x v} (h : (x, v) ∈ dueBy f l pads gid i n) :
    ∃ P ∈ l, i ∈ P.S.1 ∧ P.slot i = .inl n ∧ P.point gid pads = some x ∧ f P = v := by
  obtain ⟨P, m, e⟩ := List.mem_filterMap.1 h
  split_ifs at e with c
  obtain ⟨y, a, b⟩ := Option.map_eq_some_iff.1 e
  cases b; exact ⟨P, m, c.1, c.2, a, rfl⟩
theorem dueBy_sub (f : Plan ρ W → γ) (l pads gid i n) : ((dueBy f l pads gid i n).map (·.2)).Sublist (l.map f) := by
  induction l with
  | nil => exact .slnil
  | cons P l ih =>
    rw [dueBy, List.filterMap_cons]
    split
    · exact ih.cons _
    · next y e =>
      split_ifs at e
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
      exact ih.cons₂ _
abbrev Due (ρ : Row) (W : World ρ.n) := List (Pt ρ W × Fin W.qC)
def dues (st : Stem ρ) (a : Tok ρ W) (b : Book ρ W) (pad : Dig) : Due ρ W :=
  dueBy (·.n) b.plans (update b.pads a.n (some pad)) st.1 st.2 a.n
def law (st : Stem ρ) (a : Tok ρ W) (b : Book ρ W) : PMF (List (Pt ρ W) × Dig × Due ρ W) :=
  (unif Dig).map fun pad => ((dues st a b pad).map (·.1), pad, dues st a b pad)
def padAt (i : Fin ρ.n) : Pt ρ W → Dig | .stamp _ S _ _ pads => if h : i ∈ S.1 then pads ⟨i, h⟩ else 0 | _ => 0
theorem mass (st : Stem ρ) (a : Tok ρ W) (b : Book ρ W) (x : Pt ρ W) :
    ((law st a b).map fun z => x ∈ z.1) True ≤ .ofReal (1 / 2 ^ 512) := by
  rw [law, PMF.map_comp, PMF.map_apply, tsum_eq_single (padAt st.2 x) fun d e => ?_]
  · have : (unif Dig) (padAt st.2 x) = .ofReal (1 / 2 ^ 512) := by
      rw [PMF.uniformOfFintype_apply, show Fintype.card Dig = 2 ^ 512 from card_bytes 64, one_div,
        ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, Nat.cast_pow, Nat.cast_ofNat]
    split_ifs; exacts [this.le, zero_le]
  · refine if_neg fun c => e ?_
    obtain ⟨⟨_, n⟩, m, rfl⟩ := List.mem_map.1 (of_eq_true c.symm)
    obtain ⟨P, -, hi, s, p, -⟩ := mem_dueBy m
    rw [(point_known p).2, padAt, dif_pos hi]
    simp only [s, Sum.elim_inl, update_self, Option.getD_some]

abbrev Ask (ρ : Row) (W : World ρ.n) := Redraw.Call (Pt ρ W) (Dig × Due ρ W)
abbrev Reply (ρ : Row) (W : World ρ.n) : Ask ρ W → Type := Redraw.Call.Reply Dig
abbrev Up (ρ : Row) (W : World ρ.n) := Two (Reply ρ W) (Low.Ans (ρ := ρ) (W := W))
def lifted : (z : Low ρ W) → Prog (Ask ρ W ⊕ Low ρ W) (Up ρ W) z.Ans
  | .s (.stamp a b c d e) => call (R := Up ρ W) (.inl (.ask (.stamp a b c d e)))
  | .dig _ => pure 0
  | z => call (R := Up ρ W) (.inr z)
def pairs (i : Fin ρ.n) (S : SignerSet (Gs ρ W)) (lab : Dig) : L ρ W (Fin ρ.n → Vec 7 Fq) :=
  each ρ.n fun j => if j ∈ S.1.erase i ∧ j ∉ W.C then call (Low.mk (min i j) (max i j) lab) else pure 0
theorem noDraw_pairs (i S lab) : NoDraw (pairs (ρ := ρ) (W := W) i S lab) :=
  noDraw_each fun _ => by split_ifs; exacts [noDraw_call _, trivial]
def innerBy (low : (z : Low ρ W) → Prog Q R z.Ans) (i : Fin ρ.n) (S : SignerSet (Gs ρ W)) (_ : Dig × Fin ρ.K) (lab : Dig) (v : Vec 7 Fq)
    (K : Kept ρ W) : Prog Q R (Vec 7 Fq × Kept ρ W) := (fun m => (v + ∑ j, if i < j then m j else -m j, K)) <$> (pairs i S lab).via low
def clear (b : Book ρ W) : Book ρ W := { b with stamps := fun _ => none }
def shows (st : Stem ρ) (a : Tok ρ W) (b : Book ρ W) : Prog (Ask ρ W ⊕ Low ρ W) (Up ρ W) (Seed × Dig) :=
  .draw (unif Seed) fun sd => .ask (.inl (.set (law st a b))) fun r => .ret (sd, (r.map (·.2.1)).getD 0)
def stamping : Sim ρ W (Up ρ W) :=
  { onto lifted (fun _ _ => pure 0) (innerBy lifted) false false with h := fun b => reads lifted true false (clear b), shown := shows }
theorem tame : (stamping (ρ := ρ) (W := W)).Tame :=
  ⟨leaves_planWith (low := lifted) (hashes lifted false false) fun _ _ => pure 0, fun _ _ _ _ _ _ => leaves_map _ fun _ => rfl⟩
abbrev Held (ρ : Row) (W : World ρ.n) := ℕ × (Pt ρ W → Option Dig)
def Fits (p : PMF (List (Pt ρ W) × Dig × Due ρ W)) (s : Held ρ W) : Prop :=
  s.1 < W.qC ∧ ∀ x, (p.map fun z => x ∈ z.1) True ≤ .ofReal (1 / 2 ^ 512)
def host (new : Bool) : (c : Ask ρ W) → Held ρ W → Prog (Pt ρ W) (fun _ => Dig) (Reply ρ W c × Held ρ W)
  | .ask x, s => (·, s) <$> (s.2 x).elim (call x) pure
  | .set p, s => if Fits p s then .draw p fun z => .draw (unif (Fin z.1.length → Dig)) fun y =>
      .ret (some z, s.1 + 1, if new then Redraw.write s.2 z.1 y else s.2) else .ret (none, s)
abbrev Wide (ρ : Row) (W : World ρ.n) := Two (Low.Ans (ρ := ρ) (W := W)) fun _ : Pt ρ W => Dig
def fill : Due ρ W → (Pt ρ W → Option Dig) → Prog (Low ρ W ⊕ Pt ρ W) (Wide ρ W) (Pt ρ W → Option Dig)
  | [], T => .ret T
  | p :: l, T => .ask (.inl (.dig p.2)) fun d => fill l (update T p.1 (some d))
def host' (new : Bool) : (y : Ask ρ W ⊕ Low ρ W) → Held ρ W → Prog (Low ρ W ⊕ Pt ρ W) (Wide ρ W) (Up ρ W y × Held ρ W)
  | .inl (.set p), s => if Fits p s then .draw p fun z =>
      (fun T => (some z, s.1 + 1, T)) <$> if new then fill z.2.2 s.2 else .ret s.2 else .ret (none, s)
  | y, s => Common.Hop.under Low.Ans (host new) y s
def bad : Ask ρ W ⊕ Low ρ W → Bool | .inl (.set _) | .inr (.dig _) => true | _ => false
def own (c : Low ρ W ⊕ Pt ρ W) : Prop := ∃ n, c = .inl (.dig n)
theorem lifted_cases (z : Low ρ W) : (∃ v, lifted z = .ret v) ∨ (∃ x, ∃ φ : Dig → z.Ans,
    lifted z = .ask (.inl (.ask x)) fun v => .ret (φ v)) ∨ bad (.inr z) = false ∧ lifted z = call (R := Up ρ W) (.inr z) := by
  rcases z with x | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  · cases x <;> first | exact .inr (.inr ⟨rfl, rfl⟩) | exact .inr (.inl ⟨_, id, rfl⟩)
  all_goals first | exact .inr (.inr ⟨rfl, rfl⟩) | exact .inl ⟨_, rfl⟩
theorem quiet (z : Low ρ W) : Law.Calls bad (lifted z) 0 := by
  rcases lifted_cases z with ⟨v, e⟩ | ⟨x, φ, e⟩ | ⟨b, e⟩ <;> rw [e]
  exacts [trivial, ⟨le_rfl, fun _ => trivial⟩, ⟨by rw [b]; rfl, fun _ => trivial⟩]
theorem noDraw_lifted (z : Low ρ W) : NoDraw (lifted z) := by
  rcases lifted_cases z with ⟨v, e⟩ | ⟨x, φ, e⟩ | ⟨b, e⟩ <;> rw [e]
  exacts [trivial, fun _ => trivial, fun _ => trivial]
theorem same (new : Bool) (s : Held ρ W) (y) (h : bad y = false) : host' new y s = Common.Hop.under Low.Ans (host new) y s := by
  rcases y with (_ | _) | _ <;> first | rfl | cases h
theorem calm (new : Bool) (s : Held ρ W) : Calm own bad (Common.Hop.under Low.Ans (host new)) s := by
  rintro ((x | _) | z) h
  · simp only [Common.Hop.under, host]
    cases s.2 x with
    | none => exact .inr ⟨.inr x, fun ⟨_, e⟩ => (nomatch e), id, rfl⟩
    | some v => exact .inl ⟨v, rfl⟩
  · cases h
  · exact .inr ⟨.inl z, fun ⟨_, e⟩ => (by cases e; cases h), id, rfl⟩

abbrev cells (ρ : Row) (W : World ρ.n) := laws (Low.law (ρ := ρ) (W := W) false) fun _ : Pt ρ W => unif Dig
theorem fill_tied (l : Due ρ W) (n : (l.map (·.2)).Nodup) {S T T'} (h : Spare own S T T') (m : ∀ p ∈ l, .inl (.dig p.2) ∈ S) (A) :
    Tied (fun a b => a = b.1 ∧ Spare own {c ∈ S | ∀ p ∈ l, c ≠ .inl (.dig p.2)} T b.2)
      ((unif (Fin (l.map (·.1)).length → Dig)).map (Redraw.write A (l.map (·.1)))) (lazyT (cells ρ W) (fill l A) T') := by
  induction l generalizing S T' A with
  | nil => exact Tied.drop _ fun _ => .pure ⟨rfl, h.mono fun _ c => c.1⟩
  | cons p l ih =>
    rw [List.map_cons, List.nodup_cons] at n
    have e₁ : (unif (Fin ((p :: l).map (·.1)).length → Dig)).map (Redraw.write A ((p :: l).map (·.1))) = (unif Dig).bind fun d =>
        (unif (Fin (l.map (·.1)).length → Dig)).map (Redraw.write (update A p.1 (some d)) (l.map (·.1))) :=
      Rule.unif_cons (l.map Prod.fst).length fun d y => PMF.pure (Redraw.write (update A p.1 (some d)) (l.map Prod.fst) y)
    have e₂ : lazyT (cells ρ W) (fill (p :: l) A) T' = (lazyT (cells ρ W) (call (.inl (.dig p.2))) T').bind fun r =>
        lazyT (cells ρ W) (fill l (update A p.1 (some r.1))) r.2 :=
      lazyT_bind (call (R := Wide ρ W) (.inl (.dig p.2))) (fun d => fill l (update A p.1 (some d))) T'
    rw [e₁, e₂]
    refine (h.draw (ν := cells ρ W) (m p List.mem_cons_self)).bind fun d x e => ?_
    rw [← e.1]
    exact (ih n.2 e.2 (fun q hq => ⟨m q (List.mem_cons_of_mem _ hq), fun c =>
      n.1 (List.mem_map.2 ⟨q, hq, Low.dig.inj (Sum.inl.inj c)⟩)⟩) _).mono fun a b r =>
      ⟨r.1, r.2.mono fun c hc => ⟨⟨hc.1, hc.2 p List.mem_cons_self⟩, fun q hq => hc.2 q (List.mem_cons_of_mem _ hq)⟩⟩
theorem fixed_fill (G : (c : Low ρ W ⊕ Pt ρ W) → Wide ρ W c) (l : Due ρ W) (A) :
    fixed G (fill l A) = .pure (l.foldl (fun t p => update t p.1 (some (G (.inl (.dig p.2))))) A) := by
  induction l generalizing A with
  | nil => rfl
  | cons p l ih => exact ih _
theorem unbound {s : State ρ W} (t : Tidy s) {G i l a} (hG : G ∈ s.base.group) (o : (s.links (i, l)).other = some (a, none)) :
    s.kept.book.pads a.n = none ∧ s.kept.opened.length < W.qC ∧ (s.kept.book.plans.map (·.n)).Nodup := by
  have u := (t.named G hG).2.2.2.2
  have n := (u.link i l a none o).2.2.2.2.1 rfl
  refine ⟨Option.not_isSome_iff_eq_none.1 fun h => n (u.pads _ h), ?_, u.plansOnce⟩
  simpa using (List.nodup_cons.2 ⟨n, u.openedOnce⟩).length_le_card
end Rime.Mldsa87.Share.Stamp
