import Cost.Proof.EachMore
import Rime.Counted.Proof.Kem.Base
import Rime.Counted.Proof.Protocol.Price
open Cost Rime.Counted.Protocol
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option maxRecDepth 100000
namespace Rime.Counted.Kem
open Classical Common Cost.Val Rime Rime.Keygen
open Common (Prog call Pair)
open Cost.Data (code)
open Rime.Counted.Library.Programs.Safe
open Rime.Counted.Protocol (redo hold_cases)
open scoped ENNReal
variable {x : Caps} {Z : Type} {V : Z → Type} {J : Port Z V} {E : Library} {δ : ℝ≥0∞} {φ : Fees} {v : Val} {n n' : ℕ} {c c' : Code}

abbrev Tried := Option (Option (Fin 64 × Pair))
def tryOnce (G : Setting) (lab : Fin 64 → Prog Z V Dig) (str : Dig → Prog Z V Strings) (s : List (Fin 64) × List Dig) :
    Prog Z V ((List (Fin 64) × List Dig) ⊕ Tried) :=
  s.1.head?.elim (pure (.inr (some none))) fun r => lab r >>= fun y => if y ∈ s.2 then pure (.inr none) else str y >>= fun X =>
    pure ((G.dist.draw X).elim (.inr (some none)) fun e =>
      if G.t < G.n ∨ G.redraw (scaled e) then .inr (some (some (r, e))) else .inl (s.1.drop 1, y :: s.2))
attribute [local irreducible] gaussianSample in
theorem tries_rounds (G : Setting) (lab : Fin 64 → Prog Z V Dig) (str : Dig → Prog Z V Strings) : ∀ l used k,
    l.length ≤ k ∨ G.t < G.n ∧ 1 ≤ k → (triesBy (G := G) lab str l used).run = _root_.Cost.rounds (tryOnce G lab str) (fun _ => some none) k (l, used)
  | [], _, 0, _ => rfl
  | [], _, _ + 1, _ => rfl
  | _ :: _, _, 0, h => by simp at h
  | r :: l, used, k + 1, h => by
    rw [_root_.Cost.rounds]
    refine (bind_bind _ _ _).trans (Eq.trans (congrArg _ (funext fun y => ?_)) (bind_bind _ _ _).symm)
    change OptionT.run (if y ∈ used then _ else _) = Prog.bind (if y ∈ used then _ else _) _
    split_ifs
    · rfl
    refine (bind_bind _ _ _).trans (Eq.trans (congrArg _ (funext fun X => ?_)) (bind_bind _ _ _).symm)
    change OptionT.run (match G.dist.draw X with | none => _ | some e => _) =
      Prog.bind (.ret ((G.dist.draw X).elim _ _)) _
    cases G.dist.draw X with
    | none => rfl
    | some e =>
      dsimp only [Option.elim]
      split_ifs with g
      · rfl
      · exact tries_rounds G lab str l _ k (.inl (by rcases h with h | h; simpa using h; exact (g (.inl h.1)).elim))
theorem again_made (x : Caps) : Made 25000 fun c => ∀ E φ [Lends E x φ] (e : Pair) w, pairs 9 e w →
    Ev E w (x.G.t < x.G.n ∨ x.G.redraw (scaled e)) (sized 2) c (redraw x + 2) := by
  by_cases h : x.ρ.t < x.ρ.n
  · exact ⟨.num 1, fun E φ _ e w _ => (ev_true (.inl h)).le (by omega), by decide⟩
  · apply Exists.intro; refine ⟨fun E φ _ e w p => ?_, ?_⟩
    · have : Has _ e w := ⟨p⟩
      exact (Ev.test (p := x.ρ.keeps (scaled e) = true) inferInstance (by simp [h])).le
        (by simp only [redraw, h, if_false]; omega)
    · exact Sized.out.trans (by decide +kernel)
abbrev tried : _root_.Cost.Rep Tried := maybe (maybe (both (sized 7) (pairs 9)))
abbrev left : _root_.Cost.Rep (List (Fin 64) × List Dig) := both (many (sized 7) 64) asSet
theorem judge_made (x : Caps) : Made 110000 fun c => ∀ E φ [Lends E x φ] v (s : List (Fin 64) × List Dig) (r : Fin 64) (y : Dig) (X : Strings) t a b d,
    left s t → sized 7 r a → sized 514 y b → exact X d → Ev E (pair (pair (pair (pair v t) a) b) d)
      ((x.G.dist.draw X).elim (.inr (some none)) fun e =>
        if x.G.t < x.G.n ∨ x.G.redraw (scaled e) then .inr (some (some (r, e))) else .inl (s.1.drop 1, y :: s.2))
      (either left tried) c (pieceSteps + redraw x + 1800) := by
  apply Exists.intro; refine ⟨fun E φ _ v s r y X t a b d ht ha hb hd => ?_, ?_⟩
  · have : Has left s t := ⟨ht⟩
    have : Has (sized 7) r a := ⟨ha⟩
    have : Has (sized 514) y b := ⟨hb⟩
    have : Has exact X d := ⟨hd⟩
    apply Ev.le
    · apply Ev.caseOption (r := pairs 9) (fun o : Option Pair => o.elim (.inr (some none)) fun e =>
        if x.G.t < x.G.n ∨ x.G.redraw (scaled e) then Sum.inr (some (some (r, e))) else Sum.inl (s.1.drop 1, y :: s.2)) Ev.want
        (⟨_, _, rfl, ⟨rfl, rfl, rfl⟩, le_rfl⟩ : Ev E _ _ _ (.pair (.num 1) (.pair (.num 1) (.num 0))) _)
      intro e
      exact evIte ((ev_snd e.ok).comp ((again_made x).spec E φ e.a)) (fun _ => Ev.want) fun _ => Ev.want
    · norm_num [wd_eq, size_lit]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem range_made : Made 520 fun c => ∀ E v, Ev E v (List.finRange 64, ([] : List Dig)) left c 520 :=
  ⟨.pair (quote (code (List.finRange 64))) (.num 0), fun E v => (evPair (⟨_, _, run_quote .., rfl, le_rfl⟩ :
    Ev E v () (fun _ w => w = code (List.finRange 64)) _ (code (List.finRange 64)).size) (ev_num 0 1)
      (fun _ g => g ▸ (many_code fun i _ => ⟨rfl, Library.Programs.size_le_of_lt (d := 6) i.isLt⟩).le (by simp)) fun _ g => g.1 ▸ asSet_zero (by simp)).le
      (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
abbrev head : Code := .comp (.ite .id (.pair (.num 1) .fst) (.num 0)) (.comp .fst .snd)
abbrev stop (c : Code) : Code := .pair (.num 1) c
abbrev inTry (c : Code) : Code := .comp c (.pair (.comp .fst .fst) .snd)
abbrev tryCode (x : Caps) (c c' : Code) : Code := orElse head (.comp (.ite (ap .get (.comp .snd (.comp .snd (.comp .fst .fst))) .snd) (stop (.num 0))
  (.comp (judge_made x).code (.pair .id (.comp c' (.pair (.comp .fst (.comp .fst .fst)) .snd))))) (.pair .id (inTry c))) (stop (stop (.num 0)))
abbrev triesCode (x : Caps) (c c' : Code) : Code := roundsCode (cst 7 (redo x)) range_made.code (tryCode x c c') (stop (.num 0))
theorem ex_tries [L : Lends E x φ] {lab : Fin 64 → Prog Z V Dig} {str : Dig → Prog Z V Strings}
    (h : ∀ r : Fin 64, _root_.Cost.Ex E δ J (pair v (code r)) (lab r) (sized 514) c n) (h' : ∀ y : Dig, _root_.Cost.Ex E δ J (pair v (code y)) (str y) exact c' n') :
    _root_.Cost.Ex E δ J v (triesBy (G := x.G) lab str (List.finRange 64) []).run tried (triesCode x c c')
                  (redo x * (n + n' + pieceSteps + redraw x + 3000) + 600) := by
  have k : redo x ≤ 64 ∧ (64 ≤ redo x ∨ x.ρ.t < x.ρ.n ∧ 1 ≤ redo x) := by rcases hold_cases x with g | g <;> omega
  rw [tries_rounds x.G lab str _ _ (redo x) (by simpa using k.2)]
  have s : (redo x).size ≤ 7 := Nat.size_le.2 (by omega)
  refine exLe (Ex.rounds (n := n + n' + pieceSteps + redraw x + 2900) (b := 4) ((ev_cst (b := 7) k.1 (by decide)).as fun _ g => ⟨g.1, le_rfl⟩)
    (range_made.spec E v) (fun z => ?_) fun z => ⟨_, _, rfl, ⟨rfl, rfl⟩, by decide⟩) (by nlinarith)
  have H : Ev E (pair v z.w) z.a.1 (many (sized 7) 64) (.comp .fst .snd) 3 := ⟨_, _, rfl, z.ok.1, le_rfl⟩
  refine exLe (Ex.caseOption (r := sized 7) (n' := 7) (n'' := n + n' + pieceSteps + redraw x + 2870)
    (fun o : Option (Fin 64) => o.elim _ _) inferInstance (exPure ⟨_, _, rfl, ⟨rfl, rfl, rfl⟩, by decide⟩) fun r => ?_) (by omega)
  refine exLe (exBind (m := n' + pieceSteps + redraw x + 2860) ((r.ok.1 ▸ h r.a).after rfl) fun y => ?_) (by omega)
  have U : Ev E (pair (pair (pair v z.w) r.w) y.w) z.a.2 asSet (.comp .snd (.comp .snd (.comp .fst .fst))) 7 := ⟨_, _, rfl, z.ok.2, le_rfl⟩
  refine exLe (exIte (m := 4) (evMem (h := U) (h' := ev_snd y.ok)) (fun _ => exPure ⟨_, _, rfl, ⟨rfl, rfl⟩, by decide⟩) fun _ =>
    exBind ((y.ok.1 ▸ h' y.a).after rfl) fun X => exPure ((judge_made x).spec E φ v z.a r.a y.a X.a _ _ _ _ z.ok r.ok y.ok X.ok)) (by omega)
end Rime.Counted.Kem
