import Rime.Estimates.Repair.Proof.KeyGeneration.TossHost
import Rime.Estimates.Repair.Proof.KeyGeneration.TossStep
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Toss
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} (C' : PieceSet G) (ld : Party G) (c : Win) (y : Key × Dig × Mat)
abbrev Marked (T : Signer G) := Prog (Low₀ T ⊕ Data G × Row G) (On T (Row G))
def mark (d : Option (Data G)) : (z : Low₀ T) → Marked T (Below T z)
  | .inr (.rho U k) => match d with | some p => call (Sum.inr (p, U, k)) | none => call (Sum.inl (Sum.inr (Cell.rho U k)))
  | z => call (Sum.inl z)
theorem cases_rho (z : Low₀ T) : (∃ U k, z = .inr (.rho U k)) ∨ ∀ d, mark d z = call (Sum.inl z) := by
  rcases z with z | z
  · exact .inr fun _ => rfl
  · cases z <;> first | exact .inr fun _ => rfl | exact .inl ⟨_, _, rfl⟩
def ending (o : Option Dealt.Output) (s : Box' T) : Low T Bool := if s.won then pure true else if s.lost then pure false else
  match o, s.group with
  | some o, some g => verdict T c (fun y => base (.f y)) g.pk s.log o.1 o.2.1 o.2.2.1 o.2.2.2
  | _, _ => pure false
def init : Box' T := ⟨0, 0, 0, none, [], fun _ => none, [], none, [], none, fun _ => none, none, none, fun _ _ => none, [], [], [],
  none, none, none, none, none, fun _ => none, [], [], [], none, fun _ => T.empty, [], false, false⟩
abbrev Player (T : Signer G) := Unit → Prog (Op T) Op.Reply (Option Dealt.Output)
variable (B : Player T)
def run (lv : ℕ) (s : Box' T) : Low T Bool := (B ()).serve (answer C' ld lv) s >>= fun r => ending c r.1 r.2
theorem chance_boxed (lv : ℕ) : (boxed C' ld lv T c).chance B =
    (avg (unif (Key × Dig × Mat)) fun y => pr (low T) (run C' ld c B lv (setX y init))).toReal := by
  refine (chance_on ..).trans (congrArg _ ?_)
  refine (bind_true _ _).trans (congrArg _ (funext fun y => rfl))
theorem verdict_via {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (r : (z : Z) → Prog Z' V' (V z)) (h : Bytes → Prog Z V Out) (k l a b d e) :
    (verdict T c h k l a b d e).via r = verdict T c (fun y => (h y).via r) k l a b d e := by
  have p (m x) : (pointOf h k m x).via r = pointOf (fun y => (h y).via r) k m x := by
    unfold pointOf; cases Strong.sigDecode x <;>
      simp only [Option.elim, verify, recompute, digest, Common.via_bind, Common.via_pure]
  simp only [verdict, Common.via_bind, Common.via_pure, p]
theorem ending_plain (o) (s : Box' T) : Uses plain (ending c o s) := by
  unfold ending; split_ifs <;> try trivial
  split <;> try trivial
  have := verdict_via (T := T) c (V := fun _ : Bytes => Out) (fun y => base (T := T) (.f y)) call
  simp only [via_call] at this
  rw [← this]; exact uses_via (uses_true _) fun _ _ => uses_call trivial
def host (x : Op T) (s : Box' T) := (answer C' ld 10 x s).via (mark (data s))
def last (o : Option Dealt.Output) (s : Box' T) := (ending c o s).via (mark (data s))
def whole : Whole T := (B ()).serve (host C' ld) init >>= fun r => last c r.1 r.2
theorem serve_setX {h h' : (x : Op T) → Box' T → Low T (x.Reply × Box' T)} {l : Option Dealt.Output → Box' T → Low T Bool}
    (e : ∀ x s, h' x (setX y s) = (fun r => (r.1, setX y r.2)) <$> h x s) (e' : ∀ o s, ending c o s = l o s)
    (p : Prog (Op T) Op.Reply (Option Dealt.Output)) : ∀ s,
    (p.serve h' (setX y s) >>= fun r => ending c r.1 r.2) = p.serve h s >>= fun r => l r.1 r.2 := by
  induction p with
  | ret a => exact e' a
  | draw q k ih => exact fun s => congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x k ih =>
    intro s
    show (h' x _ >>= _) >>= _ = (h x s >>= _) >>= _
    simp only [e, LawfulMonad.bind_assoc, bind_map_left, ih]
theorem ask_rest {lv : ℕ} (hl : lv = 10 ∨ lv = 11) (s : Box' T) (z : Ora T) (a : ∀ r, z ≠ .a r) (b : ∀ U k, z ≠ .h (.rho U k)) :
    ask ld lv (setX y s) z = ask ld 10 s z ∧ Uses plain (ask ld 10 s z) := by
  cases z with
  | h x =>
    cases x with
    | image V j x => exact ⟨image_eq ld s y hl V j x, image_plain ld s V j x⟩
    | rho => exact (b _ _ rfl).elim
    | coin | dealDigest | pieceKey | partyKey =>
      refine ⟨by rcases hl with rfl | rfl <;> simp only [ask, read, readHid, Nat.reduceLeDiff] <;> rfl, ?_⟩
      simp only [ask, read, readHid, Stem.plain]; (repeat' split) <;> exact uses_call trivial
    | _ => exact ⟨rfl, uses_call trivial⟩
  | a => exact (a _ rfl).elim
  | _ => exact ⟨rfl, uses_call trivial⟩
theorem run_ten : run C' ld c B 10 (setX y init) = run C' ld c B 10 init := by
  refine serve_setX c y (fun x s => ?_) (fun _ _ => rfl) _ _
  rw [answer_eq C' ld y s (ρ := call) (.inl rfl) (fun _ _ => rfl) (fun z => ?_), via_self]
  rw [via_self]
  by_cases a : ∃ r, z = .a r
  · obtain ⟨r, rfl⟩ := a; simp only [ask, Nat.reduceLeDiff, false_and, if_false]
  by_cases b : ∃ U k, z = .h (.rho U k)
  · obtain ⟨U, k, rfl⟩ := b; simp only [ask, read, Nat.reduceLeDiff, false_and, if_false]
  exact (ask_rest ld y (.inl rfl) s z (fun r e => a ⟨r, e⟩) fun U k e => b ⟨U, k, e⟩).1
def planted : (z : Low₀ T ⊕ Data G × Row G) → Low T (On T (Row G) z)
  | .inl (.inl (.a rho)) => if rho = y.1 then pure y.2.2 else base (.a rho)
  | .inl z => call z
  | .inr (p, U, k) => if U = p.2.1 then do
      let d ← each G.n fun j => if Honest j then pure 0 else base (.h (.coin p.1 j (k j)))
      if ∀ j, if Honest j then j ≠ G.W.h → k j = p.2.2.1 j else d j = p.2.2.2 j then pure (y.1, y.2.1)
      else cell (.toss (fun j => if Honest j ∧ j ≠ G.W.h then k j else 0) d)
    else cell (.rho U k)
theorem planted_plain (d) (z : Low₀ T) (h : plain z) : (mark d z).via (planted y) = call z := by
  rcases z with z | z <;> cases z <;> first | rfl | exact h.elim
theorem run_eleven (hh : Honest G.W.h) : run C' ld c B 11 (setX y init) = (whole C' ld c B).via (planted y) := by
  rw [whole, Common.via_bind, Common.via_serve]
  refine serve_setX c y (l := fun o s => (last c o s).via (planted y)) (fun x s => ?_) (fun o s => ?_) _ _
  · rw [host, via_via]
    refine answer_eq C' ld y s (.inr rfl) (planted_plain y _) (fun z => ?_) x
    by_cases a : ∃ r, z = .a r
    · obtain ⟨r, rfl⟩ := a; simp only [ask, Nat.reduceLeDiff, false_and, if_false, true_and, base, via_call, mark, planted]
    by_cases b : ∃ U k, z = .h (.rho U k)
    · obtain ⟨U, k, rfl⟩ := b
      simp only [ask, read, Nat.reduceLeDiff, false_and, if_false, true_and, data]
      rcases s.toss with _ | ⟨k', U', cs, ds⟩
      · rfl
      dsimp only; split
      · have e (j) (h : j ≠ G.W.h) : update k G.W.h 0 j = k j := update_of_ne h ..
        have e' (j) (h : ¬ Honest j) : update k G.W.h 0 j = k j := e j fun q => h (q ▸ hh)
        simp only [cell, via_call, mark, Option.map, planted]
        split
        · congr 1
          · congr 1; funext j; split
            · rfl
            · rw [e' j ‹_›]
          · funext d; congr 1
            · refine propext (forall_congr' fun j => ?_); split
              · exact imp_congr_right fun h => by rw [e j h]
              · rfl
            · congr 3; funext j; split
              · rw [e j ‹_ ∧ _›.2]
              · rfl
        · rfl
      · rfl
    have := ask_rest ld y (.inr rfl) s z (fun r e => a ⟨r, e⟩) fun U k e => b ⟨U, k, e⟩
    rw [this.1, via_plain (planted_plain y _) this.2]
  · rw [last, via_via, via_plain (planted_plain y _) (ending_plain c o s)]
def clean : Low₀ T ⊕ Data G × Row G → Prop | .inl z => ok none z | .inr c => c.2.2 G.W.h = 0
theorem mark_uses (d) (z : Low₀ T) (h : ok d z) : Uses (fun z => clean z ∧ At d z) (mark d z) := by
  rcases z with z | z
  · exact uses_call ⟨trivial, trivial⟩
  · cases z <;> first | exact uses_call ⟨h, trivial⟩ | skip
    cases d
    exacts [(Bool.false_ne_true h.1).elim, uses_call ⟨h.2, rfl⟩]
theorem host_uses (x) (s : Box' T) : Uses (fun z => clean z ∧ At (data s) z) (host C' ld x s) :=
  uses_via (answer_ok C' ld s x).1 (mark_uses _)
theorem last_uses (o) (s : Box' T) : Uses (fun z => clean z ∧ At (data s) z) (last c o s) :=
  uses_via (uses_mono (ending_plain c o s) (ok_plain _)) (mark_uses _)
theorem whole_clean : Uses clean (whole C' ld c B) :=
  uses_play (fun x s => uses_mono (host_uses C' ld x s) fun _ h => h.1) (fun o s => uses_mono (last_uses c o s) fun _ h => h.1) _ _
theorem whole_steady : Steady (whole C' ld c B) none :=
  steady_play data Inv (fun x s => uses_mono (host_uses C' ld x s) fun _ h => h.2) (fun x s => leaves_via _ (answer_ok C' ld s x).2)
    (fun o s => uses_mono (last_uses c o s) fun _ h => h.2) _ _ _ ⟨by simp [init], by simp [init]⟩ (by simp)
end Rime.Estimates.Repair.Still.Keygen.Toss
