import Rime.BoundSessions.Proof.Agreement.Sessions.Guess
import Rime.BoundSessions.Proof.Sessions.LoosenForm
import Rime.Proof.Functions
import Rime.Proof.KeyGeneration.KemClosed
import Rime.Proof.OpenSessions.StreamVia
open Common.Hop
noncomputable section
namespace Rime.BoundSessions.Agreement.Sessions
open Classical Shared.Games Shared.GamesRime Common Rime.Tool Rime.BoundSessions.Loosen
open Function (update Involutive)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n}

def mark : Use → Option (ℕ × Dig)
  | .tag c l => if c = 2 ∨ c = 3 then none else some (c, l) | .sd l => some (2, l) | .rnd l => some (3, l) | _ => none
def headUse (c : ℕ) (l : Dig) : Use := if c = 2 then .sd l else if c = 3 then .rnd l else .tag c l
theorem mark_head (c : ℕ) (l : Dig) : mark (headUse c l) = some (c, l) := by
  unfold headUse; split_ifs with h h' <;> simp_all [mark]
def put {m : ℕ} (k : Key) (v : B m) : B m := fun i => if h : i.val < 32 then k ⟨i, h⟩ else v i
def patch : (u : Use) → Key → u.Ans → u.Ans
  | .tag c _, k, v => if c = 2 ∨ c = 3 then v else put k v | .sd _, k, v => put k v | .rnd _, k, v => put k v
  | .id .., _, v | .nonce _, _, v | .mask .., _, v | .coins _, _, v | .piece _, _, v | .seeds _, _, v | .dither _, _, v => v
theorem put_law {m : ℕ} (h : 32 ≤ m) : ((unif Key).bind fun k => (unif (B m)).map (k, ·)).map (fun y => put y.1 y.2) = unif (B m) := by
  let e : Key × B m → Key × B m := fun y => (fun i => y.2 ⟨i, by omega⟩, put y.1 y.2)
  have inv : Involutive e := fun y => Prod.ext (funext fun i => by simp [e, put]) (funext fun i => by
    simp only [e, put]; split_ifs <;> rfl)
  have pair : ((unif Key).bind fun k => (unif (B m)).map (k, ·)) = unif (Key × B m) := (Keygen.Kem.unif_pair ..).symm
  have snd : (unif (Key × B m)).map Prod.snd = unif (B m) := by
    rw [← pair, PMF.map_bind]; simp only [PMF.map_comp]
    exact (congrArg _ (funext fun _ => PMF.map_id _)).trans (PMF.bind_const _ _)
  rw [pair, ← snd]
  conv_rhs => rw [← unif_map_invol inv, PMF.map_comp]
  rfl
theorem patch_law (u : Use) : ((unif Key).bind fun k => u.law.map (k, ·)).map (fun y => patch u y.1 y.2) = u.law := by
  have same : ((unif Key).bind fun k => u.law.map (k, ·)).map (fun y : Key × u.Ans => y.2) = u.law := by
    rw [PMF.map_bind]; simp only [PMF.map_comp]
    exact (congrArg _ (funext fun _ => PMF.map_id _)).trans (PMF.bind_const _ _)
  cases u with
  | tag c l =>
    by_cases h : c = 2 ∨ c = 3
    · simp only [patch, if_pos h]; exact same
    · simp only [patch, if_neg h]; exact put_law (by omega)
  | sd l => exact put_law (by omega)
  | rnd l => exact put_law (by omega)
  | _ => exact same
theorem patch_plain {u : Use} (h : tagUse u = false) (k v) : patch u k v = v := by cases u <;> first | rfl | cases h

abbrev X (ρ : Row) := Fin ρ.n × Fin ρ.n × Use
abbrev Z (ρ : Row) (W : World ρ.n) := Low (Dealt.Ora (Upper ρ W)) (X ρ)
abbrev V (ρ : Row) (W : World ρ.n) : Z ρ W → Type := Ans Dealt.Ora.Ans fun x : X ρ => x.2.2.Ans
abbrev ν (ρ : Row) (W : World ρ.n) : (z : Z ρ W) → PMF (V ρ W z) := law Dealt.Ora.law fun x : X ρ => x.2.2.law
def route (keep : Use → Prop) : (z : Dealt.Ora (Upper ρ W)) → Prog (Z ρ W) (V ρ W) z.Ans
  | .pair a b u => if keep u then .ask (head (a, b, u)) fun k => .ask (.inr (.inr (a, b, u))) fun v => .ret (patch u k v)
      else .ask (.inr (.inr (a, b, u))) fun v => .ret (patch u 0 v)
  | .s x => .ask (.inl (.s x)) .ret | .f y => .ask (.inl (.f y)) .ret | .own i u => .ask (.inl (.own i u)) .ret
def spot' : Dealt.Ora (Upper ρ W) → Dealt.Ora (Upper ρ W) ⊕ X ρ
  | .pair a b u => .inr (a, b, u) | .s x => .inl (.s x) | .f y => .inl (.f y) | .own i u => .inl (.own i u)
def read' : (z : Dealt.Ora (Upper ρ W)) → Two Dealt.Ora.Ans (fun x : X ρ => Key × x.2.2.Ans) (spot' z) → z.Ans
  | .pair _ _ u, y => patch u y.1 y.2 | .s _, v | .f _, v | .own .., v => v
theorem lazy_all {β : Type} (p : Prog (Dealt.Ora (Upper ρ W)) Dealt.Ora.Ans β) :
    lazy (ν ρ W) (p.via (route fun _ => True)) (fun _ => none) = lazy Dealt.Ora.law p fun _ => none := by
  have a := tools.tables.1 _ _ β _ _ Dealt.Ora.law (laws Dealt.Ora.law fun x : X ρ => (unif Key).bind fun k => x.2.2.law.map (k, ·))
    (spot' (ρ := ρ) (W := W)) read' p (by intro a b h; cases a <;> cases b <;> simp_all [spot'])
    fun z => by cases z <;> first | exact patch_law _ | exact PMF.map_id _
  rw [← a, ← tools.tables.2.2.1, Sess.via_via]
  congr 2; funext z
  cases z <;> first | exact if_pos trivial | rfl
instance (z : Z ρ W) : Countable (V ρ W z) := by
  rcases z with (x | y | ⟨i, u⟩ | ⟨i, j, u⟩) | x | ⟨i, j, u⟩
  · cases x <;> dsimp only [V, Ans, Two, Dealt.Ora.Ans, Signer.A, Masked.Point.Ans] <;> infer_instance
  · dsimp only [V, Ans, Two, Dealt.Ora.Ans]; infer_instance
  · exact countable_use u
  · exact countable_use u
  · dsimp only [V, Ans, Two]; infer_instance
  · exact countable_use u
theorem noDraw_route (keep) (z : Dealt.Ora (Upper ρ W)) : NoDraw (route keep z) := by
  cases z with
  | pair a b u => rw [route]; split_ifs; exacts [fun _ _ => trivial, fun _ => trivial]
  | _ => exact fun _ => trivial
theorem route_keeps (keep : Use → Prop) {β : Type} (p : Prog (Dealt.Ora (Upper ρ W)) Dealt.Ora.Ans β) :
    Law.Calls (fun z => decide (∃ x : X ρ, z = head x ∧ ¬ keep x.2.2)) (p.via (route keep)) 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask z k ih =>
    refine calls_add (n := 0) (m := 0) (p := route keep z) ?_ ih
    cases z with
    | pair a b u =>
      rw [route]; split_ifs with h
      · exact ⟨by simp [h], fun _ => ⟨by simp, fun _ => trivial⟩⟩
      · exact ⟨by simp, fun _ => trivial⟩
    | _ => exact ⟨by simp, fun _ => trivial⟩

variable (g : (z : Z ρ W) → V ρ W z)
def pulled (keep : Use → Prop) : (z : Dealt.Ora (Upper ρ W)) → z.Ans := fun z => eval g (route keep z)
theorem fixed_routed (keep) {β : Type} (p : Prog (Dealt.Ora (Upper ρ W)) Dealt.Ora.Ans β) :
    fixed g (p.via (route keep)) = fixed (pulled g keep) p := Recorded.fixed_via (noDraw_route keep) p
def answers (keep : Use → Prop) (i : Fin ρ.n) (k : Fin ρ.n → Key) : Answers ρ W :=
  fun x => eval (pulled g keep) (Dealt.serves (T := Upper ρ W) i k x)
theorem pulled_pair (keep) (a b u) : pulled g keep (.pair a b u) =
    patch u (if keep u then g (head (a, b, u)) else 0) (g (.inr (.inr (a, b, u)))) := by
  unfold pulled; rw [route]; split_ifs <;> rfl
theorem answers_honest (keep) (i k) {j : Fin ρ.n} (h : j ≠ i ∧ j ∉ W.C) (u) : answers g keep i k (.pair j u) =
    patch u (if keep u then g (head (min i j, max i j, u)) else 0) (g (.inr (.inr (min i j, max i j, u)))) := by
  simp only [answers, Dealt.serves]
  rw [if_pos ⟨trivial, h.1, h.2⟩]; exact pulled_pair ..
theorem answers_other (keep) (i k) {j : Fin ρ.n} (h : ¬ (j ≠ i ∧ j ∉ W.C)) (u) : answers g keep i k (.pair j u) = W.prf.use (k j) u := by
  simp only [answers, Dealt.serves]
  rw [if_neg fun e => h ⟨e.2.1, e.2.2⟩]; rfl
theorem answers_plain (keep keep') (i k) (x) (h : isTag x = false) : answers g keep i k x = answers g keep' i k x := by
  rcases x with x | y | u | ⟨j, u⟩
  · rfl
  · rfl
  · rfl
  · by_cases e : j ≠ i ∧ j ∉ W.C
    · rw [answers_honest g _ i k e, answers_honest g _ i k e, patch_plain h, patch_plain h]
    · rw [answers_other g _ i k e, answers_other g _ i k e]
theorem tag_honest (i k) {j : Fin ρ.n} (h : j ≠ i ∧ j ∉ W.C) (c l) : ∃ y : B 80, ∀ keep : Use → Prop,
    eval (answers g keep i k) (Masked.tag (Masked.pair j) c l) =
      put (if keep (headUse c l) then g (head (min i j, max i j, headUse c l)) else 0) y := by
  have at' (keep u) : eval (answers g keep i k) (Masked.pair (ρ := ρ) (W := W) j u) = _ := answers_honest g keep i k h u
  by_cases c2 : c = 2
  · subst c2
    refine ⟨Masked.join (g (.inr (.inr (min i j, max i j, .tag 2 l)))) (g (.inr (.inr (min i j, max i j, .sd l))) : Seed), fun keep => ?_⟩
    simp only [Masked.tag, eval_bind, if_true, eval_map, at', patch, headUse, true_or]
    funext b; simp only [Masked.join, put]; split_ifs <;> first | rfl | omega
  by_cases c3 : c = 3
  · subst c3
    refine ⟨Masked.join (g (.inr (.inr (min i j, max i j, .tag 3 l)))) (0 : Key), fun keep => ?_⟩
    simp only [Masked.tag, eval_bind, if_neg c2, if_true, eval_map, at', patch, headUse, or_true]
    funext b; simp only [Masked.join, put]; split_ifs <;> first | rfl | omega
  · have e : headUse c l = .tag c l := by simp [headUse, c2, c3]
    refine ⟨g (.inr (.inr (min i j, max i j, .tag c l))), fun keep => ?_⟩
    rw [e]
    simp only [Masked.tag, eval_bind, eval_pure, at', patch, c2, c3, or_self, if_false]
theorem tag_other (keep keep') (i k) {j : Fin ρ.n} (h : ¬ (j ≠ i ∧ j ∉ W.C)) (c l) :
    eval (answers g keep i k) (Masked.tag (Masked.pair j) c l) = eval (answers g keep' i k) (Masked.tag (Masked.pair j) c l) := by
  have at' (keep u) : eval (answers g keep i k) (Masked.pair (ρ := ρ) (W := W) j u) = _ := answers_other g keep i k h u
  simp only [Masked.tag, eval_bind, apply_ite (eval _), eval_map, eval_pure, at']
theorem take_put (k : Key) (y : B 80) : (put k y).take 32 = k := funext fun i => by
  have := i.2; simp [B.take, B.slice, put, show i.val < 80 by omega]
theorem drop_put (k : Key) (y : B 80) : (put k y).drop 32 48 = y.drop 32 48 := funext fun i => by simp [B.drop, B.slice, put]
theorem put_put (k k' : Key) (y : B 80) : put k (put k' y) = put k y := funext fun i => by simp only [put]; split_ifs <;> rfl
end Rime.BoundSessions.Agreement.Sessions
