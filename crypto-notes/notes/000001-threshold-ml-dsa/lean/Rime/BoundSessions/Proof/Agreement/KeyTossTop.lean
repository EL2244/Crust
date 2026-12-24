import Rime.BoundSessions.Proof.Agreement.KeyCountGame
import Rime.BoundSessions.Proof.Agreement.KeyTossEnds
import Rime.BoundSessions.Proof.KeyGeneration.TossTop
open Common.Hop
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.Keygen (Box' Cost Cost.le Fit calls cost_call cost_ite cost_pure width work)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.BoundSessions.Keygen (Op Op.Reply Op.isOra W answer answer_calls ask serve start step)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen.Toss
export Rime.Keygen.Toss (Fun Pnt Spot chance_join data init skip)
end Rime.BoundSessions.Agreement.Keygen.Toss
namespace Rime.BoundSessions.Agreement.Keygen.Toss
export Rime.BoundSessions.Keygen.Toss (On Player Side ask_once calls_both host law mark mark_call through toward weigh_toward world_false world_true worth)
end Rime.BoundSessions.Agreement.Keygen.Toss
noncomputable section
set_option exponentiation.threshold 600
namespace Rime.BoundSessions.Agreement.Keygen.Toss
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} (C' : PieceSet G) (ld : Party G) (c : Event) (j : Party G) (L : List (Party G))
def toFactor : Layer Unit (Op.Reply (T := T)) (Option Dealt.Output) Unit (fun _ : Pnt => Dig × Fun G) Bool where
  σ := Box' T
  Z := Side T
  V := On T (Spot G)
  ν := law T _
  first _ := pure ((), init)
  host x s := (host C' ld x s).via (toward j L)
  last o s := (last c o s).via (toward j L)
theorem profile {n : ℕ} (h : L.length ≤ n) (h' : 1 ≤ n) :
    (toFactor (T := T) C' ld c j L).Profile Op.isOra (fun _ => true) (n + ·) := by
  intro x s hx
  cases x <;> first | exact (Bool.false_ne_true hx).elim | skip
  rename_i z
  refine ⟨((ask C' ld 10 s z).via (mark (data s))).via (toward j L), by simp only [toFactor, host, answer, Common.via_map]; rfl, fun k => ?_⟩
  have p := ask_once C' ld s z
  generalize ask C' ld 10 s z = q at p
  rcases q with a | _ | ⟨y, f⟩
  · trivial
  · exact p.elim
  obtain ⟨z', e, m⟩ := mark_call (data s) y
  simp only [Prog.via, m, Prog.bind]
  refine weigh_bind (m := 0) (weigh_toward j L h h' z') fun v => ?_
  have := p.2.2 (e v)
  rcases hf : f (e v) with a | _ | _ <;> rw [hf] at this
  exacts [trivial, this.elim, absurd this.2.1 (by simp)]
theorem ending_calls (w : ℕ) (o) (s : Box' T) : Law.Calls (fun _ => true) (ending c o s) (work G w) := by
  refine Cost.le (cost_ite (cost_pure _) (cost_ite (m := 14) (cost_pure _) ?_)) (by
    have : 1 ≤ (G.width + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    simp only [work]; omega)
  split
  · exact cost_verdict (fun _ => cost_call _) ..
  · exact (cost_pure _).le (Nat.zero_le _)
theorem step (tl : Tools) {w M : ℕ} (fit : Fit T C' ld w) {B : Player T} {v : Gains} (hv : v.Bounds Op.isOra B) (hM : Sends Op.isOra B M)
    (hj : j ∉ L) (h : L.length < G.W.C.card) : (worth (whole C' ld c B) L).toReal ≤
      (worth (whole C' ld c B) (j :: L)).toReal + v.factor (width G) (calls G w M) (2 ^ 512) := by
  have w2 : 2 ≤ width G := le_max_left ..
  have wl : G.W.C.card + 1 ≤ width G := le_max_right ..
  have st : (toFactor (T := T) C' ld c j L).Steps Op.isOra (onBelow fun _ => true) (fun _ => True) (work G w) :=
    ⟨fun _ => trivial, fun x s _ _ => spends_of (calls_both j L _ (answer_calls fit 10 x s)) (leaves_true _),
      fun o s _ => calls_both j L _ (ending_calls c w o s)⟩
  have b := (tl.passes _ _ _ _ _ _ _ _ _ _ _ _ (profile (T := T) C' ld c j L (n := width G - 1) (by omega) (by omega))).1
  have f := tl.factors Pnt Unit Dig (fun _ => Fun G) (fun _ => ()) _ _ (2 ^ 512) false (by positivity) (by simp)
    (b ⟨init⟩ B v _ ((tl.owns _ _ _ _ _ _ _ _ _ _ _ B M hM).1 _ _ st) hv)
  have e : ((B ()).serve (toFactor (T := T) C' ld c j L).host init >>= fun y => (toFactor C' ld c j L).last y.1 y.2) =
      (whole C' ld c B).via (toward j L) := by rw [whole, Common.via_bind (toward j L), Common.via_serve]; rfl
  have a := chance_join (toFactor (T := T) C' ld c j L) (Vb := fun _ => Dig × Fun G) (fun _ => unif _) call init rfl B
  rw [e] at a
  rw [← world_false fit.count tl _ hj, ← world_true fit.count tl _ hj]
  refine a.symm.trans_le (f.trans_eq (congrArg₂ _ ((chance_join _ _ _ init rfl B).trans ?_) ?_))
  · rw [e]; congr 3; funext z; cases z <;> rfl
  simp only [Gains.under, zero_add, one_mul, Nat.sub_add_cancel (show 1 ≤ width G by omega), calls]
theorem steps (tl : Tools) {w M : ℕ} (fit : Fit T C' ld w) {B : Player T} {v : Gains} (hv : v.Bounds Op.isOra B) (hM : Sends Op.isOra B M)
    (n : L.Nodup) (h : L.length ≤ G.W.C.card) : (worth (whole C' ld c B) []).toReal ≤
      (worth (whole C' ld c B) L).toReal + L.length * v.factor (width G) (calls G w M) (2 ^ 512) := by
  induction L with
  | nil => simp
  | cons j L ih =>
    have := step C' ld c j L tl fit hv hM (List.nodup_cons.1 n).1 h
    have := ih (List.nodup_cons.1 n).2 (Nat.le_of_succ_le h)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; linarith
end Rime.BoundSessions.Agreement.Keygen.Toss
namespace Rime.BoundSessions.Agreement.Keygen
open Rime.BoundSessions.Agreement.Keygen.Toss in
theorem tosses (tl : Tools) : Tosses := fun G T c C' ld w B v M fit hv hM => by
  have := steps C' ld c G.W.C.toList tl fit hv hM (Finset.nodup_toList _) (Finset.length_toList _).le
  rw [Finset.length_toList, finish C' ld c B tl fit.count (L := G.W.C.toList) fun j => by simp [Honest]] at this
  simpa only [chance_boxed, run_ten, run_eleven C' ld c _ B fit.honest, avg_const, Toss.start C' ld c B tl] using this
end Rime.BoundSessions.Agreement.Keygen
