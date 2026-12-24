import Rime.Estimates.Proof.KeyGeneration.CountGame
import Rime.Estimates.Repair.Proof.KeyGeneration.CountBox
import Rime.Estimates.Repair.Proof.KeyGeneration.TossEnds
open Common.Hop
noncomputable section
set_option exponentiation.threshold 600
namespace Rime.Estimates.Repair.Still.Keygen.Toss
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} (C' : PieceSet G) (ld : Party G) (c : Win) (j : Party G) (L : List (Party G))
def toFactor : Layer Unit (Op.Reply (T := T)) (Option Dealt.Output) Unit (fun _ : Pnt => Coin × Fun G) Bool where
  σ := Box' T
  Z := Side T
  V := On T (Spot G)
  ν := law T _
  first _ := pure ((), init)
  host x s := (host C' ld x s).via (toward j L)
  last o s := (last c o s).via (toward j L)
theorem weigh_digs {k : ℕ} (f : Party G → Low₀ T) (m : (i : Party G) → Below T (f i) → Coin) :
    Weigh (fun _ => true) k (digs (fun i => m i <$> side (T := T) (.inl (f i))) L) L.length := by
  induction L with
  | nil => trivial
  | cons j L ih => exact weigh_bind ih fun _ => weigh_map _ (weigh_map _ (weigh_side _ le_rfl))
theorem weigh_toward {k n : ℕ} (h : L.length ≤ n) (h' : 1 ≤ n) (z) : Weigh (fun _ => true) k (toward (T := T) j L z) (n + k) := by
  rcases z with z | ⟨p, U, x⟩
  · rcases cases_low z with ⟨pid, i, x, rfl⟩ | e
    · simp only [toward]; split
      exacts [weigh_map _ (weigh_below rfl (by omega)), weigh_side _ (by omega)]
    · rw [toward_other j L e]; exact weigh_side _ (by omega)
  · simp only [toward]; split
    · exact weigh_mono (weigh_bind (weigh_digs L (fun i => coin p.1 i (x i)) fun _ => id)
        fun _ => weigh_map _ (weigh_below rfl le_rfl)) (by omega)
    · exact weigh_side _ (by omega)
theorem calls_toward (z) : Law.Calls (onBelow fun _ => true) (toward (T := T) j L z) 1 := by
  have d (f : Party G → Toward T Coin) (h : ∀ i, Law.Calls (onBelow fun _ => true) (f i) 0) : Law.Calls (onBelow fun _ => true) (digs f L) 0 := by
    induction L with
    | nil => trivial
    | cons j L ih => exact calls_add (n := 0) (m := 0) ih fun _ => calls_add (n := 0) (m := 0) (h j) fun _ => trivial
  rcases z with z | ⟨p, U, x⟩
  · rcases cases_low z with ⟨pid, i, x, rfl⟩ | e
    · simp only [toward]; split
      exacts [calls_add (m := 0) (calls_one _) fun _ => trivial, calls_one _]
    · rw [toward_other j L e]; exact calls_one _
  · simp only [toward]; split
    · exact calls_add (n := 0) (d _ fun _ => calls_call _ le_rfl) fun _ => Law.calls_map.2 (calls_one _)
    · exact calls_one _
theorem mark_call (d) (z : Low₀ T) : ∃ (z' : _) (e : On T (Row G) z' → Below T z), mark d z = Prog.ask z' fun v => .ret (e v) := by
  rcases cases_rho z with ⟨U, k, rfl⟩ | h
  · rcases d with _ | p
    exacts [⟨.inl (.inr (.rho U k)), id, rfl⟩, ⟨.inr (p, U, k), id, rfl⟩]
  · exact ⟨.inl z, id, h d⟩
theorem ask_once (s : Box' T) (z : Ora T) : Law.Plain (fun _ => true) (ask ld 10 s z) 1 := by
  have o (z) : Law.Plain (fun _ => true) (call z : Low T _) 1 := ⟨rfl, one_pos, fun _ => trivial⟩
  cases z with
  | h x =>
    cases x with
    | coin | dealDigest | pieceKey | partyKey | rho | image =>
      simp only [ask, read, readHid, Stem.plain, readImage, Nat.reduceLeDiff, false_and, if_false]; (repeat' split) <;> first | exact o _ | trivial
    | _ => exact o _
  | a => simp only [ask, Nat.reduceLeDiff, false_and, if_false]; exact o _
  | _ => exact o _
theorem profile {n : ℕ} (h : L.length ≤ n) (h' : 1 ≤ n) :
    (toFactor (T := T) C' ld c j L).Profile Op.isOra (fun _ => true) (n + ·) := by
  intro x s hx
  cases x <;> first | exact (Bool.false_ne_true hx).elim | skip
  rename_i z
  refine ⟨((ask ld 10 s z).via (mark (data s))).via (toward j L), by simp only [toFactor, host, answer, Common.via_map]; rfl, fun k => ?_⟩
  have p := ask_once ld s z
  generalize ask ld 10 s z = q at p
  rcases q with a | _ | ⟨y, f⟩
  · trivial
  · exact p.elim
  obtain ⟨z', e, m⟩ := mark_call (data s) y
  simp only [Prog.via, m, Prog.bind]
  refine weigh_bind (m := 0) (weigh_toward j L h h' z') fun v => ?_
  have := p.2.2 (e v)
  rcases hf : f (e v) with a | _ | _ <;> rw [hf] at this
  exacts [trivial, this.elim, absurd this.2.1 (by simp)]
theorem calls_both {α : Type} {p : Low T α} {n : ℕ} (d) (h : Law.Calls (fun _ => true) p n) :
    Law.Calls (onBelow fun _ => true) ((p.via (mark d)).via (toward j L)) n := by
  have := calls_via (k := 1) (calls_via (c' := fun _ => true) (k := 1) (r := mark d) h fun z => by
    obtain ⟨z', e, m⟩ := mark_call d z; rw [m]; exact ⟨le_rfl, fun _ => trivial⟩) (calls_toward j L)
  simpa using this
theorem ending_calls (w : ℕ) (o) (s : Box' T) : Law.Calls (fun _ => true) (ending c o s) (work G w) := by
  refine Estimates.Keygen.Cost.le (Estimates.Keygen.cost_ite (Estimates.Keygen.cost_pure _) (Estimates.Keygen.cost_ite (m := 14) (Estimates.Keygen.cost_pure _) ?_)) (by
    have : 1 ≤ (G.width + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    simp only [work]; omega)
  split
  · have h : ∀ y, Estimates.Keygen.Cost (base (T := T) (.f y)) 1 := fun y => Estimates.Keygen.cost_call (Sum.inl (Ora.f y))
    exact Estimates.Keygen.cost_bind (Keygen.cost_pointOf h ..) fun _ =>
      Estimates.Keygen.cost_bind (Keygen.cost_pointOf h ..) fun _ => Estimates.Keygen.cost_pure _
  · exact (Estimates.Keygen.cost_pure _).le (Nat.zero_le _)
theorem answer_calls_ten {w : ℕ} (fit : Fit T C' ld w) (x : Op T) (s : Box' T) :
    Law.Calls (fun _ => true) (answer C' ld 10 x s) (work G w) := answer_calls fit 10 x s
theorem step (tl : Tools) {w M : ℕ} (fit : Fit T C' ld w) {B : Player T} {v : Gains} (hv : v.Bounds Op.isOra B) (hM : Sends Op.isOra B M)
    (hj : j ∉ L) (h : L.length < G.W.C.card) : (worth (whole C' ld c B) L).toReal ≤
      (worth (whole C' ld c B) (j :: L)).toReal + v.factor (width G) (calls G w M) (2 ^ 512) := by
  have w2 : 2 ≤ width G := le_max_left ..
  have wl : G.W.C.card + 1 ≤ width G := le_max_right ..
  have st : (toFactor (T := T) C' ld c j L).Steps Op.isOra (onBelow fun _ => true) (fun _ => True) (work G w) :=
    ⟨fun _ => trivial, fun x s _ _ => spends_of (calls_both j L _ (answer_calls_ten C' ld fit x s)) (leaves_true _),
      fun o s _ => calls_both j L _ (ending_calls c w o s)⟩
  have b := (tl.passes _ _ _ _ _ _ _ _ _ _ _ _ (profile (T := T) C' ld c j L (n := width G - 1) (by omega) (by omega))).1
  have f := tl.factors Pnt Unit Coin (fun _ => Fun G) (fun _ => ()) _ _ (2 ^ 512) false (by positivity) (by simp)
    (b ⟨init⟩ B v _ ((tl.owns _ _ _ _ _ _ _ _ _ _ _ B M hM).1 _ _ st) hv)
  have e : ((B ()).serve (toFactor (T := T) C' ld c j L).host init >>= fun y => (toFactor C' ld c j L).last y.1 y.2) =
      (whole C' ld c B).via (toward j L) := by rw [whole, Common.via_bind (toward j L), Common.via_serve]; rfl
  have a := chance_join (toFactor (T := T) C' ld c j L) (Vb := fun _ => Coin × Fun G) (fun _ => unif _) call init rfl B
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
end Rime.Estimates.Repair.Still.Keygen.Toss
namespace Rime.Estimates.Repair.Still.Keygen
open Rime.Estimates.Repair.Still.Keygen.Toss in
theorem tosses (tl : Tools) : Tosses := fun G T c C' ld w B v M fit hv hM => by
  have := steps C' ld c G.W.C.toList tl fit hv hM (Finset.nodup_toList _) (Finset.length_toList _).le
  rw [Finset.length_toList, finish C' ld c B tl fit.count (L := G.W.C.toList) fun j => by simp [Honest]] at this
  simpa only [chance_boxed, run_ten, run_eleven C' ld c _ B fit.honest, avg_const, Toss.start C' ld c B tl] using this
end Rime.Estimates.Repair.Still.Keygen
