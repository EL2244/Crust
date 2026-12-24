import Common.Tools.Prog
import Rime.BoundSessions.Proof.Sessions.ShareHideLaw
import Rime.Proof.Oracle.Lifted.PadGame
open Common.Hop Common.PadGame
noncomputable section
namespace Rime.BoundSessions.Share
open Classical Function Shared.Games Common
open Rime.Masked (Wraps)
open Rime.BoundSessions.Share.Masked (Req)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n}
abbrev Cell (ρ : Row) : Stem ρ → Type := fun _ => Dig × Wraps ρ
abbrev SealCall (ρ : Row) := Hide.Call (Msg (Stem ρ)) (Stem ρ × Seed)
abbrev SealReply (ρ : Row) : SealCall ρ → Type := Hide.Call.Reply (Msg.Reply Seed (Cell ρ)) (Ans Seed (Cell ρ))
abbrev Both₂ (ρ : Row) (W : World ρ.n) : SealCall ρ ⊕ Low ρ W → Type := Two (SealReply ρ) Low.Ans
def toBox (c : SealCall ρ) : Prog _ (Both₂ ρ W) (SealReply ρ c) := call (Sum.inl c)
def toSide (z : Low ρ W) : Prog _ (Both₂ ρ W) z.Ans := call (Sum.inr z)
def sealing : Sim ρ W (Both₂ ρ W) where
  h := fun | .commit gid i sd, _ => toBox (.ask ((gid, i), sd)) | x, _ => toSide (.s x)
  f y := toSide (.f y)
  close A st n := do (← sample (nonces ρ)).elim (pure none) fun x => (fun r : Option (Dig × Wraps ρ) =>
    some ⟨n, x, 0, (r.getD 0).1, highs A x + (r.getD 0).2⟩) <$> toBox (.send (.close st n))
  shown a := (fun r : Option Seed => { a with sd := r.getD 0 }) <$> toBox (.send (.reveal a.n))
  mask i S a lab v K := (inner i S a lab v K).via toSide
variable (C' : PieceSet (Gs ρ W))
def toSeal (weak : Bool) : Layer (Dealt.Input (Gs ρ W)) (Dealt.Call.Reply (T := Sg ρ W)) Dealt.Output Unit (SealReply ρ) Bool :=
  ⟨State ρ W, Low ρ W, Low.Ans, Low.law false, fun _ => begin, answer C' sealing, final sealing weak false⟩
abbrev Under₂ (ρ : Row) (W : World ρ.n) := PadGame.Box Seed (Cell ρ) × Tab (Ans Seed (Cell ρ)) × Tab (Low.Ans (ρ := ρ) (W := W))
def sealHost (W : World ρ.n) (late : Bool) : Host (Both₂ ρ W) (Under₂ ρ W) :=
  beneath (fun _ => unif _) (Low.law false) (world (Y := Cell ρ) (fun _ => unif _) W.qC late)
theorem seal_chance (weak late : Bool) (B : Player ρ W) :
    chance (Y := Cell ρ) (fun _ => unif _) W.qC late ((toSeal C' weak).run B ()) =
      (avg (lawWith (sealHost W late) (play begin (answer C' sealing) (final sealing weak false) B) (.empty, fun _ => none, fun _ => none))
        fun r => if r.1 = true ∨ late = false ∧ ¬ r.2.1.shown.Nodup then 1 else 0).toReal := by
  unfold chance
  congr 1
  show lazy _ (_ <$> (Prod.fst <$> (play begin (answer C' sealing) (final sealing weak false) B).serve (keeps _) _).serve _ _) _ _ = _
  rw [map_eq_bind Prod.fst, show ∀ p f s, Prog.serve _ (p >>= f) s = _ from Law.serve_bind, lazy_map, lazy_eq_map]
  erw [lazyT_bind, law_beneath]
  simp only [PMF.bind_map, PMF.map_bind, PMF.bind_apply, avg]
  refine tsum_congr fun r => congrArg _ ?_
  show PMF.map _ (PMF.map _ (PMF.pure _)) _ = _
  simp only [PMF.pure_map, PMF.pure_apply, eq_iff_iff, true_iff]

def Low.isCm : Low ρ W → Bool | .s (.commit ..) => true | _ => false
def Synced (T : Tab (Low.Ans (ρ := ρ) (W := W))) (u : Under₂ ρ W) : Prop :=
  (∀ p, u.2.1 p = T (.s (.commit p.1.1 p.1.2 p.2))) ∧ ∀ z, ¬ z.isCm → u.2.2 z = T z
abbrev lowHost (ρ : Row) (W : World ρ.n) := lazyHost (Low.law (ρ := ρ) (W := W) false)
variable {late : Bool} {T : Tab (Low.Ans (ρ := ρ) (W := W))} {u : Under₂ ρ W}
theorem law_side (z : Low ρ W) : lawWith (sealHost W late) (toSide z) u =
    peek (Low.law false z) (u.2.2 z) u fun v => (u.1, u.2.1, update u.2.2 z (some v)) := by
  rw [toSide, law_call, sealHost, beneath, lazyT_call]; exact peek_map _ _ _ _ fun T => (u.1, u.2.1, T)
theorem law_low (z : Low ρ W) : lawWith (lowHost ρ W) (call z) T = peek (Low.law false z) (T z) T fun v => update T z (some v) := by
  rw [law_call]; exact lazyT_call ..
theorem Synced.side (s : Synced T u) (z : Low ρ W) (hz : ¬ z.isCm) (v : z.Ans) :
    Synced (update T z (some v)) (u.1, u.2.1, update u.2.2 z (some v)) := by
  refine ⟨fun p => ?_, fun y hy => ?_⟩
  · rw [update_of_ne (fun e => hz (by rw [← e]; rfl))]; exact s.1 p
  · by_cases e : y = z
    · subst e; simp only [update_self]
    · simp only [update_of_ne e]; exact s.2 y hy
theorem Synced.cm (s : Synced T u) (p : Stem ρ × Seed) (v : Dig × Wraps ρ) (B) :
    Synced (update T (.s (.commit p.1.1 p.1.2 p.2)) (some v)) (B, update u.2.1 p (some v), u.2.2) := by
  refine ⟨fun q => ?_, fun y hy => ?_⟩
  · by_cases e : q = p
    · subst e; simp only [update_self]
    · rw [update_of_ne (fun e' => e (by cases q; cases p; rename_i a _ b _; cases a; cases b; cases e'; rfl))]
      simp only [update_of_ne e]; exact s.1 q
  · rw [update_of_ne (fun e => hy (by rw [e]; rfl))]; exact s.2 y hy
theorem law_ask (p : Stem ρ × Seed) : lawWith (sealHost W late) (toBox (.ask p)) u = (u.1.cells p).elim
    (peek (unif _) (u.2.1 p) u fun v => (u.1, update u.2.1 p (some v), u.2.2)) fun v => .pure (v, u) := by
  rw [toBox, law_call, sealHost, beneath, world, lazyT_map]
  cases u.1.cells p with
  | some v => simp only [Option.elim, lazyT_pure, PMF.pure_map]
  | none =>
    rw [Option.elim, Option.elim, lazyT_call, PMF.map_comp, ← peek_map _ _ u.2.1 _ fun T => (u.1, T, u.2.2)]
    congr! 4
theorem law_close (st : Stem ρ) {n : ℕ} (h1 : u.1.next ≤ n) (h2 : n < W.qC) :
    lawWith (sealHost W late) (toBox (.send (.close st n))) u = (unif Seed).bind fun sd =>
      (if late then peek (unif _) none u.2.1 (fun _ => u.2.1) else peek (unif _) (u.2.1 (st, sd)) u.2.1 fun v => update u.2.1 (st, sd) (some v)).map
        fun r => (some r.1, { u.1 with next := n + 1, made := update u.1.made n (some ⟨st, sd, r.1⟩) }, r.2, u.2.2) := by
  rw [toBox, law_call, sealHost, beneath, world, if_pos ⟨h1, h2⟩]
  erw [lazyT_draw]
  rw [PMF.map_bind]
  refine congrArg _ (funext fun sd => ?_)
  cases late
  · simp only [Bool.false_eq_true, if_false]
    refine Eq.trans (congrArg (PMF.map _) (lazyT_bind (call (st, sd)) _ _)) ?_
    rw [PMF.map_bind, lazyT_call, PMF.map]
    congr! 4
    rw [lazyT_pure, PMF.pure_map]; rfl
  · simp only [if_true]
    refine Eq.trans (congrArg (PMF.map _) (lazyT_draw _ _ _)) ?_
    rw [PMF.map_bind, peek, Option.elim, PMF.map_comp]
    exact congrArg _ (funext fun r => Eq.trans (PMF.pure_map _ (_, _)) rfl)
theorem law_reveal {n : ℕ} {st sd v} (e : u.1.made n = some ⟨st, sd, v⟩) :
    lawWith (sealHost W late) (toBox (.send (.reveal n))) u = (if late then unif Seed else .pure sd).map fun sd =>
      (some sd, { u.1 with made := update u.1.made n none, shown := (st, sd) :: u.1.shown
                           cells := if late then update u.1.cells (st, sd) (some v) else u.1.cells }, u.2) := by
  rw [toBox, law_call, sealHost, beneath, world, e]
  cases late
  · simp only [Option.elim, Bool.false_eq_true, if_false, PMF.pure_map]; exact PMF.pure_map ..
  · simp only [Option.elim, if_true]
    erw [lazyT_draw]
    rw [PMF.map_bind]
    exact congrArg _ (funext fun sd => Eq.trans (PMF.pure_map _ (_, _)) (congrArg PMF.pure (by congr!)))
theorem avg_peek {Y σ σ' : Type} {μ : PMF Y} {o : Option Y} {t : σ} {t' : σ'} {a : Y → σ} {a' : Y → σ'} {G : Y × σ → ℝ≥0∞}
    {G' : Y × σ' → ℝ≥0∞} (old : ∀ v, G (v, t) ≤ G' (v, t')) (new : ∀ v, G (v, a v) ≤ G' (v, a' v)) :
    avg (peek μ o t a) G ≤ avg (peek μ o t' a') G' := by
  cases o with
  | some v => exact (avg_pure _ G).le.trans ((old v).trans (avg_pure _ G').ge)
  | none => simp only [peek, Option.elim, avg_map']; exact avg_le_avg _ fun v _ => new v
theorem side_le (s : Synced T u) (z : Low ρ W) (hz : ¬ z.isCm) :
    Le (lowHost ρ W) (sealHost W late) (call z) T (toSide z) u fun a T' a' u' => a' = a ∧ Synced T' u' ∧ u'.1 = u.1 :=
  Le.peek (law_low z) (by rw [law_side, s.2 z hz]) (fun _ => ⟨rfl, s, rfl⟩) fun v _ => ⟨rfl, s.side z hz v, rfl⟩
theorem side_ge (s : Synced T u) (z : Low ρ W) (hz : ¬ z.isCm) :
    Le (sealHost W late) (lowHost ρ W) (toSide z) u (call z) T fun a u' a' T' => a' = a ∧ Synced T' u' ∧ u'.1 = u.1 :=
  Le.peek (by rw [law_side, s.2 z hz]) (law_low z) (fun _ => ⟨rfl, s, rfl⟩) fun v _ => ⟨rfl, s.side z hz v, rfl⟩
theorem mk_not_cm {z : Low ρ W} (h : z.isMk) : ¬ z.isCm := by cases z <;> simp_all [Low.isMk, Low.isCm]
end Rime.BoundSessions.Share
