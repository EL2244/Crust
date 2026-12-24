import Rime.Mldsa87.Masked.Proof.Sessions.EvenBase
import Rime.Proof.Tools.BoxSpec
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Share.Mk
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Mldsa87.MaskedForm.Masked (Wraps Req)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {α β : Type}
def _root_.Rime.Mldsa87.MaskedForm.Share.State.put (s : State ρ W) (σ : Sent ρ) : State ρ W := { s with kept := s.kept.put σ }
def signing (g : Group (Gs ρ W)) (i : Fin ρ.n) (E : PieceSet (Gs ρ W) → Pair) (k : Fin ρ.n → Key) (μ : Masking ρ W) (s : Link ρ W)
    (a : Tok ρ) (c : MaskedForm.Masked.Session ρ W) (sd : Fin ρ.n → Seed) : LK ρ W (Signed ρ W) := opening g c sd >>= fun o =>
  if ∀ j, (o j).1 = c.commits j then fun K => rest g i E k μ s a c (fun j => (o j).2) (K.sign (i, a, c, fun j => (o j).2))
  else pure (none, { s with other := none }, [])
variable (C' : PieceSet (Gs ρ W))
theorem plain_calls (p : Prog (Dealt.Ora (Sg ρ W)) Dealt.Ora.Ans α) :
    Law.Calls isMk (p.via fun z => sample z.law : L ρ W α) 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask z k ih => exact fun b _ => ih b
theorem plain_leaves {P : α → Prop} {p : Prog (Dealt.Ora (Sg ρ W)) Dealt.Ora.Ans α} (h : Leaves P p) :
    Leaves P (p.via fun z => sample z.law : L ρ W α) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact fun b => ih b (h b)
theorem leaves_map' {Q : Type} {R : Q → Type} {P : β → Prop} {p : Prog Q R α} {f : α → β} (h : Leaves (fun a => P (f a)) p) :
    Leaves P (f <$> p) := leaves_bind h fun _ x => x
def Quiet (x : Dealt.Call (Sg ρ W)) (s : State ρ W) : Prop := ∃ p : L ρ W (x.Reply × State ρ W),
  (∀ μ σ, answer C' (masked μ) x (s.put σ) = (fun r => (r.1, r.2.put σ)) <$> p) ∧ (∀ μ, answer C' (masked μ) x s = p) ∧
  Law.Calls isMk p 0 ∧
  Leaves (fun r => Later s.kept r.2.kept ∧ (r.2.base.group = s.base.group ∨ s.base.group = none)) p
def Loud (x : Dealt.Call (Sg ρ W)) (s : State ρ W) : Prop := ∃ G i E k l a c sd, ∃ φ : Signed ρ W × Kept ρ W → x.Reply × State ρ W,
  s.base.group = some G ∧ (∀ r, (φ r).2.kept = r.2 ∧ (φ r).2.base.group = some G) ∧
  (∀ r σ, φ (r.1, r.2.put σ) = ((φ r).1, (φ r).2.put σ)) ∧
  ∀ μ σ, answer C' (masked μ) x (s.put σ) = φ <$> signing G i E k μ l a c sd (s.kept.put σ)
theorem quiet_plain (x : Dealt.Call (Sg ρ W)) (s : State ρ W)
    (e : ∀ μ (s : State ρ W), answer C' (masked μ) x s =
      (fun r => (r.1, { s with base := r.2 })) <$> (Dealt.answer C' x s.base).via fun z => sample z.law)
    (h : Leaves (fun r => r.2.group = s.base.group ∨ s.base.group = none) (Dealt.answer C' x s.base)) : Quiet C' x s :=
  ⟨_, fun μ σ => by rw [e, Functor.map_map]; rfl, fun μ => e μ s, Law.calls_map.2 (plain_calls _),
    leaves_map' (leaves_weaken (plain_leaves h) fun _ x => ⟨.refl _, x⟩)⟩
theorem answer_split (x : Dealt.Call (Sg ρ W)) (s : State ρ W) : Quiet C' x s ∨ Loud C' x s := by
  cases x with
  | s x => exact .inl ⟨(·, s) <$> reads call true s.kept.cells x, fun μ σ => by rw [Functor.map_map]; rfl, fun _ => rfl,
      Law.calls_map.2 (reads_calls _ _), leaves_map _ fun _ => ⟨.refl _, .inl rfl⟩⟩
  | f y => exact .inl ⟨(·, s) <$> call (Low.f y), fun μ σ => by rw [Functor.map_map]; rfl, fun _ => rfl,
      Law.calls_map.2 (calls_call _ le_rfl), leaves_map _ fun _ => ⟨.refl _, .inl rfl⟩⟩
  | tries =>
    refine .inl (quiet_plain C' _ s (fun _ _ => rfl) ?_)
    simp only [Dealt.answer]; split_ifs
    exacts [leaves_map _ fun _ => .inl rfl, .inl rfl]
  | deal img =>
    refine .inl (quiet_plain C' _ s (fun _ _ => rfl) ?_)
    simp only [Dealt.answer]; split <;> exact .inl rfl
  | load i E k =>
    refine .inl (quiet_plain C' _ s (fun _ _ => rfl) ?_)
    simp only [Dealt.answer]; split
    · split_ifs <;> exact .inl rfl
    · exact .inl rfl
  | name gid vs =>
    refine .inl (quiet_plain C' _ s (fun _ _ => rfl) ?_)
    show _ ∨ _
    dsimp only; split
    · split_ifs with h
      exacts [.inr h.1, .inl rfl]
    · exact .inl rfl
  | request i l free x =>
    rcases hg : s.base.group with _ | G
    · exact .inl ⟨pure ((none, []), s), fun μ σ => by simp only [answer, State.put, hg]; rfl, fun μ => by simp only [answer, hg],
        trivial, .refl _, .inl rfl⟩
    rcases hs : s.base.shares i with _ | ⟨E, k⟩
    · exact .inl ⟨pure ((none, []), s), fun μ σ => by simp only [answer, State.put, hg, hs]; rfl,
        fun μ => by simp only [answer, hg, hs], trivial, .refl _, .inl rfl⟩
    let φ : (Option x.Rep × Link ρ W × List (Note (Gs ρ W))) × Kept ρ W → (Dealt.Call.request (T := Sg ρ W) i l free x).Reply × State ρ W :=
      fun r => ((r.1.1, r.1.2.2), ⟨{ s.base with log := r.1.2.2.map (i, ·) ++ s.base.log }, update s.links (i, l) r.1.2.1, r.2⟩)
    have e (μ σ) : answer C' (masked μ) (.request i l free x) (s.put σ) = φ <$> step (masked μ) G i E k
        (roomOf s.base G.gid free) (commits s.base.log) x (s.links (i, l)) (s.kept.put σ) := by
      simp only [answer, State.put, hg, hs, φ]
    have calm {p : LK ρ W _} (c : Calm p) (h : ∀ μ, step (masked μ) G i E k
        (roomOf s.base G.gid free) (commits s.base.log) x (s.links (i, l)) = p) : Quiet C' (.request i l free x) s :=
      ⟨φ <$> p s.kept, fun μ σ => by rw [e, h, c.frame, Functor.map_map, Functor.map_map]; rfl,
        fun μ => (e μ s.kept.sent).trans (by rw [h]; rfl), Law.calls_map.2 (c.calls _),
        leaves_map' (leaves_weaken (c.later _) fun _ x => ⟨x, .inl rfl⟩)⟩
    by_cases hx : ∀ u sd, x ≠ .sign u sd
    · exact .inl (calm (calm_step (μ := inner) G i E k _ _ x hx _) fun μ => step_same G i E k _ _ x hx _)
    push Not at hx
    obtain ⟨u, sd, rfl⟩ := hx
    obtain ⟨r, h⟩ | ⟨a, c, h⟩ := step_sign G i E k (roomOf s.base G.gid free) (commits s.base.log) u sd (s.links (i, l))
    · exact .inl (calm (.pure r) h)
    · exact .inr ⟨G, i, E, k, _, a, c, sd, φ, hg, fun r => ⟨rfl, hg⟩, fun _ _ => rfl, fun μ σ => by rw [e, h]; rfl⟩

abbrev Tb (ρ : Row) (W : World ρ.n) := Tab (Low.Ans (ρ := ρ) (W := W))
def hostL (even : Bool) (μ : Masking ρ W) (x : Dealt.Call (Sg ρ W)) (s : State ρ W × Tb ρ W) : PMF (x.Reply × State ρ W × Tb ρ W) :=
  (lazyT (Low.law even) (answer C' (masked μ) x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2)
def finL (even weak : Bool) (o : Dealt.Output) (s : State ρ W × Tb ρ W) : ℝ≥0∞ :=
  lazy (Low.law even) (final (masked inner) weak true o s.1) s.2 true
theorem valued_stored (T : Tools) (even weak : Bool) (μ : Masking ρ W) (B : Player ρ W) :
    ENNReal.ofReal ((stored C' even (masked μ) weak true).chance B) = avg (lazyT (Low.law even) begin fun _ => none) fun y =>
      Hop.val (hostL C' even μ) (finL even weak) (B y.1.1) (y.1.2, y.2) := by
  have e := (T.plays.1 _ · (Low.Ans (ρ := ρ) (W := W)) |>.1)
  have h : (stored C' even (masked μ) weak true).law = hostL C' even μ := by
    funext x s; exact congrArg (fun p => (lazyT (Low.law even) p s.2).map _) (e _ _)
  have f : (stored C' even (masked μ) weak true).fin = finL even weak := by
    funext o s; exact congrArg (fun p => lazy (Low.law even) p s.2 true) (e _ _)
  rw [T.valued, h, f]
  exact congrArg (fun p => avg (lazyT (Low.law even) p fun _ => none) _) (e _ _)
theorem begin_calls : Law.Calls isMk (begin : L ρ W (Dealt.Input (Gs ρ W) × State ρ W)) 0 := fun _ _ _ _ _ _ => trivial
theorem final_calls (weak o) (s : State ρ W) : Law.Calls isMk (final (masked inner) weak true o s) 0 := by
  unfold final; split_ifs
  · trivial
  · cases s.base.group with
    | none => trivial
    | some g => exact Law.calls_map.2 ((Calm.onF _).calls _)
end Rime.Mldsa87.MaskedForm.Share.Mk
