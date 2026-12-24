import Rime.Mldsa87.Proof.Stamped.SplitBase
open Common.Hop Rime.Mldsa87.Stamped
noncomputable section
namespace Rime.Mldsa87.Share.Cnt
open Classical Function Shared.Games Common
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {α : Type} (C' : PieceSet (Gs ρ W))
abbrev O (ρ : Row) (W : World ρ.n) := Prog (Dealt.Ora (Sg ρ W)) Dealt.Ora.Ans

theorem map_map' {Q β γ : Type} {R : Q → Type} (f : α → β) (g : β → γ) (p : Prog Q R α) :
    g <$> (f <$> p) = (fun a => g (f a)) <$> p := Law.bind_assoc ..
theorem noting_drop (i k) (p : Z ρ W α) (K : Calls ρ W) {β : Type} (F : α → β) :
    (fun r => F r.1) <$> p.serve (noting i k) K = F <$> p.via (Dealt.serves (T := Sg ρ W) i k) := by
  induction p generalizing K with
  | ret a => rfl
  | draw q f ih => exact congrArg _ (funext fun b => ih b K)
  | ask x f ih =>
    have e : ∀ u : x.Reply Stamped.Point.Ans → Calls ρ W, noting i k x K = (fun v => (v, u v)) <$> Dealt.serves (T := Sg ρ W) i k x →
        (((noting i k x K).bind fun r => (f r.1).serve (noting i k) r.2).bind fun r => .ret (F r.1)) =
          ((Dealt.serves (T := Sg ρ W) i k x).bind fun r => (f r).via (Dealt.serves (T := Sg ρ W) i k)).bind fun a => .ret (F a) := by
      intro u hu
      rw [hu, Law.bind_assoc, Law.bind_assoc]
      exact (Law.bind_assoc ..).trans (congrArg _ (funext fun v => ih v (u v)))
    cases x with
    | h x => exact e (fun v => if marked x then (x, mark x v) :: K else K) rfl
    | _ => exact e (fun _ => K) rfl
theorem noted_proj (x) (t : Dealt.State (Sg ρ W) × Calls ρ W) :
    (fun r => (r.1, r.2.1)) <$> noted C' x t = Dealt.answer C' x t.1 := by
  obtain ⟨s, K⟩ := t
  cases x with
  | request i l free x =>
    rw [noted, Dealt.answer]
    split
    · next g E k h1 h2 =>
      simp only [h1, h2]
      rw [map_map', ← noting_drop i k _ K]
      rfl
    · next h =>
      split
      · next g E k h1 h2 => exact (h g E k h1 h2).elim
      · rfl
  | _ => exact (Law.bind_assoc ..).trans (Rule.bind_ret _)
theorem _root_.Rime.Mldsa87.Share.splits (_ : Tools) : Splits := fun ρ W C' B _ => by
  let l (o) (s : Dealt.State (Sg ρ W)) : O ρ W Bool := raise ((dealtGame (Sg ρ W) .released C').last o s)
  let f : O ρ W (Dealt.Input (Gs ρ W) × Dealt.State (Sg ρ W) × Calls ρ W) := (fun r => (r.1, r.2, [])) <$> start
  let l₀ (o) (s : Dealt.State (Sg ρ W) × Calls ρ W) : O ρ W (Bool × Calls ρ W) := (·, s.2) <$> l o s.1
  have e0 : (dealtGame (Sg ρ W) .released C').chance B =
      (Game.on Dealt.Ora.law f (noted C') fun o s => Prod.fst <$> l₀ o s).chance B := by
    have e (o s) : Prod.fst <$> l₀ o s = l o s.1 := (Law.bind_assoc ..).trans (Rule.bind_ret _)
    simp only [e]
    rw [chance_on, play_proj Prod.fst (noted_proj C'), chance_eq]
    have : (fun x s => raise ((dealtGame (Sg ρ W) .released C').host x s)) = Dealt.answer C' :=
      funext fun x => funext fun s => raise_lower _
    unfold Game.play
    rw [this]
    rfl
  have e1 : (logged C' false).chance B = (Game.on Dealt.Ora.law f (noted C') fun o s =>
      (fun b => b.1 && decide (Calls.Apart b.2)) <$> l₀ o s).chance B :=
    on_last _ _ _ B fun o s T => by rw [map_map']; rfl
  have e2 : (logged C' true).chance B = (Game.on Dealt.Ora.law f (noted C') fun o s =>
      (fun b => decide ¬ Calls.Apart b.2) <$> l₀ o s).chance B :=
    on_last _ _ _ B fun o s T => by rw [map_map']; exact (lazy_const _ (l o s.1) (decide ¬ Calls.Apart s.2) T).symm
  beta_reduce
  rw [e0, e1, e2]
  exact on_split _ _ _ _ B _ _ _ fun b h => by by_cases a : Calls.Apart b.2 <;> simp [h, a]

def watchS : Dealt.Ora (Sg ρ W) → Bool | .s x => marked x | _ => false
def markS : (z : Dealt.Ora (Sg ρ W)) → z.Ans → Dig | .s x, v => mark x v | _, _ => 0
def Covers (K : Calls ρ W) (L : Seen (Dealt.Ora.Ans (T := Sg ρ W))) : Prop := ∀ e ∈ K, ∃ y, ⟨.s e.1, y⟩ ∈ L ∧ mark e.1 y = e.2
theorem Covers.mono {K : Calls ρ W} {L L'} (h : Covers K L) (s : L ⊆ L') : Covers K L' :=
  fun e he => (h e he).imp fun _ c => ⟨s c.1, c.2⟩
theorem covers_noting (i k) (p : Z ρ W α) (K L) (h : Covers K L) :
    Leaves (fun r => Covers r.1.2 r.2) ((p.serve (noting i k) K).serve (logger watchS) L) := by
  induction p generalizing K L with
  | ret a => exact h
  | draw q f ih => exact fun b => ih b K L h
  | ask x f ih =>
    show Leaves _ (((noting i k x K).bind _).serve _ _)
    rw [Law.serve_bind]
    refine leaves_bind (P := fun r => Covers r.1.2 r.2) ?_ fun r c => ih r.1.1 r.1.2 r.2 c
    cases x with
    | h x =>
      intro y
      show Covers (if marked x = true then (x, mark x y) :: K else K) (if marked x = true then ⟨.s x, y⟩ :: L else L)
      cases marked x
      · exact h
      · intro e he
        rcases List.mem_cons.1 he with rfl | a
        · exact ⟨y, List.mem_cons_self, rfl⟩
        · exact h.mono (List.subset_cons_self ⟨.s x, y⟩ L) e a
    | _ => exact leaves_imp (leaves_logger watchS (P := fun r => r.2 = K) (leaves_map _ fun _ => rfl) L) fun r c => c.1 ▸ h.mono c.2
theorem noted_keeps (x) (s : Dealt.State (Sg ρ W)) (K : Calls ρ W) (e : ∀ i l free y, x ≠ .request i l free y) :
    Leaves (fun r => r.2.2 = K) (noted C' x (s, K)) := by
  cases x with
  | request i l free y => exact (e _ _ _ _ rfl).elim
  | _ => exact leaves_map _ fun _ => rfl
theorem calls_noting (i k x K) : Law.Calls (fun _ => true) (noting (ρ := ρ) (W := W) i k x K) 1 := by
  cases x with
  | pair j u => exact Law.calls_map.2 (calls_ite (calls_one _) (calls_pure _))
  | _ => exact Law.calls_map.2 (calls_one _)
theorem calls_noted (x s) : Law.Calls (fun _ => true) (noted C' x s) (work ρ) := by
  have w := work_ge ρ
  obtain ⟨s, K⟩ := s
  cases x with
  | request i l free x =>
    rw [noted]
    split
    · exact Law.calls_map.2 (Law.calls_mono (calls_serve (calls_signer ..) (calls_noting _ _) _) (by omega))
    · exact calls_pure _
  | tries => exact Law.calls_map.2 (calls_ite (Law.calls_map.2 (calls_sample _)) (calls_pure _))
  | s x => exact Law.calls_map.2 (Law.calls_map.2 (Law.calls_mono (calls_one _) (by omega)))
  | f y => exact Law.calls_map.2 (Law.calls_map.2 (Law.calls_mono (calls_one _) (by omega)))
  | _ => exact calls_pure _
theorem clash_le (T : Tools) (B : Player ρ W) (v : Gains) (N : ℕ) (hv : v.Bounds isOra B) (hN : Sends isOra B N) :
    (Game.on Dealt.Ora.law ((fun r => (r.1, r.2, [])) <$> start) (noted C') fun _ s =>
      pure (decide ¬ ∀ a ∈ s.2, ∀ b ∈ s.2, a.2 = b.2 → a.1 = b.1)).chance B ≤ v.collide 1 (mine ρ N) (1 / 2 ^ 512) := by
  refine collide_le _ _ _ B watchS T isOra _ markS (fun (s : Dealt.State (Sg ρ W) × Calls ρ W) L => Covers s.2 L) (fun _ _ _ _ he => nomatch he)
    (fun x s L o c => ?_) (fun x s L o c => ?_) (fun a s L c => ?_) v 1 _ _ (by positivity) (fun x s o => ?_) hv
    (fun z z' y' w _ _ => ?_) ((T.owns _ _ _ _ _ _ _ _ _ _ _ B N hN).1 _ _ (steps_of _
      (fun _ => calls_lower _ (Law.calls_map.2 calls_start)) (fun x s => calls_lower _ (calls_noted C' x s)) fun _ _ => calls_pure _))
  · exact leaves_imp (noted_keeps C' x s.1 s.2 fun _ _ _ _ e => by subst e; cases o) fun r e => e ▸ c
  · obtain ⟨s, K⟩ := s
    by_cases e : ∀ i l free y, x ≠ .request i l free y
    · exact leaves_imp (leaves_logger watchS (noted_keeps C' x s K e) L) fun r a => a.1 ▸ c.mono a.2
    · push Not at e
      obtain ⟨i, l, free, y, rfl⟩ := e
      rw [noted]
      split
      · show Leaves _ ((Prog.bind _ _).serve _ _)
        rw [Law.serve_bind]
        exact leaves_bind (covers_noting i _ _ K L c) fun _ a => a
      · exact c
  · intro e A
    refine of_decide_eq_true e fun a ha b hb ab => ?_
    obtain ⟨y, m, e⟩ := c a ha; obtain ⟨y', m', e'⟩ := c b hb
    exact Dealt.Ora.s.inj (A _ m _ m' (e.trans (ab.trans e'.symm)))
  · obtain ⟨s, K⟩ := s
    cases x with
    | s x => exact ⟨call (Sum.inr (Dealt.Ora.s x)), rfl, fun _ => weigh_side _ le_rfl⟩
    | f y => exact ⟨call (Sum.inr (Dealt.Ora.f y)), rfl, fun _ => weigh_side _ le_rfl⟩
    | _ => cases o
  · cases z with
    | s x => exact mass_dig _ (mark x) (law_mark x w) _
    | _ => cases w
end Rime.Mldsa87.Share.Cnt
