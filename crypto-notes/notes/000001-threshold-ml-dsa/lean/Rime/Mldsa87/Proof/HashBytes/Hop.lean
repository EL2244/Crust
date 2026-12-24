import Common.Hops.Proof.On
import Rime.Mldsa87.Proof.HashBytes.HopUntil
import Rime.Mldsa87.Proof.HashBytes.StreamSpec
import Rime.Mldsa87.Proof.Via
import Rime.Proof.Tools.All
open Common.Hop Rime.Recorded
noncomputable section
namespace Rime.Mldsa87.Streamed
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool
open scoped ENNReal
variable {G : Setting} {T : Signer G} (S : Streams T) {α : Type}
theorem via_twice {Q Q' Z : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} (r : (x : Q) → Prog Q' R' (R x))
    (r' : (y : Q') → Prog Z V (R' y)) (p : Prog Q R α) : (p.via r).via r' = p.via fun x => (r x).via r' := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact (Hop.via_bind r' (r x) _).trans (congrArg _ (funext ih))
theorem pure_both {β γ : Type} {f : α → γ} {f' : β → γ} {a : α} {b : β} (h : f a = f' b) : (PMF.pure a).map f = (PMF.pure b).map f' := by
  rw [PMF.pure_map, PMF.pure_map, h]
theorem ite_both {β γ : Type} {c : Prop} {d d' : Decidable c} {a b : α} {a' b' : β} (f : α → γ) (f' : β → γ) (h : f a = f' a')
    (h' : f b = f' b') : f (@ite _ c d a b) = f' (@ite _ c d' a' b') := by
  by_cases e : c
  · rwa [if_pos e, if_pos e]
  · rwa [if_neg e, if_neg e]
def start (T : Signer G) : Prog (Dealt.Ora T) Dealt.Ora.Ans (Dealt.Input G × Dealt.State T) := do
  let rho ← sample (unif Key); let A ← sample (unif Mat); let ks ← sample (unif (Party G → Key))
  pure ((rho, A, fun i => (G.W.identity.gen (ks i)).1), ⟨rho, A, ks, none, none, fun _ => none, false, none, fun _ => T.empty, []⟩)
def finish (c : Win) (o : Dealt.Output) (s : Dealt.State T) : Prog (Dealt.Ora T) Dealt.Ora.Ans Bool :=
  if s.lost then pure false else s.group.elim (pure false) fun g =>
    verdict T c (fun y => call (Dealt.Ora.f y)) g.pk s.log o.1 o.2.1 o.2.2.1 o.2.2.2
theorem dealt_on (T : Signer G) (c C') : dealtGame T c C' = Game.on Dealt.Ora.law (start T) (Dealt.answer C') (finish c) := rfl

abbrev Cells : T.P ⊕ Dealt.Ora T → Type := Two S.Z Dealt.Ora.Ans
def joined : (z : Dealt.Ora S.signer) → Prog (T.P ⊕ Dealt.Ora T) (Cells S) z.Ans
  | .s x => .ask (.inr (.s x)) fun a => .ask (.inl x) fun u => .ret (S.plant x a u)
  | .f y => .ask (.inr (.f y)) .ret
  | .own i u => .ask (.inr (.own i u)) .ret
  | .pair i j u => .ask (.inr (.pair i j u)) .ret
theorem joined_still (z : Dealt.Ora S.signer) : NoDraw (joined S z) := by
  cases z
  · exact fun _ _ => trivial
  all_goals exact fun _ => trivial
abbrev Other (T : Signer G) := {z : Dealt.Ora T // ∀ x, z ≠ .s x}
abbrev Paired : Other T ⊕ T.P → Type := Two (fun o => o.1.Ans) fun x => T.A x × S.Z x
abbrev Parted : Other T ⊕ T.P ⊕ T.P → Type := Two (fun o => o.1.Ans) (Two T.A S.Z)
def toPaired : Dealt.Ora S.signer → Other T ⊕ T.P
  | .s x => .inr x | .f y => .inl ⟨.f y, nofun⟩ | .own i u => .inl ⟨.own i u, nofun⟩ | .pair i j u => .inl ⟨.pair i j u, nofun⟩
def ofPaired : (z : Dealt.Ora S.signer) → Paired S (toPaired S z) → z.Ans
  | .s x, v => S.plant x v.1 v.2 | .f _, v | .own .., v | .pair .., v => v
def toCells : Other T ⊕ T.P ⊕ T.P → T.P ⊕ Dealt.Ora T | .inl o => .inr o.1 | .inr (.inl x) => .inr (.s x) | .inr (.inr x) => .inl x
def ofCells : (z : Other T ⊕ T.P ⊕ T.P) → Cells S (toCells z) → Parted S z
  | .inl _, v => v | .inr (.inl _), v => v | .inr (.inr _), v => v
theorem joined_law {μ : ℝ} (H : S.Sound μ) (p : Prog (Dealt.Ora S.signer) Dealt.Ora.Ans Bool) :
    lazy (laws S.side Dealt.Ora.law) (p.via (joined S)) (fun _ => none) = lazy Dealt.Ora.law p fun _ => none := by
  have a := tools.tables.1 _ _ Bool Dealt.Ora.Ans (Paired S) Dealt.Ora.law (laws (fun o : Other T => o.1.law)
    fun x => (T.law x).bind fun v => (S.side x).map (v, ·)) (toPaired S) (ofPaired S) p
    (by rintro (y | y | y | y) (y' | y' | y' | y') e <;> cases e <;> rfl) (by
      rintro (x | y | y | y)
      · refine Eq.trans ?_ (H.law x)
        exact (PMF.map_bind ..).trans (congrArg _ (funext fun v => PMF.map_comp ..))
      all_goals exact PMF.map_id _)
  have b := tools.tables.2.2.1 (Other T) T.P Bool (fun o => o.1.Ans) (fun o => o.1.law) T.A S.Z T.law S.side
    (p.via fun z => ofPaired S z <$> call (toPaired S z))
  have c := tools.tables.1 _ _ Bool (Parted S) (Cells S) (laws (fun o : Other T => o.1.law) (laws T.law S.side))
    (laws S.side Dealt.Ora.law) toCells (ofCells S) ((p.via fun z => ofPaired S z <$> call (toPaired S z)).via halved) (by
      rintro (x | x | x) (y | y | y) e <;> simp only [toCells, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, Dealt.Ora.s.injEq] at e
      · rw [Subtype.ext e]
      · exact absurd e (x.2 _)
      · exact absurd e.symm (y.2 _)
      · rw [e]
      · rw [e]) (by rintro (x | x | x) <;> exact PMF.map_id _)
  rw [← a, ← b, ← c, via_twice, via_twice]
  congr 2
  funext z; cases z <;> rfl

def plain (s : Dealt.State S.signer) : Dealt.State T := ⟨s.rho, s.A, s.ks, s.star, s.img, s.shares, s.lost, s.group, s.links, s.log⟩
def watched : Dealt.Ora S.signer → Bool | .s _ => true | _ => false
def shorts : (z : Dealt.Ora S.signer) → Set z.Ans | .s x => S.short x | _ => ∅
variable (t : (z : T.P ⊕ Dealt.Ora T) → Cells S z)
abbrev left : (z : Dealt.Ora S.signer) → z.Ans := fun z => Hop.eval t (joined S z)
abbrev typed : (z : Dealt.Ora T) → z.Ans := fun z => t (.inr z)
theorem fixed_second (p : Prog (Dealt.Ora T) Dealt.Ora.Ans α) : fixed t (second (V₀ := S.Z) p) = fixed (typed S t) p :=
  fixed_via (r := fun z => call (R := Cells S) (Sum.inr z)) (fun _ => noDraw_call _) p
theorem serves_still (T : Signer G) (i : Party G) (k : Party G → Key) (x : Ask G T.P) : NoDraw (Dealt.serves (T := T) i k x) := by
  cases x with
  | pair j u => rw [Dealt.serves]; split <;> [exact noDraw_call _; trivial]
  | _ => exact noDraw_call _
theorem ask_tracks {μ : ℝ} (H : S.Sound μ) (i : Party G) (k : Party G → Key) (z : Ask G T.P) :
    Tracks (watched S) (shorts S) (left S t) ((S.route z).via (Dealt.serves (T := S.signer) i k))
      (.pure (Hop.eval (typed S t) (Dealt.serves (T := T) i k z))) id := by
  cases z with
  | h x =>
    by_cases c : S.plant x (t (.inr (.s x))) (t (.inl x)) ∈ S.short x
    · refine tracks_hit fun l r hr => ?_
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
      exact ⟨⟨.s x, _⟩, List.mem_cons_self, c⟩
    · exact tracks_same ((PMF.map_id _).trans (congrArg PMF.pure (H.back x _ _ c)))
  | f y => exact tracks_same (PMF.map_id _)
  | own u => exact tracks_same (PMF.map_id _)
  | pair j u =>
    refine tracks_same ((PMF.map_id _).trans ?_)
    rw [Streams.route, Sess.via_call, Dealt.serves, Dealt.serves]
    split <;> rfl
variable (C' : PieceSet G)
theorem forwarded (x : Dealt.Call T) (s : Dealt.State T) :
    fixed t ((fun r => (r.1.1, r.1.2, r.2)) <$> (Prog.ask (R := Two Dealt.Call.Reply S.Z) (.inl x) fun a => .ret (a, ())).serve
      (Hop.under S.Z (Dealt.answer C')) s) = (fixed (typed S t) (Dealt.answer C' x s)).map fun r => (r.1, (), r.2) := by
  refine (fixed_map ..).trans ?_
  show PMF.map _ (fixed t (second (Dealt.answer C' x s) >>= fun r => .ret ((r.1, ()), r.2))) = _
  refine (congrArg _ ((fixed_map t (fun r : x.Reply × Dealt.State T => ((r.1, ()), r.2)) _).trans
    (congrArg _ (fixed_second S t _)))).trans ?_
  exact PMF.map_comp ..
theorem host_tracks {μ : ℝ} (H : S.Sound μ) (x : Dealt.Call S.signer) (s : Dealt.State S.signer) (hx : ¬ x.isOra) :
    Tracks (watched S) (shorts S) (left S t) (Dealt.answer C' x s)
      (fixed t (Law.nest S.toValues.host (Hop.under S.toValues.V (Dealt.answer C')) x ((), plain S s)))
      fun r => (r.1, (), plain S r.2) := by
  cases x with
  | s x => exact (hx rfl).elim
  | f y => exact (hx rfl).elim
  | tries =>
    refine tracks_same (Eq.trans ?_ (forwarded S t C' .tries _).symm)
    by_cases c : s.star = none
    · simp only [Dealt.answer, plain, c, if_true, fixed_map, PMF.map_comp]; rfl
    · simp only [Dealt.answer, plain, c, if_false]; exact pure_both rfl
  | deal img =>
    refine tracks_same (Eq.trans ?_ (forwarded S t C' (.deal img) _).symm)
    refine (PMF.pure_map ..).trans (Eq.trans (congrArg _ ?_) (PMF.pure_map ..).symm)
    obtain ⟨_, _, _, _ | _ | _, _ | _, _⟩ := s <;> rfl
  | load i E k =>
    refine tracks_same (Eq.trans ?_ (forwarded S t C' (.load i E k) _).symm)
    refine (PMF.pure_map ..).trans (Eq.trans (congrArg _ ?_) (PMF.pure_map ..).symm)
    obtain ⟨_, _, _, _ | _ | _, _ | _, _⟩ := s <;> try rfl
    exact ite_both (fun r : _ × Dealt.State S.signer => (r.1, (), plain S r.2)) (fun r : _ × Dealt.State T => (r.1, (), r.2))
      (ite_both (fun r : _ × Dealt.State S.signer => (r.1, (), plain S r.2)) (fun r : _ × Dealt.State T => (r.1, (), r.2)) rfl rfl) rfl
  | name gid vs =>
    refine tracks_same (Eq.trans ?_ (forwarded S t C' (.name gid vs) _).symm)
    refine (PMF.pure_map ..).trans (Eq.trans (congrArg _ ?_) (PMF.pure_map ..).symm)
    obtain ⟨_, _, _, _, _ | _, _⟩ := s <;> try rfl
    exact ite_both (fun r : Dealt.State S.signer => ((), (), plain S r)) (fun r : Dealt.State T => ((), (), r)) rfl rfl
  | request i l free y =>
    refine (forwarded S t C' (.request i l free y) (plain S s)).symm ▸ ?_
    rcases u : s.group with _ | γ <;> rcases v : s.shares i with _ | ⟨E, k⟩ <;> simp only [Dealt.answer, plain, u, v]
    iterate 3 exact tracks_same (pure_both (by simp only [u]; rfl))
    rw [fixed_map, PMF.map_comp, fixed_via (serves_still T i k), via_twice]
    exact tracks_map (tracks_via (ask_tracks S t H i k) _) fun _ => rfl
theorem finish_eq (c o) (s : Dealt.State S.signer) : fixed (left S t) (finish c o s) = fixed (typed S t) (finish c o (plain S s)) := by
  obtain ⟨_, _, _, _, _, _, _ | _, _ | γ, _, _⟩ := s
  · rfl
  · refine (congrArg _ (Sess.verdict_via ..)).trans (.trans ?_ (congrArg _ (Sess.verdict_via ..)).symm)
    refine (fixed_via (fun _ => noDraw_call _) _).trans (.trans ?_ (fixed_via (fun _ => noDraw_call _) _).symm)
    rfl
  all_goals rfl
theorem cells_count (a : ∀ x, Countable (T.A x)) (z : ∀ x, Countable (S.Z x)) : ∀ y, Countable (Cells S y)
  | .inl x => z x | .inr (.s x) => a x | .inr (.f _) => inferInstance
  | .inr (.own _ u) => by cases u <;> infer_instance | .inr (.pair _ _ u) => by cases u <;> infer_instance
abbrev onStreams (c : Win) := Game.on Dealt.Ora.law (start S.signer) (Dealt.answer C') (finish c)
theorem until_short {μ : ℝ} (H : S.Sound μ) (a : ∀ x, Countable (T.A x)) (z : ∀ x, Countable (S.Z x)) (c : Win) (B) :
    (dealtGame S.signer c C').chance B ≤ (dealtGame T c C').chance (S.toValues.run B) +
      ((onStreams S C' c).logged Dealt.Call.isOra (watched S) fun _ _ m => Hit (shorts S) m).chance B := by
  have := cells_count S a z
  rw [dealt_on T, comp_on, dealt_on]
  refine until_le (V' := Cells S) (joined S) (joined_still S) (joined_law S H) (fun s => ((), plain S s)) (fun t => ?_)
    (fun t x s hx => ?_) (fun t x s => host_tracks S t C' H x s) (fun t o s => ?_) B
  · refine Eq.trans ?_ ((fixed_map t (fun y : Dealt.Input G × Dealt.State T => (y.1, (), y.2)) (second (start T))).trans
      (congrArg _ (fixed_second S t _))).symm
    simp only [start, fixed_bind, PMF.map_bind, fixed_pure]
    refine congrArg₂ _ rfl (funext fun _ => congrArg₂ _ rfl (funext fun _ => congrArg₂ _ rfl (funext fun _ => ?_)))
    exact pure_both rfl
  · cases x
    case s x => exact PMF.pure_map ..
    case f y => exact PMF.pure_map ..
    all_goals cases hx
  · exact (finish_eq S t c o s).trans (fixed_second S t _).symm
end Rime.Mldsa87.Streamed
