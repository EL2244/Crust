import Common.Hops.Proof.ExpandA.Bundled
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Chain.SpecPlant
import Moulin.Proof.Gauss.Wide.Patch
import Moulin.Proof.Gauss.Wide.Plant
open Common.ExpandA Common.ExpandA.Swap Common.Hop Shared.Gauss
noncomputable section
namespace Moulin.Proof.Chain.Wide
open Classical Function Shared.Games Common Moulin.Proof.Box
open Shared.Gauss (Key)
open Common (Layer)
open Common.Hop (Tools play)
open Common.Hop (leaves_bind leaves_true leaves_map)
open Common.ExpandA (Spot Full fill expandA narrow Kept byStreams byMatrix)
open Moulin.Proof.ExpandA (Patch)
open Common.ExpandA.Swap (beneath up via_call via_expand play_sim Even beside_law beneath_call)
open Common (via_via)
open Shared.Gauss.Wide.Swap (right_via)
open Common.ExpandA.Bundled (swaps)
open Shared.Gauss.Wide.Patched (pin After after_each after_ask early)
variable {I Q α β : Type} {R : Q → Type} (C : Caps) (U : Layer I R α Unit Box.Call.Reply Output)
abbrev Own := U.Z ⊕ Box.Ora
abbrev OwnV : Own U → Type := Two U.V Box.Ora.Ans
abbrev Low := Prog (Chain.Ask ⊕ Own U) (Two Ask.Reply (OwnV U))
abbrev K := U.comp (toCore C)

def Keeps (A : Mat) (ω : Omega) (t : (toCore C).σ) : Prop := t.1 = A ∧ t.2.1 = ω
variable {C U} {A : Mat} {ω : Omega}
theorem core_keeps (x) (t) (h : Keeps C A ω t) : Leaves (fun r => Keeps C A ω r.2) ((toCore C).host x t) := by
  obtain ⟨A', ω', k⟩ := t
  rcases x with (y | rho | ⟨rid, w⟩) | cls | ⟨_ | κ, x⟩
  · exact fun _ => h
  · simp only [toCore]; split_ifs; exacts [h, fun _ => h]
  · exact fun _ => h
  · cases k <;> exact h
  · rcases k with _ | k
    · cases x <;> first | exact h | exact fun _ => h
    · cases x with
      | use u => exact fun _ => h
      | publish => simp only [toCore]; split; exacts [fun | some _ => fun _ => h | none => h, h]
      | _ => exact leaves_map _ fun | some _ => h | none => h
  · cases k <;> exact h
theorem leaves_kept {Q' σ Y : Type} {R' : Q' → Type} {RY : Y → Type} {P : σ → Prop} {h : (x : Q') → σ → Prog Y RY (R' x × σ)}
    (hh : ∀ x s, P s → Leaves (fun r => P r.2) (h x s)) (p : Prog Q' R' β) (s) (hs : P s) : Leaves (fun r => P r.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hs
  | draw q k ih => exact fun b => ih b s hs
  | ask x k ih => exact leaves_bind (hh x s hs) fun r u => ih r.1 r.2 u
theorem inner_keeps : ∀ y t, Keeps C A ω t → Leaves (fun r => Keeps C A ω r.2) ((toCore C).inner U.V y t)
  | .inl y, t, h => by rw [Layer.inner, right_via]; exact Wide.Swap.leaves_via (core_keeps y t h) _
  | .inr _, _, h => fun _ => h
theorem begun_keeps : Leaves (fun r => Keeps C A ω r.2.2) (begun C U A ω) :=
  leaves_bind (leaves_kept inner_keeps _ _ ⟨rfl, rfl⟩) fun _ e => e
theorem host_keeps (x) (s : (K C U).σ) (h : Keeps C A ω s.2) : Leaves (fun r => Keeps C A ω r.2.2) ((K C U).host x s) :=
  leaves_bind (leaves_kept inner_keeps _ _ h) fun _ e => e

variable (U)
def spot : Own U → Key ⊕ Own U | .inr (.a rho) => .inl rho | z => .inr z
def spotted : (z : Own U) → ExpandA.Apart (OwnV U) (spot U z) → OwnV U z
  | .inl _, v => v | .inr (.a _), v => v | .inr (.h _), v => v | .inr (.tie ..), v => v
def apart (z : Own U) : Prog (Key ⊕ Own U) (ExpandA.Apart (OwnV U)) (OwnV U z) := spotted U z <$> call (spot U z)
theorem apart_law (Tl : Tools) (β : Type) (p : Prog (Own U) (OwnV U) β) :
    lazy (laws (fun _ => unif Mat) (laws U.ν Box.Ora.law)) (p.via (apart U)) (fun _ => none) = lazy (laws U.ν Box.Ora.law) p fun _ => none :=
  Tl.tables.1 _ _ _ _ _ _ _ (spot U) (spotted U) p
    (by rintro (a | a | a | a) (b | b | b | b) h <;> simp_all [spot])
    (by rintro (a | a | a | a) <;> exact PMF.map_id _)
def lift : (y : Chain.Ask ⊕ Own U) → Prog (Chain.Ask ⊕ Spot ⊕ Key ⊕ Own U) (Two Ask.Reply (ExpandA.Seen (OwnV U)))
    (Two Ask.Reply (OwnV U) y) := beneath fun z => (apart U z).via up
theorem streamed_part (ρ : Key) (p : Low U β) :
    (p.via (streamed U ρ)).via (beneath (beneath (apart U))) = (p.via (lift U)).via (beneath (byStreams (· = ρ))) := by
  rw [via_via, via_via]
  congr 1; funext y
  rcases y with y | e | x | rho | x
  case inr.inr.a =>
    show (streamed U ρ (.inr (.inr (.a rho)))).via _ = ((byStreams (· = ρ) (.inr (.inl rho))).via _).bind .ret
    rw [streamed, byStreams]
    split_ifs
    · rfl
    · rw [via_expand, via_expand]; exact (bind_pure _).symm
  all_goals rfl
theorem right_part (P) (p : Low U β) :
    (right (V₀ := fun _ : Spot => Full) p).via (beneath (beneath (apart U))) = (p.via (lift U)).via (beneath (byMatrix P)) := by
  rw [right_via, via_via, via_via]
  congr 1; funext y
  rcases y with y | e | x | rho | x <;> rfl
theorem right_bind (P) (p : Low U β) {γ δ : Type} (k : β → Prog (Chain.Ask ⊕ Spot ⊕ Own U) (Two Ask.Reply (Kept (OwnV U))) γ) (g : γ → δ) :
    (g <$> (right p >>= k)).via (beneath (beneath (apart U))) =
      (p.via (lift U)).via (beneath (byMatrix P)) >>= fun a => (g <$> k a).via (beneath (beneath (apart U))) := by
  rw [map_eq_pure_bind, LawfulMonad.bind_assoc, Hop.via_bind, right_part]; rfl

variable (C) {ok : Q → Prop} {ask : Key → Q} {read : (rho : Key) → R (ask rho) → Mat}
  (B : I → Prog (ExpandA.Ask ok) (ExpandA.Ask.Reply R) α) (A ω)
def refill : (x : ExpandA.Ask ok) → (K C U).σ →
    Prog (Chain.Ask ⊕ Spot ⊕ Own U) (Two Ask.Reply (Side U)) (x.Reply R × (K C U).σ)
  | .x p, s => .ask (.inr (.inl p)) fun u =>
      .ret (if p.1 = rhoOf s.2.2.1 then ExpandA.fill (ExpandA.ntt (s.2.1 p.2.1 p.2.2)) u.1 else u.1, s)
  | .send c _, s => ((K C U).host c s).via (streamed U (rhoOf s.2.2.1))
def refilled := play ((begun C U A ω).via (streamed U (rhoOf ω))) (refill C U)
  (fun a s => ((K C U).last a s).via (streamed U (rhoOf s.2.2.1))) B
def middle : (x : ExpandA.Ask ok) → (K C U).σ →
    Prog (Chain.Ask ⊕ Spot ⊕ Key ⊕ Own U) (Two Ask.Reply (ExpandA.Seen (OwnV U))) (x.Reply R × (K C U).σ)
  | .x p, s => .ask (.inr (.inl p)) fun u =>
      .ret (if p.1 = rhoOf s.2.2.1 then ExpandA.fill (ExpandA.ntt (s.2.1 p.2.1 p.2.2)) u else u, s)
  | .send c _, s => ((K C U).host c s).via (lift U)
theorem middle_keeps (x : ExpandA.Ask ok) (s : (K C U).σ) (h : Keeps C A ω s.2) :
    Leaves (fun r => Keeps C A ω r.2.2) (middle C U x s) := by
  cases x with
  | x p => exact fun _ => h
  | send c _ => exact Wide.Swap.leaves_via (host_keeps c s h) _
def both := play ((begun C U A ω).via (lift U)) (middle C U) (fun a s => ((K C U).last a s).via (lift U)) B
theorem left_eq : (refilled C U A ω B).via (beneath (beneath (apart U))) = (both C U A ω B).via (beneath (byStreams (· = rhoOf ω))) := by
  refine (via_play ..).trans (Eq.trans ?_ (via_play ..).symm)
  refine play_sim id (Keeps C A ω ·.2) ((streamed_part ..).trans (id_map _).symm)
    (Wide.Swap.leaves_via (Wide.Swap.leaves_via begun_keeps _) _)
    (fun x s h => Eq.trans ?_ (id_map _).symm) (fun x s h => Wide.Swap.leaves_via (middle_keeps C U A ω x s h) _) (fun a s h => ?_) B
  · cases x with
    | x p => rfl
    | send c _ => exact h.2 ▸ streamed_part ..
  · exact h.2 ▸ streamed_part ..
theorem host_a (f : Forwards U ask read) (rho) (s : (K C U).σ) : ∃ back : Mat → R (ask rho), (∀ M, read rho (back M) = M) ∧
    (K C U).host (ask rho) s = if rho = rhoOf s.2.2.1 then .ret (back s.2.1, s)
      else .ask (.inr (.inr (.a rho))) fun M => .ret (back M, s) := by
  obtain ⟨back, e, b⟩ := f rho s.1
  refine ⟨back, b, ?_⟩
  show _ <$> (U.host (ask rho) s.1).serve _ s.2 = _
  rw [e]
  show _ <$> (right ((toCore C).host (.ora (.a rho)) s.2) >>= _) = _
  simp only [toCore]; split_ifs <;> rfl
abbrev narrowed := (narrow I R α ok ask read).comp (K C U)
def matrixed := play ((fun y => (y.1, (), y.2)) <$> right (begun C U A ω)) (narrowed C U (ok := ok) (read := read)).host
  (narrowed C U (ok := ok) (read := read)).last B
theorem right_eq (f : Forwards U ask read) : (matrixed C U A ω B (read := read)).via (beneath (beneath (apart U))) =
    (both C U A ω B).via (beneath (byMatrix (· = rhoOf ω))) := by
  refine (via_play ..).trans (Eq.trans ?_ (via_play ..).symm)
  refine play_sim (fun s => ((), s)) (Keeps C A ω ·.2) ((Hop.via_map ..).trans (congrArg _ (right_part ..)))
    (Wide.Swap.leaves_via (Wide.Swap.leaves_via begun_keeps _) _) (fun x s h => ?_)
    (fun x s h => Wide.Swap.leaves_via (middle_keeps C U A ω x s h) _) (fun a s _ => right_part ..) B
  cases x with
  | send c _ => exact right_bind U _ ((K C U).host c s) _ _
  | x p =>
    obtain ⟨back, b, e⟩ := host_a C U f p.1 s
    refine (right_bind U (· = rhoOf ω) ((K C U).host (ask p.1) s) _ _).trans ?_
    show _ = _ <$> ((byMatrix (· = rhoOf ω) (.inl p)).via _ >>= _)
    rw [e, byMatrix, h.2]
    by_cases c : p.1 = rhoOf ω
    · rw [if_pos c, if_pos c]
      refine congrArg (Prog.ask _) (funext fun u => ?_)
      show Prog.ret (ExpandA.fill (ExpandA.ntt (read _ (back _) _ _)) _, _) = _
      rw [b]; exact congrArg (fun v => Prog.ret (v, (), s)) (if_pos c).symm
    · rw [if_neg c, if_neg c]
      refine congrArg (Prog.ask _) (funext fun a => congrArg (Prog.ask _) (funext fun u => ?_))
      show Prog.ret (ExpandA.fill (ExpandA.ntt (read _ (back _) _ _)) _, _) = _
      rw [b]; exact congrArg (fun v => Prog.ret (v, (), s)) (if_neg c).symm
abbrev ν := laws (fun _ : Spot => unif Full) (laws U.ν Box.Ora.law)
theorem refills (Tl : Tools) (f : Forwards U ask read) :
    Quantum.Same (aside (ν U) (matrixed C U A ω B (read := read))) (aside (ν U) (refilled C U A ω B)) := by
  have e : Swap.Even (ν U) (fun z => .ask z .ret) _ (beneath (apart U)) := fun β p =>
    (congrArg (lazy _ · _) (Swap.via_call p)).trans (beside_law (apart_law U Tl) _ p).symm
  have w : Swap.Even _ (byMatrix (· = rhoOf ω)) _ (byStreams (· = rhoOf ω)) := fun β p => (Bundled.swaps Tl _ β _ (laws U.ν Box.Ora.law) _ p).symm
  have k (q) (σ) (H) (s : σ) : lawWith H (aside (ν U) q) s = lawWith H (aside (laws (fun _ : Spot => unif Full)
      (laws (fun _ => unif Mat) (laws U.ν Box.Ora.law))) (Prog.via (α := Claim) (R := Two Ask.Reply _) (beneath (beneath (apart U))) q)) s :=
    (congrArg (fun p => lawWith H (aside _ p) s) (beneath_call q).symm).trans (e.same q σ H s)
  intro σ H s
  exact (k _ σ H s).trans ((congrArg (fun p => lawWith H (aside _ p) s) (right_eq C U A ω B f)).trans ((w.same _ σ H s).trans
    ((congrArg (fun p => lawWith H (aside _ p) s) (left_eq C U A ω B).symm).trans (k _ σ H s).symm)))

def Made' (rho : Key) (M : Mat) (P : Patch) (T : Tab (Side U)) : Prop :=
  ∀ a b, ∃ u : Full, T (.inl (rho, a, b)) = some u ∧ P a b = ExpandA.fill (ExpandA.ntt (M a b)) u.1
theorem after_patch (μ) (rho : Key) (M : Mat) : After μ (patch U rho M) (Made' U rho M) :=
  after_each (Q := fun a (x : Fin 5 → ExpandA.Stream) (T : Tab (Side U)) =>
      ∀ b, ∃ u : Full, T (.inl (rho, a, b)) = some u ∧ x b = ExpandA.fill (ExpandA.ntt (M a b)) u.1)
    (fun a => after_each (Q := fun b (x : ExpandA.Stream) (T : Tab (Side U)) =>
        ∃ u : Full, T (.inl (rho, a, b)) = some u ∧ x = ExpandA.fill (ExpandA.ntt (M a b)) u.1)
      (fun b => after_ask (V := Side U) (.inl (rho, a, b)) fun u => ExpandA.fill (ExpandA.ntt (M a b)) u.1)
      fun _ _ _ _ o ⟨u, e, x⟩ => ⟨u, o _ _ e, x⟩) fun _ _ _ _ o h b => let ⟨u, e, x⟩ := h b; ⟨u, o _ _ e, x⟩
def rest (P : Patch) := play ((fun y => (y.1, y.2, P)) <$> (begun C U A ω).via (streamed U (rhoOf ω))) (planted C U ok).host
  (planted C U ok).last B
theorem rest_eq {P : Patch} {T : Tab (Side U)} (h : Made' U (rhoOf ω) A P T) :
    (rest C U A ω B P).via (beneath (pin T)) = (refilled C U A ω B).via (beneath (pin T)) := by
  refine (via_play ..).trans (Eq.trans ?_ (via_play ..).symm)
  refine play_sim (·, P) (Keeps C A ω ·.2) (Hop.via_map ..) (Wide.Swap.leaves_via (Wide.Swap.leaves_via begun_keeps _) _)
    (fun x s e => ?_) (fun x s e => Wide.Swap.leaves_via ?_ _) (fun a s _ => rfl) B
  · cases x with
    | send c _ => exact Hop.via_map ..
    | x p =>
      show Prog.via _ (if p.1 = rhoOf s.2.2.1 then _ else _) = _ <$> ((pin T (.inl p)).via _ >>= fun u : Full =>
        .ret (if p.1 = rhoOf s.2.2.1 then ExpandA.fill (ExpandA.ntt (s.2.1 p.2.1 p.2.2)) u.1 else u.1, s))
      by_cases c : p.1 = rhoOf s.2.2.1
      · obtain ⟨u, a, b⟩ := h p.2.1 p.2.2
        have a' : T (.inl p) = some u := by rw [← a, ← e.2, ← c]
        simp only [if_pos c, pin, a', e.1, b]; rfl
      · simp only [if_neg c]
        show (Prog.via _ (pin T (.inl p))).bind _ = _
        generalize pin T (.inl p) = t
        induction t with
        | ret a => rfl
        | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
        | ask z k ih => exact congrArg (Prog.ask _) (funext ih)
  · cases x with
    | x p => exact fun _ => e
    | send c _ => exact Wide.Swap.leaves_via (host_keeps c s e) _
theorem plants (Tl : Tools) : Plants := fun I Q α R C U ok ask read f B A σ H s => by
  rw [← Tl.composes, ← Tl.composes]
  have e (ω) : lawWith H (aside (ν U) (matrixed C U A ω B (read := read))) s =
      lawWith H (aside (ν U) (((patch U (rhoOf ω) A).via fun z => .ask (.inr z) .ret) >>= rest C U A ω B)) s :=
    (refills C U A ω B Tl f σ H s).trans (early (after_patch U _ _ A) _ _ (fun _ _ h => rest_eq C U A ω B h) σ H s)
  refine Eq.trans (congrArg (unif Omega).bind (funext fun ω => ?_)) ((congrArg (unif Omega).bind (funext e)).trans
    (congrArg (unif Omega).bind (funext fun ω => congrArg (fun p => lawWith H (aside (ν U) p) s)
      (LawfulMonad.bind_assoc ((patch U (rhoOf ω) A).via fun z => .ask (.inr z) .ret)
        (fun P => (fun y => (y.1, y.2, P)) <$> (begun C U A ω).via (streamed U (rhoOf ω))) _).symm)))
  rfl
end Moulin.Proof.Chain.Wide
