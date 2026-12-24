import Rime.Mldsa87.Witness.Live.CtlSignSame
import Rime.Mldsa87.Witness.Live.SignRuns
noncomputable section
namespace Rime.Mldsa87.Live.Sign
open Classical Function Common Finset
open Shared.Games Shared.GamesRime
open Shared.Games.Lifted (fixed_bind fixed_pure fixed_map fixed_sample)
open Rime.Live (Play Plays Goes onGame plays_of wins_of fixed_lower)
open Rime.Live.Sign (any any_mem ev ev_mem ev_pure ev_bind ev_map ev_call ev_sample ev_each ev_ite fixed_via nd_call nd_bind nd_map nd_each nd_ite all_bind all_pure mem_bind mem_ev mem_unif mem_each scale_zero modq_zero goes_lower free)
open Rime.Mldsa87.Ctl (answerBy hosts Calls)
theorem scaled_zero : scaled 0 = 0 := by ext i <;> simp [scaled]
theorem shareOf_zero {G : Setting} (i : Party G) (S : SignerSet G) : shareOf (fun _ => 0) i S = 0 := by
  simp [shareOf, scaled_zero]
theorem app_zero (A : Mat) : A.app 0 = 0 := by funext i; simp [Mat.app, ringMul]
theorem image_zero (A : Mat) : image A 0 = 0 := by
  simp only [image, Prod.fst_zero, Prod.snd_zero, Live.Sign.modq_zero, app_zero, add_zero]
theorem zero_mem_pieceLaw {G : Setting} (h : ∃ X, G.dist.draw X = some 0) (h' : G.redraw 0 = true) :
    some (0, 0) ∈ (pieceLaw G (List.finRange 64)).support := by
  obtain ⟨X, hX⟩ := h
  rw [show List.finRange 64 = 0 :: (List.finRange 64).tail from rfl, pieceLaw]
  refine (PMF.mem_support_bind_iff _ _ _).2 ⟨some 0, (PMF.mem_support_map_iff _ _ _).2 ⟨X, mem_unif X, hX⟩, ?_⟩
  simp only [scaled_zero, h', or_true, if_true]; exact (PMF.mem_support_pure_iff _ _).2 rfl
variable {G : Setting} {T : Signer G}
def start0 (T : Signer G) : Dealt.State T := ⟨0, 0, 0, none, none, fun _ => none, false, none, fun _ => T.empty, []⟩
theorem first_mem (c : Win) (C' : PieceSet G) (tb : Ctl.Table T) :
    ((0, 0, fun _ => (G.W.identity.gen 0).1), start0 T) ∈ (fixed (onGame tb) ((dealtGame T c C').first ())).support :=
  mem_bind (by rw [fixed_sample]; exact mem_unif 0) (mem_bind (by rw [fixed_sample]; exact mem_unif 0)
    (mem_bind (by rw [fixed_sample]; exact mem_unif 0) (mem_ev rfl)))
def good (G : Setting) : List (Party G) := (List.finRange G.n).filter (Honest ·)
def loads (l : List (Party G)) : Calls T := l.map fun i => ⟨.load i (fun _ => 0) 0, true⟩
def setup (vs : Party G → Option G.W.identity.VK) : Calls T :=
  ⟨.tries, some 0⟩ :: ⟨.deal fun _ => 0, some 0⟩ :: loads (good G) ++ [⟨.name 0 vs, ()⟩]
def loaded (T : Signer G) (l : List (Party G)) : Dealt.State T := { start0 T with
  star := some (some (0, 0)), img := some fun _ => 0, shares := fun i => if i ∈ l then some (fun _ => 0, 0) else none }
def group (vs : Party G → Option G.W.identity.VK) : Group G :=
  ⟨0, 0, 0, fun _ => 0, fun j => if Honest j ∧ ¬ G.pairs then some (G.W.identity.gen 0).1 else vs j⟩
def ready (T : Signer G) (vs : Party G → Option G.W.identity.VK) : Dealt.State T := { loaded T (good G) with group := some (group vs) }
def share (i : Party G) : Share G := ⟨i, 0, fun _ => 0⟩
structure Zero (G : Setting) : Prop where
  (piece : ∃ X, G.dist.draw X = some 0) (redraw : G.redraw 0 = true) (check : ∀ i S, G.check i S 0 = true)
variable (st : Ctl.Step T) (C' : PieceSet G) (tb : Ctl.Table T)
theorem goes_loads (z : Zero G) (l l' : List (Party G)) (h : ∀ i ∈ l', Honest i) (n : (l ++ l').Nodup) :
    Goes tb (answerBy st C') (loaded T l) (loads l') (loaded T (l ++ l')) := by
  induction l' generalizing l with
  | nil => rw [List.append_nil]; exact .nil _
  | cons i l' ih =>
    have := ih (l ++ [i]) (fun j hj => h j (List.mem_cons_of_mem _ hj)) (by simpa using n)
    rw [List.append_assoc] at this
    refine .cons (mem_ev ?_) this
    have hi : i ∉ l := fun m => List.disjoint_of_nodup_append n m List.mem_cons_self
    have e : (if i ∈ C'.1 then fun _ => 0 else update (fun _ : PieceSet G => (0 : Pair)) C' 0) = fun _ => 0 := by
      split <;> simp
    simp only [answerBy, Dealt.answer, loaded, start0, ev_pure, h i List.mem_cons_self, hi, if_false, and_self, if_true, e,
      image_zero, shareOf_zero, z.check, implies_true, Prod.mk.injEq, true_and, Dealt.State.mk.injEq, and_true]
    funext j; by_cases e : j = i <;> simp [e]
theorem goes_setup (z : Zero G) (vs) : Goes tb (answerBy st C') (start0 T) (setup vs) (ready T vs) := by
  refine .cons (s' := { start0 T with star := some (some (0, 0)) }) ?_ (.cons (s' := loaded T []) (mem_ev ?_)
    ((goes_loads st C' tb z [] (good G) (fun i hi => by simpa [good] using hi)
      ((List.nodup_finRange _).filter _)).append (.cons (mem_ev ?_) (.nil _))))
  · simp only [answerBy, Dealt.answer, start0, if_true, fixed_map, fixed_sample]
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, zero_mem_pieceLaw z.piece z.redraw, rfl⟩
  · simp [answerBy, Dealt.answer, start0, loaded, image_zero]
  · simp +contextual [answerBy, Dealt.answer, start0, loaded, ready, group, good]
theorem ready_ready {v : Handler T} (hv : ∀ i x, fixed tb (Dealt.serves i 0 x) = PMF.pure (v x)) (vs) :
    Ready tb v (group vs) share (ready T vs) :=
  ⟨rfl, fun i hi => ⟨by simp [ready, loaded, good, hi, share], rfl⟩, hv⟩
def tableOf (v : Handler T) : Ctl.Table T | .s x => v (.h x) | .f y => v (.f y) | .own _ u => v (.own u) | .pair _ _ u => v (.pair G.W.h u)
theorem tableOf_serves {v : Handler T} (hp : ∀ j u, v (.pair j u) = G.W.prf.use 0 u) (i x) :
    fixed (tableOf v) (Dealt.serves i 0 x) = PMF.pure (v x) := by
  rcases x with x | y | u | ⟨j, u⟩
  · rfl
  · rfl
  · rfl
  · simp only [Dealt.serves]; split
    · exact congrArg PMF.pure ((hp _ u).trans (hp j u).symm)
    · exact congrArg PMF.pure (hp j u).symm
theorem use_support (u : Use) (x : u.Ans) : x ∈ u.law.support := by cases u <;> exact mem_unif _
theorem tableOf_support {v : Handler T} (hs : ∀ x, v (.h x) ∈ (T.law x).support) : ∀ z, tableOf v z ∈ z.law.support
  | .s x => hs x | .f _ => mem_unif _ | .own _ u => use_support u _ | .pair _ _ u => use_support u _
theorem plays_dealt (w : Wide G) (z : Zero G) (c : Win) {v : Handler T} (hp : ∀ j u, v (.pair j u) = G.W.prf.use 0 u)
    (hs : ∀ x, v (.h x) ∈ (T.law x).support) (vs) {l L} (h : Runs T.step free v (group vs) share (fun _ => T.empty) l L)
    (hi : ∀ m ∈ l, Honest m.i) (hn : l.length < 49) : Plays (dealtGame T c C') (setup vs ++ l.map Move.dealt) := by
  obtain ⟨K, -, go⟩ := h.dealt' w C' (ready T vs) (ready_ready _ (tableOf_serves hp) vs) hi (fun _ => rfl)
    (by change 0 + _ < _; omega)
  have := (goes_setup T.step C' (tableOf v) z vs).append go
  rw [hosts G T C'] at this
  exact plays_of (dealtGame T c C') _ (tableOf_support hs) (first_mem c C' _) (goes_lower this)
end Rime.Mldsa87.Live.Sign
