import Rime.Estimates.Witness.Live.SignBase
import Rime.Witness.Live.SignDealt
open Rime.Estimates.Rest Rime.Live.Sign
noncomputable section
namespace Rime.Estimates.Live.Sign.RD
open Classical Function Common
open Finset hiding image_zero
open Shared.Games Shared.GamesRime
open Shared.Games.Lifted (fixed_bind fixed_pure fixed_map fixed_sample)
open Rime.Live (Goes onGame fixed_lower forged wins_of fine)
open Rime.Live.Sign (ev ev_bind ev_pure ev_each ev_map ev_call ev_mem mem_bind mem_ev mem_unif free fixed_via goes_lower good image_zero use_support any any_mem)
variable {G : Setting} {T : Rest.Signer G}
abbrev Handler (T : Rest.Signer G) := (x : Ask G T.P) → x.Reply T.A
abbrev Table (T : Rest.Signer G) := (z : Rest.Dealt.Ora T) → z.Ans
abbrev Calls (T : Rest.Signer G) := Play (Rest.Dealt.Call.Reply (T := T))
def start0 (T : Rest.Signer G) : Rest.Dealt.State T := ⟨0, 0, 0, none, none, fun _ => none, false, none, fun _ => T.empty, []⟩
theorem first_mem (c : Win) (C' : PieceSet G) (tb : Table T) :
    ((0, 0, fun _ => (G.W.identity.gen 0).1), start0 T) ∈ (fixed (onGame tb) ((Rest.dealtGame T c C').first ())).support :=
  mem_bind (by rw [fixed_sample]; exact mem_unif 0) (mem_bind (by rw [fixed_sample]; exact mem_unif 0)
    (mem_bind (by rw [fixed_sample]; exact mem_unif 0) (mem_ev rfl)))
def tableOf (v : Handler T) : Table T | .s x => v (.h x) | .f y => v (.f y) | .own _ u => v (.own u) | .pair _ _ u => v (.pair G.W.h u)
theorem tableOf_serves {v : Handler T} (hp : ∀ j u, v (.pair j u) = G.W.prf.use 0 u) (i x) :
    fixed (tableOf v) (Rest.Dealt.serves i 0 x) = PMF.pure (v x) := by
  rcases x with x | y | u | ⟨j, u⟩
  · rfl
  · rfl
  · rfl
  · simp only [Rest.Dealt.serves]; split
    · exact congrArg PMF.pure ((hp _ u).trans (hp j u).symm)
    · exact congrArg PMF.pure (hp j u).symm
theorem tableOf_support {v : Handler T} (hs : ∀ x, v (.h x) ∈ (T.law x).support) : ∀ z, tableOf v z ∈ z.law.support
  | .s x => hs x | .f _ => mem_unif _ | .own _ u => use_support u _ | .pair _ _ u => use_support u _
def loads (l : List (Party G)) : Calls T := l.map fun i => ⟨.load i (fun _ => 0) 0, true⟩
def loaded (T : Rest.Signer G) (y : List Pair) (l : List (Party G)) : Rest.Dealt.State T := { start0 T with
  star := some (some (y, 0)), img := some fun _ => 0, shares := fun i => if i ∈ l then some (fun _ => 0, 0) else none }
def group (G : Setting) : Group G := ⟨0, 0, 0, fun _ => 0, fun j => if Honest j ∧ ¬ G.pairs then some (G.W.identity.gen 0).1 else none⟩
def named (T : Rest.Signer G) (y : List Pair) : Rest.Dealt.State T := { loaded T y (good G) with group := some (group G) }
def share (i : Party G) : Rest.Share G := ⟨i, 0, fun _ => 0⟩
def setup (y : List Pair) : Calls T :=
  ⟨.tries, some y⟩ :: ⟨.deal fun _ => 0, some 0⟩ :: loads (good G) ++ [⟨.name 0 fun _ => none, ()⟩]
def request (m : Move (Party G) (Note G) T.Rep) : (x : Rest.Dealt.Call T) × x.Reply := ⟨.request m.i (0, 0) true m.x, (m.r, m.n)⟩
variable (C' : PieceSet G)
theorem goes_moves (w : Wide G.W) {v : Handler T} (hp : ∀ j u, v (.pair j u) = G.W.prf.use 0 u) (y) {l L}
    (h : Runs (fun i x k => fixed v (T.step (group G) (share i) free x k)) (fun _ => T.empty) l L)
    (hi : ∀ m ∈ l, Honest m.i) (hn : l.length < 49) :
    ∃ s, Goes (tableOf v) (Rest.Dealt.answer C') (named T y) (l.map request) s ∧ s.lost = false := by
  refine Exists.imp (fun s (e : ∃ _ : ℕ, _ ∧ _) => e.elim fun _ a => ⟨a.1, a.2.1⟩) <| h.goes (tb := tableOf v)
    (h := Rest.Dealt.answer C') (s := named T y) request Honest (fun s L m => s.lost = false ∧ s.group = some (group G) ∧ (∀ i, Honest i → s.shares i = some (fun _ => 0, 0)) ∧
    s.ks = 0 ∧ (∀ i, s.links (i, 0, 0) = L i) ∧ s.log.length ≤ m) ?_ hi (m := 0)
    ⟨rfl, rfl, fun i hi => by simp [named, loaded, good, hi], rfl, fun _ => rfl, le_rfl⟩ (by omega)
  rintro s L m i x r k n ⟨a₀, a₁, a₂, a₃, a₄, a₅⟩ hm hi p hn
  refine ⟨{ s with links := update s.links (i, 0, 0) k, log := n.map (i, ·) ++ s.log }, ?_, a₀, a₁, a₂, a₃,
    fun j => by by_cases e : j = i <;> simp [e, a₄], by simp only [List.length_append, List.length_map]; omega⟩
  have e := w.room (s.log.map ((group G).gid, ·)) (group G).gid (by rw [List.length_map]; omega)
  simp only [request, Rest.Dealt.answer, a₁, a₂ i hi, a₃, a₄, e, fixed_map, fixed_via _ (tableOf_serves hp i), Bool.true_and]
  exact (PMF.mem_support_map_iff _ _ _).2 ⟨(r, k, n), p, rfl⟩
theorem shareOf_zero (i : Party G) (S : SignerSet G) : Rest.shareOf (fun _ => 0) i S = 0 := by
  rw [Rest.shareOf, Rime.Live.Sign.shareOf_zero, sub_zero]
theorem goes_loads (tb : Table T) (y) (z : T.short 0 = true) (l l' : List (Party G)) (h : ∀ i ∈ l', Honest i) (n : (l ++ l').Nodup) :
    Goes tb (Rest.Dealt.answer C') (loaded T y l) (loads l') (loaded T y (l ++ l')) := by
  induction l' generalizing l with
  | nil => rw [List.append_nil]; exact .nil _
  | cons i l' ih =>
    have := ih (l ++ [i]) (fun j hj => h j (List.mem_cons_of_mem _ hj)) (by simpa using n)
    rw [List.append_assoc] at this
    refine .cons (mem_ev ?_) this
    have hi : i ∉ l := fun m => List.disjoint_of_nodup_append n m List.mem_cons_self
    have e : (if i ∈ C'.1 then fun _ => 0 else update (fun _ : Rest.Slot G => (0 : Pair)) C' 0) = fun _ => 0 := by
      split <;> simp
    simp only [Rest.Dealt.answer, loaded, start0, ev_pure, h i List.mem_cons_self, hi, if_false, and_self, if_true, e,
      Live.Sign.image_zero, shareOf_zero, z, implies_true, Prod.mk.injEq, true_and, Rest.Dealt.State.mk.injEq, and_true]
    funext j; by_cases e : j = i <;> simp [e]
theorem goes_setup {tb : Table T} {y} (star : some (y, 0) ∈ T.star.support) (short : T.short 0 = true) :
    Goes tb (Rest.Dealt.answer C') (start0 T) (setup y) (named T y) := by
  refine .cons (s' := { start0 T with star := some (some (y, 0)) }) ?_ (.cons (s' := loaded T y []) (mem_ev ?_)
    ((goes_loads C' _ y short [] (good G) (fun i hi => by simpa [good] using hi)
      ((List.nodup_finRange _).filter _)).append (.cons (mem_ev ?_) (.nil _))))
  · simp only [Rest.Dealt.answer, start0, if_true, fixed_map, fixed_sample]
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, star, rfl⟩
  · simp [Rest.Dealt.answer, start0, loaded, Live.Sign.image_zero]
  · simp +contextual [Rest.Dealt.answer, start0, loaded, named, group, good]
theorem zero_mem_starLaw (l : List (ℕ × ℕ)) (h : ∃ X, G.dist.draw X = some 0) :
    some (any (Rest.hintLaw l 0), 0) ∈ (Rest.starLaw G l).support := by
  obtain ⟨X, hX⟩ := h
  exact (PMF.mem_support_bind_iff _ _ _).2 ⟨some 0, (PMF.mem_support_map_iff _ _ _).2 ⟨X, mem_unif X, hX⟩,
    (PMF.mem_support_map_iff _ _ _).2 ⟨_, any_mem _, rfl⟩⟩
theorem plays (w : Wide G.W) (c : Win) {v : Handler T} (hs : ∀ x, v (.h x) ∈ (T.law x).support) (hp : ∀ j u, v (.pair j u) = G.W.prf.use 0 u) {y}
    (star : some (y, 0) ∈ T.star.support) (short : T.short 0 = true) {l L}
    (h : Runs (fun i x k => fixed v (T.step (group G) (share i) free x k)) (fun _ => T.empty) l L)
    (hi : ∀ m ∈ l, Honest m.i) (hn : l.length < 49) :
    ∃ s, Ends (Rest.dealtGame T c C') (setup y ++ l.map request) s ∧ s.lost = false := by
  obtain ⟨s, go, e⟩ := goes_moves C' w hp y h hi hn
  exact ⟨s, ends_of (Rest.dealtGame T c C') _ (tableOf_support hs) (first_mem c C' _) (goes_lower ((goes_setup C' star short).append go)), e⟩
theorem ev_verdict {Z : Type} {V : Z → Type} (g : (z : Z) → V z) {hash : Bytes → Prog Z V Out} {o : Out}
    (hT : ∀ msg x, ¬ T.Released [] msg x) (c : Win) (h : ∀ y, Rime.Live.ev g (hash y) = o) (k : PK) :
    Rime.Live.ev g (Rest.verdict T c hash k [] [] [] (forged o) (forged o)) = true := by
  obtain ⟨x, e⟩ := Rime.Live.ev_pointOf g h k (format [] [])
  cases c <;> simp [Rest.verdict, e, hT]
attribute [local irreducible] Rest.verdict in
theorem wins (c : Win) {v : Handler T} (hs : ∀ x, v (.h x) ∈ (T.law x).support) {y}
    (star : some (y, 0) ∈ T.star.support) (short : T.short 0 = true) {o} (hf : ∀ y, v (.f y) = o)
    (hT : ∀ msg x, ¬ T.Released [] msg x) : ∃ B, 0 < (Rest.dealtGame T c C').chance B := by
  refine wins_of (Rest.dealtGame T c C') (tableOf v) (tableOf_support hs) ([], [], forged o, forged o) (first_mem c C' _)
    (goes_lower (goes_setup C' star short)) ?_
  change true ∈ (fixed (onGame _) (Hop.lower (Rest.verdict T c _ _ [] [] [] (forged o) (forged o)))).support
  exact (congrArg PMF.support (fixed_lower (tableOf v) _)).ge
    (Set.mem_of_eq_of_mem (ev_verdict (tableOf v) (hash := fun y => call (Rest.Dealt.Ora.f y)) hT c hf _).symm (Rime.Live.ev_mem _ _))
theorem mem_request {l : List (Move (Party G) (Note G) T.Rep)} {i x r n y} (h : (⟨i, x, r, n⟩ : Move _ _ T.Rep) ∈ l) :
    (⟨.request i (0, 0) true x, (r, n)⟩ : (c : Rest.Dealt.Call T) × c.Reply) ∈ setup y ++ l.map request :=
  List.mem_append_right _ (List.mem_map.2 ⟨_, h, rfl⟩)
end Rime.Estimates.Live.Sign.RD
