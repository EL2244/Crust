import Rime.Estimates.Repair.Proof.Dealt
import Rime.Estimates.Witness.Live.SignBase
import Rime.Estimates.Witness.Live.SignDealt
import Rime.Witness.Live.SignDealt
open Rime.Live.Sign
noncomputable section
namespace Rime.Estimates.Repair.Live.Sign.D
open Rime.Estimates.Live Rime.Estimates.Live.Sign Rime.Estimates.Live.Sign.D
open Classical Function Common
open Finset hiding image_zero
open Shared.Games Shared.GamesRime
open Shared.Games.Lifted (fixed_bind fixed_pure fixed_map fixed_sample)
open Rime.Live (Goes onGame fixed_lower forged wins_of fine)
open Rime.Live.Sign (ev ev_bind ev_pure ev_each ev_map ev_call ev_mem mem_bind mem_ev mem_unif free fixed_via goes_lower good image_zero use_support any any_mem)
variable {G : Setting} {T : Signer G}
abbrev Handler (T : Signer G) := (x : Ask G T.P) → x.Reply T.A
abbrev Table (T : Signer G) := (z : Dealt.Ora T) → z.Ans
abbrev Calls (T : Signer G) := Play (Dealt.Call.Reply (T := T))
def start0 (T : Signer G) : Dealt.State T := ⟨0, 0, 0, none, none, fun _ => none, false, none, fun _ => T.empty, []⟩
theorem first_mem (c : Win) (C' : PieceSet G) (tb : Table T) :
    ((0, 0, fun _ => (G.W.identity.gen 0).1), start0 T) ∈ (fixed (onGame tb) ((dealtGame T c C').first ())).support :=
  mem_bind (by rw [fixed_sample]; exact mem_unif 0) (mem_bind (by rw [fixed_sample]; exact mem_unif 0)
    (mem_bind (by rw [fixed_sample]; exact mem_unif 0) (mem_ev rfl)))
def tableOf (v : Handler T) : Table T | .s x => v (.h x) | .f y => v (.f y) | .own _ u => v (.own u) | .pair _ _ u => v (.pair G.W.h u)
theorem tableOf_serves {v : Handler T} (hp : ∀ j u, v (.pair j u) = G.W.prf.use 0 u) (i x) :
    fixed (tableOf v) (Dealt.serves i 0 x) = PMF.pure (v x) := by
  rcases x with x | y | u | ⟨j, u⟩
  · rfl
  · rfl
  · rfl
  · simp only [Dealt.serves]; split
    · exact congrArg PMF.pure ((hp _ u).trans (hp j u).symm)
    · exact congrArg PMF.pure (hp j u).symm
theorem tableOf_support {v : Handler T} (hs : ∀ x, v (.h x) ∈ (T.law x).support) : ∀ z, tableOf v z ∈ z.law.support
  | .s x => hs x | .f _ => mem_unif _ | .own _ u => use_support u _ | .pair _ _ u => use_support u _
def loads (l : List (Party G)) : Calls T := l.map fun i => ⟨.load i (fun _ => 0) 0, true⟩
def loaded (T : Signer G) (y : Fin 64) (l : List (Party G)) : Dealt.State T := { start0 T with
  star := some (some (y, 0)), img := some fun _ => 0, shares := fun i => if i ∈ l then some (fun _ => 0, 0) else none }
def group (G : Setting) : Group G := ⟨Estimates.Live.Sign.D.group G, 0⟩
def named (T : Signer G) (y : Fin 64) : Dealt.State T := { loaded T y (good G) with group := some (group G) }
export Rime.Estimates.Live.Sign.D (share)
def setup (y : Fin 64) : Calls T :=
  ⟨.tries, some y⟩ :: ⟨.deal fun _ => 0, some 0⟩ :: loads (good G) ++ [⟨.name 0 0 fun _ => none, ()⟩]
def request (m : Sign.Move (Party G) (Note G) T.Rep) : (x : Dealt.Call T) × x.Reply := ⟨.request m.i (0, 0) true m.x, (m.r, m.n)⟩
variable (C' : PieceSet G)
theorem goes_moves (w : Live.Sign.Wide G.W) {v : Handler T} (hp : ∀ j u, v (.pair j u) = G.W.prf.use 0 u) (y) {l L}
    (h : Sign.Runs (fun i x k => fixed v (T.step (group G) (share i) free x k)) (fun _ => T.empty) l L)
    (hi : ∀ m ∈ l, Honest m.i) (hn : l.length < 49) :
    ∃ s, Goes (tableOf v) (Dealt.answer C') (named T y) (l.map request) s ∧ s.lost = false := by
  refine Exists.imp (fun s (e : ∃ _ : ℕ, _ ∧ _) => e.elim fun _ a => ⟨a.1, a.2.1⟩) <| h.goes (tb := tableOf v)
    (h := Dealt.answer C') (s := named T y) request Honest (fun s L m => s.lost = false ∧ s.group = some (group G) ∧ (∀ i, Honest i → s.shares i = some (fun _ => 0, 0)) ∧
    s.ks = 0 ∧ (∀ i, s.links (i, 0, 0) = L i) ∧ s.log.length ≤ m) ?_ hi (m := 0)
    ⟨rfl, rfl, fun i hi => by simp [named, loaded, good, hi], rfl, fun _ => rfl, le_rfl⟩ (by omega)
  rintro s L m i x r k n ⟨a₀, a₁, a₂, a₃, a₄, a₅⟩ hm hi p hn
  refine ⟨{ s with links := update s.links (i, 0, 0) k, log := n.map (i, ·) ++ s.log }, ?_, a₀, a₁, a₂, a₃,
    fun j => by by_cases e : j = i <;> simp [e, a₄], by simp only [List.length_append, List.length_map]; omega⟩
  have e := w.room (s.log.map ((group G).gid, ·)) (group G).gid (by rw [List.length_map]; omega)
  simp only [request, Dealt.answer, a₁, a₂ i hi, a₃, a₄, e, fixed_map, fixed_via _ (tableOf_serves hp i), Bool.true_and]
  exact (PMF.mem_support_map_iff _ _ _).2 ⟨(r, k, n), p, rfl⟩
theorem goes_loads (tb : Table T) (y) (z : ∀ i S, G.check i S 0 = true) (l l' : List (Party G)) (h : ∀ i ∈ l', Honest i) (n : (l ++ l').Nodup) :
    Goes tb (Dealt.answer C') (loaded T y l) (loads l') (loaded T y (l ++ l')) := by
  induction l' generalizing l with
  | nil => rw [List.append_nil]; exact .nil _
  | cons i l' ih =>
    have := ih (l ++ [i]) (fun j hj => h j (List.mem_cons_of_mem _ hj)) (by simpa using n)
    rw [List.append_assoc] at this
    refine .cons (mem_ev ?_) this
    have hi : i ∉ l := fun m => List.disjoint_of_nodup_append n m List.mem_cons_self
    have e : (if i ∈ C'.1 then fun _ => 0 else update (fun _ : PieceSet G => (0 : Pair)) C' 0) = fun _ => 0 := by
      split <;> simp
    simp only [Dealt.answer, loaded, start0, ev_pure, h i List.mem_cons_self, hi, if_false, and_self, if_true, e,
      Live.Sign.image_zero, Rime.Live.Sign.shareOf_zero, z, implies_true, Prod.mk.injEq, true_and, Dealt.State.mk.injEq, and_true]
    funext j; by_cases e : j = i <;> simp [e]
export Rime.Estimates.Live.Sign.D (mem_mapM)
theorem goes_setup {v : Handler T} (hp : ∀ j u, v (.pair j u) = G.W.prf.use 0 u) {y}
    (star : some (y, 0) ∈ (pieceLaw G (List.finRange 64)).support) (check : ∀ i S, G.check i S 0 = true)
    (ready : ∀ i, Honest i → T.ready i (fun _ => 0) (ev v (noise (T.tag 0) (T.label 0) i)) = true) :
    Goes (tableOf v) (Dealt.answer C') (start0 T) (setup y) (named T y) := by
  refine .cons (s' := { start0 T with star := some (some (y, 0)) }) ?_ (.cons (s' := loaded T y []) (mem_ev ?_)
    ((goes_loads C' _ y check [] (good G) (fun i hi => by simpa [good] using hi)
      ((List.nodup_finRange _).filter _)).append (.cons ?_ (.nil _))))
  · simp only [Dealt.answer, start0, if_true, fixed_map, fixed_sample]
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, star, rfl⟩
  · simp [Dealt.answer, start0, loaded, Live.Sign.image_zero]
  · simp only [Dealt.answer, loaded, start0, List.nil_append]
    rw [if_pos ⟨trivial, fun i hi => by simp [good, hi]⟩, fixed_map]
    refine (PMF.mem_support_map_iff _ _ _).2 ⟨_, mem_mapM _ _ true _ fun i _ => ?_, by simp [named, loaded, start0, group, Estimates.Live.Sign.D.group]⟩
    split_ifs with hi
    · rw [Option.elim, fixed_map, fixed_via _ (tableOf_serves hp i)]
      exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, ev_mem _ _, ready i (by simpa [good] using hi)⟩
    · exact mem_ev rfl
theorem plays (w : Live.Sign.Wide G.W) (c : Win) {v : Handler T} (hs : ∀ x, v (.h x) ∈ (T.law x).support) (hp : ∀ j u, v (.pair j u) = G.W.prf.use 0 u) {y}
    (star : some (y, 0) ∈ (pieceLaw G (List.finRange 64)).support) (check : ∀ i S, G.check i S 0 = true)
    (ready : ∀ i, Honest i → T.ready i (fun _ => 0) (ev v (noise (T.tag 0) (T.label 0) i)) = true) {l L}
    (h : Sign.Runs (fun i x k => fixed v (T.step (group G) (share i) free x k)) (fun _ => T.empty) l L)
    (hi : ∀ m ∈ l, Honest m.i) (hn : l.length < 49) :
    ∃ s, Ends (dealtGame T c C') (setup y ++ l.map request) s ∧ s.lost = false := by
  obtain ⟨s, go, e⟩ := goes_moves C' w hp y h hi hn
  exact ⟨s, ends_of (dealtGame T c C') _ (tableOf_support hs) (first_mem c C' _) (goes_lower ((goes_setup C' hp star check ready).append go)), e⟩
theorem ev_verdict {Z : Type} {V : Z → Type} (g : (z : Z) → V z) {hash : Bytes → Prog Z V Out} {o : Out}
    (hT : ∀ msg x, ¬ T.Released [] msg x) (c : Win) (h : ∀ y, Rime.Live.ev g (hash y) = o) (k : PK) :
    Rime.Live.ev g (verdict T c hash k [] [] [] (forged o) (forged o)) = true := by
  obtain ⟨x, e⟩ := Rime.Live.ev_pointOf g h k (format [] [])
  cases c <;> simp [verdict, e, hT]
attribute [local irreducible] verdict in
theorem wins (c : Win) {v : Handler T} (hs : ∀ x, v (.h x) ∈ (T.law x).support) (hp : ∀ j u, v (.pair j u) = G.W.prf.use 0 u) {y}
    (star : some (y, 0) ∈ (pieceLaw G (List.finRange 64)).support) (check : ∀ i S, G.check i S 0 = true)
    (ready : ∀ i, Honest i → T.ready i (fun _ => 0) (ev v (noise (T.tag 0) (T.label 0) i)) = true) {o} (hf : ∀ y, v (.f y) = o)
    (hT : ∀ msg x, ¬ T.Released [] msg x) : ∃ B, 0 < (dealtGame T c C').chance B := by
  refine wins_of (dealtGame T c C') (tableOf v) (tableOf_support hs) ([], [], forged o, forged o) (first_mem c C' _)
    (goes_lower (goes_setup C' hp star check ready)) ?_
  change true ∈ (fixed (onGame _) (Hop.lower (verdict T c _ _ [] [] [] (forged o) (forged o)))).support
  exact (congrArg PMF.support (fixed_lower (tableOf v) _)).ge
    (Set.mem_of_eq_of_mem (ev_verdict (tableOf v) (hash := fun y => call (Dealt.Ora.f y)) hT c hf _).symm (Rime.Live.ev_mem _ _))
theorem mem_request {l : List (Sign.Move (Party G) (Note G) T.Rep)} {i x r n y} (h : (⟨i, x, r, n⟩ : Sign.Move _ _ T.Rep) ∈ l) :
    (⟨.request i (0, 0) true x, (r, n)⟩ : (c : Dealt.Call T) × c.Reply) ∈ setup y ++ l.map request :=
  List.mem_append_right _ (List.mem_map.2 ⟨_, h, rfl⟩)
end Rime.Estimates.Repair.Live.Sign.D
