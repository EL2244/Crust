-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.GapFirstBase`.
import MoulinHelped.Adaptive.Static.Proof.Fast.GapCalmBase
import MoulinHelped.Adaptive.Static.Proof.Fast.TidyFacts
import MoulinHelped.Adaptive.Static.Proof.Fast.UpFirstLaw
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Gap
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.Fast.First
open Moulin.Engine (nth)
open MoulinHelped.Adaptive.Brief (Box boxL boxR)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w₀ w : World G} {s : State G} {ds : List (Due G)} {p : Entries G} {γ : Shift G} {b b' : Box G}
  {a : PrepRun G} {κ : PrepResult G} {I : SessionId G}

theorem run_lt (W : Well w₀ g s ds) {x : OnlineRun G} (hx : x ∈ s.runs) : x.own.1 < ds.length := by
  obtain ⟨C, hC, -⟩ := W.tidy.runs x hx
  exact crowds_size w₀ ds ▸ (List.getElem?_eq_some_iff.1 hC).1
theorem tied_first (hG : G.Ok) (W : Well w₀ g s ds) (J : Tied g w₀ s ds p γ b b') (same : w.committed = w₀.committed) {v v' σ : Party G → OutputShares} {D : Due G}
    (R : Well (w.with I v) g s (ds ++ [D])) (u u' : ℕ → Vals) (old : ∀ n < ds.length, u' n = b'.guards n) :
    let C := crowdAt (w.with I v) ds.length D
    (∀ j ∈ (C.t.parties ∪ C.t.receivers) \ G.corrupt, fill C.t j (D.key j) (D.raw j + v' j) = C.E j - σ j) → (¬ C.t matches .batch .. → σ = 0) →
    (∀ S key K, C.t = .batch S key K → Lowered g s C key (u' ds.length) σ) →
    Tied g (w.with I v) s (ds ++ [D]) (p ++ [(I, v')]) (update γ ds.length σ) { b with guards := u } { b' with guards := u' } ∧
      less s (update γ ds.length σ) = less s γ := by
  intro C due plain low
  have len : ds.length = w.committed.length := same ▸ W.owes.length_eq
  have plen : p.length = ds.length := by simpa [len, same] using congrArg List.length J.rids
  replace J := J.same same
  have lt (C') (h : C' ∈ w.crowds ds) : C'.no < ds.length := crowds_size w ds ▸ (List.getElem?_eq_some_iff.1 (crowd_get h)).1
  have cs := crowds_add len I v D
  refine ⟨⟨?_, ?_, fun C' h => ?_, fun C' h S key K ht => ?_, J.tables, J.keys, J.extra⟩, ?_⟩
  · simp only [World.with, List.map_append, J.rids, List.map_cons, List.map_nil]
  · intro no D' C' y hD hC hy j hj hb
    rw [cs] at hC
    rcases lt_trichotomy no ds.length with hn | rfl | hn
    · rw [List.getElem?_append_left hn] at hD
      rw [List.getElem?_append_left (by rwa [crowds_size])] at hC
      rw [List.getElem?_append_left (by omega)] at hy
      rw [update_of_ne hn.ne]
      exact J.due no D' C' y hD hC hy j hj hb
    · rw [List.getElem?_concat_length] at hD
      rw [← crowds_size w, List.getElem?_concat_length, crowds_size] at hC
      rw [← plen, List.getElem?_concat_length] at hy
      obtain rfl := Option.some.inj hD; obtain rfl := Option.some.inj hC; obtain rfl := Option.some.inj hy
      rw [update_self]; exact due j hj
    · rw [List.getElem?_eq_none (by simp; omega)] at hD; cases hD
  · rcases List.mem_append.1 (cs ▸ h) with h | h
    · rw [update_of_ne (lt C' h).ne]; exact J.plain C' h
    · obtain rfl := List.mem_singleton.1 h
      exact fun n => (update_self ..).trans (plain n)
  · rcases List.mem_append.1 (cs ▸ h) with h' | h'
    · rw [update_of_ne (lt C' h').ne]
      exact ⟨by have := (J.batch C' h' S key K ht).1; rwa [← old _ (lt C' h')] at this, (J.batch C' h' S key K ht).2⟩
    · obtain rfl := List.mem_singleton.1 h'
      refine ⟨(update_self (β := fun _ => Party G → OutputShares) ds.length σ γ).symm ▸ low S key K ht, fun d un _ all => ?_⟩
      obtain ⟨j, hj⟩ := (keepers_card hG (R.tidy.ok (crowd_get h)) ht).2.2.2
      obtain ⟨x, hx, -, nx, -⟩ := R.tidy.mark_run (crowd_get h) R.shorts ((J.keys j d).1 (J.tables.2 ▸ all j hj)) un
      exact absurd nx (run_lt W hx).ne
  · have : s.runs.map (lower (update γ ds.length σ)) = s.runs.map (lower γ) :=
      List.map_congr_left fun x hx => by simp only [lower, update_of_ne (run_lt W hx).ne]
    rw [less, this]; rfl

theorem term_moved {t : Task G} {j : Party G} {q : ReadyBatch} {o o' σ τ : OutputShares} {y : Vals} (hn : t.attempts ≤ 32 ∧ #t.signers ≤ 128)
    (h : SameOn o o') (h' : SameOn (o - τ) (o' - σ)) (pad : τ .pad = cut (2 ^ 21, 2 ^ 21)
      (y - weightIn t.dealers.toFinset j • (depositProducts t q o' - depositProducts t q (o' - σ)))) :
    depositShare t j q (o - τ) = depositShare t j q o - cut t.terms y := by
  have b1 : 512 + 2788 * t.attempts ≤ 2 ^ 21 := by omega
  have b2 : (8 + 8 * #t.signers) * t.attempts ≤ 2 ^ 21 := (Nat.mul_le_mul (by omega : _ ≤ 1032) hn.1).trans (by norm_num)
  have c (n : ℕ × ℕ) (x y : Vals) : cut n (x - y) = cut n x - cut n y := (cutL n).map_sub x y
  rw [depositShare, depositShare, deposited_congr _ h', deposited_congr _ h, Pi.sub_apply, pad, cut_plus, c, cut_big b1 b2, Task.terms, ← c, ← cut_plus,
    ← c, smul_sub]
  exact congrArg _ (by abel)
theorem ideal_guards {i : Fintype Brief.Guards} {S key K h} (ht : a.transcript.task = .batch S key K) (hh : a.transcript.task.IsLeader h) (Ψ : OutputShares → ℝ≥0∞) :
    avg (w.ideal a κ) Ψ = avg (Aim.unguarded World.ideal w a κ) fun o =>
      avg (@unif _ i _) fun y => Ψ (update o .macKeys (cut a.transcript.task.macCount (nth y))) := by
  obtain rfl : i = instFintypeGuards := Subsingleton.elim ..
  obtain ⟨seat, ⟨t, past⟩, own, log, wait, kept⟩ := a
  obtain rfl : t = _ := ht
  have e : ((Task.batch S key K : Task G).holders \ G.corrupt).min = some h := hh
  rw [Aim.unguarded, Up.mean_map]
  simp only [World.ideal, World.idealOn, e, Up.mean_bind', Up.mean_pure', Task.unguarded, update_idem]
  refine congrArg _ (funext fun m => congrArg _ (funext fun z => congrArg _ (funext fun δ => ?_)))
  refine ((Up.mean_const (unif Guards) _).symm.trans (Up.mean_congr _ fun y' _ => ?_))
  refine Up.mean_congr _ fun y _ => congrArg Ψ (funext fun x => ?_)
  by_cases c : x = .macKeys
  · subst c; rw [update_self]
  · rw [update_of_ne c]; cases x <;> first | rfl | exact absurd rfl c

end MoulinHelped.Adaptive.Gap
