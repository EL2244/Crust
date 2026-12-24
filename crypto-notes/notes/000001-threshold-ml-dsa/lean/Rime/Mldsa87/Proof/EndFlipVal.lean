import Common.Hops.Proof.On
import Rime.Mldsa87.Proof.EndFlipCouple
import Rime.Mldsa87.Proof.EndFlipSplit
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Ideal.Flipping
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Mldsa87.Box (head Named)
open scoped ENNReal
variable {ρ : Row} {T : ℕ} {Cn : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn) (g : (z : Cell ρ T) → z.Ans Cn)
variable (L : Label ρ T) (v₀ : Fin ρ.K → Fin ρ.n → Fin (2 ^ 128)) {c c' : Fin (2 ^ 128)}

theorem label_beta (r r' : Res ρ T) (h2 : r'.2 = r.2) (F : Info ρ T → Fin ρ.K → Fin ρ.n → Fin (2 ^ 128))
    (h1 : r'.1 = r.1.map fun yi => (yi.1, yi.2.map fun e => { e with β := F e })) : label r' = label r := by
  unfold label
  rw [h1, h2]
  rcases r.1 with _ | ⟨y, _ | e⟩ <;> rfl
theorem mark_other (s : State ρ T) (tk : Fin T) (i : Fin ρ.n) (r : Option Dig) (h : ¬ (tk = L.tk ∧ i = L.i)) :
    mark s tk i r L.tk L.i = s.used L.tk L.i := by
  unfold mark
  by_cases e : L.tk = tk
  · subst e
    rw [update_self, update_of_ne fun c => h ⟨rfl, c.symm⟩]
  · rw [update_of_ne e]
theorem stay (x : Call ρ T) (s : State ρ T) (b : Bad O g L s) (r) (hr : r ∈ (fixed (with_ g L v₀ c) (answer O .plain x s)).support) :
    Bad O g L r.2 := by
  by_cases px : ∃ tk mu i, x = .peek tk mu i
  swap
  · push Not at px
    obtain ⟨l, u, -, -, -⟩ := other_support O _ x px s r hr
    unfold Bad; rw [l, u]; exact b
  obtain ⟨tk, mu, i, rfl⟩ := px
  rcases peek_support O _ s tk mu i r hr with e | ⟨d, hd, nl, -, -, hu, e | e | ⟨G, e, -⟩⟩
  · rw [e]; exact b
  all_goals rw [e]
  all_goals have b2 := b.resolve_left nl
  · refine .inr ⟨b2.1, ?_⟩
    show mark s tk i none L.tk L.i = _
    rw [mark_other L s tk i none fun c => by rw [c.1, c.2, b2.2] at hu; cases hu]
    exact b2.2
  · exact .inl rfl
  · refine .inr ⟨b2.1, ?_⟩
    show mark s tk i (some mu) L.tk L.i = _
    rw [mark_other L s tk i (some mu) fun c => by rw [c.1, c.2, b2.2] at hu; cases hu]
    exact b2.2
theorem with_cell (c₀ : Fin (2 ^ 128)) (z : Cell ρ T) (hz : z ≠ .coins (at₀ L)) : with_ g L v₀ c₀ z = g z := update_of_ne hz _ _
theorem with_vw (c₀ : Fin (2 ^ 128)) (d : Data ρ) (tk : Fin T) (mu : Dig) : vw O (with_ g L v₀ c₀) d tk mu = vw O g d tk mu :=
  vw_update O g _ _ d tk mu
theorem with_pk (c₀ : Fin (2 ^ 128)) (y : Bytes) : pk (with_ g L v₀ c₀) y = pk g y := pk_update g _ _ y
theorem close_with (c₀ : Fin (2 ^ 128)) (o : Dig × Bytes) (s : State ρ T) {y : Bytes} {e : Info ρ T}
    (h : (Hop.eval (with_ g L v₀ c₀) (close O o s)).1 = some (y, some e)) (hl : e.tk = L.tk ∧ e.d = L.d ∧ e.mu = L.mu) :
    e.β = put v₀ L.k L.i c₀ ∧ e.p = (fun k => pk g (e.v.x k)) ∧ e.v = vw O g e.d e.tk e.mu := by
  have hi := close_fst O _ o s y (some e) h
  obtain ⟨-, ev, eβ, ep⟩ := probe_some O _ s.slots y e hi.symm
  obtain ⟨a1, a2, a3⟩ := hl
  refine ⟨?_, by rw [ep]; funext k; exact with_pk g L v₀ c₀ _, by rw [ev, with_vw]⟩
  rw [eβ, a1, a2, a3]
  exact update_self ..
theorem turn_val (hc' : ¬ heads ρ c') (p : Prog (Call ρ T) Call.Reply (Dig × Bytes)) (s : State ρ T) :
    Hop.val (fun x s => fixed (with_ g L v₀ c) (answer O .plain x s)) (fun a s => avg (fixed (with_ g L v₀ c) (close O a s)) (flipped L true)) p s ≤
    Hop.val (fun x s => fixed (with_ g L v₀ c') (answer O .plain x s)) (fun a s => avg (fixed (with_ g L v₀ c') (close O a s)) (flipped L false)) p s := by
  have fe (c₀ : Fin (2 ^ 128)) (a : Dig × Bytes) (s : State ρ T) (φ : Res ρ T → ℝ≥0∞) :
      avg (fixed (with_ g L v₀ c₀) (close O a s)) φ = φ (Hop.eval (with_ g L v₀ c₀) (close O a s)) := by
    rw [fixed_eval (g := with_ g L v₀ c₀) (noDraw_close O a s), avg_pure]
  refine val_until (Bad O g L) (fun x s b r hr => stay O g L v₀ x s b r hr) (fun x s r hs hr => ?_) (fun a s b => ?_)
    (fun a s hs => ?_) p s
  · by_cases px : ∃ tk mu i, x = .peek tk mu i
    · obtain ⟨tk, mu, i, rfl⟩ := px
      exact peek_le O g L v₀ s tk mu i hs r hr
    · push Not at px
      unfold with_
      rw [other_update O g _ _ x px s, other_update O g _ _ x px s]
  · rw [fe]
    unfold flipped
    refine if_neg fun h => ?_
    obtain ⟨l, lab, -⟩ := h
    rw [close_snd] at l
    obtain ⟨y, e, e1, t1, t2, t3, pu⟩ := label_some L lab
    obtain ⟨-, ep, ev⟩ := close_with O g L v₀ c a s e1 ⟨t1, t2, t3⟩
    rcases b with b | ⟨pp, uu⟩
    · exact l b
    rw [close_snd, t1, t3] at pu
    rcases pu with pu | pu
    · rw [ep, ev, t1, t2, t3] at pu
      have pu' : pk g ((vw O g L.d L.tk L.mu).x L.k) = none := pu
      rw [pu'] at pp; cases pp
    · exact pu uu
  · rw [fe, fe]
    unfold flipped
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      obtain ⟨l, lab, y, e, e1, others, me⟩ := h1
      obtain ⟨y', e', e1', t1, t2, t3, -⟩ := label_some L lab
      rw [e1] at e1'; cases e1'
      obtain ⟨eβ, -, -⟩ := close_with O g L v₀ c a s e1 ⟨t1, t2, t3⟩
      have cg := close_congr O (with_ g L v₀ c) (with_ g L v₀ c') (fun y => by rw [with_cell _ _ _ _ _ (by simp),
        with_cell _ _ _ _ _ (by simp)]) (fun h => by rw [with_cell _ _ _ _ _ (by simp), with_cell _ _ _ _ _ (by simp)])
        (fun d tk mu => by rw [with_vw, with_vw]) (fun y => by rw [with_pk, with_pk]) a s
      have lab' : label (Hop.eval (with_ g L v₀ c') (close O a s)) = some L := by
        rw [label_beta (Hop.eval (with_ g L v₀ c) (close O a s)) _ ((close_snd O _ a s).trans (close_snd O _ a s).symm) _ cg]
        exact lab
      rw [e1, Option.map_some] at cg
      refine h2 ⟨by rw [close_snd]; rw [close_snd] at l; exact l, lab', y, _, cg, fun j hj nj => ?_, ?_⟩
      · have := others j hj nj
        show heads ρ (with_ g L v₀ c' (.coins (some e.d, e.tk, e.mu)) L.k j) = true
        rw [t1, t2, t3, show with_ g L v₀ c' (.coins (some L.d, L.tk, L.mu)) = put v₀ L.k L.i c' from update_self ..,
          put_ne _ _ _ _ _ _ (.inr nj)]
        rw [eβ, put_ne _ _ _ _ _ _ (.inr nj)] at this
        exact this
      · show heads ρ (with_ g L v₀ c' (.coins (some e.d, e.tk, e.mu)) L.k L.i) = false
        rw [t1, t2, t3, show with_ g L v₀ c' (.coins (some L.d, L.tk, L.mu)) = put v₀ L.k L.i c' from update_self ..]
        simp only [put, update_self]
        simpa using hc'
    · exact zero_le
    · exact le_rfl
end Rime.Mldsa87.Ideal.Flipping
