import HelpersCores.Wire.Witness.Run
/-! # The view of a corrupt party, and what one more corrupt party would see -/
noncomputable section
namespace HelpersCores.Wire.Witness
open Classical Finset Function Common Common.KeyOnly Common.Channels
open NunatakCores (Profile Parties Draw)
open NunatakCores.Plain (Known Widths)
open NunatakCores.Plain.Witness (crew line nine one first)
open HelpersCores.Witness (design)
section Any
variable {p : Profile} {Γ : Parties} {L : Locks} {C : Cast p Γ L} {K : ℕ}
/-- One member and no row, from any state in which this label is new: the message is the input. -/
theorem clear' {Id U ρ Λ K : Type} [AddCommGroup U] [LinearOrder Id] [Fintype Id] [Fintype U] (S : Shape Id U ρ Λ) (κ : K) (j l x T R s)
    (hm : S.members l = {j}) (hr : S.rows l = []) (hs : (s.2 l).2 j = none) :
    (lawWith (S.ground Pads.real) (S.code κ (.send j l x T) R) s).map (·.1.1) = PMF.pure (x κ) := by
  simp only [Shape.code, hr, Shape.gather, Shape.pad, pure_bind]
  rw [lawWith_call_seq]
  simp only [Shape.ground, family, hm, lawWith_map, lawWith_call, Pads.real]
  simp [hs, Pads.share, PMF.pure_map, PMF.pure_bind]
/-- The move `sees` is one message under `own` once its guard holds. -/
theorem sees_step (w H Q pub z) (k : Fin K) (α o B D X a) (hc : Own.Corrupt (C := C) o) (hh : (α.1, a) ∈ D.handed) (hf : front B D α = some X) :
    step (C := C) w H Q pub z k (.sees α o) (B, D) = (·, B, D) <$> runAll w pub z B D k [.send (Γ.hidden X.crew) (.own α X.crew o)] := by
  simp only [step, hf, Option.elim_some]; rw [if_pos ⟨hc, a, hh⟩]
/-- **At the first call for the view of a holder, the real layer shows its true share.** The claim reads neither corruption nor the move. At distinct nonzero places, the share of a holder
in `named` is the value that the adversary named (`point_named`), and that of a holder outside `named` fixes `s₁` modulo `q` (`share_fixes`). No run with one more corrupt holder is played. -/
theorem sees_share (w pub) (z : Secrets p) (k : Fin K) (α j B D X) (κ : Keys Γ L K) (R s) (hf : front B D α = some X) (hs : (s.2 (k, Label.own α X.crew (.share j))).2 (Γ.hidden X.crew) = none) :
    (lawWith ((shape C K).ground Pads.real) ((shape C K).code κ (.send (Γ.hidden X.crew) (k, .own α X.crew (.share j))
      (fun κ : Keys Γ L K => sendIn w pub z B D (Γ.hidden X.crew) (.own α X.crew (.share j)) fun i => κ (k, i)) (claim pub B D (.own α X.crew (.share j)))) R) s).map (·.1.1) =
      PMF.pure (C.five (point C.holder C.named (modq z.s.1) X.key.s j)) := by
  rw [clear' _ _ _ _ _ _ _ _ rfl rfl hs]; simp only [sendIn, hf, Option.elim_some]
theorem share_fixes (inj : Injective C.holder) (ne : ∀ j, C.holder j ≠ 0) {j} (hj : j ∉ C.named) (s s' : Vec 5 Fq) (ν)
    (h : C.five (point C.holder C.named s ν j) = C.five (point C.holder C.named s' ν j)) : s = s' :=
  outside inj ne hj s s' ν (congrArg (·.2.1) h)
/-- Control: the call fits only if the point is the named one, which fails for a corrupt helper outside `plus` at all nonces but one (`outside`). -/
theorem fits_needs (w pub) (z : Secrets p) (k : Fin K) (α a B D X ε) (t : Shape.Shown _ C.U _ _) (g) (hf : front B D α = some X)
    (new : t.sent (k, Label.own α X.crew (.points a)) (Γ.hidden X.crew) = none)
    (fit : (shape C K).Fits (unif (Keys Γ L K)) ε t g (.send (Γ.hidden X.crew) (k, .own α X.crew (.points a))
      (fun κ => sendIn w pub z B D (Γ.hidden X.crew) (.own α X.crew (.points a)) fun i => κ (k, i)) (claim pub B D (.own α X.crew (.points a))))) :
    point C.pt C.plus (z.draw α).items.1.xi X.xi a = X.xi a := by
  have := (fit (mem_singleton_self _) new (by simp [Shape.Last, shape])).2.2
  simp only [claim, hf, Option.map_some, Option.elim_some, Shape.sum, shape, erase_singleton, sum_empty, List.map_nil, List.sum_nil, add_zero, sendIn] at this
  exact congrArg (·.2.1) (this 0)
end Any
variable {Q : ℕ} {g : Bytes → Out} {key : Key} {κ : Keys crew design 1} {c : HelpersCores.Cells crew design}
/-- **`sees` is played.** After the batch of `plays`, each view of a corrupt party gets one value. -/
theorem sees_plays (hQ : 0 < Q) {U : Vec 5 ℤ} (hU : nine.Others 7 U) {ν : Known line} (hν : ν.Valid nine) (x : Draw line) (hm : x.masks ∈ nine.masks.support) (o : Own all) (ho : o.Corrupt) :
    Can Q g key κ (fun m _ _ _ _ => List.length m = 1) (do batch U ν; let m ← does (.sees first o); pure m) {} {} (c, {}, {}) fun _ => none := by
  refine Can.seq ((batch_reaches (g := g) (key := key) (κ := κ) (c := c) hQ hU hν x hm).mono ?_)
  rintro _ B D u R ⟨ready, -, -, hd, -⟩
  obtain ⟨X, hX⟩ : ∃ X, front B D first = some X := by simp [front, show B.requests[first.1]? = _ from ready.req, ready.rounds]
  refine .step ?_
  rw [sees_step _ _ _ _ _ _ _ _ _ _ X eight ho hd hX]
  exact .map (.seq ((does_act _).mono fun _ _ _ _ => .seq (.pure (.pure (.pure rfl)))))
end HelpersCores.Wire.Witness
