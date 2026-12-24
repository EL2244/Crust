import Rime.Estimates.Proof.ExpandA.Exact
import Rime.Estimates.Proof.ExpandA.SwapCarry
import Rime.Estimates.Repair.Proof.ExpandA.Plan
import Rime.Estimates.Repair.Proof.ExpandA.SwapBase
import Rime.Estimates.Repair.Proof.ExpandA.WitSpec
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Wide.Swap
open Rime.Estimates.Wide Rime.Estimates.Wide.Swap
variable [Caps]
open Classical Function Shared.Games Common Rime.Estimates.Repair.Keygen
section
variable {I Q Q' α Z β σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}
theorem lazy_support {ν ν' : (z : Z) → PMF (V z)} (h : ∀ z, (ν z).support ⊆ (ν' z).support) (p : Prog Z V β) (T : Tab V) :
    (lazy ν p T).support ⊆ (lazy ν' p T).support := by
  induction p generalizing T with
  | ret a => exact subset_rfl
  | draw q k ih =>
    simp only [lazy_draw, PMF.support_bind]; exact Set.iUnion₂_mono fun b _ => ih b T
  | ask z k ih =>
    cases e : T z with
    | some v => rw [lazy_ask_some k e, lazy_ask_some k e]; exact ih v T
    | none =>
      rw [lazy_ask_none k e, lazy_ask_none k e, PMF.support_bind, PMF.support_bind]
      exact Set.iUnion₂_subset fun v hv => (ih v _).trans (Set.subset_biUnion_of_mem (u := fun a => (lazy ν' (k a) (update T z (some a))).support) (h z hv))
export Rime.Estimates.Wide.Swap (whole')
theorem full_pos (Tl : Tools) (Γ : Game I R α) (ok τ') (A : I → Prog (Ask ok) (Ask.Reply R) α) (h : 0 < (widenFull Γ ok τ').chance A) :
    0 < (widen Γ ok τ').chance A := by
  have e : (widenFull Γ ok τ').chance A = (lazy (laws (fun _ : Spot => unif Full) Γ.ν)
      (((widen Γ ok τ').play A).via fun z => whole' z <$> call (id z)) (fun _ => none) true).toReal := by
    refine (chance_on ..).trans ?_
    refine congrArg (fun p => (lazy _ p _ true).toReal) ((via_play ..).symm.trans (congrArg (Prog.via · _) ?_))
    funext z; cases z <;> rfl
  replace h := h.trans_eq (e.trans (congrArg (fun μ : PMF Bool => (μ true).toReal)
    (Tl.tables.1 _ _ _ _ _ (fun z => (laws (fun _ : Spot => unif Full) Γ.ν z).map (whole' z)) _ id whole' _ injective_id fun _ => rfl)))
  rw [chance_eq]
  refine ENNReal.toReal_pos (lazy_support (ν' := (widen Γ ok τ').ν) ?_ _ _ (ENNReal.toReal_pos_iff.1 h).1.ne') (PMF.apply_ne_top _ _)
  rintro (p | z)
  · exact fun (x : Stream) _ => PMF.mem_support_uniformOfFintype x
  · exact (congrArg PMF.support (PMF.map_id (Γ.ν z))).subset
theorem serve_via (h : (y : Q') → σ → Prog Z V (R' y × σ)) (r : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R β) (s : σ) :
    (p.via r).serve h s = p.serve (fun x s => (r x).serve h s) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x k ih => exact (serve_seq h (r x) _ s).trans (congrArg (Prog.bind _) (funext fun y => ih y.1 y.2))
theorem serve_each {h : (y : Q') → σ → Prog Z V (R' y × σ)} {s : σ} : ∀ {n} {f : Fin n → Prog Q' R' β} {g : Fin n → Prog Z V β},
    (∀ i, (f i).serve h s = (·, s) <$> g i) → (each n f).serve h s = (·, s) <$> each n g
  | 0, _, _, _ => rfl
  | _ + 1, f, g, e => by
    simp only [each, serve_seq, e 0, serve_each fun i => e i.succ, map_eq_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]; rfl
theorem play_via (f : Prog Z V (I × σ)) (h : (y : Q') → σ → Prog Z V (R' y × σ)) (l : α → σ → Prog Z V β) (r : (x : Q) → Prog Q' R' (R x))
    (B : I → Prog Q R α) : play f h l (fun i => (B i).via r) = play f (fun x s => (r x).serve h s) l B := by
  simp only [play, serve_via]
theorem lifted (Tl : Tools) {Γ : Game I R α} {o ok τ' ask read σ' w} (s : Slots Γ o ok τ' ask read σ' w)
    (lf : (c : Q) → Prog (Ask ok) (Ask.Reply R) (R c)) (hl : ∀ c, (∃ h, lf c = .ask (.send c h) .ret) ∨ ∃ rho, ask rho = c)
    (ha : ∀ rho back, (∀ A, read rho (back A) = A) → lf (ask rho) = back <$> expandA (fun p => .ask (.x p) .ret) rho) (B : I → Prog Q R α) :
    (widenFull Γ ok τ').chance (fun i => (B i).via lf) = Γ.chance B := by
  have e : (opened Γ σ' fun i => (B i).via lf).via (byStreams fun _ => False) =
      (((Γ.play B).via σ').via up).via (byStreams fun _ => False) := by
    rw [opened, play_via, Game.play, via_play, via_play, via_play, via_play]
    congr 1; funext x t
    obtain ⟨h, e⟩ | ⟨rho, rfl⟩ := hl x
    · rw [e]; exact congrArg (Prog.via _) (serve_call _ (Ask.send x h) t)
    · obtain ⟨back, hb, hr⟩ := s.asks rho t
      rw [hb, ha rho back hr, serve_map, expandA, serve_each (g := fun r => each 5 fun s => (fun x => intt (rej x)) <$> .ask (.inl (rho, r, s)) .ret)
        fun r => serve_each fun s => rfl, Common.via_map, Common.via_map]
      show _ <$> _ <$> (expandA (V := Seen' Γ.V) (fun p => .ask (.inl p) .ret) rho).via _ = (byStreams (fun _ => False) (.inr (.inl rho))).bind _
      rw [via_expand, byStreams, if_neg id, Functor.map_map]; rfl
  rw [full_eq _ σ' Tl s.through, e, swaps Tl, via_via up, chance_eq, ← s.law]
  exact congrArg (fun μ : PMF Bool => (μ true).toReal) (Tl.tables.1 _ _ _ _ _ (laws (fun _ : Key => unif Mat) Γ.ν)
    (laws (fun _ : Spot => unif Full) (laws (fun _ : Key => unif Mat) Γ.ν)) Sum.inr (fun _ => id) _ Sum.inr_injective fun _ => PMF.map_id _)
end
theorem carried (Tl : Tools) (slots : Slotting) : Carried := fun G T C' ld w c B f h => by
  obtain ⟨σ', s⟩ := (slots G T C' ld w _ f (.inl ⟨c, rfl⟩)).1
  refine full_pos Tl _ _ _ _ (h.trans_eq (lifted Tl s lifting (fun x => ?_) (fun rho back hr => ?_) B).symm)
  · by_cases p : Plain x
    · exact .inl ⟨p, dif_pos p⟩
    · exact .inr (by simpa [Plain, eq_comm] using p)
  · obtain rfl : back = id := funext hr
    exact (dif_neg fun p : Plain _ => p rho rfl).trans (id_map _).symm
end Rime.Estimates.Repair.Wide.Swap
