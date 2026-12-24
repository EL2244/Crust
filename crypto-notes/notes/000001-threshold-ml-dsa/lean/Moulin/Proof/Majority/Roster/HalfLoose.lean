import Moulin.Proof.Majority.Roster.HalfBase
import Moulin.Proof.Majority.Roster.HalfNear
import Moulin.Proof.Majority.String.AfterLoose
open Common.Hop MoulinUnaided.Whole.CheckKeys MoulinUnaided.Whole.CheckLayer MoulinUnaided.Whole.PadLayer
noncomputable section
namespace Moulin.Proof.Half
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Whole.LatticeCommit (ComKeys Value Bits sigma fit)
open MoulinUnaided.Whole.CheckLayer (Reading Reply Low Log net look ran held retag Inner takes real loose Pay mean_call val_avg Pend Kept fill fill_congr fill_set fill_erase)
open MoulinUnaided.Whole.CheckKeys (Rings Keyless Plain Seats Seated commits layer layer_cases takes_cases yields_both still_fill worth worth_ret worth_draw worth_keyless worth_none worth_gate sets_gate)
open Common.Hop (val)
open Common.Hop (eval)
open Shared.Gauss.Tool.Hyb (val_pure val_map val_sample avg_comm avg_const avg_map avg_bind')
open scoped ENNReal
variable {G : Setup} {α γ τ υ Q ι : Type} {R : Q → Type} {g : (x : Q) → υ → PMF (R x × υ)} {h : MoulinUnaided.Whole.CheckLayer.Inner G τ R} {O : Table}
  {K : ℕ → ComKeys (eng G)} {S₀ : List (Finset (Party G))} {ok : (x : Q) → R x → Prop}

abbrev Notes.keep (n : Notes G) (r : ℕ) (j : Party G) (o : Value × Bits) : Notes G :=
  { n with made := update n.made r (update (n.made r) j o) }
variable (O h K) in
def lating : (x : Low G) → Notes G × τ → Prog Q R (x.Reply × Notes G × τ)
  | .pass x, (n, w) => (fun r => (r.1, Hop.eval O (n.follow x r.1), r.2)) <$> h.answer x w
  | .seats r, (n, w) => pure (n.sets.getD r ∅, n, w)
  | .commit r j, (n, w) => (fun o : Value × Bits => (o.1, n.keep r j o, w)) <$>
    sample (if n.Leads r j then (unif Value).map (·, 0) else real (K r j) (sigma (coords (held (n.stage r j)))))
  | .opening r j σ, (n, w) => (fun b => ((σ, b), n, w)) <$>
    sample (if n.Leads r j then fit (K r j) (sigma (coords σ)) (n.made r j).1 else .pure (n.made r j).2)
  | .waive .., z => pure ((), z)
section
variable (n : Notes G) (w : τ) (t : υ) (r : ℕ) (j : Party G)
theorem lt_pass (x : Ask G) (F : MoulinUnaided.Whole.PadLayer.Reply x → Notes G × τ → υ → ℝ≥0∞) : MoulinUnaided.Whole.CheckLayer.mean (γ := MoulinUnaided.Whole.PadLayer.Reply x) g (lating h O K) F
    (call (Low.pass x)) (n, w) t = Hop.val g (fun o t => F o.1 (Hop.eval O (n.follow x o.1), o.2) t) (h.answer x w) t :=
  (mean_call g (lating h O K) _ _ (Low.pass x) F).trans (val_map ..)
theorem lt_commit (F : Value → Notes G × τ → υ → ℝ≥0∞) : MoulinUnaided.Whole.CheckLayer.mean (γ := Value) g (lating h O K) F (call (Low.commit r j)) (n, w) t =
    avg (if n.Leads r j then (unif Value).map (·, 0) else real (K r j) (sigma (coords (held (n.stage r j))))) fun o =>
      F o.1 (n.keep r j o, w) t :=
  (mean_call g (lating h O K) _ _ (Low.commit r j) F).trans (by simp only [lating, val_map, val_sample])
theorem lt_opening (F : Moulin.F × Bits → Notes G × τ → υ → ℝ≥0∞) (σ) : MoulinUnaided.Whole.CheckLayer.mean (γ := Moulin.F × Bits) g (lating h O K) F
    (call (Low.opening r j σ)) (n, w) t =
    avg (if n.Leads r j then fit (K r j) (sigma (coords σ)) (n.made r j).1 else .pure (n.made r j).2) fun b => F (σ, b) (n, w) t :=
  (mean_call g (lating h O K) _ _ (Low.opening r j σ) F).trans (by simp only [lating, val_map, val_sample])
end
theorem fill_at {d P} {p : ℕ × Party G} (hp : p ∉ P) (κ : MoulinUnaided.Whole.CheckLayer.Kept G) (Φ : Moulin.F × Bits → MoulinUnaided.Whole.CheckLayer.Kept G → ℝ≥0∞) :
    avg (MoulinUnaided.Whole.CheckLayer.fill d P κ) (fun κ' => Φ (κ' p.1 p.2) κ') = avg (MoulinUnaided.Whole.CheckLayer.fill d P κ) fun κ' => Φ (κ p.1 p.2) κ' := by
  have := fill_set (d := d) hp κ (κ p.1 p.2)
  rw [show κ.set p (κ p.1 p.2) = κ by simp [Kept.set]] at this
  rw [this, Shared.Gauss.Tool.Hyb.avg_map, Shared.Gauss.Tool.Hyb.avg_map]
  simp only [Kept.set_self]
theorem set_other {δ : Type} (f : ℕ → Party G → δ) {r j} (o) {p : ℕ × Party G} (e : ¬ p = (r, j)) :
    update f r (update (f r) j o) p.1 p.2 = f p.1 p.2 := by
  by_cases c : p.1 = r
  · rw [c, update_self, update_of_ne fun c' => e (Prod.ext c c')]
  · rw [update_of_ne c]
variable (h K) in
abbrev owes (w : τ) (n : Notes G) := MoulinUnaided.Whole.CheckKeys.owes h K w fun r j => (n.made r j).1
variable (h) in
def At (n : Notes G) (w : τ) (P : List (ℕ × Party G)) (κ : MoulinUnaided.Whole.CheckLayer.Kept G) (p : ℕ × Party G) : Prop :=
  (p ∈ P ↔ Pend (h.get w) p.1 p.2 ∧ n.Leads p.1 p.2) ∧ (Pend (h.get w) p.1 p.2 → ¬ n.Leads p.1 p.2 →
    h.due w p.1 p.2 = .pure (κ p.1 p.2).1 ∧ (κ p.1 p.2).2 = (n.made p.1 p.2).2)
variable (h) in
def Holds (n : Notes G) (w : τ) (P : List (ℕ × Party G)) (κ : MoulinUnaided.Whole.CheckLayer.Kept G) : Prop := P.Nodup ∧ Shadows n (h.get w) ∧ ∀ p, At h n w P κ p
variable (O h K S₀) in
def Fills (F : Pay G τ υ γ) (F' : γ → Notes G × τ → υ → ℝ≥0∞) : Prop := ∀ a n w t P κ, Holds h n w P κ → n.sets = S₀ →
  avg (MoulinUnaided.Whole.CheckLayer.fill (owes h K w n) P κ) (fun κ => F a ((S₀, κ), w) t) = F' a (n, w) t
variable {n n' : Notes G} {w w' : τ} {P P' : List (ℕ × Party G)} {κ κ' : MoulinUnaided.Whole.CheckLayer.Kept G} {but : ℕ × Party G → Prop}
theorem Holds.at (i : Holds h n w P κ) (s : h.Still but w w') {x m} (sets : n'.sets = ran x m n.sets) {p} (b : ¬ but p)
    (e : n'.made p.1 p.2 = n.made p.1 p.2) (e' : κ' p.1 p.2 = κ p.1 p.2) (l : p ∈ P' ↔ p ∈ P) : At h n' w' P' κ' p := by
  have leads (q : Pend (h.get w) p.1 p.2) : n'.Leads p.1 p.2 ↔ n.Leads p.1 p.2 := by
    have : p.1 < n.sets.length := by rw [← i.2.1.seated.1, List.length_map]; exact q.1
    rw [Notes.Leads, Notes.Leads, sets]
    unfold ran
    split
    exacts [by rw [List.getD_append _ _ _ _ this], .rfl]
  rw [At, s.pend _ _ b, l, e, e', (i.2.2 p).1]
  exact ⟨and_congr_right fun q => (leads q).symm, fun q c => s.due _ _ b q ▸ (i.2.2 p).2 q (mt (leads q).2 c)⟩
theorem Holds.calm (i : Holds h n w P κ) (s : h.Still (fun _ => False) w w') {x m} (a : Shadows (Hop.eval O (n.follow x m)) (h.get w')) :
    Holds h (Hop.eval O (n.follow x m)) w' P κ ∧ MoulinUnaided.Whole.CheckLayer.fill (owes h K w n) P κ = MoulinUnaided.Whole.CheckLayer.fill (owes h K w' (Hop.eval O (n.follow x m))) P κ :=
  have e := follow_sets (O := O) n x m
  ⟨⟨i.1, a, fun _ => i.at s e.1 id (by rw [e.2]) rfl .rfl⟩,
    still_fill s (fun p hp => ⟨id, ((i.2.2 p).1.1 hp).1, by rw [e.2]⟩) κ⟩
variable (hh : h.Fits) (hs : Seats h) (ht : Tracks O h ok) (hg : ∀ x t, ∀ r ∈ (g x t).support, ok x r.1)
include hs ht hg
theorem pass_eq {x : Ask G} {T : MoulinUnaided.Whole.PadLayer.Reply x × τ → Prop} {F : Pay G τ υ (MoulinUnaided.Whole.PadLayer.Reply x)} {F' t} (μ : PMF (MoulinUnaided.Whole.CheckLayer.Kept G))
    (hT : Yields T (h.answer x w)) (i : Shadows n (h.get w)) (hF : ∀ o t, T o → Shadows (Hop.eval O (n.follow x o.1)) (h.get o.2) →
      avg μ (fun κ => F o.1 ((ran x o.1 n.sets, κ), o.2) t) = F' o.1 (Hop.eval O (n.follow x o.1), o.2) t) :
    avg μ (fun κ => MoulinUnaided.Whole.CheckLayer.mean (γ := MoulinUnaided.Whole.PadLayer.Reply x) g (making h K loose) F (call (Low.pass x)) ((n.sets, κ), w) t) =
      MoulinUnaided.Whole.CheckLayer.mean (γ := MoulinUnaided.Whole.PadLayer.Reply x) g (lating h O K) F' (call (Low.pass x)) (n, w) t := by
  simp only [mk_pass, lt_pass, val_avg]
  exact ((lands_of (yields_both hT (hs x w _ i.seated))).both (ht.went x w)).same hg (fun o t e => hF o t e.1.1 (i.went e.2 e.1.2)) t
include hh
theorem plain_eq {F : Pay G τ υ γ} {F'} (hF : Fills h K S₀ F F') {p : Prog (Low G) Low.Reply γ} (hp : MoulinUnaided.Whole.CheckKeys.Plain p) :
    Fills h K S₀ (fun (_ : Unit) z t => MoulinUnaided.Whole.CheckLayer.mean g (making h K loose) F p z t) fun _ z t => MoulinUnaided.Whole.CheckLayer.mean g (lating h O K) F' p z t := by
  rintro _ n w t P κ i e
  induction p generalizing n w t with
  | ret a => simp only [mean_ret]; exact hF a n w t P κ i e
  | draw q k ih => simp only [mean_draw]; rw [avg_comm]; exact congrArg _ (funext fun b => ih b (hp b) n w t i e)
  | ask x k ih =>
    cases x with
    | pass x =>
      subst e
      have := pass_eq (g := g) (K := K) (t := t) hs ht hg (MoulinUnaided.Whole.CheckLayer.fill (owes h K w n) P κ) (hh.calm x w hp.1.1) i.2.1
        (F := fun a z t => MoulinUnaided.Whole.CheckLayer.mean g (making h K loose) F (k a) z t) (F' := fun a z t => MoulinUnaided.Whole.CheckLayer.mean g (lating h O K) F' (k a) z t)
        fun o t e a => by
          rw [(i.calm e a).2, hp.1.2.ran]
          exact ih o.1 (hp.2 _) _ o.2 t (i.calm (K := K) e a).1 ((follow_sets ..).1.trans (hp.1.2.ran ..))
      exact (congrArg _ (funext fun κ => MoulinUnaided.Whole.CheckLayer.mean_bind g _ F _ t (call (Low.pass x)) k)).trans
        (this.trans (MoulinUnaided.Whole.CheckLayer.mean_bind g _ F' _ t (call (Low.pass x)) k).symm)
    | seats r => simp only [mean_ask, making, MoulinUnaided.Whole.CheckKeys.making, MoulinUnaided.Whole.CheckKeys.commits, lating, val_pure, e]; exact ih _ (hp.2 _) n w t i e
    | waive r j l => simp only [mean_ask, making, MoulinUnaided.Whole.CheckKeys.making, MoulinUnaided.Whole.CheckKeys.commits, lating, val_pure]; exact ih _ (hp.2 _) n w t i e
    | _ => exact hp.1.elim
end Moulin.Proof.Half
