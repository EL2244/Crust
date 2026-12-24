import Moulin.Proof.Majority.Roster.LoneChainClose
import MoulinUnaided.Proof.Whole.Crs.ChainBook
import MoulinUnaided.Proof.Whole.Crs.ChainLaw
open Common Moulin.Base MoulinUnaided.Whole.LatticeCommit
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Chain
open Classical
open Finset hiding val
open scoped ENNReal
open Common (avg Leaves)
open Common.Hop (val)
open Common.Hop (leaves_bind leaves_map leaves_true avg_le_avg)
open Shared.Gauss.Tool.Hyb (avg_const avg_add avg_mono val_ret val_pure val_draw val_ask val_bind val_bind' val_sample val_le_one)
open MoulinUnaided.Whole.LatticeCommit (ComKey ComKeys Value Bits Pledge Reply entry piece comKeys)
open MoulinUnaided.Whole.SeedLayer (keyOf cellsOf place lower Taking)
open MoulinUnaided.Whole.KeyStore (Source Ring Covered Store upTo)
open Moulin.Engine.Maj.Com (oneReal oneLoose)
open MoulinUnaided.Whole.SeedLayer (start)
open Moulin.Engine.Maj.Com (val_call val_le_add)
open MoulinUnaided.Whole.KeyStore (lead_le seat_le)
open MoulinUnaided.Whole.KeyStore.Chain (val_dead call_le)
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {α β τ ι X Q : Type} {D : Finset (Fin 256)}

theorem mean_again {γ : Type} (p : PMF γ) {n : ℕ} (e : Fin n) (f : Fin n → γ → β) (g : (Fin n → β) → ℝ≥0∞) :
    mean (each n fun _ => p) (fun o => g fun i => f i (o i)) =
      mean p fun a => mean (each n fun _ => p) fun o => g (Function.update (fun i => f i (o i)) e (f e a)) := by
  refine (Moulin.Engine.Base.mean_each_update (fun _ => p) e _).trans (congrArg _ (funext fun a => congrArg _ (funext fun o => congrArg g ?_)))
  exact funext fun _ => Function.apply_update (fun i => f i) ..
theorem mean_pledges (l l' s i two four) (g : (Fin 4 → Pledge) → ℝ≥0∞) : mean (pledges l l' s i two four) g =
    mean (oneReal two) fun a => mean (pledges l l' s i two four) fun o => g (Function.update o 1 a) := by
  simp only [pledges, oneReal, Moulin.Base.mean_map, show unif (Fin 4 → Moulin.Engine.Piece × Bits) = _ from (Moulin.Engine.Maj.Com.each_flat 4).symm]
  exact mean_again _ 1 (fun e (y : Moulin.Engine.Piece × Bits) => ((y.1, com (if e = 3 then four else two) (digits y.1.val) y.2, y.2) : Pledge)) g
def Apart (n : ℕ) (μ ν : Drawing) : Prop := ∀ l l' s i two four,
  ((l ∧ l') ∧ i ≤ n → Moulin.Engine.Maj.Com.Within (.ofReal (gap two)) (μ l l' s i two four) (ν l l' s i two four)) ∧
    (¬ ((l ∧ l') ∧ i ≤ n) → μ l l' s i two four = ν l l' s i two four)
theorem apart (n : ℕ) : Apart n pledges (loosely n) ∧ Apart n (loosely n) pledges := by
  refine ⟨fun l l' s i two four => ⟨fun h g hg => ?_, fun h => (if_neg h).symm⟩,
    fun l l' s i two four => ⟨fun h g hg => ?_, fun h => if_neg h⟩⟩ <;>
    rw [mean_pledges l l' s i two four g] <;> simp only [loosely, if_pos h, Moulin.Base.mean_bind, Moulin.Base.mean_map]
  exacts [(Moulin.Engine.Maj.Com.one_two two).1 _ fun _ => Moulin.Base.mean_le_one _ fun _ => hg _, (Moulin.Engine.Maj.Com.one_two two).2 _ fun _ => Moulin.Base.mean_le_one _ fun _ => hg _]
variable {name : Moulin.Engine.Digest G → Moulin.Engine.Piece} {gate : ℕ → ℕ} {nb n : ℕ} {μ ν : Drawing}
theorem opens_leads (c : ℕ) (u : Book G ι) : Leaves (·.2.leads = u.leads) (opens (F := F) (X := X) c u) := by
  refine leaves_bind (leaves_true _) fun s _ => ?_
  split
  · dsimp only
    split
    · rfl
    split
    swap
    · rfl
    split
    · split
      · exact leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => rfl
      · exact leaves_map _ fun _ => rfl
    · exact leaves_map _ fun _ => rfl
  · rfl
theorem layer_other (x : Moulin.Engine.Act (upper F)) (hx : ∀ j t, x ≠ .move (.start j t)) (u : Book G ι) :
    layer (X := X) D name gate nb μ x u = layer D name gate nb ν x u ∧
      Leaves (·.2.leads = u.leads) (layer (X := X) D name gate nb ν x u) := by
  rcases x with ((y | s) | ⟨j, t⟩ | c | d | ⟨c, v⟩ | ⟨c, r, q, o⟩ | _) | p
  any_goals first | exact absurd rfl (hx _ _) | exact ⟨rfl, rfl⟩ | exact ⟨rfl, leaves_map _ fun _ => rfl⟩
  · refine ⟨rfl, leaves_bind (leaves_true _) fun s _ => ?_⟩
    split
    · split
      · exact leaves_bind (leaves_true _) fun y _ => show Book.leads (ite _ _ _) = _ by split <;> rfl
      · rfl
    · rfl
  have go (u' : Book G ι) (e : u'.leads = u.leads := by rfl) :
      Leaves (·.2.leads = u.leads) (call (Tell.move (F := F) (X := X) (.reply c r q o)) >>= fun y : Moulin.Engine.Seen G =>
      (fun z => ((y, z.1), z.2)) <$> opens c u') :=
    leaves_bind (leaves_true _) fun _ _ => leaves_bind (opens_leads c u') fun _ h => h.trans e
  refine ⟨rfl, leaves_bind (leaves_true _) fun s _ => ?_⟩
  repeat' split
  all_goals first
    | exact leaves_map _ fun _ => rfl
    | exact go _
    | exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => go _
variable {ρ : Moulin.Engine.Rules G} {k : Supply D G} {h : (x : Tell F ι X) → τ → PMF (x.Reply × τ)} {world : τ → Moulin.Engine.World G} {wr : τ → Written}
theorem close_step (H : Hosts ρ n k h world wr) (hk : Keyed n k) (hG : G.Ok) (hμ : Apart n μ ν) (x : Moulin.Engine.Act (upper F))
    {u : Book G ι} {z : τ} (i : Inv ρ n k u (world z) (wr z)) (hz : (wr z).2 = false)
    {f : Reply x × Book G ι → τ → ℝ≥0∞} (hf : ∀ r t, f r t ≤ 1) :
    val h (fun r t => f r t + (G.R - r.2.leads : ℕ) * k.1.gap) (layer D name gate nb μ x u) z ≤
      val h f (layer D name gate nb ν x u) z + (G.R - u.leads : ℕ) * k.1.gap := by
  by_cases hx : ∀ j t, x ≠ .move (.start j t)
  · rw [(layer_other x hx u).1]
    exact val_le_add h (layer_other (μ := μ) x hx u).2 (fun r t hr => by rw [hr]) z
  obtain ⟨j, a, rfl⟩ : ∃ j t, x = .move (.start j t) := by simpa using hx
  simp only [layer]
  by_cases h0 : j ∈ G.C ∨ nb ≤ u.notes.made.length ∨ ((Moulin.Engine.honest a.old).head? = some j ∧ a.to.isSome) ∧ G.R ≤ u.leads
  · simp only [if_pos h0, val_pure, le_refl]
  simp only [if_neg h0]
  rcases hs : u.source D gate a with _ | s
  · simp only [val_pure, le_refl]
  simp only [val_bind]
  refine call_le (h := h) (x := Tell.move .look) fun r₁ h₁ => call_le (h := h) (x := Tell.start j _ s) fun r₂ h₂ => ?_
  have w₁ : world r₁.2 = world z := congrArg Prod.snd (moves_look (H.move _ _ _ h₁))
  have t₂ : wr r₂.2 = wr z := (H.same (.start ..) _ (fun _ e => nomatch e) _ h₂).trans (H.same (.move .look) _ (fun _ e => nomatch e) _ h₁)
  have m := i.tame.start (w₁ ▸ H.start _ _ _ _ _ h₂)
  obtain ⟨_ | y, z₂⟩ := r₂
  · simp only [val_pure, le_refl]
  have ok : a.Ok := by
    rcases m with m | m
    · cases (Prod.mk.inj m).1
    · exact at_ok m.2.2.task.1
  simp only [val_bind, val_sample, val_pure]
  refine call_le (h := h) (x := Tell.ring s) fun r₃ h₃ => call_le (h := h) (x := Tell.ring _) fun r₄ _ => ?_
  by_cases hl : (Moulin.Engine.honest a.old).head? = some j ∧ a.to.isSome
  swap
  · simp only [if_neg hl, (hμ _ _ s u.moments.length (r₃.1.1 j) (r₄.1.1 j)).2 fun e => hl e.1, avg_add, avg_const, le_refl]
  have lt : u.leads < G.R := not_le.1 fun e => h0 (.inr (.inr ⟨hl, e⟩))
  simp only [if_pos hl, avg_add, avg_const]
  rw [show G.R - u.leads = G.R - (u.leads + 1) + 1 by omega, Nat.cast_succ, add_mul, one_mul, add_comm _ k.1.gap, ← add_assoc]
  refine add_le_add ?_ le_rfl
  by_cases hn : u.moments.length ≤ n
  swap
  · rw [(hμ _ _ s u.moments.length (r₃.1.1 j) (r₄.1.1 j)).2 fun e => hn e.2]
    exact le_self_add
  have hj := mem_sdiff.1 (Moulin.Engine.mem_of_head_honest hl.1)
  obtain ⟨below, set⟩ := i.source hk hs ok
  have key := H.ring s z₂ _ (t₂ ▸ set hz (by cases s; exacts [trivial, lt_of_lt_of_le below hn])) _ h₃ j hj.1
  refine ((hμ _ _ s u.moments.length (r₃.1.1 j) (r₄.1.1 j)).1 ⟨hl, hn⟩ _ fun _ => hf _ _).trans (add_le_add le_rfl ?_)
  rw [key]
  rcases s with b | ⟨s, m⟩
  · obtain ⟨_ | _ | _⟩ := a <;> simp only [Book.source] at hs
    · split_ifs at hs
      cases hs
      exact lead_le k.1 _ hl.1
    · cases hl.2
    · split_ifs at hs with h1
      obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 hs
      cases e
  · rw [Source.slot, dif_pos (lt_of_lt_of_le below (i.moments_le.trans lt.le))]
    exact seat_le hG k.1 _ hj.2
theorem close (H : Hosts ρ n k h world wr) (hk : Keyed n k) (hG : G.Ok) (hμ : Apart n μ ν) {fin : α → τ → ℝ≥0∞}
    (hf : ∀ a t, fin a t ≤ 1) (lost : ∀ a t, (wr t).2 = true → fin a t = 0) (B : Prog (Moulin.Engine.Act (upper F)) Reply α)
    (u : Book G ι) (z : τ) (i : Inv ρ n k u (world z) (wr z)) :
    val h (fun r t => fin r.1 t) (B.serve (layer D name gate nb μ) u) z ≤
      val h (fun r t => fin r.1 t) (B.serve (layer D name gate nb ν) u) z + (G.R - u.leads : ℕ) * k.1.gap := by
  induction B generalizing u z with
  | ret a => exact le_self_add
  | draw p f ih =>
    refine (val_draw h _ p _ z).trans_le (le_of_le_of_eq ?_ (congrArg (· + _) (val_draw h _ p _ z).symm))
    rw [← avg_const p (_ * k.1.gap), ← avg_add]
    exact avg_mono _ fun b => ih b u z i
  | ask x f ih =>
    rcases hz : (wr z).2 with _ | _
    swap
    · refine (val_dead (fun t => (wr t).2 = true) (fun y t ht r hr => ?_) (fun a t ht => lost a.1 t ht) _ z hz).trans_le zero_le
      by_cases hy : ∀ m, y ≠ .lead m
      · rw [H.same y t (fun m e => absurd e (hy m)) r hr, ht]
      obtain ⟨m, rfl⟩ : ∃ m, y = .lead m := by simpa using hy
      exact Bool.eq_true_of_not_eq_false fun e => by rw [((H.grows m t r hr).2 e).1] at ht; cases ht
    refine (val_bind' h _ (layer D name gate nb μ x u) _ z).trans_le
      (le_of_le_of_eq ?_ (congrArg (· + _) (val_bind' h _ (layer D name gate nb ν x u) _ z).symm))
    refine le_trans (avg_le_avg fun r hr => ih r.1.1 r.1.2 r.2 (i.step H hk hG μ x r hr)) ?_
    exact close_step (f := fun r t => val h (fun r t => fin r.1 t) ((f r.1).serve (layer D name gate nb ν) r.2) t) H hk hG hμ x i hz fun _ _ => val_le_one _ _ (fun _ _ => hf _ _) _ _
theorem closes : Closes := fun G F α D name gate K ρ A n N k hG hρ hk hn => by
  have go {μ ν} (hμ : Apart n μ ν) :
      kept name gate K ρ A (fun _ => False) N μ k ≤ kept name gate K ρ A (fun _ => False) N ν k + G.R * k.1.gap := by
    unfold kept played start worth
    rw [← avg_const (lazyT K.ν K.init fun _ => none) (G.R * k.1.gap), ← avg_add]
    refine avg_mono _ fun y => close (fin := ending K (keeper (fun _ => False) N k)) (hosting G F α D K ρ _ n N k hn) hk hG hμ
      (fun a t => ?_) (fun a t ht => if_pos ht) (A y.1.1.2) .empty ((⟨[], [], [], []⟩, (y.1.2, y.2), fun _ => none), k.first, fun _ => none)
      (inv_empty hρ)
    unfold ending
    split
    exacts [zero_le, PMF.coe_le_one _ _]
  exact ⟨go (apart n).1, go (apart n).2⟩
end MoulinUnaided.Whole.CrsLayer.Chain
