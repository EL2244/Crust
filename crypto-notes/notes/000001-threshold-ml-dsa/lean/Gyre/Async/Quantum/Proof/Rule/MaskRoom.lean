import Gyre.Async.Proof.Keys.Cover
import Gyre.Async.Quantum.Proof.Rule.Plan
open Gyre.Async.Base.CoverRun Common Common.Coin
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Rule
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Coupling Gyre.Async.Ahead Common.Ahead Classical
open Gyre.Async.Base.CoverRun (nodes nodes_loc nodes_finite stage_ret stage_ask allV mem_allV)
open Gyre.Async.Fallback.Cover (aimS aimR)
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L] {I : Idx L} {α : Type} {E : Coupling.Env L}

def fakes : (x : Call₂ (V L)) → List x.Reply
  | .old (.hash _) => allV | .old (.guess ..) => [false] | .old (.fips _) => [0]
  | .old (.act _) => [none] | .mul _ => [0] | .salt .. => [none]
theorem fake_mem (ψ : Place (V L) → V L) (x : Call₂ (V L)) : fake ψ x ∈ fakes x := by
  rcases x with (y | _ | _ | a) | _ | _
  · exact mem_allV _
  all_goals exact List.mem_singleton.2 rfl
def widen : Coin.Prog (Call₂ (V L)) Call₂.Reply α → Coin.Prog (Call₂ (V L)) Call₂.Reply α
  | .ret a => .ret a
  | .coin n k => .coin n fun i => widen (k i)
  | .ask x k => .coin (fakes x).length fun i =>
      if h : i.1 < (fakes x).length then widen (k (fakes x)[i.1]) else .ask x fun r => widen (k r)
theorem widen_mask (t ψ) : ∀ (a a' : Coin.Prog (Call₂ (V L)) Call₂.Reply α), Resolves a a' → Resolves (widen a) (mask t ψ a')
  | .ret _, _, h => by cases h; rfl
  | .coin _ k, _, ⟨i, h⟩ => ⟨i, widen_mask t ψ (k i) _ h⟩
  | .ask x k, _, ⟨k', e, h⟩ => by
    subst e
    rw [mask]
    split_ifs
    · obtain ⟨i, hi, e⟩ := List.getElem_of_mem (fake_mem ψ x)
      refine ⟨⟨i, Nat.lt_succ_of_lt hi⟩, ?_⟩
      simp only [dif_pos hi, e]
      exact widen_mask t ψ _ _ (h _)
    · refine ⟨Fin.last _, ?_⟩
      simp only [Fin.val_last, lt_irrefl, dif_neg, not_false_eq_true]
      exact ⟨_, rfl, fun r => widen_mask t ψ _ _ (h r)⟩
theorem nodes_widen {σ : Type} {h h' : (x : Call₂ (V L)) → σ → x.Reply × σ}
    (hh : ∀ x s, h' x s = h x s ∨ ∃ ψ, h' x s = (fake ψ x, s)) (a : Coin.Prog (Call₂ (V L)) Call₂.Reply α) :
    ∀ s, CoverRun.nodes h' a s ⊆ CoverRun.nodes h (widen a) s := by
  induction a with
  | ret a => exact fun _ => subset_rfl
  | coin n k ih => exact fun s => Set.iUnion_mono fun i => ih i s
  | ask x k ih =>
    intro s
    have last : CoverRun.nodes h (.ask x fun r => widen (k r)) s ⊆ CoverRun.nodes h (widen (.ask x k)) s := fun v hv =>
      Set.mem_iUnion.2 ⟨Fin.last _, by simpa only [Fin.val_last, lt_irrefl, dif_neg, not_false_eq_true] using hv⟩
    rintro v (rfl | hv)
    · exact last (Set.mem_insert _ _)
    rcases hh x s with e | ⟨ψ, e⟩ <;> rw [e] at hv
    · exact last (Set.mem_insert_of_mem _ (ih _ _ hv))
    · obtain ⟨i, hi, e⟩ := List.getElem_of_mem (fake_mem ψ x)
      exact Set.mem_iUnion.2 ⟨⟨i, Nat.lt_succ_of_lt hi⟩, by simpa only [dif_pos hi, e] using ih _ _ hv⟩

def roam (C : List (Call₂ (V L))) : ℕ → Foe L
  | 0 => .ret ⟨[], [], 0, fun _ => false⟩
  | b + 1 => .coin C.length fun i =>
      if h : i.1 < C.length then .ask C[i.1] fun _ => roam C b else .ret ⟨[], [], 0, fun _ => false⟩
def play : List (Call₂ (V L)) → Foe L
  | [] => .ret ⟨[], [], 0, fun _ => false⟩
  | x :: l => .ask x fun _ => play l
theorem roam_play (C : List (Call₂ (V L))) : ∀ (b : ℕ) (l : List (Call₂ (V L))), l ⊆ C → l.length ≤ b →
    Resolves (roam C b) (play l)
  | 0, [], _, _ => rfl
  | 0, _ :: _, _, h => absurd h (by simp)
  | b + 1, [], _, _ => ⟨Fin.last _, by
      simp only [Fin.val_last, lt_irrefl, dif_neg, not_false_eq_true]
      exact rfl⟩
  | b + 1, x :: l, hl, h => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hl List.mem_cons_self)
    refine ⟨⟨i, Nat.lt_succ_of_lt hi⟩, ?_⟩
    simp only [dif_pos hi]
    exact ⟨_, rfl, fun _ => roam_play C b l (fun y hy => hl (List.mem_cons_of_mem _ hy)) (Nat.le_of_succ_le_succ h)⟩
theorem stage_play {σ : Type} {h : (x : Call₂ (V L)) → σ → x.Reply × σ} (hh : ∀ x s, acts x = false → (h x s).2 = s)
    {C : Finset (Call₂ (V L))} (a : Foe L) : ∀ s b n, Base.Plain a → Within C a → a.Calls acts b →
    (∀ x ∈ (stage h a s n).head, x ∈ C) ∧
      ∃ l, l ⊆ C.toList ∧ l.length ≤ b ∧ (stage h a s n).st = (stage h (play l) s l.length).st := by
  induction a with
  | ret f =>
    intro s b n _ _ _
    rw [stage_ret]
    exact ⟨fun _ hy => (by cases hy), [], List.nil_subset _, Nat.zero_le _, rfl⟩
  | coin => exact fun _ _ _ hp => hp.elim
  | ask x k ih =>
    intro s b n hp hC hb
    cases n with
    | zero => exact ⟨fun y hy => by cases hy; exact hC.1, [], List.nil_subset _, Nat.zero_le _, rfl⟩
    | succ n =>
      rw [stage_ask]
      obtain ⟨h1, l, h2, h3, h4⟩ := ih _ (h x s).2 _ n (hp _) (hC.2 _) (hb.2 _)
      refine ⟨h1, ?_⟩
      cases e : acts x
      · exact ⟨l, h2, h3.trans (Nat.sub_le _ _), by rw [h4, hh x s e]⟩
      · have := hb.1
        rw [e] at this h3
        refine ⟨x :: l, List.cons_subset.2 ⟨Finset.mem_toList.2 hC.1, h2⟩, ?_, ?_⟩
        · simp only [Bool.toNat_true, List.length_cons] at this h3 ⊢
          omega
        · rw [h4, List.length_cons, play, stage_ask]

theorem room : Room L := by
  intro E H a b
  obtain ⟨V₀, hV₀⟩ := Cover.named (fun z₀ => nodes_loc (fun x s => Cover.hz_loc E H z₀ x s) (widen a) .init)
    fun z => nodes_finite (Cover.hz E H z) (widen a) .init
  let C : Finset (Call₂ (V L)) := V₀.biUnion fun v => v.1.toFinset
  obtain ⟨I₁, h₁⟩ := long_real₃ E H (widen a)
  obtain ⟨I₂, h₂⟩ := long_real₃ E H (roam C.toList b)
  refine ⟨C, ⟨I₁.S ∪ I₂.S ∪ C.biUnion fun x => (aimS (some x)).toFinset, ∅, I₁.M ∪ I₂.M,
    I₁.R ∪ I₂.R ∪ C.biUnion fun x => (aimR (some x)).toFinset, I₁.P ∪ I₂.P, I₁.T ∪ I₂.T, I₁.K ∪ I₂.K, I₁.C ∪ I₂.C, H⟩,
    fun I hH hS hM hR hP hT hK hC => ?_⟩
  simp only [Finset.union_subset_iff] at hS hM hR hP hT hK hC
  have e₁ := h₁ I hH hS.1.1 hM.1 hR.1.1 hP.1 hT.1 hK.1 hC.1
  have e₂ := h₂ I hH hS.1.2 hM.2 hR.1.2 hP.2 hT.2 hK.2 hC.2
  have wide (ω : Ω I) : ∀ v ∈ CoverRun.nodes (realH E ω) (widen a) .init, ∀ x ∈ v.1, x ∈ C := fun v hv x hx =>
    Finset.mem_biUnion.2 ⟨v, hV₀ (Cover.pack ω.τ ω.υ (table I.R ω.1.2.2.2.2.1) ω.π) v
      (by rw [Cover.hz_pack, ← hH]; exact hv), Option.mem_toFinset.2 hx⟩
  have aimed : ∀ x ∈ C, Aimed I x := fun x hx => Cover.aimed
    (fun y hy => hS.2 (Finset.mem_biUnion.2 ⟨x, hx, List.mem_toFinset.2 hy⟩))
    fun y hy => hR.2 (Finset.mem_biUnion.2 ⟨x, hx, List.mem_toFinset.2 hy⟩)
  refine ⟨fun ω v hv => wide ω v (nodes_widen (fun _ _ => .inl rfl) a _ hv),
    fun z v hv => wide z.1 v (nodes_widen (fun x s => ?_) a _ hv), aimed, fun a' hp hw hb => ?_,
    fun a' ha t ψ => (e₁ _ (widen_mask t ψ a a' ha)).1⟩
  · unfold maskH
    split_ifs
    exacts [.inr ⟨_, rfl⟩, .inl rfl]
  · refine ⟨(e₂ _ (roam_play _ b [] (List.nil_subset _) (Nat.zero_le _))).1.1, fun ω n => ?_⟩
    obtain ⟨h1, l, h2, h3, h4⟩ := stage_play (h := realH E ω) (fun x s hx => by
      rcases x with (y | _ | _ | a) | _ | _
      · cases y <;> rfl
      case old.act => cases hx
      all_goals rfl) a' .init b n hp hw hb
    obtain ⟨k1, k2, k3, -⟩ := (e₂ _ (roam_play _ b l h2 h3)).1.2 ω l.length
    have e : (realAt E ω a' n).st = (realAt E ω (play l) l.length).st := h4
    dsimp only
    rw [e]
    exact ⟨k1, k2, k3, fun x hx => aimed x (h1 x hx)⟩
end Gyre.Async.Rule
