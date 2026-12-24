import Gyre.Party.Proof.Linked
import Gyre.Party.Statement.WideMore
import Gyre.Party.Witness.HonestWin
/-! # Control: the game with derived link seeds can be won, and the counts pass through the private label -/
noncomputable section
namespace Gyre.Party.Linked.Witness
open Common Classical Function
open Gyre.Engine (Setup)
open Gyre.Party.Seeds Gyre.Party.Linked
variable {p : Setup} {κ : Fixed} {g : Table} {M : Machine} {ids : Fin p.N → Seed} {α : Type}

def lift : Prog Move Move.Reply α → Prog (Move ⊕ Input) Linked.Reply α
  | .ret a => .ret a
  | .draw l k => .draw l fun b => lift (k b)
  | .ask x k => .ask (.inl x) fun r => lift (k r)

theorem lifted (t : Input → Seed) (w : Fin p.N → Bytes → Seed) (L : Fin p.N → Seed) (hw : ∀ j u, u.length < 2 ^ 62 → w j u = L j)
    (c : Prog Move Move.Reply α) : ∀ (s : State M) (l : Fin p.N → Seed), (∀ j ∉ p.C, j.val + 1 ∈ s.linked → l j = L j) →
      (s.record ≠ none → ∀ i, Honest p i → i ∈ s.linked) → ∀ r ∈ (lawWith (plainHost κ g M ids L) c s).support,
      ∃ l', (r.1, r.2, l') ∈ (lawWith (fun x u => Env.closed.law (Linked.answer p κ g M ids t w x u)) (lift c) (s, l)).support := by
  induction c with
  | ret a => intro s l _ _ r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨l, (PMF.mem_support_pure_iff ..).2 rfl⟩
  | draw d k ih =>
    intro s l h1 h2 r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨l', h⟩ := ih b s l h1 h2 r hr
    exact ⟨l', (PMF.mem_support_bind_iff ..).2 ⟨b, hb, h⟩⟩
  | ask x k ih =>
    intro s l h1 h2 r hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    have nth (f : Fin p.N → Seed) (j : Fin p.N) : Circuit.nth f (j.val + 1 - 1) = f j := by simp [Circuit.nth]
    have same : plainHost κ g M ids (linking p w s.linked l x) x s = plainHost κ g M ids L x s := by
      cases x <;> try rfl
      case link i v =>
        simp only [plainHost, Party.answer]; split <;> rename_i d
        · obtain ⟨j, hj, rfl⟩ := d.1
          simp only [nth, linking, hj, d.2.1, d.2.2, not_false_eq_true, and_self, if_true, hw j _ d.2.2]
        · rfl
      case join i job =>
        simp only [plainHost, Party.answer, linking]; split
        · rename_i c₀ e; split <;> rename_i d
          · obtain ⟨j, hj, rfl⟩ := d.1
            simp only [nth, h1 j hj (h2 (by simp [e]) _ d.1)]
          · rfl
        · rfl
    obtain ⟨a1, a2, -, a4, -⟩ := after hy
    have g1 : ∀ j ∉ p.C, j.val + 1 ∈ y.2.linked → linking p w s.linked l x j = L j := fun j hj hl => by
      by_cases old : j.val + 1 ∈ s.linked
      · have : linking p w s.linked l x j = l j := by
          cases x <;> simp only [linking]
          split
          · rename_i d; exact absurd (d.1 ▸ old) d.2.1.2
          · rfl
        exact this.trans (h1 j hj old)
      · obtain ⟨v, rfl, hv⟩ := (a2 _ hl).resolve_left old
        exact (if_pos ⟨rfl, ⟨hj, old⟩, hv⟩).trans (hw j v hv)
    obtain ⟨l', h⟩ := ih y.1 y.2 (linking p w s.linked l x) g1 (fun e i hi => a1 ((a4 e).elim (h2 · i hi) (· i hi))) r hr
    refine ⟨l', (PMF.mem_support_bind_iff ..).2 ⟨(y.1, y.2, linking p w s.linked l x), ?_, h⟩⟩
    simp only [Linked.answer, Env.law_map]
    exact (PMF.mem_support_map_iff ..).2 ⟨y, by rw [← same] at hy; exact hy, rfl⟩

theorem pick {β : Type} {l : PMF β} {f : β → ENNReal} (h : mean l f ≠ 0) : ∃ a ∈ l.support, f a ≠ 0 := by
  by_contra c
  push Not at c
  refine h (ENNReal.tsum_eq_zero.2 fun a => ?_)
  by_cases ha : a ∈ l.support
  · rw [c a ha, mul_zero]
  · rw [(l.apply_eq_zero_iff a).2 ha, zero_mul]

theorem wins_lift (hN : p.N ≤ 128) (machine : Table → Machine) (H E NG N) (𝒜 : Party.Adversary)
    (h : 0 < Party.game p κ machine H E NG N 𝒜) : 0 < Linked.game p κ machine H E NG N (fun k => lift (𝒜 k)) := by
  rw [real_eq] at h
  have h0 := (ENNReal.toReal_pos_iff.1 h).1.ne'
  obtain ⟨g, -, h0⟩ := pick h0
  obtain ⟨ids, -, h0⟩ := pick h0
  obtain ⟨L, -, h0⟩ := pick h0
  obtain ⟨r, hr, h0⟩ := pick h0
  let v : Fin p.N → Seed := fun j _ => ⟨j.val, by have := j.2; omega⟩
  have inj : Injective v := fun a b e => Fin.ext (by simpa [v] using congrFun e 0)
  let t : Input → Seed := fun x => if h : ∃ j, Linked.Ends (v j) x then L h.choose else 0
  have hw : ∀ j u, u.length < 2 ^ 62 → seedOf p κ g ids t v j u = L j := fun j u hu => by
    have len : (cell κ g ids v j u).length < 2 ^ 64 := by
      have := ck_len κ g ids (j.val + 1); simp only [ck] at this; simp only [cell, List.length_append, List.length_ofFn] at this ⊢; omega
    have e : Linked.Ends (v j) ⟨_, len⟩ := List.suffix_append _ _
    have ex : ∃ j', Linked.Ends (v j') ⟨_, len⟩ := ⟨j, e⟩
    refine (dif_pos len).trans ((dif_pos ex).trans (congrArg L (inj (ex.choose_spec.eq e))))
  obtain ⟨l', hl⟩ := lifted t (seedOf p κ g ids t v) L hw _ _ 0 (by simp) (by simp) r hr
  rw [real_eq']
  refine ENNReal.toReal_pos ?_ (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => ind_le_one _)
  exact Engine.Witness.mean_ne_zero (a := g) (PMF.mem_support_uniformOfFintype _) <| Engine.Witness.mean_ne_zero (a := ids) (PMF.mem_support_uniformOfFintype _) <|
    Engine.Witness.mean_ne_zero (a := v) (PMF.mem_support_uniformOfFintype _) <| Engine.Witness.mean_ne_zero (a := t) (PMF.mem_support_uniformOfFintype _) <|
    Engine.Witness.mean_ne_zero hl h0

/-- Control: the game with derived link seeds can be won, on the specification's machine at either width. -/
theorem winnable (H E) {Ends : Rho → Prop} (hE : ∀ rho, Ends rho) (w : Bool) : ∃ (p : Setup) (κ : Fixed) (𝒜 : Linked.Adversary) (NG N : ℕ),
    (p.Ok ∧ Bridge.CodedFor w p ∧ 2 ≤ p.T ∧ p.rows ≤ 2 ^ 24 ∧ Bridge.Sizes κ) ∧
    0 < Linked.game p κ (fun g => machine (oracles κ g) H E Ends w) H E NG N 𝒜 := by
  obtain ⟨p, κ, 𝒜, NG, N, -, -, -, -, pre, -, h⟩ := Party.Witness.winnable H E hE w
  exact ⟨p, κ, _, NG, N, pre, wins_lift pre.1.1 _ H E NG N 𝒜 h⟩
/-- The counts of the premises pass through the private label. -/
theorem calls_serve (o : Move → Bool) (c : Prog Move Move.Reply α) : ∀ n T, c.Calls o n →
    (Prod.fst <$> (lift c).serve (keeps fun _ : Input => unif Seed) T : Prog Move Move.Reply α).Calls o n := by
  induction c with
  | ret a => intro _ _ _; trivial
  | draw d k ih => intro n T h b; exact ih b n T (h b)
  | ask x k ih => intro n T h; exact ⟨h.1, fun r => ih r _ T (h.2 r)⟩
theorem frames_serve {w} (c : Prog Move Move.Reply α) : ∀ n T, Bridge.Frames w c n →
    Bridge.Frames w (Prod.fst <$> (lift c).serve (keeps fun _ : Input => unif Seed) T : Prog Move Move.Reply α) n := by
  induction c with
  | ret a => intro _ _ _; trivial
  | draw d k ih => intro n T h b; exact ih b n T (h b)
  | ask x k ih =>
    intro n T h
    cases x
    case deliver => exact ⟨h.1, fun r => ih r _ T (h.2 r)⟩
    all_goals exact fun r => ih r _ T (h r)
/-- An adversary that calls the new label once and then plays a bounded adversary meets the premises. -/
def once (𝒜 : Party.Adversary) : Linked.Adversary := fun k => .ask (.inr ⟨[], by simp⟩) fun _ => lift (𝒜 k)
theorem bounded_once {𝒜 Q a F G} (h : Bridge.Bounded 𝒜 Q a F G) : Bridge.Bounded (plain (once 𝒜)) Q a F G := fun k =>
  ⟨fun _ => calls_serve _ _ _ _ (h k).1, fun _ => calls_serve _ _ _ _ (h k).2.1, fun _ => frames_serve _ _ _ (h k).2.2.1,
    fun _ => frames_serve _ _ _ (h k).2.2.2⟩
theorem lift_calls {α : Type} (c : Prog Move Move.Reply α) : ∀ n, (lift c).Calls Sum.isRight n := by
  induction c with
  | ret a => intro _; trivial
  | draw d k ih => intro n b; exact ih b n
  | ask x k ih => intro n; exact ⟨Nat.zero_le _, fun r => ih r _⟩
/-- All premises of `WideLinked` hold together at the least bounds of the standard, for an adversary that calls the label once. -/
theorem allMet (𝒜 : Party.Adversary) (h : Bridge.Bounded 𝒜 (2 ^ 128) (2 ^ 40) (2 ^ 60) (2 ^ 44)) :
    (∀ k, (once 𝒜 k).Calls Sum.isRight 1) ∧ Fips204.Bound.least.ball ≤ 256 ∧ ∃ enc₀, Bridge.WidePremises (Party.Witness.setupW true) Party.Witness.toy enc₀
      (plain (once 𝒜)) (2 ^ 128) (2 ^ 40) (2 ^ 60) (2 ^ 44) Fips204.Bound.least.tries := by
  refine ⟨fun k => ⟨le_rfl, fun _ => lift_calls _ _⟩, by decide, ?_⟩
  obtain ⟨e, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ := Party.Witness.widePremises _ (bounded_once h)
  exact ⟨e, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, by decide⟩
end Gyre.Party.Linked.Witness
