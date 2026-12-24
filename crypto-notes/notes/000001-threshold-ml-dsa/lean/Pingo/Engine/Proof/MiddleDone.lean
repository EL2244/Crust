import Pingo.Engine.Proof.MiddleDefer
/-! Complete rounds as views of chains, and the constraints under one name. -/
noncomputable section
namespace Pingo.Engine.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting}
variable {s : Mid G} {i : G.Party} {ν : G.Nonce} {h : Entry G} {L : G.Lay} {v : G.View} {τ : G.Msg}

/-- The round after the view is complete with the sum `τ`. -/
def Done (s : Mid G) (L : G.Lay) (v : G.View) (τ : G.Msg) : Prop :=
  (∃ x, Chain s.tab x L v) ∧ v.len < last L ∧ s.log.drawn (v.len + 1) v.now = some τ

theorem Done.entry (hs : Inv s) (d : Done s L v τ) : ∃ i ν h, s.hist i ν = some h ∧ v.len ≤ h.v.len ∧ h.L = L ∧
    cut h.v v.len = v ∧ h.v.digest v.len = v.now := by
  obtain ⟨⟨x, c⟩, -, e⟩ := d
  obtain ⟨i, ν, h, a, b, -⟩ := (hs.sums _ _).1 (show (s.log.drawn (v.len + 1) v.now).isSome by simp [e])
  obtain ⟨-, d, f⟩ := hs.same_label a c b.label.1 b.label.2
  exact ⟨i, ν, h, a, b.label.1, d, f, b.label.2⟩

theorem forall_done (hs : Inv s) (Q : G.Lay → ℕ → G.View → G.Msg → Prop) :
    (∀ i ν h, s.hist i ν = some h → ∀ r ≤ h.v.len, r < last h.L → ∀ τ, s.log.drawn (r + 1) (h.v.digest r) = some τ →
      Q h.L r (cut h.v r) τ) ↔ ∀ L v τ, Done s L v τ → Q L v.len v τ := by
  constructor
  · intro k L v τ d
    obtain ⟨i, ν, h, a, b, rfl, c, e⟩ := d.entry hs
    have := k i ν h a _ b d.2.1 τ (e ▸ d.2.2)
    rwa [c] at this
  · intro k i ν h a r le lt τ e
    have := k h.L (cut h.v r) τ ⟨⟨_, (hs.entry _ _ _ a).2.2.2.1.cut r⟩, by rwa [cut_len le], by rwa [cut_len le, cut_now le]⟩
    rwa [cut_len le] at this

theorem truths_iff (hs : Inv s) (hid : G.Table) : Truths s hid ↔
    (∀ L v τ, Done s L v τ → τ = truth L (v.len + 1) v.seen (values L (hid.mix s.table) v.pid)) ∧
      ∀ pid b, s.shown pid = some b → b = pick (hid.bits pid) (s.table.bits pid) :=
  and_congr_left' (forall_done hs fun L r v τ => τ = truth L (r + 1) v.seen (values L (hid.mix s.table) v.pid))

/-- The sum holds the bits of `d` at the open places of round `r`. -/
def OpenHolds (L : G.Lay) (r : ℕ) (d : G.Att → Coin.Score) (τ : G.Msg) : Prop :=
  ∀ l a, G.circ.round (G.circ.out l) = r → a ∈ L.atts → τ.1 (G.circ.out l) a = digit (d a) l

theorem digits_iff (hs : Inv s) (ω : Spare G) : Digits s ω ↔
    (∀ L v τ, Done s L v τ → s.log.Agrees v → OpenHolds L (v.len + 1) (ω.masked s.table L v.pid) τ) ∧
      ∀ pid b, s.shown pid = some b → b = pick (ω.1 pid) (s.table.bits pid) :=
  and_congr_left' (forall_done hs fun L r v τ => s.log.Agrees v → OpenHolds L (r + 1) (ω.masked s.table L v.pid) τ)

theorem done_fix (hs : Inv s) (hr : Ready s i ν h) (lt : h.v.len < last h.L) (m τ₀ : G.Msg) :
    Done (s.after i ν h ((s.log.note h.v h.j m).fix h.v τ₀)) L v τ ↔ Done s L v τ ∨ (L = h.L ∧ v = h.v ∧ τ = τ₀) := by
  have fr := (hr.fresh hs).2.2
  simp only [Done, Mid.after, Log.fix, Log.note]
  constructor
  · rintro ⟨⟨x, c⟩, a, e⟩
    split_ifs at e with k
    · obtain ⟨-, b, d⟩ := c.unique hs.clean hr.chain k.2
      exact .inr ⟨b, d, (Option.some.inj e).symm⟩
    · exact .inl ⟨⟨x, c⟩, a, e⟩
  · rintro (⟨c, a, e⟩ | ⟨rfl, rfl, rfl⟩)
    · refine ⟨c, a, (if_neg ?_).trans e⟩
      rintro ⟨k1, k2⟩
      rw [k1, k2, fr] at e; cases e
    · exact ⟨⟨_, hr.chain⟩, lt, if_pos ⟨rfl, rfl⟩⟩

/-- The complete rounds on the name of the view are those of the view, and no bits under the name are shown. -/
structure Line (s : Mid G) (L : G.Lay) (v : G.View) : Prop where
  only : ∀ L' v' τ, Done s L' v' τ → v'.pid = v.pid → L' = L ∧ v'.len < v.len ∧ cut v v'.len = v'
  all : ∀ r < v.len, ∃ τ, Done s L (cut v r) τ
  shown : s.shown v.pid = none

theorem Ready.only_done (hs : Inv s) (hr : Ready s i ν h) (d : Done s L v τ) (e : v.pid = h.v.pid) :
    L = h.L ∧ v.len < h.v.len ∧ cut h.v v.len = v := by
  obtain ⟨i', ν', h', a, b, rfl, c, f⟩ := d.entry hs
  obtain ⟨k1, k2, k3⟩ := hr.only hs a ((congrArg View.pid c :).trans e) b d.2.1 (by simp [f, d.2.2])
  exact ⟨k2, k1, k3.symm.trans c⟩

theorem done_cut {x : G.Name} (c : Chain s.tab x L v) {r : ℕ} (lt : r < v.len)
    (e : (s.log.drawn (r + 1) (v.digest r)).isSome) : ∃ τ, Done s L (cut v r) τ := by
  obtain ⟨τ, e⟩ := Option.isSome_iff_exists.1 e
  have := c.len_le
  exact ⟨τ, ⟨x, c.cut r⟩, by rw [cut_len lt.le]; omega, by rwa [cut_len lt.le, cut_now lt.le]⟩

theorem Ready.line (hs : Inv s) (hr : Ready s i ν h) (ho : s.Rest h) : Line s h.L h.v :=
  ⟨fun _ _ _ d e => hr.only_done hs d e, fun r lt => done_cut hr.chain lt (hr.earlier hs ho r lt),
    Option.not_isSome_iff_eq_none.1 fun k => hr.not_passed hs ((hs.shown _).1 k)⟩

theorem Inv.line (hs : Inv s) (hh : s.hist i ν = some h) (e : h.v.len = last h.L) (ho : Others h.L h.j (s.log.told h.v.now))
    (n : s.shown h.v.pid = none) : Line s h.L h.v := by
  obtain ⟨-, -, a, b⟩ := hs.complete hh e ho
  refine ⟨fun L' v' τ d k => ?_, fun r lt => done_cut (hs.entry _ _ _ hh).2.2.2.1 lt (a r lt), n⟩
  obtain ⟨i', ν', h', a', -, rfl, c, -⟩ := d.entry hs
  obtain ⟨-, k1, k2⟩ := b i' ν' h' a' ((congrArg View.pid c :).trans k)
  exact ⟨k1, by have := d.2.1; rw [k1] at this; omega, k2 ▸ c⟩

/-- A value that reads one name has the law that the constraints under this name give it. -/
theorem Line.marginal {Ω M : Type} [Fintype Ω] [Nonempty Ω] (hl : Line s L v) {K : Ω → Prop}
    {C : G.Lay → G.View → G.Msg → Ω → Prop} {b : G.Dg → Ω → G.Group → G.Bits}
    (hK : ∀ ω, K ω ↔ (∀ L v τ, Done s L v τ → C L v τ ω) ∧ ∀ pid y, s.shown pid = some y → y = b pid ω)
    (put : Ω → Ω → Ω) (inv : ∀ u w, put (put u w) (put w u) = u)
    (h1 : ∀ L v' τ u w, v'.pid = v.pid → (C L v' τ (put u w) ↔ C L v' τ u))
    (h2 : ∀ L v' τ u w, v'.pid ≠ v.pid → (C L v' τ (put u w) ↔ C L v' τ w))
    (h3 : ∀ pid u w, pid ≠ v.pid → b pid (put u w) = b pid w) (f : Ω → M) (hf : ∀ u w, f (put u w) = f u) (ne : ∃ ω, K ω) :
    (∃ ω, ∀ r < v.len, ∀ τ, Done s L (cut v r) τ → C L (cut v r) τ ω) ∧ (given (unif Ω) K).map f =
      (given (unif Ω) fun ω => ∀ r < v.len, ∀ τ, Done s L (cut v r) τ → C L (cut v r) τ ω).map f := by
  have split : ∀ ω, K ω ↔ (∀ r < v.len, ∀ τ, Done s L (cut v r) τ → C L (cut v r) τ ω) ∧
      (∀ L v' τ, Done s L v' τ → v'.pid ≠ v.pid → C L v' τ ω) ∧ ∀ pid y, s.shown pid = some y → y = b pid ω := fun ω => by
    rw [hK, ← and_assoc]
    refine and_congr_left' ⟨fun k => ⟨fun r _ τ d => k _ _ _ d, fun _ _ _ d _ => k _ _ _ d⟩, fun k L' v' τ d => ?_⟩
    by_cases e : v'.pid = v.pid
    · obtain ⟨rfl, a, c⟩ := hl.only _ _ _ d e
      have := k.1 _ a τ (by rwa [c])
      rwa [c] at this
    · exact k.2 _ _ _ d e
  refine ⟨ne.imp fun ω k => ((split ω).1 k).1, ?_⟩
  rw [on_congr split]
  refine on_marginal put inv f (fun u w => forall₂_congr fun r _ => forall₂_congr fun τ _ => h1 _ _ _ _ _ rfl)
    (fun u w => and_congr (forall₃_congr fun _ _ _ => forall₂_congr fun _ e => h2 _ _ _ _ _ e)
      (forall₃_congr fun pid y e => ?_)) hf (ne.imp fun ω => (split ω).1)
  rw [h3 pid u w fun k => by rw [k, hl.shown] at e; cases e]

/-- The step at a pass, from the law of the bits. -/
theorem pass_defer {Ω : Type} [Fintype Ω] [Nonempty Ω] {K : Mid G → Ω → Prop} {C : Ω → Prop} {b : G.Dg → Ω → G.Group → G.Bits}
    (hK : ∀ y ω, K (s.pass i ν v y) ω ↔ C ω ∧ ∀ pid z, (s.pass i ν v y).shown pid = some z → z = b pid ω)
    (hK' : ∀ ω, K s ω ↔ C ω ∧ ∀ pid z, s.shown pid = some z → z = b pid ω) (ne : ∃ ω, K s ω) (μ : PMF (G.Group → G.Bits))
    (law : s.shown v.pid = none → (given (unif Ω) (K s)).map (b v.pid) = μ) (F : Mid G → Ω → ℝ≥0∞) :
    mean (given (unif Ω) (K s)) (fun ω => F (s.pass i ν v (b v.pid ω)) ω) =
      mean μ fun y => mean (given (unif Ω) (K (s.pass i ν v y))) (F (s.pass i ν v y)) := by
  cases e : s.shown v.pid with
  | none =>
    rw [mean_on_split ne (b v.pid) fun y ω => F (s.pass i ν v y) ω, law e]
    refine mean_congr _ fun y _ => by
      rw [on_congr fun ω => (hK y ω).trans ?_]
      rw [hK', and_assoc]
      refine and_congr_right fun _ => ⟨fun k => ⟨fun pid z a => k pid z ?_, (k v.pid y ?_).symm⟩, fun k pid z a => ?_⟩
      · simp only [Mid.pass]; rwa [update_of_ne fun p => by rw [p, e] at a; cases a]
      · simp [Mid.pass, e]
      · by_cases p : pid = v.pid
        · subst p
          simp only [Mid.pass, update_self, e, Option.getD_none, Option.some.injEq] at a
          exact a.symm.trans k.2.symm
        · exact k.1 pid z (by simpa only [Mid.pass, update_of_ne p] using a)
  | some y₀ =>
    have same : ∀ y, s.pass i ν v y = s.pass i ν v y₀ := fun y => by simp only [Mid.pass, e, Option.getD_some]
    simp only [same, mean_const]
    rw [on_congr fun ω => (hK y₀ ω).trans ?_]
    rw [hK']
    have : (s.pass i ν v y₀).shown = s.shown := by simp only [Mid.pass, e, Option.getD_some]; rw [← e, update_eq_self]
    rw [this]

end Pingo.Engine.Proof
