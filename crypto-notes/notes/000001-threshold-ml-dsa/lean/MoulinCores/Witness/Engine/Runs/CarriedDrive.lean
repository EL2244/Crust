import MoulinCores.Witness.Engine.Honest.Drive

/-! # An honest batch on the functionality, with the outputs that later batches carry -/
noncomputable section
namespace MoulinCores.Run.Honest
open Common Finset Function Classical SeedEngine SeedEngine.Setting Drive
variable {G : Setting} [G.Chosen]

/-- The outputs of a batch on the run `e`, with addresses and values. -/
def outputsOf (P : G.Program) (rid : G.Dg) (h : G.Hand) (e : G.Replies) : (s : G.S) → G.Out s → Option (Option G.Address × (G.kind s).P) :=
  fun s o => (P.out s o).map fun u => (u.tag.map fun a => ⟨rid, a, u.wire.slot, u.knows⟩, P.wire u.wire none h e)
/-- `Ended`, with the outputs under the digest and their holders. -/
structure Made (P : G.Program) (rule : Rule G) (rid : G.Dg) (n : ℕ) (s s' : G.Func) (h : G.Hand) (w : G.H → G.Priv) (y : G.Read → G.Entry)
    (g : G.Dg) (zero : Prop) (out : G.Replies) : Prop where
  passed : ∃ e, P.pub out = P.pub e ∧ P.TrueRun h w e ∧ Summed P rule h w y zero e ∧
    (∀ j ∈ P.preparers, s'.stand j n = .passed (resultOf P rid h e g j) ∧ s'.holds j g) ∧ s'.made g = some (outputsOf P rid h e)
  same : s'.hid = s.hid ∧ s'.known = s.known ∧ s'.store = s.store ∧ s'.count = s.count ∧ s'.salt = s.salt ∧ s'.stood = s.stood
  others : (∀ r, r ≠ rid → s'.records r = s.records r) ∧ (∀ j m, m ≠ n → s'.stand j m = s.stand j m) ∧ ∀ g', g' ≠ g → s'.made g' = s.made g'

theorem drives_made {X : G.Profile} {M : G.Program → G.Matching} {hash : (z : G.Hash) → Hash.Ans G z} {P : G.Program} {rule : Rule G} {rid g : G.Dg}
    {n : ℕ} {y : G.Read → G.Entry} {s₀ : G.Func} {B₀ : G.Record} {w : G.H → G.Priv} {all : Bool} (clean : G.corrupt = ∅) (sh : P.Shape X)
    (me : P.Meets) (tg : P.targets = P.preparers) (short : P.tail = 0) (b : Begun P rid n s₀ B₀ w g) {h : G.Hand}
    (hh : B₀.hand (s₀.streams B₀.req.prog rid) = h) (hv : P.Values h) (al : ∀ j ∈ P.preparers, P.allowed j (w j))
    (gap : ∀ e, (∀ j ∈ P.preparers, P.Stands h w e j) → P.Linked → P.gap h e = 0)
    (test : ∀ e, (∀ p, P.Checked p → e p = P.truth h w e p) → (∀ p, P.IsSum (.prog p) → ∃ m, e p = rule p m) →
      ∀ r, 1 ≤ r → r ≤ P.depth → P.test r (P.pub (P.before (r + 1) e)))
    (hz : all = false → ∀ p S term ws cut b, P.role p = .sum S term ws cut b → ∀ (e : G.H → G.Replies) e',
      ∑ j ∈ S, P.privately j (P.own j h (w j)) (e j) (y (P.early j (Program.held j h.t))) p + P.summed h e' p = 0) :
    Meet all (lawWith (host X M hash) ((drive P rule rid n g).via (handOn y)) s₀) fun r => Made P rule rid n s₀ r.2 h w y g (all = false) r.1 := by
  subst hh
  set h := B₀.hand (s₀.streams B₀.req.prog rid)
  have u : Setup X P B₀ w := ⟨clean, sh, tg, short, b.record.2, fun j hj => (b.joined j hj).1⟩
  obtain ⟨f₁, f₂, f₃, f₄, f₅, f₆, f₇⟩ := b.fresh
  have base : Base rid g n s₀ B₀ s₀ B₀ := ⟨b.record.1, ⟨rfl, rfl, rfl, rfl, f₆⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  rw [lawWith_via]
  change Meet all (lawWith (side X M hash y) _ s₀) _
  refine (forSet (Inv := fun D s => Base rid g n s₀ B₀ s B₀ ∧ s.made g = none ∧
    ∀ j ∈ P.preparers, s.stand j n = if j ∈ D then .going rid 1 else .joined rid) (fun D j s _ hj hD ⟨i, i', k⟩ => .call ?_)
    ⟨base, b.digest, fun j hj => (b.joined j hj).2⟩).seq fun ⟨_, s₁⟩ ⟨i, i', k⟩ => ?_
  · rw [side_go ((k j hj).trans (if_neg hD)) i.record (i.joined u)]
    refine .pure ⟨⟨i.record, i.kept, i.same, i.others.1, fun l m x => (put_apply ..).trans ((if_neg fun z => x z.2).trans (i.others.2.1 l m x)),
      i.others.2.2⟩, i', fun l hl => (put_apply ..).trans ?_⟩
    by_cases x : l = j
    · simp [x]
    · simp [x, k l hl]
  have start : Within P rule rid g n y s₀ B₀ w (all = false) 0 0 ∅ 0 s₁ B₀ := by
    refine ⟨i, ⟨f₂, f₇, i'⟩, fun j hj => (k j hj).trans (by simp [hj]), fun _ _ _ => by omega, fun p _ => ⟨congrFun f₁ p, fun _ => rfl⟩, fun p c => ?_,
      fun _ _ _ _ c => by simp at c; omega,
      by simp [f₅], fun _ _ _ => rfl, fun _ _ _ _ _ _ z => absurd z (notMem_empty _), by simp [f₄],
      fun p S term ws cut b x c => ⟨0, by simp, by simp [f₄], fun _ => rfl, fun z => ?_⟩⟩
    · have := (sh.places p).1
      unfold Program.Fitted at this
      refine ⟨fun how ⟨S, φ, o⟩ => ?_, fun j v o _ => ?_, fun S term ws cut b o => ?_⟩ <;> rw [o] at this <;> omega
    · obtain rfl := subset_empty.1 z
      simp [(sum_senders sh x).2.2 rfl]
  refine (start.rounds u hz).seq fun ⟨e, s₂⟩ ⟨B₂, i₂⟩ => (i₂.enterAll u hz le_rfl).seq fun ⟨m, s₃⟩ ⟨B, i₃⟩ => ?_
  obtain ⟨t₁, t₂, t₃, t₄⟩ := i₃.true u me hv al gap test
  obtain ⟨j₀, hj₀⟩ : P.preparers.Nonempty := card_pos.1 (by have := sh.preparers.2; omega)
  refine (forSet (Inv := fun D s => ∃ f, Base rid g n s₀ B₀ s { B with first := f } ∧
    (f = none ∧ s.made g = none ∧ D = ∅ ∨ f = some (g, 0) ∧ s.made g = some (outputsOf P rid h (P.run h w e P.depth))) ∧ (∀ j ∈ D, s.holds j g) ∧
    ∀ j ∈ P.preparers, s.stand j n = if j ∈ D then .passed (resultOf P rid h (P.run h w e P.depth) g j) else .going rid (P.depth + 2))
    (fun D j s _ hj hD ⟨f, i, i', ho, k⟩ => .call ?_) ⟨none, i₃.stage.2.1 ▸ i₃.base, .inl ⟨rfl, i₃.stage.2.2, rfl⟩, fun _ z => absurd z (notMem_empty _),
      fun j hj => (i₃.stand j hj).trans (by simp [hj])⟩).seq
    fun ⟨_, s₄⟩ ⟨f, i, i', ho, k⟩ => .ret ⟨⟨_, t₁, t₂, t₃, fun j hj => ⟨(k j hj).trans (if_pos hj), ho j hj⟩,
      (i'.resolve_left fun z => absurd (z.2.2 ▸ hj₀) (notMem_empty _)).2⟩, i.same, i.others⟩
  have run : Record.run { B with first := f } (s₀.streams B₀.req.prog rid) (w j) = P.run h w e P.depth := i₃.run u _
  have hd : Record.hand { B with first := f } (s₀.streams B₀.req.prog rid) = h := i₃.base.hand_eq _
  have st : s.streams P rid = s₀.streams B₀.req.prog rid := i₃.base.prog u ▸ i.streams
  rw [side_judge ((k j hj).trans (if_neg hD)) i.record (i.priv u hj) ⟨i.streams ▸ t₄ _ f, by rcases i' with ⟨rfl, x, -⟩ | ⟨rfl, -⟩; exacts [x, rfl]⟩
    (by rcases i' with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl)]
  refine .pure ⟨some (g, 0), ⟨by simp [Func.note], i.kept, i.same, fun r x => (update_of_ne x ..).trans (i.others.1 r x),
    fun l m x => (put_apply ..).trans ((if_neg fun z => x z.2).trans (i.others.2.1 l m x)), fun g' x => (update_of_ne x ..).trans (i.others.2.2 g' x)⟩,
    .inr ⟨rfl, ?_⟩, fun l hl => (mem_insert.1 hl).elim (fun z => .inr ⟨z, rfl⟩) fun z => .inl (ho l z),
    fun l hl => (put_apply ..).trans ?_⟩
  · dsimp only
    rw [update_self]
    unfold Record.outputs outputsOf
    simp only [st, run, hd, i₃.base.prog u]
  · by_cases x : l = j
    · simp only [x, and_self, if_true, mem_insert_self, Record.result, st, run, hd, i₃.base.prog u]; rfl
    · simp [x, k l hl]

end MoulinCores.Run.Honest
