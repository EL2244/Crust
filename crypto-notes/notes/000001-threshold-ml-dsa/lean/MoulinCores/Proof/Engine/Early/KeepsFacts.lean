import MoulinCores.Proof.Engine.Early.Plan

/-! # Early calls for weights: the facts on the translator's copy -/
noncomputable section
namespace MoulinCores.Run.Soon
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Over Core
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {N : Counts} (X : F.Rules C C')

/-- The batch is joined, and its first round is named. -/
def Settled (c : F.Copy C C') (n : ℕ) : Prop := ∃ o rid b, c.orders[n]? = some o ∧ c.name n = some rid ∧ c.func.records rid = some b ∧ b.x = .inl o ∧
  b.Joined ∧ c.func.known.isSome ∧ 1 ≤ b.stage
structure Sure (c : F.Copy C C') (W : Desk F.rings) : Prop where
  fine : Fine c W
  req : ∀ rid b o, c.func.records rid = some b → b.x = .inl o → b.req = o.request (X.layout o)
  fixed : ∀ a, c.Fixed c.func a → (a ∈ W.book.rounded ∨ Started W.book a) ∧ Settled c a.1 ∧
    ∃ r, c.desk.book.requests[a.1]? = some r ∧ ∀ b, Settled c (r.blockAt a.1 a.2 b).1.1
  shown : ∀ j m n out o rid b (a : F.Index), c.runs j m = some n → c.func.stand j m = .passed out → c.orders[n]? = some o → c.name n = some rid →
    c.func.records rid = some b → o.Has .attempts a → out.shown (.terms a) = b.named (.terms a)
theorem depth_pos (o : F.Order) : 1 ≤ o.depth := by
  have : 1 ≤ o.ready := le_trans (Nat.succ_pos _) (le_max_right _ o.sends)
  unfold Order.depth
  split <;> omega

variable {X}
theorem sure [Draws] {key : Key} (G : Given X) {l r} (R : Rel N X key l r) : Sure X r.1.1 r.1.2.1 := by
  obtain ⟨⟨s, f⟩, T⟩ := l
  obtain ⟨⟨c, W, V, y'⟩, T'⟩ := r
  have fn : Fine c W := CoreSide.fine valuesShown valuesLoose G R
  obtain ⟨c, g, name⟩ := c
  obtain rfl : c = s.toFront := R.front
  have n : Names N s f name := R.names
  have d : Desks s f name W := R.desks
  have S : Sound X 0 g T := R.copy
  have hs : Sound X key.2.1 f T := R.sound
  have tw : Twin key.2.1 f g := R.twin
  have back {rid b} (e : g.records rid = some b) : ∃ B, f.records rid = some B ∧ RecRel B b := by
    rcases z : f.records rid with _ | B
    · cases e.symm.trans (tw.record_none z)
    · obtain ⟨b', e', k⟩ := tw.record z
      cases e.symm.trans e'; exact ⟨B, rfl, k⟩
  have settle {k o rid B} (A : At s f name k o rid B) (J : B.Joined) (st : 1 ≤ B.stage) : Settled ⟨s.toFront, g, name⟩ k := by
    obtain ⟨b, e, z⟩ := tw.record A.2.2.1
    exact ⟨o, rid, b, A.1, A.2.1, e, z.x ▸ A.2.2.2, z.joined.1 J, S.known rid b e, z.stage ▸ st⟩
  refine ⟨fn, fun rid b o e x => ?_, ?_, fun j m k out o rid b a u v o₁ o₂ o₃ h => ?_⟩
  · obtain ⟨o', u, -, q, -⟩ := S.request rid b e
    obtain rfl := Sum.inl.inj (x.symm.trans u)
    exact q
  · rintro ⟨k, i⟩ ⟨o, rid, b, o₁, e, x, a, hi, st, l, hl, one⟩
    obtain ⟨B, e', z⟩ := back e
    have A := n.at hs (List.mem_of_getElem? o₁) e' (z.x.trans x)
    rw [n.number o₁] at A
    replace one : (B.given l o.sends).isSome := z.given ▸ one
    have J : B.Joined := ((hs.given rid B o e' A.2.2.2 l).1 _ one).1
    have born : Born B o := ⟨J, fun _ u => by rw [u l (mem_sdiff.1 hl).1] at one; cases one⟩
    have st' : 1 ≤ B.stage := le_trans (Nat.succ_pos _) (z.stage ▸ st : o.sends ≤ B.stage)
    obtain ⟨r, hr⟩ := n.request_at o₁
    obtain ⟨-, -, -, r₄⟩ := n.request k o r o₁ hr
    obtain ⟨o', u, sz, -⟩ := hs.request rid B e'
    obtain rfl := Sum.inl.inj (A.2.2.2.symm.trans u)
    have wb {β : Type} (g : Book p → β) : g W.book = g (graft s.desk.book W.book) := congrArg g d.book
    refine ⟨(Classical.em _).imp_right fun new => ⟨(wb (·.key)).trans_ne (Collect.key_some n A), ((wb (·.requests[k]?)).trans hr).trans_ne nofun,
      (d.started _).2 ⟨o, rid, B, A, born, a, hi⟩, new⟩, settle A J st', r, hr, fun sl => ?_⟩
    have := (r₄ ⟨i, hi.trans_le sz⟩ ⟨a, hi⟩).2 sl
    unfold MoulinCores.Request.blockAt
    rcases hc : o.carried ⟨i, hi.trans_le sz⟩ sl with _ | w
    · rw [show r.carried i sl = none from this.1 hc]; exact settle A J st'
    · obtain ⟨n', bt, cr⟩ := this.2 w hc
      rw [show r.carried i sl = _ from cr]
      obtain ⟨o', rid', B', y, A', fi, -⟩ := n.batch _ _ bt
      have done := (hs.first rid' B' o' _ y A'.2.2.1 A'.2.2.2 fi).1
      exact settle A' done.born.1 ((depth_pos o').trans done.stage)
  · obtain ⟨rid', b', y, a₁, a₂, a₃⟩ := fn.run j m k out u v
    obtain rfl := Option.some.inj (o₂.symm.trans a₁)
    obtain rfl := Option.some.inj (o₃.symm.trans a₂)
    obtain ⟨⟨rid', b', b₁, b₂, x⟩, -⟩ := fn.named k o o₁
    obtain rfl := Option.some.inj (o₂.symm.trans b₁)
    obtain rfl := Option.some.inj (o₃.symm.trans b₂)
    obtain ⟨rid', b', w, got, c₁, c₂, -, res'⟩ := S.passed j m out v
    obtain ⟨done, -, one⟩ := S.first rid b o _ y o₃ x a₃
    obtain rfl := one rid' b' w c₁ c₂
    cases o₃.symm.trans c₁
    rw [res' 0, (CoreSide.run_terms valuesShown G S o₃ x done.stage h _ 0).2]
theorem facts [D : Draws] (G : Given X) (key : Key) : Facts N X key (Sure X) where
  hid c t W := ⟨fun h => ⟨(LateRight.fine_hid c t W).1 h.1, h.2, h.3, h.4⟩, fun h => ⟨(LateRight.fine_hid c t W).2 h.1, h.2, h.3, h.4⟩⟩
  rel τ _ _ R := @sure p F C C' N X (D.withTau F τ) key G _ _ R

end MoulinCores.Run.Soon
