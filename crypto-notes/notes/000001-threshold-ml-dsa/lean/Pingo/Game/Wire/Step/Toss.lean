import Pingo.Game.Wire.Step.TossPoint
import Pingo.Game.Wire.Real
import Pingo.Game.Wire.Tables

/-! # Pingo: the steps Toss and Ready keep the likeness -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family}
namespace Toss
variable {X : Ctx Γ} {c : Config (scheme Γ)} {s t : Mir Γ} {L L' : Rec Γ} {h h' : Ghost Γ} {V : Touch Γ → Prop} {n : ℕ}
  {Y : Layout Γ} {j : Place Γ} {u u' : Stage Γ}

/-- The end of a step that leaves the vault and the resources as they are. -/
theorem close (F : X.Fine c s L) (N : Names X.g X.C X.p.key s L h) (D : Desks X.g X.C s L h)
    (hr : (s.book.desk (Y.S j)).pool n = some ⟨Y, j, u⟩) (y : In Γ) (out) (ch : Change X.C V s L h t L' h') (a : Mild s t)
    (desk : t.book.desk = s.book.desk) (H : X.Held h' t L') (f : For V t h' (Y.S j) n) (calm : ∀ x, V (.call x) → mild x)
    (fresh : ∀ x, u' ≠ .named x) (own : StageOk X.g t L' h' n Y j u') (name : ∀ pid ∈ pidOf u', pidOf u = some pid) :
    X.Fine (stepped c (Y.S j) n (.inr y) out ((s.book.desk (Y.S j)).after n Y j u') ((c.state (Y.S j)).vault n) c.shared)
      (t.stepped (Y.S j) n (.inr y) ((s.book.desk (Y.S j)).after n Y j u')) L' := by
  obtain ⟨hi, -, begun, size, -⟩ := D.pool _ n _ hr
  rw [← desk]
  have last : ∀ W : Touch Γ → Prop, W (.desk (Y.S j) n) → Change X.C W t L' h'
      (t.stepped (Y.S j) n (.inr y) ((t.book.desk (Y.S j)).after n Y j u')) L' h' := fun W w =>
    .restage H.names.lawful _ n Y j u' _ w fun x e => (fresh x e).elim
  have all := (ch.mono (V' := fun z => V z ∨ z = .desk (Y.S j) n) fun _ => .inl).trans (last _ (.inr rfl))
  have f' : For (fun z => V z ∨ z = .desk (Y.S j) n) (t.stepped (Y.S j) n (.inr y) ((t.book.desk (Y.S j)).after n Y j u')) h' (Y.S j) n :=
    ⟨fun i' n' v => v.elim (f.desk i' n') fun e => by cases e; exact ⟨rfl, rfl⟩, fun x v => f.call x (v.resolve_right nofun),
      fun p q v => f.held p q (v.resolve_right nofun), fun p q v => f.ready p q (v.resolve_right nofun)⟩
  have pool : ((t.stepped (Y.S j) n (.inr y) ((t.book.desk (Y.S j)).after n Y j u')).book.desk (Y.S j)) =
      (t.book.desk (Y.S j)).after n Y j u' := by simp [Mir.stepped]
  refine ⟨H.fine, { H.tabs with }, F.shut.frame N all fun ct j v => ?_, ⟨h', H.names.frame (last (· = .desk (Y.S j) n) rfl),
    D.frame all f' (fun r e => ?_) fun r e => .inl ?_⟩, ?_⟩
  · rcases v with ⟨_, v | v⟩ | ⟨_, v | v⟩ <;> first | exact (calm _ v).elim | cases v
  · rw [pool, Desk.after] at e
    simp only [update_self, Option.some.injEq] at e
    subst e
    exact ⟨hi, rfl, (all.begun ..).1 begun, size, own.frame (last (· = .desk (Y.S j) n) rfl)⟩
  · rw [pool, desk] at e; exact e
  have := F.same.step (x := .inr y) (out := out) (v := (c.state (Y.S j)).vault n) D all f' hi ?_
    ⟨fun _ => .inl begun, fun _ => (all.begun ..).1 begun⟩ fun r e => .inl (by rw [pool, desk] at e; exact e)
  · rw [pool] at this
    have eb := a.book; have et := a.truth
    convert this using 1
    rw [stepped, F.same.shared]
    congr 2 <;> simp only [Mir.stepped] <;> first | rw [eb] | rw [et]
  · have old := (F.same.state _ hi).2.2.2 n
    rw [hr] at old
    rw [pool, Desk.after]
    simp only [update_self]
    have key : ∀ pid ∈ pidOf u', (∀ b k, ((c.state (Y.S j)).vault n).att b k = t.truth.att pid b k j) ∧
        ∀ b, t.ledger.Has (.commit pid b j) → ((c.state (Y.S j)).vault n).sd b = t.truth.sd pid b j := fun pid e => by
      have e' := name pid e
      rw [a.att, a.sd]; simp only [a.ledger.commit]
      cases u <;> first | exact old pid e' | cases e'
    cases u' <;> first | exact key | exact (fresh _ rfl).elim

/-- A step that fails ends the pool. -/
theorem ends (F : X.Fine c s L) (hr : (s.book.desk (Y.S j)).pool n = some ⟨Y, j, u⟩) (y : In Γ) :
    X.Fine (stepped c (Y.S j) n (.inr y) none ((s.book.desk (Y.S j)).after n Y j .ended) ((c.state (Y.S j)).vault n) c.shared)
      (s.stepped (Y.S j) n (.inr y) ((s.book.desk (Y.S j)).after n Y j .ended)) L :=
  let ⟨_, N, D⟩ := F.rest
  close (V := fun _ => False) F N D hr y none (.grow N.lawful List.suffix_rfl) (.refl _) rfl ⟨F.fine, F.tabs, N⟩
    ⟨nofun, nofun, nofun, nofun⟩ nofun nofun trivial nofun
theorem blocks {g pid tr b z} (B : BlockOk g s L Y j pid 0 b z) (e : z = .idle ∨ ∃ y, z = .rooted y) : BlockOk g s L Y j pid tr b z := by
  rcases e with rfl | ⟨_, rfl⟩ <;> exact B
end Toss
open Ctx Toss

theorem keepsReady : KeepsReady := fun Γ X i n a => keeps_message fun c s L ⟨Y, j, u⟩ F hr => by
  obtain ⟨h, N, D⟩ := F.rest
  obtain ⟨hi, rfl, -, -, S⟩ := D.pool i n _ hr
  dsimp only at hi hr S ⊢
  have ends := ends F hr (.ready a)
  cases u
  case tossed x m lst y =>
    show X.Runs Y j _ _ _ (if Seeds.Passes Γ.places a j y then _ else _) _ _ s L _
    split
    swap; · exact Runs.pure ends
    next pass =>
    refine Runs.bind (Runs.dig calls unmoved ⟨F.fine, F.tabs, N⟩ (.inl F.shut) fun s' L' H q k => Runs.pure ?_)
    have gave : L'.Gave (.turn lst x.dig x.coins a) _ := k.2
    generalize X.g (.other (.digest (.turn lst x.dig x.coins a))) = tr at gave ⊢
    change Dig at tr
    have N' := H.names
    obtain ⟨owner, hY, held, unready, κ, shaped, list, listed, point, rfl, bl⟩ := (unmoved Γ X s L s' L' h q).2.2.1 _ _ _ _ S
    let h' : Ghost Γ := { h with ready := fun p l => if (p, l) = (x.pid, j) then some tr else h.ready p l }
    have a₁ : Mild s' (s'.readied (.ready x m tr)) := ⟨fun _ _ => id, rfl, .refl _, rfl, rfl⟩
    have c₁ : Change X.C (fun z => z = .late x.pid ∨ z = .ready x.pid j) s' L' h (s'.readied (.ready x m tr)) L' h' :=
      (Change.book (B := { s'.book with late := fun q => s'.book.late q ∨ q = x.pid }) N'.lawful
        (late := fun p => ⟨.inl, Or.imp_right fun e => .inl (congrArg _ e)⟩)).trans
        (.ghost N'.lawful (ready := fun p l => by
          by_cases e : (p, l) = (x.pid, j)
          · cases e; exact .inr ⟨unready, .inr rfl⟩
          · exact .inl (if_neg e)))
    have now : h'.ready x.pid j = some tr := if_pos rfl
    refine close F N D hr _ _ ((Change.quiet q N.lawful).trans c₁) ((Mild.of_quiet q).trans a₁)
      (show s'.book.desk = _ by rw [q.book])
      ⟨H.fine, { H.tabs with }, N'.frame c₁ (ready := ?_) (late := ?_)⟩ ⟨nofun, nofun, nofun, ?_⟩ nofun nofun
      ⟨owner, hY, held, now, κ, shaped, ?_, fun b hb => blocks (bl b hb).1 (bl b hb).2⟩ fun _ => id
    · rintro _ _ _ (⟨⟨⟩⟩ | ⟨⟨⟩⟩) e
      cases now.symm.trans e
      exact ⟨.inr rfl, lst, a, _, Y, hY, held, listed, point, gave, pass⟩
    · rintro _ (⟨⟨⟩⟩ | ⟨⟨⟩⟩) - old
      refine .inr ⟨j, tr, lst, _, _, a, Y, hY, now, gave, fun e => H.tabs.turnOnly _ _ _ _ _ gave ⟨?_, Y, by simp [listed, hY], e⟩⟩
      rintro ⟨p, Y', j', e₁, e₂, o, has⟩
      cases listed.symm.trans e₁
      obtain ⟨p, e₃, -, -, u⟩ := N'.point _ _ has
      cases listed.symm.trans e₃
      exact old (u _ e₂ o)
    · rintro _ _ (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
      exact ⟨owner, Y, hY, rfl⟩
    · obtain ⟨_, pool⟩ := (N'.layout _ Y hY).2.1
      exact ⟨_, _, _, _, _, pool, list, gave⟩
  all_goals exact Runs.pure ends

theorem keepsToss : KeepsToss := fun Γ X i n m => keeps_message fun c s L ⟨Y, j, u⟩ F hr => by
  obtain ⟨h, N, D⟩ := F.rest
  obtain ⟨hi, rfl, -, -, S⟩ := D.pool i n _ hr
  dsimp only at hi hr S ⊢
  have ends := ends F hr (.toss m)
  cases u
  case rooted x own =>
    show X.Runs Y j _ _ _ (if m j = own ∧ ∀ p, (m p).Shaped Y p then _ else _) _ _ s L _
    split
    swap; · exact Runs.pure ends
    next pass =>
    obtain ⟨rfl, shaped⟩ := pass
    refine Runs.bind (Runs.dig calls unmoved ⟨F.fine, F.tabs, N⟩ (.inl F.shut) fun s₁ L₁ H q k => ?_)
    have gave : L₁.Gave (.list x.pid m) _ := k.2
    generalize X.g (.other (.digest (.list x.pid m))) = lst at gave ⊢
    change Dig at lst
    refine Runs.bind (Runs.act_sure (X.real_toss ..) ?_)
    obtain ⟨P, hP, e⟩ := vault_point X.C X.p.key X.part Y j x m (m j) (msgOf (s.book.desk (Y.S j)) (.inr (.toss m))) lst
    rw [e]
    refine .after (M.run_note ..) (.unbroken (fun nb => ?_) (.seq .book fun _ => by
      split <;> repeat' first
        | exact steady_rest .. | exact .inner .. | exact .again .. | exact .change _ | refine .seq ?_ fun _ => ?_))
    generalize hd : List.flatMap _ _ = d at nb ⊢
    have noted : ∀ p b r, (m p).root b = some r → Rec.Saw (⟨.note d, ()⟩ :: L₁) r := fun p b r e => Rec.saw_note
      List.mem_cons_self (hd ▸ List.mem_flatMap.2 ⟨p, List.mem_finRange _, List.mem_filterMap.2 ⟨b, List.mem_finRange _, e⟩⟩)
    have q' : Quiet X.C s L s₁ (⟨.note d, ()⟩ :: L₁) := { q with record := q.record.trans (List.suffix_cons _ _) }
    have H' : X.Held h s₁ (⟨.note d, ()⟩ :: L₁) := ⟨H.fine, (Mild.refl _).tabs H.tabs (List.suffix_cons _ _)
      (fun z v e => H.tabs.mints z v ((Rec.has_skip (by simp)).1 e)) (fun y v e => H.tabs.hashes y v (by simpa using e))
      ((Rec.once_skip (by simp)).2 H.tabs.once) (fun z v e => (H.tabs.table z v e).tail) (fun z v e => .inl ((Rec.has_skip (by simp)).1 e))
      H.tabs.missed H.tabs.calls, (unmoved Γ X s L s₁ _ h q').1 N⟩
    have S₁ := (unmoved Γ X s L s₁ _ h q').2.2.1 _ _ _ _ S
    refine listing H' (fun c => nb (.inl (.inl c))) S₁.2.1 gave.tail hP (steady_rest ..) fun s₂ H₂ a₂ d₂ c₂ listed => ?_
    obtain ⟨owner, hY, held, unready, κ, first, bl⟩ := S₁.frame c₂
    refine (pointing H₂ hY hi listed gave.tail first held (by simp [owner]) noted).mono ?_
    rintro _ s₃ L₃ ⟨rfl, H₃, a₃, d₃, c₃, point⟩
    have a := ((Mild.of_quiet q).trans a₂).trans a₃
    have tapes : c.shared.tapes = s₂.truth.tapes := by rw [F.same.shared, a₂.tapes, (Mild.of_quiet q).tapes]
    have hY' : s₃.ledger.layout x.pid = some Y := a₃.ledger.layout ▸ hY
    have listed' : s₃.ledger.listed lst = some x.pid := c₃.legal.listed_later c₃.suffix listed
    refine ⟨by rw [tapes], Runs.pure (close (t := s₃) (V := fun z => z = .call (.list lst x.pid) ∨ onPoint lst x.pid j z) F N D hr _ _
      (((Change.quiet q' N.lawful).trans (c₂.mono fun _ => .inl)).trans (c₃.mono fun _ => .inr)) a (by rw [d₃, d₂, q.book]) H₃
      ⟨by simp, ?_, by simp, by simp⟩ ?_ nofun ⟨owner, hY', held, unready, κ.frame c₃, shaped, gave.tail.mono c₃.record, listed', point,
        by rw [a₃.tapes], fun b hb => ⟨(bl b hb).1.frame c₃ ?_, (bl b hb).2⟩⟩ fun _ => id)⟩
    · rintro _ (⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨_, _, _, ⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) y hy
      · cases hy
      · rw [Ledger.about, listed'] at hy; cases hy; exact ⟨owner, Y, hY', rfl⟩
      · cases hy
    · rintro _ (⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨_, _, _, ⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) <;> trivial
    · rintro _ (⟨⟨⟩⟩ | ⟨_, _, _, ⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) <;> nofun
  all_goals exact Runs.pure ends
end Pingo.Game
