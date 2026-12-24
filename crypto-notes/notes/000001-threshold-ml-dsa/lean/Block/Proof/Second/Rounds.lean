import Block.Proof.Second.Checks
import Block.Proof.Linear
/-! # The rounds of an attempt, run on the core -/
noncomputable section
namespace Block.Middle.OnCore
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function
open IdealSigner (Oracle)
open _root_.Block.Core (Secrets Public KeyingStage BatchStage TryStage)
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {g : Table} {bad : ℕ → Prop} {Q : Caps} {J : Joint} {s : Said}

theorem noDraw_bind {α β : Type} {p : Prog Oracle Oracle.Answer α} {k : α → Prog Oracle Oracle.Answer β} (hp : NoDraw p)
    (hk : ∀ a, NoDraw (k a)) : NoDraw (p >>= k) := by
  show NoDraw (p.bind k)
  induction p with
  | ret a => exact hk a
  | draw p f ih => exact hp.elim
  | ask x f ih => exact fun r => ih r (hp r)
theorem noDraw_each {α : Type} {n : ℕ} (f : Fin n → Prog Oracle Oracle.Answer α) (h : ∀ i, NoDraw (f i)) : NoDraw (each n f) := by
  induction n with
  | zero => exact trivial
  | succ n ih => exact noDraw_bind (h _) fun _ => noDraw_bind (ih _ fun _ => h _) fun _ => trivial
theorem noDraw_one {β : Type} (x : Bytes) (f : Out → β) : NoDraw (f <$> (call (Oracle.hash x) : Prog Oracle Oracle.Answer _)) :=
  fun _ => trivial
attribute [local irreducible] each hashPoint ranked firstPassing NoDraw in
theorem noDraw_pick (A mu w) : NoDraw (pick (fun x => (call (Oracle.hash x) : Prog Oracle Oracle.Answer _)) A mu w) := by
  unfold pick
  refine noDraw_bind (noDraw_each _ fun _ => noDraw_one _ _) fun _ => noDraw_bind (noDraw_each _ fun _ => noDraw_one _ _) fun _ => ?_
  unfold NoDraw; trivial
attribute [local irreducible] pick in
theorem noDraw_pickOn (key : Key) (msg : Bytes) (w : Digits) : NoDraw (Core.pickOn call key msg w : Prog Oracle Oracle.Answer _) :=
  fun _ _ _ => noDraw_pick ..
attribute [local irreducible] Core.pickOn in
theorem fix_pickOn (key : Key) (msg : Bytes) (w : Digits) : fixed g (Core.pickOn call key msg w) = .pure (pickAt g key msg w) :=
  Hop.fixed_eval g (noDraw_pickOn key msg w)

/-- The facts last when one round of attempt `k` of `sid` is noted. -/
theorem Joint.Inv.rounded (F : J.Inv g bad Q s) {sid l : ℕ} {k : Slot} {x : Val} {st : TryStage} {signed : List Bytes}
    (ns : st ≠ .fresh) (sg : signed = J.p.signed ∨ ∃ msg old h S z, signed = msg :: J.p.signed ∧ J.p.tries sid k = .fresh ∧
      J.Drawn sid (.batch old h S z) ∧ ∀ j ∈ S, ¬ bad j → s.started j (.sign ⟨h, S, msg, .attempt sid k⟩))
    (tried : (⟨J.b, { J.n with round := update J.n.round (sid, k, l) (some x) }, J.B, { J.p.setTry sid k st with signed := signed }, J.u⟩ :
      Joint).Tried g bad sid k) :
    After g bad Q s J ⟨J.b, { J.n with round := update J.n.round (sid, k, l) (some x) }, J.B, { J.p.setTry sid k st with signed := signed }, J.u⟩ := by
  have other {a c} (e : ¬ (a = sid ∧ c = k)) : (J.p.setTry sid k st).tries a c = J.p.tries a c := by
    unfold Public.setTry
    by_cases q : a = sid
    · subst q; simp only [update_self]; exact update_of_ne (fun q => e ⟨rfl, q⟩) ..
    · simp only [update_of_ne q]
  have used {a c} (n : J.p.tries a c ≠ .fresh ∨ (a = sid ∧ c = k)) : (J.p.setTry sid k st).tries a c ≠ .fresh := by
    by_cases e : a = sid ∧ c = k
    · obtain ⟨rfl, rfl⟩ := e; simp only [Public.setTry, update_self]; exact ns
    · rw [other e]; exact n.resolve_right e
  refine ⟨⟨rfl, rfl, rfl, fun _ _ => id⟩, ⟨Same.boarded (J := J) ⟨rfl, rfl, rfl, fun _ _ => id⟩ F.board,
    { F.started with signed := fun m hm => ?_, opened := ?_ }, fun a t d r => ⟨(F.keyed a t d r).1, (F.keyed a t d r).2⟩,
    fun a o h S z d => ⟨(F.batched a o h S z d).1, (F.batched a o h S z d).2⟩, fun a c => ?_, F.unset⟩, fun _ => id, fun _ => id⟩
  · rcases sg with rfl | ⟨msg, o, h, S, z, rfl, -, d, e⟩
    · exact F.started.signed m hm
    · exact (List.mem_cons.1 hm).elim (fun q => ⟨sid, o, h, S, z, k, d, q ▸ e⟩) (F.started.signed m)
  · obtain ⟨O, a, b⟩ := F.started.opened
    rcases sg with rfl | ⟨msg, o, h, S, z, rfl, fr, d, e⟩
    · exact ⟨O, a, fun x hx => ⟨used (.inl (b x hx).1), (b x hx).2⟩⟩
    · have m := mem_filter.1 (Task.Fit.honest (F.started.fit _ _ d.1))
      refine ⟨insert (sid, k) O, by rw [card_insert_of_notMem fun q => (b _ q).1 fr, a]; rfl, fun x hx => ?_⟩
      rcases mem_insert.1 hx with rfl | hx
      · exact ⟨used (.inr ⟨rfl, rfl⟩), h, S, msg, _, e _ m.1 m.2⟩
      · exact ⟨used (.inl (b x hx).1), (b x hx).2⟩
  · by_cases e : a = sid ∧ c = k
    · obtain ⟨rfl, rfl⟩ := e; exact tried
    · have r (l') : update J.n.round (sid, k, l) (some x) (a, c, l') = J.n.round (a, c, l') :=
        update_of_ne (fun q => e ⟨congrArg (·.1) q, congrArg (·.2.1) q⟩) ..
      have t := other e
      have := F.tried a c
      unfold Joint.Tried at this ⊢
      simp only [r, t]; exact this

/-- The setting of one attempt: `i₀` sent under the view `L₀`, and all honest signers approved. -/
structure Going (g : Table) (bad : ℕ → Prop) (s : Said) (J : Joint) (sid old : ℕ) (h : Holding τ) (S : Finset ℕ) (z : kit.Pub) (k : Slot)
    (msg : Bytes) (L₀ : List In) : Prop where
  drawn : J.Drawn sid (.batch old h S z)
  sent : J.Sent ((Task.batch old h S z).lead bad) sid k msg L₀
  all : ∀ j ∈ S, ¬ bad j → s.started j (.sign ⟨h, S, msg, .attempt sid k⟩)
variable {sid old : ℕ} {h : Holding τ} {S : Finset ℕ} {z : kit.Pub} {k : Slot} {msg : Bytes} {L₀ L : List In}
/-- What was asked so far is a view on the same path. -/
theorem Going.path (F : J.Inv g bad Q s) (G : Going g bad s J sid old h S z k msg L₀) :
    (J.p.tries sid k = .fresh ∧ ∀ l, J.n.round (sid, k, l) = none) ∨ ∃ La, La ≠ [] ∧ (∀ L, L <:+ L₀ → L <:+ La ∨ La <:+ L) ∧
      J.p.tries sid k = stageAt (challenge g bad J.b ⟨sid, .batch old h S z, none, []⟩ k msg) msg La ∧
      (∀ L', L' <:+ La → L' ≠ [] → J.n.round (sid, k, L'.length) =
        some (truth g bad J.u J.b J.B ⟨sid, .batch old h S z, some (k, msg), L'⟩)) ∧
      ∀ l, La.length < l → J.n.round (sid, k, l) = none := by
  refine (F.tried sid k).imp_right ?_
  rintro ⟨t, msg', La, L₁, d, ne, suf, sent, a⟩
  obtain rfl := G.drawn.1.unique d.1
  obtain ⟨rfl, c⟩ := F.board.path _ _ _ _ _ _ _ G.sent sent
  refine ⟨La, ne, fun L hL => ?_, a⟩
  rcases c with c | c
  · exact List.suffix_or_suffix_of_suffix (hL.trans c) suf
  · exact List.suffix_or_suffix_of_suffix hL (suf.trans c)
theorem Going.noted (F : J.Inv g bad Q s) (G : Going g bad s J sid old h S z k msg L₀) (hL : L <:+ L₀) (ne : L ≠ []) {x}
    (e : J.n.round (sid, k, L.length) = some x) : x = truth g bad J.u J.b J.B ⟨sid, .batch old h S z, some (k, msg), L⟩ := by
  rcases G.path F with p | ⟨La, -, c, -, a, b⟩
  · exact nomatch (p.2 _).symm.trans e
  · have : L <:+ La := (c L hL).elim id fun q => by
      by_cases l : La.length < L.length
      · exact nomatch (b _ l).symm.trans e
      · exact (q.eq_of_length_le (not_lt.1 l)) ▸ List.suffix_refl _
    exact Option.some.inj (e.symm.trans (a L this ne))
/-- An attempt that is fresh at the core fits under the cap. -/
theorem Going.room (F : J.Inv g bad Q s) (G : Going g bad s J sid old h S z k msg L₀) (fr : J.p.tries sid k = .fresh) :
    J.p.signed.length < Q.attempts := by
  obtain ⟨O, a, b⟩ := F.started.opened
  have m := mem_filter.1 (Task.Fit.honest (F.started.fit _ _ G.drawn.1))
  have sub : ((insert (sid, k) O : Finset _) : Set _) ⊆ s.tried := fun x hx => by
    rcases mem_insert.1 hx with rfl | hx
    exacts [⟨h, S, msg, _, G.all _ m.1 m.2⟩, (b x hx).2]
  have := (Set.encard_le_encard sub).trans F.started.cap
  rw [Set.encard_coe_eq_coe_finsetCard, card_insert_of_notMem fun q => (b _ q).1 fr, a, Nat.cast_le] at this
  exact this
/-- The next round: the core stands at the stage of the view before, and the facts last. -/
theorem Going.next (F : J.Inv g bad Q s) (G : Going g bad s J sid old h S z k msg L₀) {y : In} (hL : y :: L <:+ L₀)
    (before : L ≠ [] → (J.n.round (sid, k, L.length)).isSome) (e : J.n.round (sid, k, L.length + 1) = none) :
    let c := challenge g bad J.b ⟨sid, .batch old h S z, none, []⟩ k msg
    J.p.tries sid k = (if L = [] then .fresh else stageAt c msg L) ∧ ∀ signed, (signed = J.p.signed ∨ signed = msg :: J.p.signed ∧ L = []) →
      After g bad Q s J ⟨J.b, { J.n with round := update J.n.round (sid, k, L.length + 1) (some (truth g bad J.u J.b J.B
        ⟨sid, .batch old h S z, some (k, msg), y :: L⟩)) }, J.B, { J.p.setTry sid k (stageAt c msg (y :: L)) with signed := signed }, J.u⟩ := by
  intro c
  have old' : J.p.tries sid k = (if L = [] then .fresh else stageAt c msg L) ∧ (∀ L', L' <:+ L → L' ≠ [] → J.n.round (sid, k, L'.length) =
      some (truth g bad J.u J.b J.B ⟨sid, .batch old h S z, some (k, msg), L'⟩)) ∧ ∀ l, L.length < l → J.n.round (sid, k, l) = none := by
    rcases G.path F with p | ⟨La, ne, cmp, st, a, b⟩
    · have : L = [] := by_contra fun n => by have := before n; rw [p.2] at this; cases this
      subst this
      exact ⟨p.1, fun L' q n => absurd (List.suffix_nil.1 q) n, fun l _ => p.2 l⟩
    · have q : La <:+ L := by
        rcases cmp _ hL with q | q
        · exact nomatch e.symm.trans (a _ q (List.cons_ne_nil _ _))
        · rcases List.suffix_cons_iff.1 q with q | q
          · subst q; exact nomatch e.symm.trans (a _ (List.suffix_refl _) (List.cons_ne_nil _ _))
          · exact q
      have n : L ≠ [] := fun n => ne (List.suffix_nil.1 (n ▸ q))
      obtain rfl : La = L := q.eq_of_length_le (not_lt.1 fun l => by have := before n; rw [b _ l] at this; cases this)
      exact ⟨st.trans (if_neg n).symm, a, b⟩
  refine ⟨old'.1, fun signed sg => F.rounded (by unfold stageAt; split <;> nofun)
    (sg.imp_right fun q => ⟨msg, old, h, S, z, q.1, old'.1.trans (if_pos q.2), G.drawn, G.all⟩)
    (.inr ⟨_, msg, y :: L, L₀, G.drawn, List.cons_ne_nil _ _, hL, G.sent, ?_, fun L' q n => ?_, fun l q => ?_⟩)⟩
  · simp only [Public.setTry, update_self]; rfl
  · show update _ _ _ _ = _
    rcases List.suffix_cons_iff.1 q with rfl | q
    · exact update_self ..
    · rw [update_of_ne fun e => by have := q.length_le; have := congrArg (·.2.2) e; simp only at this; omega]
      exact old'.2.1 L' q n
  · show update _ _ _ _ = _
    rw [List.length_cons] at q
    rw [update_of_ne fun e => by have := congrArg (·.2.2) e; simp only at this; omega]
    exact old'.2.2 l (by omega)
end Block.Middle.OnCore
