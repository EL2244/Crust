import Stateless.Steps.Proof.Realizes.Lock.DealerHalves
import Stateless.Steps.Proof.Realizes.Lock.Each
/-! # Two runs in step: the parts of the dealer's replies

The dealer's tags and MAC for one evaluator, and its verdict on the proof of one evaluator. -/
noncomputable section
namespace Stateless.Steps.Ops.Dealer
open Classical Finset Function Common
open Nunatak.Engine (B64 FinalPair encodeTag)
open Stateless.Sessions (Pieces Book label itemTags maskAt)

variable {P : Setup} {X : Fix P} {s : Sess} {x : Place} {mu : Bytes} {a : St P} {b : St P × Book} {α β : Type}

/-! ## Rules -/
section Rules
variable {κ : Option Key} {N : Set (Mac P)} {Q : α → β → St P → St P → Prop}
theorem calm {p : Code P Unit α} {p' : Code P Shown β} (h : X.Sync Calm a b p p' Q) :
    X.Sync (Moves κ N) a b p p' fun v v' a' b' => Q v v' a' b' ∧ Calm a a' ∧ Calm b.1 b' :=
  h.mono (fun _ _ => Calm.moves) fun _ _ _ _ w q => ⟨q, w.one, w.two⟩
theorem free_calm {σ σ' : St P} {i : Party} {y : Place} {V : B64} (f : Fix.Free σ i y V) (c : Calm σ σ') : Fix.Free σ' i y V := by
  have p := c.prov y V
  simp only [reduceCtorEq, exists_false, or_false] at p
  refine ⟨fun l => c.chan_eq ▸ f.chan l, ⟨p.1.trans f.prov.1, p.2.trans f.prov.2⟩, fun VP h => ?_, fun e => c.etas_eq ▸ f.etas e⟩
  have q := c.prf VP
  simp only [reduceCtorEq, false_and, exists_false, or_false] at q
  rw [q.1, q.2] at h
  obtain ⟨y', V', v, ne⟩ := f.prf VP h
  exact ⟨y', V', v.mono c.later.T, ne⟩
end Rules

/-! ## Tags and MACs -/
/-- The real tags for `J` are those of the simulator. -/
theorem tags_same (hX : X.Ok) (l : Dig) (W : Party) (i : Sessions.Item) : X.one.tagsOf l X.J W i = X.two.tagsOf l X.J W i := by
  funext p
  have e : X.xi l W (maskAt i p) p = X.xi l W i p := by
    rcases p with p | p
    · simp only [Fix.xi, Sessions.itemPart, Sessions.polys, maskAt, Sum.isLeft, if_true]
    · rfl
  simp only [Fix.one, Fix.two, Fix.real, if_true, itemTags, hX.masks, Fix.gave, e, add_sub_cancel]
  rcases p with p | p <;> rfl
section Game
variable {Memo τ : Type} (X) (G : Game P Memo τ) (σ : St P) (s mu) (w : Run P Memo)
/-- The dealer's tags for the evaluator in place `x`. -/
def tagsFor (x : Place) (k : Fin 64) : Sessions.Poly → Sessions.Tag := if s.kind = .attempts ∧ (k : ℕ) < s.list.length then
  G.tagsOf (label mu) (s.party x) (s.party (across x)) (s.item k) else 0
/-- The MAC on the masks of the evaluator in place `x`. -/
def Macs (V : B64) (x : Place) (mac : P.F.E) : Prop :=
  if s.party x = X.J then σ.log.etas V = some (topsOf s (halfD G.F X.A s (label mu) w x))
  else mac = P.mac (X.held (.etaKey (s.party x) V)) (topsOf s (halfD G.F X.A s (label mu) w x))
/-- The verdict on the proof of the evaluator in place `x`, whose message is `m`. -/
def Judged (x : Place) (m : Body P) (h : B64) (p : FinalPair P.F) : Prop :=
  σ.T (.pub (.verdict m.2.2.2.1 m.2.2.1)) = some h ∧ (s.party x = X.J →
    X.Firsted σ.T (.seed (s.party (across x))) m.2.2.2.1 m.2.2.1 (openerSide₁ s (halfD G.F X.A s (label mu) w x)) p)
variable {X G σ s mu w} {σ' : St P}
theorem Macs.mono {V : B64} {mac : P.F.E} (l : Later σ σ') (h : Macs X s mu G σ w V x mac) : Macs X s mu G σ' w V x mac := by
  unfold Macs at h ⊢
  split_ifs at h ⊢
  exacts [l.etas _ _ h, h]
theorem Judged.mono {m : Body P} {h : B64} {p : FinalPair P.F} (l : Later σ σ') (j : Judged X s mu G σ w x m h p) :
    Judged X s mu G σ' w x m h p := ⟨l.T _ _ j.1, fun e => (j.2 e).mono l.T⟩
end Game

variable {w : Run P Unit} {w' : Run P Shown}
/-- The dealer's part for one evaluator in reply `E + 1`. -/
theorem part_sync (h₁ : X.OpSpecs) (t : X.Twins a b.1) (i : Party) (V : B64) (ms ms' : Levels P) (c c' : Coins P)
    (e : s.party x = X.J → a.log.etas V = none ∧
      topsOf s (halfD X.one.F X.A s (label mu) w x) = topsOf s (halfD X.two.F X.A s (label mu) w' x)) :
    X.Sync (Moves (some (i, 0, V)) ∅) a b (dealerPart X.one.F X.A s (label mu) V w ms c x)
      (dealerPart X.two.F X.A s (label mu) V w' ms' c' x) fun o o' a' b' => ∃ mac mac',
        o = some (.sealed (0, ms, c, 0, 0, mac, fun k p => encodeTag (tagsFor s mu X.one x k p))) ∧
        o' = some (.sealed (0, ms', c', 0, 0, mac', fun k p => encodeTag (tagsFor s mu X.two x k p))) ∧
        Macs X s mu X.one a' w V x mac ∧ Macs X s mu X.two b' w' V x mac' ∧ (s.party x = X.J → mac = mac') ∧
        (s.party x ≠ X.J → a'.log.etas = a.log.etas) ∧ a'.kept.chan = a.kept.chan ∧ b'.kept.chan = b.1.kept.chan := by
  have mac : X.Sync (Moves (some (i, 0, V)) ∅) a b (core (.etaMac (s.party x) V (topsOf s (halfD X.one.F X.A s (label mu) w x))))
      (core (.etaMac (s.party x) V (topsOf s (halfD X.two.F X.A s (label mu) w' x)))) fun mac mac' a' b' =>
        Macs X s mu X.one a' w V x mac ∧ Macs X s mu X.two b' w' V x mac' ∧ (s.party x = X.J → mac = mac') ∧
        (s.party x ≠ X.J → a'.log.etas = a.log.etas) ∧ a'.kept.chan = a.kept.chan ∧ b'.kept.chan = b.1.kept.chan := by
    unfold Macs
    by_cases hJ : s.party x = X.J
    · simp only [if_pos hJ]
      rw [← (e hJ).2, hJ]
      exact ((h₁ a b t).1.etaHidden i V _ (e hJ).1).imp fun _ _ _ _ k q =>
        ⟨q.2.1, k.twins.log ▸ q.2.1, fun _ => q.1, fun ne => absurd rfl ne, q.2.2⟩
    · simp only [if_neg hJ]
      exact (calm ((h₁ a b t).1.etaHeld _ V _ _ hJ)).imp fun _ _ _ _ _ q =>
        ⟨q.1.1, q.1.2, fun k => absurd k hJ, fun _ => q.2.1.etas_eq, q.2.1.chan_eq, q.2.2.chan_eq⟩
  unfold dealerPart
  refine mac.bind fun mac mac' a₁ b₁ k q => (calm (Fix.Sync.each'
    (Q := fun j v v' => v = tagsFor s mu X.one x j ∧ v' = tagsFor s mu X.two x j) (fun j a b t => ?_) k.twins)).bind
    fun _ _ a₂ b₂ k' ⟨e, c₁, c₂⟩ => .pure k'.twins ⟨mac, mac', by simp only [(e _).1], by simp only [(e _).2], q.1.mono c₁.later, q.2.1.mono c₂.later, q.2.2.1, fun ne => c₁.etas_eq.trans (q.2.2.2.1 ne), c₁.chan_eq.trans q.2.2.2.2.1,
      c₂.chan_eq.trans q.2.2.2.2.2⟩
  unfold tagsFor
  split_ifs
  exacts [(h₁ a b t).1.tags _ _ _ _, .pure t ⟨rfl, rfl⟩]

/-! ## Verdicts -/
variable {D : Recs P} {z : Notes} {slots : ℕ → Slots} {d : Delivery P} {old old' : Msgs P} {inbox inbox' : Place → Option (Payload P)}
  {a₁ : St P} {b₁ : St P × Book}
/-- The first verifier's step on the message of an honest evaluator. -/
theorem first_honest (hX : X.Ok) (h₂ : X.ProofSpecs) (R : X.Ready D z a b s mu 0 (s.C.E + 2) slots d old old' w w' inbox inbox')
    (hx : x ≠ 0) (W : X.Went Calm a b a₁ b₁) {ρ : Rec P} (e : D (s.party x, w.views (s.C.E + 1)) = some ρ) (es : ρ.s = s)
    (em : ρ.mu = mu) (ey : ρ.y = x) (en : ρ.n = s.C.E + 1) :
    let m := ρ.one.msg (s.C.E + 1) x 0; let m' := ρ.two.msg (s.C.E + 1) x 0
    m.2.2.1 = m'.2.2.1 ∧ m.2.2.2.1 = m'.2.2.2.1 ∧ X.SyncO Calm a₁ b₁
      (firstOf (.seed (s.party (across x))) m.2.2.2.1 m.2.2.1 (openerSide₁ s (halfD X.one.F X.A s (label mu) w x)))
      (firstOf (.seed (s.party (across x))) m.2.2.2.1 m.2.2.1 (openerSide₁ s (halfD X.two.F X.A s (label mu) w' x)))
      fun p p' _ _ => p = p' := by
  have k := R.inv.recs _ _ e
  have v := R.started.valid
  have ev : ρ.one.z.views ρ.n = w.views (s.C.E + 1) := k.view
  obtain ⟨hA, hB, oA, oB, rel⟩ := And.intro k.baseA (And.intro k.baseB (And.intro k.ownA (And.intro k.ownB k.rel)))
  rw [es, ey, en] at rel
  rw [es, em, ey, en] at hA hB oA oB
  rw [en] at ev
  have al := rel.gave _ le_rfl 0 (Sess.due_one.2 hx)
  refine ⟨al.coins, al.hash, ?_⟩
  by_cases ho : s.party (across x) = X.J
  · obtain ⟨sh, VP, ms, c, -, pr, -, e₁⟩ := oA.proveE hx rfl
    obtain ⟨sh', VP', ms', c', -, pr', -, e₂⟩ := oB.proveE hx rfl
    have eh := al.hash
    rw [e₁, e₂] at eh
    obtain rfl : VP = VP' := eh
    have nh : ¬ (KeyName.seed (s.party (across x))).HeldBy X.J := not_not.2 ho
    obtain ⟨p, kp⟩ := pr.2.2 fun h => nh h.1
    obtain ⟨p', kp'⟩ := pr'.2.2 fun h => nh h.1
    rw [e₁, ← openerSide₁_congr v fun k i => (before R).1.half R.drewA R.inv.twins.liveA.inj hx hA oA ev, ← openerSide₁_congr v
      fun k i => (before R).2.half R.drewB R.inv.twins.liveB.inj hx hB oB (by rw [← rel.views, ev, R.views])]
    exact (h₂ a₁ b₁ W.twins).firstKept VP _ _ nh (by rfl) (W.one.later.prf _ _ kp) (W.two.later.prf _ _ kp')
  · rw [← openerSide₁_congr v (same R hX (Nat.le_succ _) hx ho)]
    exact ((h₂ a₁ b₁ W.twins).firstHeld (.seed _) _ _ _ ho).imp fun _ _ _ _ _ q => q.1
theorem bodyFrom_sealed {Memo : Type} {m : Body P} (e : inbox x = some (.sealed m)) :
    bodyFrom (Q := Op P Memo) (R := Op.Reply P) inbox x = pure m := by
  unfold bodyFrom; rw [e]
theorem bodyFrom_clear {Memo : Type} {m : Payload P} (e : inbox x = some m) (ne : ∀ c, m ≠ .sealed c) :
    bodyFrom (Q := Op P Memo) (R := Op.Reply P) inbox x = failure := by
  unfold bodyFrom; rw [e]
  cases m
  exacts [absurd rfl (ne _), rfl, rfl, rfl]
/-- The dealer's verdict on one evaluator's proof in reply `E + 2`. -/
theorem verdict_sync (hX : X.Ok) (h₁ : X.OpSpecs) (h₂ : X.ProofSpecs)
    (R : X.Ready D z a b s mu 0 (s.C.E + 2) slots d old old' w w' inbox inbox') (hx : x ≠ 0) (W : X.Went Calm a b a₁ b₁) :
    X.SyncO Calm a₁ b₁ (dealerVerdict X.one.F X.A s (label mu) inbox w x) (dealerVerdict X.two.F X.A s (label mu) inbox' w' x)
      fun o o' a' b' => ∃ m m' h p, inbox x = some (.sealed m) ∧ inbox' x = some (.sealed m') ∧
        o = some (.sealed (0, 0, 0, h, p, 0, 0)) ∧ o' = o ∧ Judged X s mu X.one a' w x m h p ∧ Judged X s mu X.two b' w' x m' h p := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, H⟩ := R.prev _ rfl
  obtain ⟨⟨m, t⟩, e⟩ := Option.isSome_iff_exists.1 ((H.due x).2.2 (Sess.due_one.2 hx))
  unfold dealerVerdict
  by_cases hm : ∀ c, m ≠ .sealed c
  · obtain ⟨e₁, e₂, -⟩ := H.clear x m t e hm
    rw [bodyFrom_clear e₁ hm, bodyFrom_clear e₂ hm]
    exact (Fix.SyncO.fail (Q := fun _ _ _ _ => False) W.twins).bind fun _ _ _ _ _ q => q.elim
  obtain ⟨c, hc⟩ := not_forall.1 hm
  obtain rfl := not_not.1 hc
  obtain ⟨m, m', e₁, e₂, ec, eh, k⟩ : ∃ m m', inbox x = some (.sealed m) ∧ inbox' x = some (.sealed m') ∧ m.2.2.1 = m'.2.2.1 ∧
      m.2.2.2.1 = m'.2.2.2.1 ∧ X.SyncO Calm a₁ b₁
        (firstOf (.seed (s.party (across x))) m.2.2.2.1 m.2.2.1 (openerSide₁ s (halfD X.one.F X.A s (label mu) w x)))
        (firstOf (.seed (s.party (across x))) m.2.2.2.1 m.2.2.1 (openerSide₁ s (halfD X.two.F X.A s (label mu) w' x)))
        fun p p' a' _ => p = p' ∧ (s.party x = X.J → ∀ T, T = openerSide₁ s (halfD X.one.F X.A s (label mu) w x) ∨
          T = openerSide₁ s (halfD X.two.F X.A s (label mu) w' x) →
          X.Firsted a'.T (.seed (s.party (across x))) m.2.2.2.1 m.2.2.1 T p) := by
    have hs := H.sealed x c t e
    by_cases hJ : s.party x = X.J
    · rw [if_pos hJ] at hs
      have ho : s.party (across x) ≠ X.J := hJ ▸ ne_across R.started.valid x
      refine ⟨_, _, hs.1, hs.2.trans hs.1, rfl, rfl, ?_⟩
      rw [← openerSide₁_congr R.started.valid (same R hX (Nat.le_succ _) hx ho)]
      exact ((h₂ a₁ b₁ W.twins).firstHeld (.seed _) _ _ _ ho).imp fun _ _ _ _ _ q =>
        ⟨q.1, fun _ T k => by rw [or_self] at k; exact k ▸ q.2⟩
    · rw [if_neg hJ] at hs
      obtain ⟨ρ, e, es, em, ey, en, e₁, e₂⟩ := hs
      obtain ⟨ec, eh, k⟩ := first_honest hX h₂ R hx W e es em ey en
      exact ⟨_, _, e₁, e₂, ec, eh, k.imp fun _ _ _ _ _ q => ⟨q, fun h => absurd h hJ⟩⟩
  rw [bodyFrom_sealed e₁, bodyFrom_sealed e₂, pure_bind, pure_bind, ← ec, ← eh]
  refine k.bind fun p p' a₂ b₂ W₂ q => (Fix.SyncO.lift ((h₁ a₂ b₂ W₂.twins).1.ro _)).bind fun h h' a₃ b₃ W₃ q' => .pure W₃.twins
    ⟨m, m', h, p, e₁, e₂, rfl, by rw [q.1, q'.1], ⟨q'.2, fun hJ => ?_⟩, ?_⟩
  · exact (q.2 hJ _ (.inl rfl)).mono W₃.one.later.T
  · unfold Judged
    rw [← ec, ← eh, ← W₃.twins.T]
    exact ⟨q'.2, fun hJ => (q.2 hJ _ (.inr rfl)).mono W₃.one.later.T⟩
end Stateless.Steps.Ops.Dealer
