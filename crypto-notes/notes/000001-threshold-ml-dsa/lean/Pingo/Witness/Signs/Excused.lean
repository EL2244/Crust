import Pingo.Witness.Signs.Moves
import Pingo.Game.Honest.Rounds
import Pingo.Refused.Main
import Pingo.Game.Contents.Stronger

/-! # Pingo: the coordinator does not forge against the signers of the protocol

On each run of the game with the engine, the output of the coordinator is a fixed value that the verifier refuses, or all signers have bound a block to one
content that holds the message. So its chance of a win is zero in all three notions (`Excused`). -/
noncomputable section
namespace Pingo.Witness.Signs
open Classical Finset Function Common Common.Threshold Pingo.Honest Game.Engine
open Pingo.Engine.Setting

/-- **The same output is no win against the protocol**, with all parties honest. Here the applications get the commands to approve. -/
def Excused : Prop := ∀ (Γ : Family) (κ : Arith Γ) (J : Job Γ), J.Fit ∅ →
  Refused.strictWhole κ ∅ (signer κ J) = 0 ∧ Contents.wholeForgery Γ κ ∅ (signer κ J) = 0 ∧ κ.forgery ∅ (signer κ J) = 0

namespace Excuse
variable {Γ : Family} {κ : Arith Γ} {g : (z : κ.Ora) → κ.Ans z} {α β ι : Type}

/-! ## One signer -/
/-- The oracles answer by `g`, the engine gives `out`, and the vault answers anything. -/
def loose (g : (z : κ.Ora) → κ.Ans z) (out : Option (Coins × Dig)) : Honest.Rel (Ora Γ ⊕ Act Γ) (Two Ora.Ans Act.Ans) Unit
  | .inl z, _, r, _ => r = g (.inl z)
  | .inr (.result _), _, r, _ => r = out
  | _, _, _, _ => True
variable {out : Option (Coins × Dig)} {i : Party Γ} {z : Tapes Γ × κ.Pages} {s q : Signer κ} {L : Layout Γ} {j : Place Γ} {n : ℕ}
theorem gives_loose (y : Ora Γ) : Gives (loose g out) (call (R := Two Ora.Ans Act.Ans) (.inl y)) () (g (.inl y)) :=
  fun _ _ => can_call.trans (by simp [loose])
theorem loose_dig (p : Point Γ) : Gives (loose g out) (dig p) () (g (.inl (.other (.digest p)))) := gives_loose _
/-- A message to a pool is a step of its stage. -/
theorem old_stage {u y o} (e : s.state.desk.pool n = some ⟨L, j, u⟩) (h : Returns g i z (s.old i n (.inr y) out) (o, q)) :
    ∃ u', Can (loose g out) (u.step s.state.pub.key s.state.desk.approved L j y) () (o.1, u') () ∧ q.state.pub = s.state.pub ∧
      q.state.desk = s.state.desk.after n L j u' ∧ q.view = s.view := by
  obtain ⟨a, h, e₁⟩ := can_map.1 (mem_lawWith.1 h)
  simp only [State.step, Desk.step, e, Option.elim] at h
  obtain ⟨⟨⟨o', u'⟩, v⟩, h', rfl⟩ := can_map.1 (can_via.1 h)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e₁
  obtain ⟨_, k, -⟩ := (can_serve.1 h').follow (H' := loose g out) (S := fun _ _ => True) (u := ()) (fun x _ r _ _ _ k => ⟨(), by
    rcases x with x | x
    · obtain ⟨_, k, e⟩ := can_map.1 k
      have := can_call.1 (can_call.1 (show Can _ (call (R := Two Ora.Ans Ask.Ans) (.inl x)) _ _ _ from k))
      exact (Prod.mk.inj e).1.trans (Prod.mk.inj ((PMF.mem_support_pure_iff ..).1 this)).1
    · cases x <;> try trivial
      obtain ⟨_, k, e⟩ := can_map.1 k
      exact (Prod.mk.inj e).1.trans (can_pure.1 (can_call.1 k)).1, trivial⟩) trivial
  exact ⟨u', k, rfl, rfl, rfl⟩
/-- The store is that of the set-up, and the pool has the stage `u`. -/
def At (p : Public Γ.X) (L : Layout Γ) (j : Place Γ) (s : Signer κ) (u : Stage Γ) : Prop :=
  s.state.pub = p ∧ s.state.desk.pool 0 = some ⟨L, j, u⟩
variable {p : Public Γ.X}
theorem At.old {u y o} (e : At p L j s u) (h : Returns g i z (s.old i 0 (.inr y) out) (o, q)) :
    ∃ u', Can (loose g out) (u.step p.key s.state.desk.approved L j y) () (o.1, u') () ∧ At p L j q u' ∧
      q.state.desk.approved = s.state.desk.approved ∧ q.view = s.view := by
  obtain ⟨u', k, a, b, c⟩ := old_stage e.2 h
  exact ⟨u', e.1 ▸ k, ⟨a.trans e.1, by simp only [b, Desk.after, update_self]⟩, by rw [b]; rfl, c⟩
/-- The pool has ended, or its engine runs on the view `v`. -/
def On (p : Public Γ.X) (L : Layout Γ) (j : Place Γ) (v : κ.own.View) (s : Signer κ) : Prop :=
  At p L j s .ended ∨ At p L j s (.started v.pid) ∧ s.view 0 = v
theorem On.stop {v o} (e : On p L j v s) (h : Returns g i z (s.old i 0 (.inr .roots) none) (o, q)) : o.1 = none ∧ At p L j q .ended := by
  rcases e with e | ⟨e, -⟩ <;> obtain ⟨u, k, a, -⟩ := e.old h
  · obtain ⟨b, rfl⟩ := Prod.mk.inj (can_pure.1 k).1
    exact ⟨b, a⟩
  · obtain ⟨_, _, k₁, k₂⟩ := can_bind.1 k
    cases can_call.1 k₁
    obtain ⟨b, rfl⟩ := Prod.mk.inj (can_pure.1 k₂).1
    exact ⟨b, a⟩
theorem On.reply {v e o} (a : On p (L) j v s) (h : Returns g (L.S j) z (s.step (L.S j) 0 (.inr (.reply e))) (o, q)) :
    let y : Dig × κ.bare.Coins := g (.inr (v.len + 1, v.now, e)); On p L j (v.snoc e y.2 y.1) q := by
  intro y
  rw [Signer.step] at h
  rcases a with a | ⟨a, b⟩
  · rw [show s.running 0 = none by simp only [Signer.running, a.2]] at h
    exact .inl (On.stop (v := v) (.inl a) h).2
  have stop {o q} (h : Returns g (L.S j) z (s.old (L.S j) 0 (.inr .roots) none) (o, q)) : On p L j (v.snoc e y.2 y.1) q :=
    .inl (On.stop (.inr ⟨a, b⟩) h).2
  rw [show s.running 0 = some (L, j, v.pid) by simp only [Signer.running, a.2], Option.elim_some] at h
  dsimp only at h
  split_ifs at h
  swap; · exact stop h
  rw [advance_eq, b] at h
  split_ifs at h with k
  swap; · exact stop h
  obtain ⟨_, m, h'⟩ := (PMF.mem_support_bind_iff ..).1 h
  cases (PMF.mem_support_pure_iff ..).1 m
  replace h : Returns g (L.S j) z ((next (G := κ.own) (κ.lay L) v e y).elim (s.old (L.S j) 0 (.inr .roots) none) (s.sends 0 none L j)) (o, q) := h'
  rw [next] at h
  split_ifs at h
  · exact stop h
  rw [Option.elim_some, Returns, at_sends, PMF.mem_support_pure_iff] at h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Prod.mk.inj h).1
  exact .inr ⟨a, by simp only [update_self]; exact congrArg (v.snoc · y.2 y.1) k⟩
theorem On.verdict {v y o} (a : On p L j v s) (h : Returns g i z (s.step i 0 (.inr (.verdict y))) (o, q)) :
    o.1 = none ∨ ∃ blk m, At p L j q (.rooted ⟨v.pid, v.now, curry (shownCoins v.seen), blk⟩ m) := by
  rw [Signer.step] at h
  rcases a with a | ⟨a, b⟩
  · rw [show s.running 0 = none by simp only [Signer.running, a.2]] at h
    exact .inl (On.stop (v := v) (.inl a) h).1
  rw [show s.running 0 = some (L, j, v.pid) by simp only [Signer.running, a.2], Option.elim_some] at h
  obtain ⟨_, -, h⟩ := mem_lawWith_seq.1 h
  split_ifs at h
  swap; · exact .inl (On.stop (.inr ⟨a, b⟩) h).1
  obtain ⟨u, k, c, -⟩ := a.old h
  obtain ⟨_, _, k₁, k₂⟩ := can_bind.1 k
  cases can_call.1 k₁
  obtain ⟨_, _, -, k₃⟩ := can_bind.1 k₂
  obtain ⟨_, _, -, k₄⟩ := can_bind.1 k₃
  have := (can_pure.1 k₄).1
  split_ifs at this <;> obtain ⟨d, rfl⟩ := Prod.mk.inj this
  exacts [.inr ⟨_, _, b ▸ c⟩, .inl d]
theorem At.toss {x own m o} (a : At p L j s (.rooted x own)) (h : Returns g i z (s.step i 0 (.inr (.old (.toss m)))) (o, q)) :
    o.1 = none ∨ ∃ y, At p L j q (.tossed x m (g (.inl (.other (.digest (.list x.pid m))))) y) := by
  obtain ⟨u, k, c, -⟩ := a.old h
  simp only [Stage.step, In.block, pooling] at k
  split_ifs at k
  · obtain ⟨_, _, -, k⟩ := can_bind.1 ((loose_dig _).seq.1 k)
    obtain ⟨-, rfl⟩ := Prod.mk.inj (can_pure.1 k).1
    exact .inr ⟨_, c⟩
  · exact .inl (Prod.mk.inj (can_pure.1 k).1).1
theorem At.ready {x m lst y d o} (a : At p L j s (.tossed x m lst y)) (h : Returns g i z (s.step i 0 (.inr (.old (.ready d)))) (o, q)) :
    o.1 = none ∨ At p L j q (.ready x m (g (.inl (.other (.digest (.turn lst x.dig x.coins d)))))) := by
  obtain ⟨u, k, c, -⟩ := a.old h
  simp only [Stage.step, In.block, pooling] at k
  split_ifs at k
  · replace k := (loose_dig _).seq.1 k
    obtain ⟨-, rfl⟩ := Prod.mk.inj (can_pure.1 k).1
    exact .inr c
  · exact .inl (Prod.mk.inj (can_pure.1 k).1).1
variable {msg : Bytes × Bytes} {x : Honest.Ready Γ}
/-- The pool is ready on the public values `x`. -/
def Set (p : Public Γ.X) (L : Layout Γ) (j : Place Γ) (x : Honest.Ready Γ) (s : Signer κ) : Prop :=
  ∃ X : Pingo.Pool Γ, X.pid = x.pid ∧ At p L j s (.ready X x.m x.tr)
/-- The message is approved as well. -/
def Armed (p : Public Γ.X) (L : Layout Γ) (msg : Bytes × Bytes) (j : Place Γ) (x : Honest.Ready Γ) (s : Signer κ) : Prop :=
  Set p L j x s ∧ s.state.desk.approved 1 = some (univ.map L.S.toEmbedding, msg)
theorem Set.sign (len : msg.1.length < 256) {o} (a : Set p L j x s)
    (h : Returns g i z (s.step i 1 (.inl (.sign ⟨holding p, univ.map L.S.toEmbedding, msg, none⟩))) (o, q)) : Armed p L msg j x q := by
  obtain ⟨X, a, b, c⟩ := a
  simp only [Returns, Signer.step, Signer.old, State.step, Desk.step, b, len, and_self, if_true] at h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Prod.mk.inj ((PMF.mem_support_pure_iff ..).1 h)).1
  exact ⟨⟨X, a, rfl, c⟩, by simp only [update_self]⟩
theorem old_block {y : In Γ} {b} (e : y.block = some b) : s.step i n (.inr (.old y)) = s.old i n (.inr y) none := by
  cases y <;> first | rfl | cases e
theorem Armed.block {y : In Γ} {b o} (e : y.block = some b) (a : Armed p L msg j x s)
    (h : Returns g i z (s.step i 0 (.inr (.old y))) (o, q)) : Armed p L msg j x q := by
  obtain ⟨⟨X, a, b⟩, c⟩ := a
  obtain ⟨u, k, d, f, -⟩ := b.old (old_block e ▸ h)
  simp only [Stage.step, e] at k
  split_ifs at k
  · obtain ⟨_, -, k⟩ := can_map.1 k
    obtain ⟨-, rfl⟩ := Prod.mk.inj k
    exact ⟨⟨_, by exact a, d⟩, f ▸ c⟩
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (can_pure.1 k).1
    exact ⟨⟨_, a, d⟩, f ▸ c⟩
/-- A Reveal that is answered binds the block. -/
theorem Armed.reveal {b cm σ o} {sum : Cells} (lt : b < L.blocks) (a : Armed p L msg j x s)
    (hσ : σ = .inl sum ∨ σ = .inr (g (.inl (.other (.digest (.sum x.pid b sum))))))
    (h : Returns g i z (s.step i 0 (.inr (.old (.reveal 1 b cm σ)))) (o, q)) : o.1 = none ∨
    q.state.desk.Binds 0 (.reveal 1 b cm σ) ⟨L, x.pid, b, g (.inl (.other (.digest (.content x.tr b
      (muOf (hashOf fun z => g (.inl z)) p.key.pk (format msg)) cm (g (.inl (.other (.digest (.sum x.pid b sum))))))))), msg⟩ := by
  obtain ⟨⟨X, a, c⟩, d⟩ := a
  obtain ⟨u, k, e, f, -⟩ := c.old h
  simp only [Stage.step, In.block, if_pos lt, blocking, d, Option.elim_some, if_true] at k
  obtain ⟨⟨o', blk⟩, k', e'⟩ := can_map.1 k
  obtain ⟨e₁, rfl⟩ := Prod.mk.inj e'
  clear k
  have k := (Gives.via (fun y => gives_loose (.other (.fips y))) (gives_digest (hashOf fun z => g (.inl z)) _ _)).seq.1 k'
  clear k'
  refine or_iff_not_imp_left.2 fun ne => ⟨1, cm, σ, j, _, _, _, rfl, f ▸ d, e.2, a, lt, ?_⟩
  simp only [update_self]
  rw [e₁] at ne
  generalize X.block b = w at k
  rcases hσ with rfl | rfl <;> cases w <;> try exact absurd (Prod.mk.inj (can_pure.1 k).1).1 ne
  · rw [Pingo.reveal] at k
    split_ifs at k
    swap; · exact absurd (Prod.mk.inj (can_pure.1 k).1).1 ne
    obtain ⟨_, _, -, k⟩ := can_bind.1 ((loose_dig _).seq.1 ((loose_dig _).seq.1 k))
    rw [(Prod.mk.inj (can_pure.1 k).1).2, a]; rfl
  · replace k := (loose_dig _).seq.1 (show Can _ (dig _ >>= _) _ _ _ from k)
    obtain ⟨_, _, -, k⟩ := can_bind.1 k
    rw [(Prod.mk.inj (can_pure.1 k).1).2]; rfl

/-! ## The game with its record -/
/-- The state of the game and the record of bindings. -/
abbrev Both (κ : Arith Γ) := Config (whole κ) × _root_.Set (Party Γ × Content Γ)
abbrev note (κ : Arith Γ) := fun x a (c : Config (whole κ)) => Contents.bindings (whole κ) (·.plain) (fun i => (c.state i).state.desk) x a
/-- How the game answers at the table `g`, and how it answers the moves of the printed network. -/
def noted (g : (z : κ.Ora) → κ.Ans z) := hosted g (noting (model (whole κ)).answer (note κ))
def lifted (g : (z : κ.Ora) → κ.Ans z) : Honest.Rel (Move (scheme Γ)) Move.Reply (Both κ) := fun x s r t => Can (noted g) (lift κ x) s r t
variable {w w' : Both κ}
theorem noted_iff {x r} : noted g x w r w' ↔ game (whole κ) g x w.1 r w'.1 ∧ w'.2 = w.2 ∪ note κ x r w'.1 :=
  can_map.trans ⟨fun ⟨_, k, e⟩ => by cases e; exact ⟨k, rfl⟩, fun ⟨k, e⟩ => ⟨_, k, Prod.ext rfl (Prod.ext rfl e)⟩⟩
theorem gives_query (y : κ.Ora) : Gives (noted g) (query κ y) w (g y) := fun _ _ => can_call.trans (noted_iff.trans (by
  rw [game_oracle]
  exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, Prod.ext b (c.trans (Set.union_empty _))⟩, fun ⟨a, b⟩ => b ▸ ⟨⟨a, rfl⟩, (Set.union_empty _).symm⟩⟩))
theorem gives_lifted (y : Ora Γ) : Gives (lifted g) (call (R := Move.Reply) (Move.oracle (S := scheme Γ) y)) w (g (.inl y)) :=
  fun _ _ => can_call.trans (gives_query _ _ _)
theorem lifted_oracle (y : Other Γ) : Gives (lifted g) (Honest.oracle y) w (g (.inl (.other y))) := gives_lifted _
/-- No party is corrupt, and no command has begun a run from `n` on. -/
def Open (n : ℕ) (w : Both κ) : Prop := (∀ i, ¬ w.1.log.Corrupt i) ∧ ∀ i m t, n ≤ m → ¬ w.1.log.Started i m t
theorem grows {Q : Type} {R : Q → Type} {k : (x : Q) → Wire κ (R x)} {p : Prog Q R α} {a}
    (c : Can (fun x s r t => Can (noted g) (k x) s r t) p w a w') : w.2 ⊆ w'.2 :=
  c.keeps (I := fun t => w.2 ⊆ t.2) (fun _ _ _ _ e k => k.keeps (I := fun t => w.2 ⊆ t.2)
    (fun _ _ _ _ e k => e.trans ((noted_iff.1 k).2 ▸ Set.subset_union_left)) e) le_rfl
variable {J : Job Γ}
/-- A round of steps at distinct signers, in a run that no command has begun or on messages. -/
theorem all_steps {Q : Type} {R : Q → Type} {H : Honest.Rel Q R (Both κ)} [Fintype ι] {who : ι → Place Γ} (inj : Injective who) {n m : ℕ}
    {x : ι → Command (types Γ) ⊕ Inbound κ} {f : ι → Prog Q R α} {φ : Option (Says κ × List (Note (types Γ))) → α}
    (h : ∀ a s r t, Can H (f a) s r t → ∃ r', noted g (.step (J.L.S (who a)) n (x a)) s r' t ∧ r = φ r') (o : Open m w)
    (new : ∀ a, (x a).isLeft → m ≤ n) {v} (c : Can H (every f) w v w') :
    (∀ k, m ≤ k → (∀ a, (x a).isLeft → n < k) → Open k w') ∧ (∀ j, (∀ a, who a ≠ j) → w'.1.state (J.L.S j) = w.1.state (J.L.S j)) ∧ w.2 ⊆ w'.2 ∧
    ∀ a, ∃ o z, v a = φ (some (o, [])) ∧ Returns g (J.L.S (who a)) z ((w.1.state (J.L.S (who a))).step (J.L.S (who a)) n (x a))
      (o, w'.1.state (J.L.S (who a))) ∧ ∀ y X, x a = .inr y → (w'.1.state (J.L.S (who a))).state.desk.Binds n y.plain X → (J.L.S (who a), X) ∈ w'.2 := by
  obtain ⟨p, l⟩ := c.every (Pre := fun a s => s.1.state (J.L.S (who a)) = w.1.state (J.L.S (who a)) ∧ Lets s.1 (J.L.S (who a)) n (x a))
    (Post := fun a r s => ∃ o z, r = φ (some (o, [])) ∧ Returns g (J.L.S (who a)) z ((w.1.state (J.L.S (who a))).step (J.L.S (who a)) n (x a))
      (o, s.1.state (J.L.S (who a))) ∧ ∀ y X, x a = .inr y → (s.1.state (J.L.S (who a))).state.desk.Binds n y.plain X → (J.L.S (who a), X) ∈ s.2)
    (L := fun s t => (∀ k, (∀ a, (x a).isLeft → n < k) → Open k s → Open k t) ∧
      (∀ j, (∀ a, who a ≠ j) → t.1.state (J.L.S j) = s.1.state (J.L.S j)) ∧ s.2 ⊆ t.2)
    (fun _ => ⟨fun _ _ => id, fun _ _ => rfl, le_rfl⟩)
    (fun _ _ _ a b => ⟨fun k e o => b.1 k e (a.1 k e o), fun j e => (b.2.1 j e).trans (a.2.1 j e), a.2.2.trans b.2.2⟩)
    (fun a s r t e c => by
      obtain ⟨r', k, rfl⟩ := h a s r t c
      obtain ⟨k₁, k₂⟩ := noted_iff.1 k
      obtain ⟨o, q, k', rfl, k₃⟩ := (whole_step e.2).1 k₁
      have ne j (n' : j ≠ who a) : t.1.state (J.L.S j) = s.1.state (J.L.S j) := by
        rw [k₃, Config.next_ne _ _ _ _ _ _ _ (J.L.S.injective.ne n')]
      have sub : s.2 ⊆ t.2 := k₂ ▸ Set.subset_union_left
      refine ⟨⟨o, _, rfl, by rw [← e.1, k₃, Config.next_self]; exact k', fun y X e' b => ?_⟩, ⟨fun k lt p => ⟨fun i c => p.1 i ?_, fun i m t' l c => ?_⟩,
        fun j n' => ne j (n' a).symm, sub⟩, fun a' n' => ⟨fun p => ⟨(ne _ (inj.ne n')).trans p.1, fun c => p.2.1 ?_, fun l t' c => ?_⟩,
          fun _ ⟨o, z, p₁, p₂, p₃⟩ => ⟨o, z, p₁, by rw [ne _ (inj.ne n')]; exact p₂, by rw [ne _ (inj.ne n')]; exact fun y X c d => sub (p₃ y X c d)⟩⟩⟩
      · rw [k₂]; right
        revert b; rw [e']; exact fun b => ⟨rfl, b⟩
      · rwa [k₃, Config.next_corrupt] at c
      · rw [k₃, Config.next_started] at c
        exact c.elim (fun c => absurd (lt a (by rw [c.2.2]; rfl)) (by omega)) (p.2 i m t' l)
      · rwa [k₃, Config.next_corrupt] at c
      · rw [k₃, Config.next_started] at c
        exact c.elim (fun c => n' (inj (J.L.S.injective c.1))) (p.2.2 l t'))
    fun a => ⟨rfl, o.1 _, fun l t => o.2 _ _ t (new a l)⟩
  exact ⟨fun k e lt => l.1 k lt ⟨o.1, fun i m' t l => o.2 i m' t (e.trans l)⟩, l.2.1, l.2.2, p⟩
theorem all_round {x v m} (o : Open m w) (new : ∀ a, (x a).isLeft → m ≤ 0) (c : Can (noted g) (round κ J x) w v w') :
    (m ≤ 1 → Open 1 w') ∧ ∀ j, ∃ z, Returns g (J.L.S j) z ((w.1.state (J.L.S j)).step (J.L.S j) 0 (x j)) (v j, w'.1.state (J.L.S j)) := by
  obtain ⟨a, -, -, d⟩ := all_steps injective_id (φ := (·.elim (none, none) (·.1)))
    (fun _ _ _ _ k => let ⟨r, k, e⟩ := can_map.1 k; ⟨r, can_call.1 k, e⟩) o new c
  exact ⟨fun e => a 1 e fun _ _ => one_pos, fun j => let ⟨_, z, e, k, _⟩ := d j; ⟨z, e ▸ k⟩⟩
theorem lifted_round [Fintype ι] {who : ι → Place Γ} (inj : Injective who) {n m x} {read : Said Γ → Option β} {v} (o : Open m w)
    (new : x.isLeft → m ≤ n) (c : Can (lifted g) (J.round n who x read) w v w') :
    (∀ k, m ≤ k → (x.isLeft → n < k) → Open k w') ∧ (∀ j, (∀ a, who a ≠ j) → w'.1.state (J.L.S j) = w.1.state (J.L.S j)) ∧ w.2 ⊆ w'.2 ∧
    ∀ a, ∃ o z, v a = o.1.bind read ∧ Returns g (J.L.S (who a)) z ((w.1.state (J.L.S (who a))).step (J.L.S (who a)) n (x.map id .old))
      (o, w'.1.state (J.L.S (who a))) ∧ ∀ y X, x = .inr y → (w'.1.state (J.L.S (who a))).state.desk.Binds n y X → (J.L.S (who a), X) ∈ w'.2 := by
  obtain ⟨a, b, c, d⟩ := all_steps inj (x := fun _ => x.map id .old) (φ := fun r => ((r.map fun o => (o.1.1, o.2)).bind (·.1)).bind read)
    (fun _ _ _ _ k => let ⟨_, k, e⟩ := can_map.1 k; let ⟨r, k, e'⟩ := can_map.1 (can_call.1 k); ⟨r, can_call.1 k, e' ▸ e⟩) o
    (fun _ l => new (by simpa using l)) c
  exact ⟨fun k e l => a k e fun _ l' => l (by simpa using l'), b, c, fun a => let ⟨o, z, e, k, n⟩ := d a
    ⟨o, z, e, k, fun y X e => n (.old y) X (e ▸ rfl)⟩⟩
theorem can_needs {H : Honest.Rel (Move (scheme Γ)) Move.Reply (Both κ)} {v : ι → Option β} {z : α} {k : (ι → β) → Net Γ α} {a}
    (c : Can H (needs v z k) w a w') : a = z ∧ w' = w ∨ ∃ u, (∀ i, v i = some (u i)) ∧ Can H (k u) w a w' := by
  unfold needs at c
  split_ifs at c with h
  exacts [.inr ⟨_, fun i => (Option.some_get _).symm, c⟩, .inl (can_pure.1 c)]
theorem said {o : Option (Said Γ)} {read : Said Γ → Option β} {u} (h : o.bind read = some u) : o ≠ none := by rintro rfl; cases h

/-! ## The pool -/
theorem can_rounds {k v o r} (op : Open 1 w) (a : ∀ j, On p J.L j v (w.1.state (J.L.S j))) (c : Can (noted g) (rounds κ J k v o) w r w') :
    Open 1 w' ∧ r.1.pid = v.pid ∧ ∀ j, On p J.L j r.1 (w'.1.state (J.L.S j)) := by
  induction k generalizing v o w with
  | zero => obtain ⟨rfl, rfl⟩ := can_pure.1 c; exact ⟨op, rfl, a⟩
  | succ k ih =>
    obtain ⟨_, w₁, c₁, c₂⟩ := can_bind.1 c
    obtain ⟨b, d⟩ := all_round op (fun _ h => by cases h) c₁
    replace c₂ := (gives_query _).seq.1 c₂
    have := ih (b le_rfl) (fun j => let ⟨_, d⟩ := d j; (a j).reply d) c₂
    exact this
theorem can_engine (size : 0 < J.L.blocks.val * J.L.size ∧ J.L.blocks.val * J.L.size ≤ 2 ^ 16) (op : Open 0 w)
    (pub : ∀ i, (w.1.state i).state.pub = p) {r} (c : Can (noted g) (engine κ J) w r w') : Open 1 w' ∧ ∀ j, r.2 j ≠ none →
      ∃ blk m, At p J.L j (w'.1.state (J.L.S j)) (.rooted ⟨r.1.pid, r.1.now, curry (shownCoins r.1.seen), blk⟩ m) := by
  obtain ⟨a, w₁, c₁, c⟩ := can_bind.1 c
  obtain ⟨o₁, d₁⟩ := all_round op (fun _ _ => le_rfl) c₁
  obtain ⟨o, w₂, c₂, c⟩ := can_bind.1 c
  obtain ⟨o₂, d₂⟩ := all_round (o₁ zero_le_one) (fun _ h => by cases h) c₂
  obtain ⟨v, w₃, c₃, c⟩ := can_bind.1 ((gives_query _).seq.1 c)
  obtain ⟨o₃, -, d₃⟩ := can_rounds (p := p) (o₂ le_rfl) (fun j => by
    obtain ⟨_, d₁⟩ := d₁ j
    obtain ⟨_, d₂⟩ := d₂ j
    obtain ⟨ν, e⟩ := at_name ⟨⟨j, rfl⟩, size⟩ _ d₁
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    rw [Returns, at_coins (by simp only [e₂, e₁, bytesIn, Game.Engine.moved, Desk.after, update_self]) rfl, PMF.mem_support_pure_iff] at d₂
    rw [(Prod.mk.inj (Prod.mk.inj d₂).1).2, e₂]
    exact .inr ⟨⟨pub _, by simp only [Game.Engine.moved, Desk.after, update_self]; rfl⟩, by simp only [update_self]; rfl⟩) c₃
  obtain ⟨y, w₄, c₄, c⟩ := can_bind.1 c
  obtain ⟨o₄, d₄⟩ := all_round o₃ (fun _ h => by cases h) c₄
  obtain ⟨rfl, rfl⟩ := can_pure.1 c
  exact ⟨o₄ le_rfl, fun j ne => let ⟨_, d⟩ := d₄ j; ((d₃ j).verdict d).resolve_left fun e => ne (by simp only [e]; rfl)⟩
theorem can_readying {pid dg d r} (op : Open 1 w) (a : ∀ j, r j ≠ none → ∃ blk m, At p J.L j (w.1.state (J.L.S j)) (.rooted ⟨pid, dg, d, blk⟩ m))
    (c : Can (lifted g) (readying J pid dg d r) w (.ready x) w') : Open 1 w' ∧ ∀ j, Set p J.L j x (w'.1.state (J.L.S j)) := by
  obtain ⟨m, e₀, c⟩ := (can_needs c).resolve_left fun e => nomatch e.1
  obtain ⟨_, w₁, c₁, c⟩ := can_bind.1 c
  obtain ⟨o₁, -, -, d₁⟩ := lifted_round injective_id op (fun h => by cases h) c₁
  obtain ⟨y, e₁, c⟩ := (can_needs c).resolve_left fun e => nomatch e.1
  obtain ⟨_, w₂, c₂, c⟩ := can_bind.1 c
  obtain ⟨o₂, -, -, d₂⟩ := lifted_round injective_id (o₁ 1 le_rfl fun h => by cases h) (fun h => by cases h) c₂
  obtain ⟨_, e₂, c⟩ := (can_needs c).resolve_left fun e => nomatch e.1
  replace c := (lifted_oracle _).seq.1 ((lifted_oracle _).seq.1 c)
  obtain ⟨e, rfl⟩ := can_pure.1 c
  cases e
  refine ⟨o₂ 1 le_rfl fun _ => one_pos, fun j => ?_⟩
  obtain ⟨blk, _, a⟩ := a j (by simp [e₀])
  obtain ⟨_, _, f₁, k₁, -⟩ := d₁ j
  obtain ⟨_, _, f₂, k₂, -⟩ := d₂ j
  obtain ⟨_, b⟩ := (a.toss k₁).resolve_left (said (f₁.symm.trans (e₁ j)))
  exact ⟨_, rfl, (b.ready k₂).resolve_left (said (f₂.symm.trans (e₂ j)))⟩

/-! ## The blocks -/
/-- All signers are ready and have approved the message. -/
def Fleet (p : Public Γ.X) (J : Job Γ) (x : Honest.Ready Γ) (w : Both κ) : Prop := Open 2 w ∧ ∀ j, Armed p J.L J.msg j x (w.1.state (J.L.S j))
/-- A complete content holds the message. -/
def Done (J : Job Γ) (w : Both κ) : Prop := ∃ X : Content Γ, X.msg = J.msg ∧ X.Complete ∅ w.2
theorem Done.mono (h : Done J w) (e : w.2 ⊆ w'.2) : Done J w' := let ⟨X, a, b⟩ := h; ⟨X, a, fun j n => e (b j n)⟩
/-- The moves of a block. -/
def InBlock (J : Job Γ) : Move (scheme Γ) → Prop
  | .oracle _ => True
  | .step i n (.inr y) => n = 0 ∧ (∃ j, i = J.L.S j) ∧ ∃ b, y.block = some b
  | _ => False
theorem Fleet.keeps {q : Net Γ α} (o : Only (InBlock J) q) {a} (f : Fleet p J x w) (c : Can (lifted g) q w a w') : Fleet p J x w' := by
  induction q generalizing w with
  | ret _ => exact (can_pure.1 c).2 ▸ f
  | draw μ k ih => obtain ⟨b, -, c⟩ := can_draw.1 c; exact ih b (o b) f c
  | ask y k ih =>
    obtain ⟨r, u, c₁, c₂⟩ := (can_bind (p := call y) (f := k)).1 c
    refine ih r (o.2 r) ?_ c₂
    rcases y with y | ⟨i, n, _ | y⟩ | _ | _ <;> try exact o.1.elim
    · exact ((gives_lifted y _ _).1 c₁).2 ▸ f
    obtain ⟨rfl, ⟨j, rfl⟩, b, e⟩ := o.1
    obtain ⟨_, k, -⟩ := can_map.1 (can_call.1 c₁)
    obtain ⟨k₁, -⟩ := noted_iff.1 (can_call.1 k)
    obtain ⟨_, q, k, -, k₃⟩ := (whole_step ⟨f.1.1 _, fun h => by cases h⟩).1 k₁
    refine ⟨⟨fun i c => f.1.1 i (by rwa [k₃, Config.next_corrupt] at c), fun i m t l c => ?_⟩, fun j' => ?_⟩
    · rw [k₃, Config.next_started] at c
      exact c.elim (fun c => by cases c.2.2) (f.1.2 i m t l)
    · by_cases n : j' = j
      · subst n; rw [k₃, Config.next_self]; exact (f.2 _).block e k
      · rw [k₃, Config.next_ne _ _ _ _ _ _ _ (J.L.S.injective.ne n)]; exact f.2 _
theorem in_round [Fintype ι] {who y b} {read : Said Γ → Option β} (e : y.block = some b) :
    Only (InBlock J) (J.round (ι := ι) 0 who (.inr y) read) := only_round fun _ => ⟨rfl, ⟨_, rfl⟩, b, e⟩
theorem can_opening {b u} (lt : b < J.L.blocks) (f : Fleet p J x w) (c : Can (lifted g) (J.opening p x b) w (some u) w') : Done J w' := by
  obtain ⟨_, w₁, c₁, c⟩ := can_bind.1 c
  have f₁ := f.keeps (in_round rfl) c₁
  obtain ⟨y, -, c⟩ := (can_needs c).resolve_left fun e => nomatch e.1
  replace c := (lifted_oracle _).seq.1 c
  replace c := (Gives.via (fun y => lifted_oracle (.fips y)) (gives_digest (hashOf fun z => g (.inl z)) _ _)).seq.1 c
  replace c := (lifted_oracle _).seq.1 c
  obtain ⟨_, w₂, c₂, c⟩ := can_bind.1 c
  obtain ⟨-, -, -, d₂⟩ := lifted_round Subtype.val_injective f₁.1 (fun h => by cases h) c₂
  have f₂ := f₁.keeps (in_round rfl) c₂
  obtain ⟨_, e₂, c⟩ := (can_needs c).resolve_left fun e => nomatch e.1
  obtain ⟨_, w₃, c₃, c⟩ := can_bind.1 c
  obtain ⟨-, -, s₃, d₃⟩ := lifted_round (seat_inj κ.le J.j b) f₂.1 (fun h => by cases h) c₃
  obtain ⟨_, e₃, c⟩ := (can_needs c).resolve_left fun e => nomatch e.1
  refine Done.mono ⟨⟨J.L, x.pid, b, g (.inl (.other (.digest (.content x.tr b (muOf (hashOf fun z => g (.inl z)) p.key.pk (format J.msg))
    (fun a => (y a).1) (g (.inl (.other (.digest (.sum x.pid b (∑ a, (y a).2)))))))))), J.msg⟩, rfl, fun j _ => ?_⟩ (grows c)
  by_cases a : Γ.Active b j
  · obtain ⟨a, rfl⟩ : ∃ a, J.seat b a = j := a
    obtain ⟨_, _, e, k, n⟩ := d₃ a
    exact n _ _ rfl (((f₂.2 _).reveal lt (.inl rfl) k).resolve_left (said (e.symm.trans (e₃ a))))
  · obtain ⟨_, _, e, k, n⟩ := d₂ ⟨j, a⟩
    exact s₃ (n _ _ rfl (((f₁.2 _).reveal lt (.inr rfl) k).resolve_left (said (e.symm.trans (e₂ _)))))
theorem can_blocks {l : List Serial} (lt : ∀ b ∈ l, b < J.L.blocks) (f : Fleet p J x w) {r} (c : Can (lifted g) (J.blocks p x l) w r w') :
    (∀ t ∈ r, J.signature p t.1 t.2 = none) ∨ Done J w' := by
  induction l generalizing w r with
  | nil => obtain ⟨rfl, -⟩ := can_pure.1 c; exact .inl (by simp)
  | cons b l ih =>
    obtain ⟨t, w₁, c₁, c⟩ := can_bind.1 c
    have f₁ := f.keeps (only_block (fun _ => trivial) (fun _ _ b e => ⟨rfl, ⟨_, rfl⟩, b, e⟩) ..) c₁
    obtain ⟨o, w₀, c₀, c₁⟩ := can_bind.1 c₁
    rcases o with _ | u
    swap; · exact .inr (((can_opening (lt b List.mem_cons_self) f c₀).mono (grows c₁)).mono (grows c))
    obtain ⟨rfl, -⟩ := can_pure.1 c₁
    rw [if_neg (by simp [Job.signature])] at c
    obtain ⟨r', c', rfl⟩ := can_map.1 c
    exact (ih (fun b m => lt b (List.mem_cons_of_mem _ m)) f₁ c').imp_left fun h => List.forall_mem_cons.2 ⟨rfl, h⟩
theorem can_coordinate (fit : J.Fit ∅) (op : Open 0 w) (pub : ∀ i, (w.1.state i).state.pub = p) {r}
    (c : Can (noted g) (coordinate κ J p) w r w') : (J.output p r).ct = [] ∨ Done J w' := by
  obtain ⟨v, w₁, c₁, c⟩ := can_bind.1 c
  obtain ⟨o₁, d₁⟩ := can_engine ⟨fit.2.2.2.1, fit.2.2.2.2.1⟩ op pub c₁
  obtain ⟨made, w₂, c₂, c⟩ := can_bind.1 (show Can (lifted g) _ _ _ _ from can_via.1 c)
  cases made
  case ready x =>
    obtain ⟨o₂, d₂⟩ := can_readying o₁ d₁ c₂
    obtain ⟨_, w₃, c₃, c⟩ := can_bind.1 c
    obtain ⟨o₃, -, -, d₃⟩ := lifted_round injective_id o₂ (fun _ => le_rfl) c₃
    obtain ⟨t, c', rfl⟩ := can_map.1 c
    refine (can_blocks (fun b hb => by obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hb; exact k.2) ⟨o₃ 2 one_le_two fun _ => one_lt_two, fun j => ?_⟩ c').imp_left
      fun h => by rw [Job.output, List.filterMap_eq_nil_iff.2 h]; rfl
    obtain ⟨_, _, -, k, -⟩ := d₃ j
    exact (d₂ j).sign fit.2.2.2.2.2 k
  all_goals obtain ⟨rfl, -⟩ := can_pure.1 c; exact .inl rfl
/-- The verifier refuses a signature with an empty commitment hash. -/
theorem refused {k m σ} (e : σ.ct = []) : Leaves (¬ ·) ((whole κ).verify p k m σ) :=
  Game.Contents.leaves_via _ fun _ _ _ _ h => by
    have len (o : Out) : (take 48 o).length = 48 := by rw [take, List.length_take, List.length_ofFn]; rfl
    exact absurd ((congrArg List.length (e.symm.trans h.2.1.2)).trans (len _)) (by decide)
theorem Leaves.can {Q σ : Type} {R : Q → Type} {H : Honest.Rel Q R σ} {P : α → Prop} {q : Prog Q R α} (h : Leaves P q) {s a t}
    (c : Can H q s a t) : P a := by
  induction q generalizing s with
  | ret _ => exact (can_pure.1 c).1 ▸ h
  | draw μ k ih => obtain ⟨b, -, c⟩ := can_draw.1 c; exact ih b (h b) c
  | ask y k ih => obtain ⟨r, _, -, c⟩ := (can_bind (p := call y) (f := k)).1 c; exact ih r (h r) c
end Excuse
open Excuse in
theorem excused : Excused := fun Γ κ J fit => by
  have zero : Refused.strictWhole κ ∅ (signer κ J) = 0 := by
    refine (ENNReal.toReal_eq_zero_iff _).2 (.inl (by_contra fun m => ?_))
    obtain ⟨_, h₀, m⟩ := (PMF.mem_support_bind_iff ..).1 ((PMF.mem_support_iff ..).2 m)
    obtain ⟨⟨_, T⟩, m, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    let g : (z : κ.Ora) → κ.Ans z := fun z => (T z).getD (lawsAll κ z).support_nonempty.some
    obtain ⟨y, _, s, c⟩ := can_bind.1 (mem_fixed.1 (of_random (g := g) m fun z v e => by simp [g, e]))
    obtain ⟨⟨f, w⟩, _, c₁, c₂⟩ := can_bind.1 c
    obtain ⟨r, c₀, rfl⟩ := can_map.1 (can_hosted.1 c₁)
    obtain ⟨v, _, c₂, e⟩ := can_bind.1 c₂
    obtain ⟨ok, no⟩ : v ∧ _ := (can_pure.1 e).1 ▸ trivial
    obtain ⟨v', _, c₃, e'⟩ := can_bind.1 c₂
    rw [(can_pure.1 e').1] at ok
    have pub : ∀ i, (y.2.1 i).state.pub = y.1 :=
      Leaves.can (P := fun y : Setup κ => ∀ i, (y.2.1 i).state.pub = y.1) (q := (whole κ).setup) (fun _ _ _ _ _ _ => rfl) s
    exact (can_coordinate (g := g) fit ⟨by simp [Log.Corrupt], by simp [Log.Started]⟩ pub c₀).elim (fun e => Leaves.can (refused e) c₃ ok.1) no
  have a := (Refused.Main.stricter Γ ∅).2 κ (signer κ J)
  have b := Game.Contents.stronger.2 Γ κ ∅ (signer κ J)
  rw [zero] at a
  exact ⟨zero, a.antisymm ENNReal.toReal_nonneg, (b.trans a).antisymm ENNReal.toReal_nonneg⟩
end Pingo.Witness.Signs
