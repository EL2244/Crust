import Pingo.Game.Honest.World

/-! # Pingo, an honest run: rounds -/
noncomputable section
namespace Pingo.Honest
open Classical Finset Function Common Common.Threshold
variable {Γ : Family} {α β ι : Type} {g : Table Γ} {C : Finset (Party Γ)} {J : Job Γ} {w w' : World Γ}

theorem gives_query (o : Ora Γ) : Gives (netRel g C) (call (R := Move.Reply) (Move.oracle (S := scheme Γ) o)) w (g o) :=
  fun _ _ => can_call
theorem gives_oracle (o : Other Γ) : Gives (netRel g C) (oracle o) w (g (.other o)) := gives_query _
theorem gives_standard {p : P α} {v : α} (h : Gives (fix (hashOf g)) p () v) : Gives (netRel g C) (standard p) w v :=
  Gives.via (fun _ => gives_oracle _) h
theorem needs_some {v : ι → Option β} {u : ι → β} (h : ∀ a, v a = some (u a)) (z : α) (k : (ι → β) → Net Γ α) : needs v z k = k u := by
  rw [needs, dif_pos fun a => by simp [h a]]; congr 1; funext a; simp [h a]
theorem needs_none {v : ι → Option β} {a : ι} (h : v a = none) (z : α) (k : (ι → β) → Net Γ α) : needs v z k = pure z :=
  dif_neg fun e => by simpa [h] using e a
theorem can_round [Fintype ι] {n : ℕ} {who : ι → Place Γ} {x : Command (types Γ) ⊕ In Γ} {read : Said Γ → Option β}
    (inj : Injective who) {I : Ideal Γ → Ideal Γ → Prop} (refl : ∀ z, I z z) (trans : ∀ a b c, I a b → I b c → I a c)
    {Step : ι → Option (Said Γ) → State Γ → Ideal Γ → Prop} (mono : ∀ a o q z z', I z z' → Step a o q z → Step a o q z')
    (fresh : x.isLeft → ∀ a, ¬ w.begun (J.L.S (who a)) n)
    (h : ∀ a z o q z', I w.z z → Can (codeRel g (· ∈ C) (J.L.S (who a))) ((w.st (J.L.S (who a))).step (J.L.S (who a)) n x) z (o, q) z' →
      I z z' ∧ Step a o q z') {v : ι → Option β} (c : Can (netRel g C) (J.round n who x read) w v w') :
    I w.z w'.z ∧ (∀ i n', w'.begun i n' → w.begun i n' ∨ n' = n) ∧ (∀ i, (∀ a, J.L.S (who a) ≠ i) → w'.st i = w.st i) ∧
      ∀ a, ∃ o, v a = o.bind read ∧ Step a o (w'.st (J.L.S (who a))) w'.z := by
  obtain ⟨p, l⟩ := c.every (σ := World Γ)
    (Pre := fun a s => s.st (J.L.S (who a)) = w.st (J.L.S (who a)) ∧ I w.z s.z ∧ (x.isLeft → ¬ s.begun (J.L.S (who a)) n))
    (Post := fun a r s => ∃ o, r = o.bind read ∧ Step a o (s.st (J.L.S (who a))) s.z)
    (L := fun s t => I s.z t.z ∧ (∀ i n', t.begun i n' → s.begun i n' ∨ n' = n) ∧ ∀ i, (∀ a, J.L.S (who a) ≠ i) → t.st i = s.st i)
    (fun _ => ⟨refl _, fun _ _ => .inl, fun _ _ => rfl⟩)
    (fun _ _ _ a b => ⟨trans _ _ _ a.1 b.1, fun i n' k => (b.2.1 i n' k).elim (a.2.1 i n') .inr,
      fun i k => (b.2.2 i k).trans (a.2.2 i k)⟩)
    (fun a s r t e c => by
      obtain ⟨r', c', rfl⟩ := can_map.1 c
      rcases can_call.1 c' with ⟨l, b, -⟩ | ⟨o, q, z, k, rfl, rfl⟩
      · exact absurd b (e.2.2 l)
      rw [e.1] at k
      obtain ⟨i, s'⟩ := h a _ _ _ _ e.2.1 k
      refine ⟨⟨o, rfl, by simpa only [update_self] using s'⟩, ⟨i, fun _ _ k => k.imp_right (·.2), fun i' k => update_of_ne (k a).symm ..⟩,
        fun a' n => ?_⟩
      have n' : J.L.S (who a') ≠ J.L.S (who a) := fun e => n (inj (J.L.S.injective e))
      exact ⟨fun e' => ⟨(update_of_ne n' ..).trans e'.1, trans _ _ _ e.2.1 i, fun l k => k.elim (e'.2.2 l) fun k => n' k.1⟩,
        fun _ ⟨o', x, y⟩ => ⟨o', x, by simpa only [update_of_ne n'] using mono _ _ _ _ _ i y⟩⟩)
    fun a => ⟨rfl, refl _, fun l => fresh l a⟩
  exact ⟨l.1, l.2.1, l.2.2, p⟩

/-- What stays fixed in a run. -/
structure Crew (Γ : Family) where
  (g : Table Γ) (C : Finset (Party Γ)) (J : Job Γ) (p : Public Γ.X) (part : Party Γ → Finset (Party Γ) → Part)
namespace Crew
variable (Y : Crew Γ)
abbrev X (j : Place Γ) : Ctx Γ := ⟨Y.g, (· ∈ Y.C), Y.p.key.1.2, Y.part (Y.J.L.S j), Y.J.L, j⟩
abbrev rel := netRel Y.g Y.C
def Store (w : World Γ) : Prop := ∀ i, (w.st i).pub = Y.p ∧ (w.st i).part = Y.part i
/-- The vault of place `j`, and the states of its blocks. -/
abbrev V (w : World Γ) (j : Place Γ) : Vault Γ := (w.st (Y.J.L.S j)).vault 0
def B (w : World Γ) (j : Place Γ) : Serial → Block Γ := match (w.st (Y.J.L.S j)).desk.pool 0 with
  | some ⟨_, _, .ready x _ _⟩ => x.block
  | _ => fun _ => .used
def At (w : World Γ) (j : Place Γ) (u : Stage Γ) : Prop := (w.st (Y.J.L.S j)).desk.pool 0 = some ⟨Y.J.L, j, u⟩
abbrev pool (x : Ready Γ) (blk : Serial → Block Γ) : Pool Γ := ⟨x.pid, Y.J.dig, x.coins, blk⟩
/-- All signers are ready on the same public values and have approved the message. -/
structure Fleet (x : Ready Γ) (z : Ideal Γ) (w : World Γ) : Prop where
  z : w.z = z
  store : Y.Store w
  ok : ∀ j, (w.st (Y.J.L.S j)).desk.approved 1 = some (univ.map Y.J.L.S.toEmbedding, Y.J.msg)
  ready : ∀ j, Y.At w j (.ready (Y.pool x (Y.B w j)) x.m x.tr)
/-- Only block `b` has changed. -/
def Frame (b : Serial) (w w' : World Γ) : Prop := ∀ j, Off b (Y.V w j) (Y.V w' j) ∧ ∀ b' ≠ b, Y.B w' j b' = Y.B w j b'
variable {Y}
theorem Frame.refl (b : Serial) (w : World Γ) : Y.Frame b w w := fun _ => ⟨.refl _ _, fun _ _ => rfl⟩
theorem Frame.trans {b : Serial} {w'' : World Γ} (h : Y.Frame b w w') (h' : Y.Frame b w' w'') : Y.Frame b w w'' :=
  fun j => ⟨(h j).1.trans (h' j).1, fun b' e => ((h' j).2 b' e).trans ((h j).2 b' e)⟩
theorem At.B {j : Place Γ} {x : Pool Γ} {m tr} (h : Y.At w j (.ready x m tr)) : Y.B w j = x.block := by rw [Crew.B, h]
theorem Store.next {p : Net Γ α} {a : α} (s : Y.Store w) (c : Can Y.rel p w a w') : Y.Store w' := c.keeps (fun x u r t s k => by
  cases x with
  | oracle o => exact k.2 ▸ s
  | corrupt i => exact (show t = u from k) ▸ s
  | ideal c x => exact fun i => k.1 ▸ s i
  | step i n x =>
    rcases k with ⟨-, -, -, rfl⟩ | ⟨o, q, z, k, -, rfl⟩
    · exact s
    intro i'
    by_cases e : i' = i
    · subst e
      simp only [update_self]
      rw [State.step] at k
      split at k
      · obtain ⟨-, rfl⟩ := Prod.mk.inj (can_pure.1 k).1; exact s i'
      · obtain ⟨_, -, e⟩ := can_map.1 k; obtain ⟨-, rfl⟩ := Prod.mk.inj e; exact s i'
    · simp only [update_of_ne e]; exact s i') s
theorem Store.ctx (s : Y.Store w) (j : Place Γ) : ctx Y.g (· ∈ Y.C) (w.st (Y.J.L.S j)) Y.J.L j = Y.X j := by
  rw [Honest.ctx, (s _).1, (s _).2]
theorem round_pool {y : In Γ} {read : Said Γ → Option β} {u : Place Γ → Stage Γ} {I : Ideal Γ → Ideal Γ → Prop} (refl : ∀ z, I z z)
    (trans : ∀ a b c, I a b → I b c → I a c) {Step : Place Γ → Option (Said Γ) → Stage Γ → Vault Γ → Ideal Γ → Prop}
    (mono : ∀ a o q v z z', I z z' → Step a o q v z → Step a o q v z') (s : Y.Store w) (e : ∀ j, Y.At w j (u j)) (hy : y.block = none)
    (h : ∀ j z o u' t, I w.z z → Can (Y.X j).rel (pooling Y.J.L j y (u j)) (Y.V w j, z) (o, u') t → I z t.2 ∧ Step j o u' t.1 t.2)
    {v : Place Γ → Option β} (c : Can Y.rel (Y.J.round 0 id (.inr y) read) w v w') :
    I w.z w'.z ∧ (∀ i, w'.begun i 1 → w.begun i 1) ∧ ∀ j, ∃ o u', v j = o.bind read ∧ Y.At w' j u' ∧ Step j o u' (Y.V w' j) w'.z := by
  obtain ⟨a, b, -, d⟩ := can_round injective_id refl trans
    (Step := fun j o q z => ∃ u', q.desk.pool 0 = some ⟨Y.J.L, j, u'⟩ ∧ Step j o u' (q.vault 0) z)
    (fun _ _ _ _ _ i ⟨u, x, y⟩ => ⟨u, x, mono _ _ _ _ _ _ i y⟩) (by simp) (fun j z o q z' i k => by
      obtain ⟨-, u', x, k'⟩ := can_message (e j) k
      unfold Stage.step at k'
      rw [hy, s.ctx] at k'
      exact (h j _ _ _ _ i k').imp_right fun k => ⟨u', x, k⟩) c
  exact ⟨a, fun i k => (b i 1 k).resolve_right one_ne_zero, fun j => let ⟨o, x, u', y, z⟩ := d j; ⟨o, u', x, y, z⟩⟩
theorem round_block [Fintype ι] {x : Ready Γ} {z : Ideal Γ} {b : Serial} {who : ι → Place Γ} {y : In Γ} {read : Said Γ → Option β}
    (inj : Injective who) {Step : ι → Option (Said Γ) → Block Γ → Vault Γ → Prop} (f : Y.Fleet x z w) (hy : y.block = some b)
    (hb : b < Y.J.L.blocks) (h : ∀ a ok o u t, ok 1 = some (univ.map Y.J.L.S.toEmbedding, Y.J.msg) →
      Can (Y.X (who a)).rel (blocking Y.p.key Y.J.L (who a) (Y.pool x (Y.B w (who a))) x.m x.tr b ok y (Y.B w (who a) b))
        (Y.V w (who a), z) (o, u) t → t.2 = z ∧ Off b (Y.V w (who a)) t.1 ∧ Step a o u t.1)
    {v : ι → Option β} (c : Can Y.rel (Y.J.round 0 who (.inr y) read) w v w') :
    Y.Fleet x z w' ∧ Y.Frame b w w' ∧ (∀ j, (∀ a, who a ≠ j) → Y.B w' j = Y.B w j ∧ Y.V w' j = Y.V w j) ∧
      ∀ a, ∃ o, v a = o.bind read ∧ Step a o (Y.B w' (who a) b) (Y.V w' (who a)) := by
  obtain ⟨e, -, rest, d⟩ := can_round inj (I := Eq) (fun _ => rfl) (fun _ _ _ => Eq.trans)
    (Step := fun a o q _ => q.desk.approved = (w.st (Y.J.L.S (who a))).desk.approved ∧ ∃ u,
      q.desk.pool 0 = some ⟨Y.J.L, who a, .ready (Y.pool x (update (Y.B w (who a)) b u)) x.m x.tr⟩ ∧
      Off b (Y.V w (who a)) (q.vault 0) ∧ Step a o u (q.vault 0))
    (fun _ _ _ _ _ _ => id) (by simp) (fun a z' o q z'' i k => by
      obtain ⟨same, u, p, k'⟩ := can_block hy hb (f.ready (who a)) k
      rw [f.store.ctx, (f.store _).1, ← i, f.z] at k'
      obtain ⟨k₁, k₂⟩ := h a _ _ _ _ (f.ok _) k'
      exact ⟨(i.symm.trans f.z).trans k₁.symm, same.2.2, u, p, k₂⟩) c
  have out j (n : ∀ a, who a ≠ j) : w'.st (Y.J.L.S j) = w.st (Y.J.L.S j) := rest _ fun a e => n a (Y.J.L.S.injective e)
  have out' j (n : ∀ a, who a ≠ j) : Y.B w' j = Y.B w j ∧ Y.V w' j = Y.V w j := by simp only [Crew.B, Crew.V, out j n, and_self]
  refine ⟨⟨e.symm.trans f.z, f.store.next c, fun j => ?_, fun j => ?_⟩, fun j => ?_, out', fun a => ?_⟩
  · by_cases n : ∀ a, who a ≠ j
    · rw [out j n]; exact f.ok j
    · obtain ⟨a, rfl⟩ : ∃ a, who a = j := by simpa using n
      obtain ⟨_, -, k, -⟩ := d a; rw [k]; exact f.ok _
  · by_cases n : ∀ a, who a ≠ j
    · rw [(out' j n).1, At, out j n]; exact f.ready j
    · obtain ⟨a, rfl⟩ : ∃ a, who a = j := by simpa using n
      obtain ⟨_, -, -, u, k, -⟩ := d a; rw [At.B k]; exact k
  · by_cases n : ∀ a, who a ≠ j
    · rw [(out' j n).1, (out' j n).2]; exact ⟨.refl _ _, fun _ _ => rfl⟩
    · obtain ⟨a, rfl⟩ : ∃ a, who a = j := by simpa using n
      obtain ⟨_, -, -, u, k, k', -⟩ := d a; rw [At.B k]; exact ⟨k', fun _ e => update_of_ne e ..⟩
  · obtain ⟨o, r, -, u, k, -, k'⟩ := d a
    exact ⟨o, r, by rw [At.B k]; simpa only [update_self] using k'⟩
end Crew
end Pingo.Honest
