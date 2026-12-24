import MoulinMajority.Proof.Approvals.GateBase
import MoulinMajority.Proof.ByteCountWire
import MoulinMajority.Witness.Bytes.RunPairs
import MoulinMajority.Witness.OnBytes.RunMachine
open Common.Hop MoulinMajority.Approvals
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.ByteMove.Wit
open MoulinMajority.ByteMove.Run (Tri kit)
open MoulinMajority.Approvals (Path)
variable {β : Type} {tab : (z : LZ kit) → LV kit z} {g : Oracles} {h : Bytes → Dig} {L : ByteMove.Run.Low ByteMove.Run.Below g h}

theorem pk_path (ht : PrZero kit tab)
    (hL : ∀ q m r m', L.act q m r m' → (r, m') ∈ (fixed tab (raise (handler kit q m))).support) :
    ∀ (p : Prog (Vault Tri) Vault.Reply β) (m : ByteMove.Run.Below) (b : β) (m' : ByteMove.Run.Below),
      Approvals.Path L.act p m b m' → PrGrow kit m.2 m'.2 := by
  intro p
  induction p with
  | ret a => rintro m b m' ⟨-, e⟩; rw [e]; exact pr_grow_refl kit m.2
  | draw q f ih => rintro m b m' ⟨c, u⟩; exact ih c m b m' u
  | ask x f ih =>
    rintro m b m' ⟨y, m₁, a, u⟩
    exact pr_grow_trans kit _ _ _ (pr_step kit ht (hL x m y m₁ a)) (ih y m₁ b m' u)

variable (L) in
def PkAll (p : W Tri β) (P : β → ByteMove.Run.Below → ByteMove.Run.Below → Prop) : Prop :=
  ∀ w m b w' m', Approvals.Path L.act (p w) m (some b, w') m' → P b m m'

theorem pk_bind {α : Type} {p : W Tri α} {f : α → W Tri β} {P₁ : α → ByteMove.Run.Below → ByteMove.Run.Below → Prop}
    {P₂ : α → β → ByteMove.Run.Below → ByteMove.Run.Below → Prop} (u : PkAll L p P₁) (v : ∀ a, PkAll L (f a) (P₂ a)) :
    PkAll L (p >>= f) fun b m m' => ∃ a m₁, P₁ a m m₁ ∧ P₂ a b m₁ m' := by
  intro w m b w' m' hp
  rw [Byte.wc_bind_eq] at hp
  obtain ⟨⟨o, w₁⟩, m₁, p1, p2⟩ := path_bind.1 hp
  rcases o with _ | a
  · obtain ⟨e, -⟩ := p2; cases e
  · exact ⟨a, m₁, u w m a w₁ m₁ p1, v a w₁ m₁ b w' m' p2⟩

theorem pk_pure {b : β} : PkAll L (pure b) fun b' m m' => b' = b ∧ m' = m := by
  rintro w m b' w' m' ⟨e, e'⟩
  cases e
  exact ⟨rfl, e'⟩

theorem pk_down {x : Vault Tri} : PkAll L (down x) fun y m m' => L.act x m y m' := by
  rintro w m y w' m' ⟨y', m₁, a, e, e'⟩
  cases e
  rw [e']
  exact a

theorem pk_mono {p : W Tri β} {P P' : β → ByteMove.Run.Below → ByteMove.Run.Below → Prop} (u : PkAll L p P)
    (v : ∀ b m m', P b m m' → P' b m m') : PkAll L p P' := fun w m b w' m' hp => v _ _ _ (u w m b w' m' hp)

theorem pk_any (ht : PrZero kit tab)
    (hL : ∀ q m r m', L.act q m r m' → (r, m') ∈ (fixed tab (raise (handler kit q m))).support) (p : W Tri β) :
    PkAll L p fun _ m m' => PrGrow kit m.2 m'.2 := fun w m _ _ m' hp => pk_path ht hL (p w) m _ m' hp

theorem pk_and {p : W Tri β} {P P' : β → ByteMove.Run.Below → ByteMove.Run.Below → Prop} (u : PkAll L p P) (v : PkAll L p P') :
    PkAll L p fun b m m' => P b m m' ∧ P' b m m' := fun w m b w' m' hp => ⟨u w m b w' m' hp, v w m b w' m' hp⟩

theorem pk_mapM {ι α : Type} {f : ι → W Tri α} {Q : α → ByteMove.Run.Below → Prop} (ht : PrZero kit tab)
    (hL : ∀ q m r m', L.act q m r m' → (r, m') ∈ (fixed tab (raise (handler kit q m))).support)
    (mono : ∀ a m m', Q a m → PrGrow kit m.2 m'.2 → Q a m') :
    ∀ xs : List ι, (∀ i ∈ xs, PkAll L (f i) fun a _ m' => Q a m') → PkAll L (xs.mapM f) fun bs _ m' => ∀ a ∈ bs, Q a m'
  | [], _ => by
    rw [List.mapM_nil]
    exact pk_mono pk_pure fun b m m' ⟨e, _⟩ a ha => by rw [e] at ha; cases ha
  | i :: xs, u => by
    rw [List.mapM_cons]
    refine pk_mono (pk_bind (u i List.mem_cons_self) fun a =>
      pk_bind (pk_and (pk_mapM ht hL mono xs fun j m => u j (List.mem_cons_of_mem _ m)) (pk_any ht hL _)) fun bs => pk_pure) ?_
    rintro _ m m' ⟨a, m₁, qa, bs, m₂, ⟨qb, g⟩, e, e'⟩ c hc
    subst e e'
    rcases List.mem_cons.1 hc with rfl | hc
    · exact mono _ _ _ qa g
    · exact qb c hc

theorem pk_lookup_mem {α' β' : Type} [BEq α'] [LawfulBEq α'] {a : α'} {b : β'} : ∀ {l : List (α' × β')}, l.lookup a = some b → (a, b) ∈ l
  | [], h => by simp at h
  | (a', b') :: l, h => by
    by_cases e : a = a'
    · subst e
      simp only [List.lookup_cons_self, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
    · rw [List.lookup_cons, show (a == a') = false by simpa using e] at h
      exact List.mem_cons_of_mem _ (pk_lookup_mem h)

theorem pk_need {p : Prop} : PkAll L (need' p) fun _ m m' => m' = m := by
  intro w m b w' m' hp
  unfold need' at hp
  split_ifs at hp
  · exact (pk_pure (L := L) w m b w' m' hp).2
  · obtain ⟨e, -⟩ := hp; cases e

theorem pk_len {s s' : (Lows kit).σ} (g : PrGrow kit s s') : s.1.pairs.length ≤ s'.1.pairs.length := by
  obtain ⟨n, e⟩ := g
  rw [e, List.length_append]
  exact Nat.le_add_right _ _

theorem pk_map {α : Type} {p : W Tri α} {f : α → β} {P : α → ByteMove.Run.Below → ByteMove.Run.Below → Prop} (u : PkAll L p P) :
    PkAll L (f <$> p) fun b m m' => ∃ a, P a m m' ∧ b = f a := by
  intro w m b w' m' hp
  have e : (f <$> p) = (p >>= fun a => pure (f a)) := rfl
  rw [e] at hp
  obtain ⟨a, m₁, pa, eb, em⟩ := pk_bind u (fun _ => pk_pure) w m b w' m' hp
  subst em
  exact ⟨a, pa, eb⟩

theorem pk_keyed (ht : PrZero kit tab)
    (hL : ∀ q m r m', L.act q m r m' → (r, m') ∈ (fixed tab (raise (handler kit q m))).support)
    (l : Link Tri) (x : Cut Tri) (s : Wires Tri) :
    PkAll L (l.keyed kit x s) fun l' _ m' => ∀ j, l'.keys j = l.keys j ∨ l'.keys j < m'.2.1.pairs.length := by
  unfold Link.keyed
  dsimp only
  split_ifs
  all_goals refine pk_mono (pk_bind (pk_any ht hL _) fun y => pk_bind (pk_mapM (Q := fun (e : Party Tri × ℕ) (m : ByteMove.Run.Below) =>
    e.2 < m.2.1.pairs.length) ht hL (fun _ _ _ q g => lt_of_lt_of_le q (pk_len g)) _
      fun (e : (Field Tri × Party Tri) × Bytes) _ => ?_) fun got =>
      pk_bind (pk_and (pk_any ht hL _) (pk_any ht hL _)) fun runs => pk_pure) ?_
  all_goals first
    | (obtain ⟨⟨_, j⟩, ct⟩ := e
       refine pk_mono (pk_bind pk_need fun _ => pk_map pk_down) ?_
       rintro _ m m' ⟨_, m₁, e₁, r, a, e⟩
       subst e₁ e
       obtain ⟨er, ep⟩ := pr_step_pair kit ht (hL _ _ _ _ a)
       show r < m'.2.1.pairs.length
       rw [ep, er, List.length_append]
       exact Nat.lt_succ_self _)
    | (rintro l' m m' ⟨y, m₁, -, got, m₂, qg, runs, m₃, ⟨g, -⟩, e, e'⟩ j
       subst e e'
       show (got.lookup j).getD (l.keys j) = l.keys j ∨ (got.lookup j).getD (l.keys j) < _
       rcases hl : got.lookup j with _ | v
       · exact .inl rfl
       · exact .inr (lt_of_lt_of_le (qg (j, v) (pk_lookup_mem hl)) (pk_len g)))
end MoulinMajority.OnBytes.Witness
