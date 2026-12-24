import Ogive.Proof.Pairs.KeepOpenDone
/-! # Open at a party of B: what holds before it, and a completion is ripe -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Function Common Common.Hop Keeper
open Ogive.Front (Shadow Inner)
open Ogive.Pairs.Front (InB Hid)
variable {slots : Bool} {Γ : Setting} {a : Rho × Mat} {s rest : Pair} {g : Table slots Γ} {v : Vals slots Γ} {ℓ ℓ' : Trace slots Γ} {σ : State slots Γ}
  {t t' : Shadow (.pairs slots) Γ} {i : Γ.Party} {pid ct : Hash} {P : Pool slots Γ} {b K : ℕ} {cm : Fin 4 → Hash} {sum : Fin 64 → Γ.ρ.Wrap}
/-- A party of B holds a committed block, and the trace has grown to one that names its content. -/
structure Due (a : Rho × Mat) (s rest : Pair) (g : Table slots Γ) (v : Vals slots Γ) (ℓ ℓ' : Trace slots Γ) (σ : State slots Γ) (t : Shadow (.pairs slots) Γ)
    (i : Γ.Party) (pid ct : Hash) (P : Pool slots Γ) (b K : ℕ) (cm : Fin 4 → Hash) (sum : Fin 64 → Γ.ρ.Wrap) : Prop where
  (inv : Inv a s rest g v ℓ σ t) (inB : InB i) (pool : (σ.keepers i).pools pid = some P) (block : (σ.keepers i).blocks (pid, b) = some (.committed K))
  (own : cm P.p = (v (.com pid P.S P.p b K)).1) (clean : Clean ℓ' g v) (sub : ℓ ⊆ ℓ') (content : Content g ℓ' pid P.S b K cm sum ct)
namespace Due
variable (h : Due a s rest g v ℓ ℓ' σ t i pid ct P b K cm sum)
include h
theorem sits : P.S P.p = i := (h.inv.pools.pool i pid P h.pool).2.1
theorem seated : Seated _ P.S := h.content.1.1
theorem group : groupOf P.p = hidden Γ := (seated_inB h.seated).1 (h.sits ▸ h.inB)
theorem sent : Sent a s v ℓ t pid P.S P.p b K := h.inv.blocks.committed i pid b K P h.inB h.block h.pool
theorem place : ∃ e, Sym.inB Γ e = P.p := (eq_inB.1 h.group).elim (⟨0, ·.symm⟩) (⟨1, ·.symm⟩)
theorem ne : P.S (partner P.p) ≠ i := fun e => partner_ne _ (seated_injective h.seated (e.trans h.sits.symm))
theorem unopened {l K' ct'} : ¬ Has ℓ (.opens i l pid b K' ct') := fun m => (h.inv.blocks.opens _ _ _ _ _ _ m).1.2 K h.block
/-- An Open on this content is an Open on this block. -/
theorem same {j l pid' b' K'} (m : Has ℓ (.opens j l pid' b' K' ct)) : pid' = pid ∧ b' = b ∧ K' = K ∧ ∃ p, P.S p = j ∧ l = P.S (partner p) ∧
    cm p = (v (.com pid P.S p b K)).1 ∧ Sent a s v ℓ t pid P.S p b K := by
  obtain ⟨-, -, -, S, p, cm', sum', h₁, h₂, h₃, h₄, h₅⟩ := h.inv.blocks.opens _ _ _ _ _ _ m
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := (h₃.mono h.sub).unique h.clean h.content
  exact ⟨rfl, rfl, rfl, p, h₁, h₂, h₄, h₅⟩
theorem mate (m : (P.S (partner P.p), ct) ∈ t.opens) : Has ℓ (.opens (P.S (partner P.p)) i pid b K ct) ∧
    cm (partner P.p) = (v (.com pid P.S (partner P.p) b K)).1 ∧ Sent a s v ℓ t pid P.S (partner P.p) b K := by
  obtain ⟨l, pid', b', K', o⟩ := h.inv.blocks.shadow _ _ m
  obtain ⟨rfl, rfl, rfl, p, h₁, rfl, h₂, h₃⟩ := h.same o
  obtain rfl := seated_injective h.seated h₁
  rw [partner_partner, h.sits] at o
  exact ⟨o, h₂, h₃⟩
/-- A commitment of this pool is one of this set. -/
theorem set {S p b' K'} (m : .make (.com pid S p b' K') ∈ ℓ) : S = P.S :=
  ((h.inv.pools.seat _ _ (h.inv.blocks.made _ _ _ _ _ m).1.2.1).mono h.sub).unique h.clean h.content.1
theorem shut {p} (m : .make (.com pid P.S p b K) ∈ ℓ) : Shut ℓ (.com pid P.S p b K) := by
  by_contra n
  obtain ⟨_, _, _, -, o, -⟩ := h.inv.blocks.done _ _ _ _ _ m n
  obtain ⟨e, u⟩ := h.place
  exact h.unopened (h.sits ▸ u ▸ o e)
theorem unsummed (j : ℕ) (l : j < K) (w) : ¬ Has ℓ (.summed pid (b + j) w) := fun m => by
  obtain ⟨S, b', K', ct', h₁, h₂, h₃, h₄⟩ := h.inv.blocks.summed _ _ _ m
  obtain rfl := (h₁.mono h.sub).unique h.clean h.content.1
  obtain ⟨e, u⟩ := h.place
  have o := h₂ e
  rw [u, h.sits] at o
  obtain ⟨left, -, -, S, p, _, _, e₁, -, -, -, e₂⟩ := h.inv.blocks.opens _ _ _ _ _ _ o
  obtain rfl := h.set e₂.1
  obtain rfl := seated_injective h.seated (e₁.trans h.sits.symm)
  rcases h.inv.blocks.apart _ _ _ _ _ _ _ h.sent.1 e₂.1 with ⟨rfl, -⟩ | c | c
  exacts [left.2 K h.block, by omega, by omega]
/-- The count of tosses after a completion. -/
theorem count : ∃ D : Finset (Hash × ℕ), t.tosses + K = D.card ∧ D ⊆ σ.attempts ∪ Pairs.block pid b K ∧
    ∀ x ∈ D, (∃ w, Has ℓ (.summed x.1 x.2 w)) ∨ ∃ j < K, x = (pid, b + j) := by
  obtain ⟨D, e, u, m⟩ := h.inv.blocks.count
  refine ⟨D ∪ Pairs.block pid b K, ?_, Finset.union_subset_union_left u, fun x y => (Finset.mem_union.1 y).imp (m x) mem_block.1⟩
  rw [Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun x y z => ?_), card_block, e]
  obtain ⟨j, l, rfl⟩ := mem_block.1 z
  obtain ⟨w, y⟩ := m _ y
  exact h.unsummed j l w y
theorem ripe (cap : (σ.attempts ∪ Pairs.block pid b K).card ≤ Γ.Qa) (m : (P.S (partner P.p), ct) ∈ t.opens) (seat : Has ℓ' (.seat pid P.S))
    (old : ∀ x ∈ ℓ', x ∈ ℓ ∨ (∀ L, x ≠ .unlock L) ∧ ∀ j w, x ≠ .mark (.summed pid j w)) (sent : t'.sent = t.sent) (tosses : t'.tosses = t.tosses)
    (table : Tabled g ℓ' t') : Ripe a s g v ℓ' t' pid P.S b K cm := by
  have both (e) : cm (Sym.inB Γ e) = (v (.com pid P.S (Sym.inB Γ e) b K)).1 ∧ Sent a s v ℓ t pid P.S (Sym.inB Γ e) b K := by
    rcases inB_cases h.group e with u | u <;> rw [u]
    exacts [⟨h.own, h.sent⟩, (h.mate m).2]
  refine ⟨seat, ((h.inv.pools.sound i).block _ _ h.block).2.1, fun e => (both e).2.mono h.sub (by rw [sent]), fun e => (both e).1,
    fun e => (h.inv.blocks.made _ _ _ _ _ (both e).2.1).1.mono h.sub, fun e => ⟨h.sub (both e).2.1, fun L u => ?_⟩, fun j l w u => ?_, ?_, table⟩
  · exact (h.shut (both e).2.1).2 L ((old _ u).resolve_right fun n => n.1 L rfl)
  · exact h.unsummed j l w ((old _ u).resolve_right fun n => n.2 _ w rfl)
  · obtain ⟨D, e, u, -⟩ := h.count
    rw [tosses, e]; exact (Finset.card_le_card u).trans cap
end Due

/-- The state after an Open that answered. -/
def afterOpen (σ : State slots Γ) (i : Γ.Party) (pid : Hash) (b K : ℕ) (cm : Fin 4 → Hash) (sum : Fin 64 → Γ.ρ.Wrap) (ct : Hash) (P : Pool slots Γ)
    (y : Pairs.Links) : State slots Γ := { σ with
  keepers := update σ.keepers i (((σ.keepers i).setBlock (pid, b) (some (.opened K cm sum ct))).setPool pid { P with more := y })
  attempts := σ.attempts ∪ Pairs.block pid b K }
theorem left_after (sound : (σ.keepers i).Sound) (pool : (σ.keepers i).pools pid = some P) (block : (σ.keepers i).blocks (pid, b) = some (.committed K)) (y) :
    ((afterOpen σ i pid b K cm sum ct P y).keepers i).Left (pid, b) := by
  simp only [afterOpen, update_self]
  exact (open_left (cm := cm) (sum := sum) (ct := ct) sound block).act (m := .onPool pid P y) (by simpa only [Act.Ok, act, setBlock] using pool)
theorem frame_open {y : Pairs.Links} (pool : (σ.keepers i).pools pid = some P) (block : (σ.keepers i).blocks (pid, b) = some (.committed K))
    (string : ∀ z, P.more.string = some z → y.string = some z) (sub : ℓ ⊆ ℓ') (content : Content g ℓ' pid P.S b K cm sum ct)
    (has : InB i → ∃ l, Has ℓ' (.opens i l pid b K ct)) (new : ∀ x ∈ ℓ', x ∈ ℓ ∨ Witness a s rest g v ℓ' (afterOpen σ i pid b K cm sum ct P y) t' x)
    (sent : t'.sent = t.sent) (opens : t.opens ⊆ t'.opens)
    (shadow : ∀ i ct, (i, ct) ∈ t'.opens → (i, ct) ∈ t.opens ∨ ∃ l pid b K, Has ℓ' (.opens i l pid b K ct)) (ready : t.ready ⊆ t'.ready)
    (count : t'.tosses = t.tosses ∨ ∃ D : Finset (Hash × ℕ), t'.tosses = D.card ∧ D ⊆ σ.attempts ∪ Pairs.block pid b K ∧ ∀ x ∈ D, ∃ w, Has ℓ' (.summed x.1 x.2 w)) :
    Frame a s rest g v ℓ ℓ' σ (afterOpen σ i pid b K cm sum ct P y) t t' := by
  have o₁ : (Act.open (pid, b) K cm sum ct).Ok (σ.keepers i) := block
  have d₁ : Deed a s rest g v ℓ' (afterOpen σ i pid b K cm sum ct P y) t' i (σ.keepers i) (.open (pid, b) K cm sum ct) := fun P' e => by
    obtain rfl := Option.some.inj (pool.symm.trans e)
    exact ⟨content, has⟩
  have o₂ : (Act.onPool pid P y).Ok ((σ.keepers i).act (.open (pid, b) K cm sum ct)) := by simpa only [Act.Ok, act, setBlock] using pool
  have u := Acts.step (A := Deed a s rest g v ℓ' (afterOpen σ i pid b K cm sum ct P y) t' i) (.onPool pid P y) (Acts.one o₁ d₁) o₂ string
  simp only [act] at u
  exact ⟨sub, new, acts_update (A := Deed a s rest g v ℓ' _ t') u, fun _ => .inl, Finset.subset_union_left, fun _ _ _ _ _ _ => by rw [sent], opens, shadow,
    ready, count, .inl rfl, fun _ _ => id, fun _ _ => .inl⟩
end Ogive.Pairs.Sym
