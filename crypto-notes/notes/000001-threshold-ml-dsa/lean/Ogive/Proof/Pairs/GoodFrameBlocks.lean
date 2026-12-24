import Ogive.Proof.Pairs.GoodFrame
/-! # The frame keeps pools and blocks -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Function Finset Common Common.Hop Keeper
open Ogive.Front (Shadow AllListed)
open Ogive.Pairs.Front (InB Hid)
variable {slots : Bool} {Γ : Setting} {a : Rho × Mat} {s rest : Pair} {g : Table slots Γ} {v : Vals slots Γ} {ℓ ℓ' : Trace slots Γ}
  {σ σ' : State slots Γ} {t t' : Shadow (.pairs slots) Γ}
/-- A pool under an act keeps its link string once it has one. -/
theorem string_act {i} {k : Keeper slots Γ} {m : Act slots Γ} (o : m.Ok k) (d : Deed a s rest g v ℓ σ t i k m) {pid P'} (n : pid ∈ k.seen)
    (h : (k.act m).pools pid = some P') : ∃ P, k.pools pid = some P ∧ P.Later P' ∧ ∀ x, P.more.string = some x → P'.more.string = some x := by
  rcases pools_from o h with ⟨P, e, l, u | rfl⟩ | ⟨-, c⟩
  exacts [⟨P, e, l, fun x m => u ▸ m⟩, ⟨P, e, l, d⟩, (c n).elim]
theorem Pools.frame (h : Pools a s g v ℓ σ) (f : Frame a s rest g v ℓ ℓ' σ σ' t t') : Pools a s g v ℓ' σ' := by
  refine ⟨fun x m => (f.runs x m).elim (h.runs x) id, fun i => (h.sound i).acts (f.acts i), fun i => ?_,
    fun pid S m => (f.new _ m).elim (fun m => (h.seat pid S m).mono f.sub) id, fun i pid δ m => (f.new _ m).elim (fun m => ?_) id⟩
  · refine (f.acts i).keeps (I := fun k => ∀ pid P, k.pools pid = some P → Pooled g ℓ' pid P.S ∧ P.S P.p = i ∧ i ≠ Γ.u ∧ P.toss = pid)
      (fun k m I o d pid P' e => ?_) fun pid P e => ⟨(h.pool i pid P e).1.mono f.sub, (h.pool i pid P e).2⟩
    rcases pools_from o e with ⟨P, e, l, -⟩ | ⟨rfl, c⟩
    · rw [l.S, l.p, l.toss]; exact I pid P e
    · exact d c
  · refine (f.acts i).keeps (I := fun k => pid ∈ k.seen ∧ ∀ P, k.pools pid = some P →
      ∃ x, P.more.string = some x ∧ δ = x + (Look.string pid P.S (mateOf P.p)).view a.2 s v) (fun k m I o d => ⟨seen_act I.1, fun P' e => ?_⟩) (h.took i pid δ m)
    obtain ⟨P, e, l, u⟩ := string_act o d I.1 e
    obtain ⟨x, y, z⟩ := I.2 P e
    exact ⟨x, u x y, by rw [l.S, l.p]; exact z⟩
theorem Sent.made {pid S p b K} (h : Sent a s v ℓ t pid S p b K) : .make (.com pid S p b K) ∈ ℓ := h.1
theorem Blocks.frame (h : Blocks a s g v ℓ σ t) (hp : Pools a s g v ℓ σ) (c : Sound ℓ) (f : Frame a s rest g v ℓ ℓ' σ σ' t t') :
    Blocks a s g v ℓ' σ' t' := by
  have sent {pid S p b K} (m : Sent a s v ℓ t pid S p b K) : Sent a s v ℓ' t' pid S p b K := m.mono f.sub (f.sent _ _ _ _ _ m.1)
  /- a pool under a block that stands is an old one -/
  have old {k : Keeper slots Γ} {m : Act slots Γ} (u : k.Sound) (o : m.Ok k) {x : Hash × ℕ} {b P'} (e : k.blocks x = some b)
      (p : (k.act m).pools x.1 = some P') : ∃ P, k.pools x.1 = some P ∧ P.Later P' := by
    obtain ⟨-, -, P, q, -⟩ := u.block x b e
    rcases pools_from o p with ⟨P, e, l, -⟩ | ⟨-, n⟩
    exacts [⟨P, e, l⟩, (n (u.seen _ _ q)).elim]
  refine ⟨fun i label pid b K m => (f.new _ m).elim (fun m => ⟨f.sub (h.token _ _ _ _ _ m).1, (h.token _ _ _ _ _ m).2⟩) id,
    fun pid S p b K m => (f.new _ m).elim (fun m => ?_) And.left, fun pid S p b K b' K' m m' => ?_, fun i pid b K P n => ?_,
    fun i pid b K cm sum ct P => ?_, fun i l pid b K ct m => (f.new _ m).elim (fun m => ?_) id, fun i ct m => ?_, fun pid S p b K m n => ?_,
    fun pid j w m => (f.new _ m).elim (fun m => ?_) id, ?_, fun i => ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := h.made _ _ _ _ _ m
    exact ⟨h₁.mono f.sub, h₂, fun j l => (h₃ j l).acts (f.acts _)⟩
  · rcases f.new _ m with k | k
    · rcases f.new _ m' with k' | k'
      · exact h.apart _ _ _ _ _ _ _ k k'
      · have := k'.2 b K m; omega
    · exact k.2 b' K' m'
  · revert pid b K P
    refine (f.acts i).keeps' (I := fun k => ∀ pid b K P, k.blocks (pid, b) = some (.committed K) → k.pools pid = some P → Sent a s v ℓ' t' pid P.S P.p b K)
      (hp.sound i) (fun k m u I o d pid b K P' e p => ?_) fun pid b K P e p => sent (h.committed i pid b K P n e p)
    rcases blocks_act o e with e₀ | ⟨_, _, _, _, -, -, z⟩ | ⟨P, K', rfl, z⟩
    · obtain ⟨P, q, l⟩ := old u o e₀ p
      rw [l.S, l.p]; exact I _ _ _ _ e₀ q
    · cases z
    · cases z
      simp only [act, setPool, setBlock, update_self] at p; cases p; exact d n
  · revert pid b K cm sum ct P
    refine (f.acts i).keeps' (I := fun k => ∀ pid b K cm sum ct P, k.blocks (pid, b) = some (.opened K cm sum ct) → k.pools pid = some P →
      Content g ℓ' pid P.S b K cm sum ct ∧ (InB i → ∃ l, Has ℓ' (.opens i l pid b K ct))) (hp.sound i) (fun k m u I o d pid b K cm sum ct P' e p => ?_)
      fun pid b K cm sum ct P e p => ⟨(h.opened _ _ _ _ _ _ _ _ e p).1.mono f.sub, fun n => ((h.opened _ _ _ _ _ _ _ _ e p).2 n).imp fun _ => (f.sub ·)⟩
    rcases blocks_act o e with e₀ | ⟨_, _, _, _, rfl, e₀, z⟩ | ⟨P, K', rfl, z⟩
    · obtain ⟨P, q, l⟩ := old u o e₀ p
      rw [l.S]; exact I _ _ _ _ _ _ _ e₀ q
    · cases z
      simp only [act, setBlock] at p; exact d P' p
    · cases z
  · obtain ⟨h₁, h₂, h₃, S, p, cm, sum, e₁, e₂, e₃, e₄, e₅⟩ := h.opens _ _ _ _ _ _ m
    exact ⟨h₁.acts (f.acts i), f.opens h₂, h₃.trans f.attempts, S, p, cm, sum, e₁, e₂, e₃.mono f.sub, e₄, sent e₅⟩
  · exact (f.shadow i ct m).elim (fun m => let ⟨l, pid, b, K, x⟩ := h.shadow i ct m; ⟨l, pid, b, K, f.sub x⟩) id
  · simp only [Shut, m, true_and, not_forall, not_not] at n
    obtain ⟨l, u, x⟩ := n
    rcases f.new _ u with u | u
    · exact (h.done _ _ p _ _ (c.made_of_unlock u x).2 fun z => z.2 l u x).mono f.sub f.ready
    · exact u _ _ _ _ _ x
  · obtain ⟨S, b, K, ct, h₁, h₂, h₃⟩ := h.summed _ _ _ m
    exact ⟨S, b, K, ct, h₁.mono f.sub, h₂.mono f.sub, h₃⟩
  · refine f.count.elim (fun e => ?_) id
    obtain ⟨D, h₁, h₂, h₃⟩ := h.count
    exact ⟨D, e.trans h₁, h₂.trans f.attempts, fun x m => (h₃ x m).imp fun _ => (f.sub ·)⟩
  · exact ((h.records i).mono fun y m => ⟨m.1.imp fun _ m => m.mono f.sub, fun n => (m.2 n).mono f.sub f.ready⟩).acts (f.acts i) fun _ _ _ d => d
end Ogive.Pairs.Sym
