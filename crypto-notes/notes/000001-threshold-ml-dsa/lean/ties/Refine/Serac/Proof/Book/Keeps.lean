import Refine.Serac.Proof.Book.Base
/-! # The start, the calls of other parties, and the steps that drop -/
noncomputable section
namespace Refine.Serac.Model
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Classical Function
open _root_.MoulinCores (Book Call Act Item Hold Request Program Phase Code Counts Name Split)
open Refine.NunatakCores (Ident Stand)
variable {π : MoulinCores.Profile} {η : Naming π} {sh : key.Share} {j : π.Party} {C : Finset π.Party} {N : Counts} {B B' : Book π}
  {φ : Type} {ρ : φ → Flying} {m : Memory φ} {w : Option (ℕ × order.Order)}

/-- B' holds at j what B holds. -/
structure Same (j : π.Party) (B B' : Book π) : Prop where
  key : B.keyed → B'.keyed ∧ B'.key = B.key
  requests : ∀ (n : ℕ) r, B.requests[n]? = some r → B'.requests[n]? = some r
  fields : B'.status j = B.status j ∧ B'.held j = B.held j ∧ B'.phase j = B.phase j ∧ ∀ a, B'.releases a j = B.releases a j
theorem Same.reads (s : Same j B B') (r : InBook η sh j ρ m w B) : InBook η sh j ρ m w B' := by
  obtain ⟨s1, s2, s3, s4⟩ := s.fields
  have g : Grows j B B' := ⟨s.key, fun n h => s1 ▸ h, s.requests⟩
  refine ⟨g.keyed r.key, r.apart, r.bound, r.locked, fun h hh b => ?_, fun x hx => ⟨g.born (r.kits x hx).1, s2 ▸ (r.kits x hx).2⟩,
    fun x hx b => g.born (r.pools x hx b), fun a ha => g.open (r.attempts a ha) (by rw [s3]) (s4 _), fun x hx => ?_⟩
  · obtain ⟨a, c, d⟩ := r.items h hh b
    exact ⟨g.named a, s2 ▸ c, d⟩
  · obtain ⟨a, b, c⟩ := r.work x hx
    exact ⟨a, b, fun e => let ⟨p, q, u, v⟩ := c e
      ⟨⟨s.requests _ _ p.1, s1 ▸ p.2⟩, s2 ▸ q, fun z hz => ⟨g.named (u z hz).1, (u z hz).2⟩, v⟩⟩
theorem same_of (k : B'.key = B.key) (k' : B'.keyed = B.keyed) (q : B'.requests = B.requests) (a : B'.status j = B.status j)
    (b : B'.held j = B.held j) (c : B'.phase j = B.phase j) (d : ∀ x, B'.releases x j = B.releases x j) : Same j B B' :=
  ⟨fun h => ⟨k' ▸ h, k⟩, fun _ _ h => q ▸ h, a, b, c, d⟩
theorem Same.rfl : Same j B B := same_of _root_.rfl _root_.rfl _root_.rfl _root_.rfl _root_.rfl _root_.rfl fun _ => _root_.rfl

theorem act_same {pk n r} {x : Act π} (h : ¬ Moves j (.act n x)) : Always (fun o => Same j B o.2) (B.act C N pk n r x) := by
  have up : ∀ {l : π.Party} (h : ¬ l = j) {a b : Name} {v}, update B.releases a (update (B.releases a) l v) b j = B.releases b j := by
    intro l h a b v
    by_cases e : b = a <;> simp [e, Ne.symm h]
  cases x <;> simp only [Moves] at h <;> simp only [Book.act]
  all_goals repeat' first
    | refine always_vault.2 fun _ => ?_
    | simp only [always_map, always_pure, always_bind, always_hash, Common.challengeOf, Common.digest]
    | split
  all_goals apply same_of <;> simp [Book.pass, Book.close, Book.mark, Book.setPhase, Book.setStatus, h, Ne.symm, up]
theorem step_same {x : Call π} (h : ¬ Moves j x) : Always (fun o => Same j B o.2) (Book.step C N x B) := by
  cases x with
  | key =>
    simp only [Book.step]
    split_ifs with k
    · exact Same.rfl
    · simp only [always_map]
      exact fun _ => ⟨fun h => absurd h k, fun _ _ h => h, rfl, rfl, rfl, fun _ => rfl⟩
  | propose r => exact ⟨fun h => ⟨h, rfl⟩, fun n q e => by
      show (B.requests ++ [r])[n]? = _
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e], rfl, rfl, rfl, fun _ => rfl⟩
  | act n x =>
    simp only [Book.step]
    split
    · exact act_same h
    · exact Same.rfl
  | drop l y =>
    simp only [Book.step, always_pure]
    split <;> first | exact Same.rfl | (apply same_of <;> simp [Book.close, Book.mark, Book.setPhase, Ne.symm h])
  | restart l =>
    simp only [Book.step, always_pure]
    apply same_of <;> simp [Ne.symm h]

theorem empty_reads (k : B.keyed) (e : ∃ k ∈ B.key, k.pk.encode = bytes sh.group.pk.val) : InBook η sh j ρ {} none B := by
  refine ⟨⟨k, e⟩, by simp [Memory.Apart, Memory.names, Memory.keys], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp

/-- Memory under another reading of flights. -/
def remap {ψ : Type} (f : φ → ψ) (m : Memory φ) : Memory ψ :=
  ⟨m.items, m.kits, m.pools, m.attempts.map fun a => ⟨a.key, a.signers, a.names, a.data, a.flight.map f⟩⟩
theorem remap_reads : InBook η sh j ρ m w B ↔ InBook η sh j id (remap ρ m) w B := by
  have keys : (remap ρ m).keys = m.keys := by simp [remap, Memory.keys]
  have apart : (remap ρ m).Apart ↔ m.Apart := by unfold Memory.Apart; rw [keys]; rfl
  have holds : hold η sh id (remap ρ m) w = hold η sh ρ m w := by
    funext s
    cases s <;> simp [hold, remap]
  have opens : ∀ a : Opened φ, Open η sh j id B ⟨a.key, a.signers, a.names, a.data, a.flight.map ρ⟩ ↔ Open η sh j ρ B a := fun a => by
    have : a.flight = none ∨ ∃ f, a.flight = some f := by cases a.flight <;> simp
    constructor <;> rintro ⟨p, q, r, s⟩ <;> refine ⟨p, q, r, ?_⟩ <;> rcases this with e | ⟨f, e⟩ <;> simpa [e] using s
  constructor <;> intro r
  · refine ⟨r.key, apart.2 r.apart, keys ▸ r.bound, r.locked, holds ▸ r.items, r.kits, r.pools, fun a ha => ?_, fun x hx => ?_⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      exact (opens b).2 (r.attempts b hb)
    · obtain ⟨a, b, c⟩ := r.work x hx
      exact ⟨a, b, fun e => let ⟨p, q, u, v⟩ := c e; ⟨p, q, u, v⟩⟩
  · refine ⟨r.key, apart.1 r.apart, keys ▸ r.bound, r.locked, holds ▸ r.items, r.kits, r.pools,
      fun a ha => (opens a).1 (r.attempts _ (List.mem_map_of_mem ha)), fun x hx => ?_⟩
    obtain ⟨a, b, c⟩ := r.work x hx
    exact ⟨a, b, fun e => let ⟨p, q, u, v⟩ := c e; ⟨p, q, u, v⟩⟩

theorem keeps_holds : Keeps := fun _ _ _ _ _ _ _ =>
  ⟨fun _ _ => ⟨empty_reads, fun _ _ _ r h => Always.mono (fun _ s => s.reads r) (step_same h)⟩, fun p _ => by
    rw [remap_reads, show remap flying (memory id p) = memory flying p by simp [remap, memory, openedOf]]⟩

/-- With no locked item, the batch in work may be forgotten. -/
theorem InBook.rest (r : InBook η sh j ρ m w B) (h : ∀ x ∈ m.items, x.state ≠ .locked) : InBook η sh j ρ m none B := by
  refine ⟨r.key, r.apart, r.bound, fun x hx e => absurd e (h x hx), fun x hx b => ?_, r.kits, r.pools, r.attempts, by simp⟩
  obtain ⟨a, c, d⟩ := r.items x hx b
  refine ⟨a, fun y hy => (c y hy).trans ?_, d⟩
  have := h x hx
  cases e : x.state <;> simp_all [hold]
theorem fails (r : InBook η sh j ρ m none B) {n : ℕ} (s : B.status j n = .joined) :
    InBook η sh j ρ m none ((B.mark j (B.held j · = some (.locked n)) .dropped).setStatus j n .failed) := by
  set B' := (B.mark j (B.held j · = some (.locked n)) .dropped).setStatus j n .failed
  have g : Grows j B B' := ⟨fun h => ⟨h, rfl⟩, fun k h => by
    have : k ≠ n := fun e => by simp [e, s] at h
    simpa [B', Book.setStatus, Book.mark, this] using h, fun _ _ h => h⟩
  have held : ∀ y v, B.held j y = some v → v ≠ .locked n → B'.held j y = some v := fun y v e ne => by
    simp [B', Book.setStatus, Book.mark, e, ne]
  refine ⟨g.keyed r.key, r.apart, r.bound, r.locked, fun h hh b => ?_, fun x hx => ⟨g.born (r.kits x hx).1, held _ _ (r.kits x hx).2 (by simp)⟩,
    fun x hx b => g.born (r.pools x hx b), fun a ha => g.open (r.attempts a ha) rfl rfl, by simp⟩
  obtain ⟨a, c, d⟩ := r.items h hh b
  refine ⟨g.named a, fun y hy => held _ _ (c y hy) ?_, d⟩
  cases e : h.state with
  | free => simp [hold]
  | locked => simpa using r.locked h hh e
  | bound x => rcases hold_bound (η := η) (sh := sh) (ρ := ρ) (m := m) (w := none) x with p | p <;> simp [p]

theorem drops_holds : Drops := by
  intro π η sh j C N B φ ρ m w f r
  refine ⟨takes_closes f r (thins_closeFlights r.tied), fun x => takes_closes f r (thins_dropNamed r.tied x), fun x hx => ?_,
    ⟨trivial, empty_reads r.key.1 r.key.2⟩⟩
  obtain ⟨t, same, free⟩ := thins_fail r.tied
  have r' : InBook η sh j ρ m.fail none B := by
    have := r.thin f t
    rw [show m.keys.filter (· ∉ m.fail.keys) = [] by simp [Memory.keys, same]] at this
    exact this.rest free
  unfold asSigner
  split_ifs with s
  · obtain ⟨e, q⟩ := ((r.work x hx).2.2 s).joined
    obtain ⟨-, k, hk, -⟩ := r.key
    simp only [Takes, Book.step, Option.mem_def.1 hk, e, Book.act, if_pos q, always_map, always_pure]
    exact ⟨rfl, fails r' q⟩
  · exact r'

end Refine.Serac.Model
