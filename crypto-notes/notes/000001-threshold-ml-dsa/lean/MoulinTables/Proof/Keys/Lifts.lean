import MoulinTables.Proof.Keys.Gains
import MoulinTables.Proof.Keys.Bound
import MoulinTables.Proof.Keys.Sum
import MoulinCores.Proof.Quantum.Hosts

/-! # The game and the forger around a quantum adversary, for one key and for many -/
noncomputable section
namespace MoulinTables.Keys
open Common Common.KeyOnly Common.Ladder Function Classical Quantum.Lifting
open MoulinCores (Costs costs_iff costs_read Hosts bits)
open MoulinCores.Gained

/-- The book with the state of the simulator. -/
@[reducible] def Inner : Setup → Type
  | .three p .. => Book p × Sim p × List Bytes × Table | .two p .. => Two.Book p × Two.Sim p × List Bytes × Table
def inner₀ : (s : Setup) → Inner s | .three .. => ({}, {}, [], fun _ => none) | .two .. => ({}, {}, [], fun _ => none)
def table : (s : Setup) → Inner s → Table | .three .., u => u.2.2.2 | .two .., u => u.2.2.2
def Fine : (s : Setup) → Inner s → Prop | .three .., u => Counted.Short u.1 | .two .., u => u.1.Short
/-- One move of the honest preparers over the simulator. -/
def move (k : Public) : (s : Setup) → (x : s.Call) → Inner s → P (s.Reply x × Inner s)
  | .three p C C' Q, x, u => (fun r => (r.1.1, r.1.2, r.2)) <$> (Book.step C C' Q x u.1).serve (simHost (bare p) k) u.2
  | .two p C C' Q, x, u => (fun r => (r.1.1, r.1.2, r.2)) <$> (Two.Book.step C C' Q x u.1).serve (simHost (Two.bare p) k) u.2
def joined (s : Setup) (k : Public) : (x : Bytes ⊕ s.Call) → Inner s → P (Two (fun _ => Out) s.Reply x × Inner s)
  | .inl x, u => (·, u) <$> read (table s u) x
  | .inr x, u => move k s x u
theorem forger_eq : ∀ (s : Setup) (A : s.Adversary) (k : Public), s.forger A k = Prod.fst <$> A.serve (joined s k) (inner₀ s)
  | .three p C C' Q, A, k => by
    show forger C C' Q A k = _
    rw [forger, toNma, serve_map, around, serve_serve_pair, Functor.map_map, Functor.map_map]
    congr 2
    funext x u
    rcases x with x | x
    · simp only [joined, table, MoulinTables.hash, serve_map, serve_call, KeyOnly.simHost, Functor.map_map]
    · rfl
  | .two p C C' Q, A, k => by
    show Two.forger C C' Q A k = _
    rw [Two.forger, toNma, serve_map, Two.around, serve_serve_pair, Functor.map_map, Functor.map_map]
    congr 2
    funext x u
    rcases x with x | x
    · simp only [joined, table, Two.hash, serve_map, serve_call, KeyOnly.simHost, Functor.map_map]
    · rfl
theorem fine₀ : ∀ s : Setup, Fine s (inner₀ s)
  | .three .. => fun _ _ _ e => nomatch e
  | .two .. => fun _ _ _ e => nomatch e
theorem move_kept (k : Public) : ∀ (s : Setup) (x : s.Call) (u : Inner s), Fine s u →
    Costs (fun _ => 1) (move k s x u) 544 ∧ Leaves (Fine s ·.2) (move k s x u)
  | .three p C C' Q, x, u, i => by
    have := step_three C C' Q (c := Counted.price) (j := 1) (a := 0) (b := 0) (n := 544) (fun _ => le_rfl) (fun _ _ _ => le_rfl)
      (fun _ _ _ => le_rfl) (fun x => by cases x <;> simp [Counted.price]) le_rfl x i
    exact ⟨(Costs.serve (Counted.costs_simHost k) this.1 _).map, leaves_mapped (leaves_serve this.2 _ _) fun _ h => h⟩
  | .two p C C' Q, x, u, i => by
    have := step_two C C' Q (c := Two.price) (j := 1) (u := 0) (n := 544) (fun _ => le_rfl) (fun _ _ _ => le_rfl) le_rfl
      (fun x => by cases x <;> simp only [Two.price] <;> omega) x i
    exact ⟨(Costs.serve (Two.costs_simHost k) this.1 _).map, leaves_mapped (leaves_serve this.2 _ _) fun _ h => h⟩
theorem joined_keeps (s : Setup) (k x u) (i : Fine s u) : Leaves (Fine s ·.2) (joined s k x u) := by
  rcases x with x | x
  exacts [leaves_mapped (leaves_any _) fun _ _ => i, (move_kept k s x u i).2]
theorem calls_won (s : Setup) (key : Key) (a t) : Law.Calls (fun _ => true) (won s key a t) 4 :=
  costs_iff.1 (Costs.bind (Costs.of_calls (Prog.Calls.accepts Prog.Calls.call_one 55 _ _ _)) (fun _ => Costs.pure _ 0) (by omega))

/-- `hosts_served`, for a host whose costs hold on an invariant. -/
theorem hosts_kept {X α J β K σ : Type} {R : X → Type} {F : Quantum.Attacker Unit (Bytes ⊕ X) (Two (fun _ => Out) R) α} {q d h m n w : ℕ}
    (sends : Sends Sum.isLeft F.shadow m) {G : Prog (Bytes ⊕ X) (Two (fun _ => Out) R) α → J → P β} (first : J → P K)
    (host : K → (x : Bytes ⊕ X) → σ → P (Two (fun _ => Out) R x × σ)) (s₀ : σ) (last : α → K × σ → P β) (T : σ → Table) (I : σ → Prop)
    (no : (x : X) → R x) (i : I s₀) (keep : ∀ k x s, I s → Leaves (I ·.2) (host k x s))
    (hf : ∀ j, Law.Calls (fun _ => true) (first j) 0) (reads : ∀ k x s, host k (.inl x) s = (·, s) <$> read (T s) x)
    (costs : ∀ k x s, I s → Costs (fun _ => 1) (host k (.inr x) s) w) (hl : ∀ r s, Law.Calls (fun _ => true) (last r s) n)
    (e : ∀ A j, G A j = first j >>= fun k => A.serve (host k) s₀ >>= fun r => last r.1 (k, r.2)) : Hosts F q d h (w * m + n) G :=
  hosts_served sends first (fun k => cap I no (host k)) s₀ last T hf reads (fun k => costs_cap (costs k)) hl fun A j => by
    rw [e]; exact congrArg _ (funext fun k => by rw [serve_cap (no := no) (keep k) A s₀ i])

variable {G : ℕ} (s : Fin G → Setup) (g : Fin G)
/-- The other keys, with their secrets in the state. -/
def others (x : Bytes ⊕ (g : Fin G) × (s g).Call) (u : (Fin G → Key) × States s) :
    Prog (Bytes ⊕ (s g).Call) (Two (fun _ => Out) (s g).Reply) (Two (fun _ => Out) (fun x => (s x.1).Reply x.2) x × (Fin G → Key) × States s) :=
  (fun r => (r.1, u.1, r.2)) <$> cap (AllShort s) (refuseAll s) (otherHost s g u.1) x u.2
theorem atKey_wrapped (A : Keyed s) : atKey s g A =
    wrapped ((·, fun g => (s g).start) <$> sample (each G fun _ => ideal Stock.key)) (others s g) (fun a _ => pure a.2) A := by
  rw [atKey_eq, wrapped, bind_map_left]
  refine congrArg _ (funext fun key => ?_)
  rw [serve_cap (no := refuseAll s) (other_keeps s g key) A _ fun g => short_start _]
  exact (map_eq_pure_bind ..).trans (Quantum.Lifting.carried (fun k => cap (AllShort s) (refuseAll s) (otherHost s g k)) key A _ fun a _ => pure a.2)
variable {A : Keyed s} {m : ℕ} {v : Gains}
theorem others_forward : KeyOnly.Forwards (others s g) Sum.isLeft Sum.isLeft := by
  rintro (x | c) u h
  · exact ⟨.inl x, id, rfl, rfl⟩
  · cases h
theorem atKey_bounds (sends : Sends Sum.isLeft (fun _ : Unit => A) m) (h : v.Bounds Sum.isLeft fun _ : Unit => A) :
    (v.under (fun k => k) (544 * m + 0)).Bounds Sum.isLeft fun _ : Unit => atKey s g A := by
  rw [atKey_wrapped]
  have : Nonempty ((Fin G → Key) × States s) := ⟨0, fun g => (s g).start⟩
  refine bounds_wrapped (e := 0) (last := fun (a : Fin G × Bytes × Sig) _ => pure a.2) (by exact fun _ => trivial) (others_forward s g) sends ?_
    (fun _ _ => trivial) h
  rintro (x | x) B hx
  · exact absurd rfl hx
  · exact spends_of_costs (costs_cap (costs_other s g (j := 1) (fun _ => le_rfl) le_rfl (fun _ => Nat.zero_le _) _) x _).map
theorem atKey_sends (sends : Sends Sum.isLeft (fun _ : Unit => A) m) : Sends Sum.isLeft (fun _ : Unit => atKey s g A) (1 * m + 0) := by
  rw [atKey_wrapped]
  refine sends_wrapped (e := 0) (last := fun (a : Fin G × Bytes × Sig) _ => pure a.2) (fun _ => trivial) (others_forward s g) sends ?_
    fun _ _ => trivial
  rintro (x | x) B hx
  · exact absurd rfl hx
  · exact spends_of_costs (costs_cap (costs_other s g (j := 0) (fun _ => le_rfl) (by omega) (fun _ => le_rfl) _) x _).map

end MoulinTables.Keys

namespace MoulinTables
open Common Common.KeyOnly Common.Ladder Function Classical Quantum.Lifting Keys
open MoulinCores (Costs costs_read Hosts bits)

theorem quantumHosts : QuantumHosts := by
  intro s F q d h m sends
  have all {β : Type} (last : Bytes × Sig → Public × _ → P β) (n) (hl : ∀ r u, Law.Calls (fun _ => true) (last r u) n) {G}
      (e : ∀ A k, G A k = A.serve (joined s k) (inner₀ s) >>= fun r => last r.1 (k, r.2)) : Hosts F q d h (544 * m + n) G :=
    hosts_kept sends pure (joined s) _ last (table s) (Fine s) (refuse s) (fine₀ s) (joined_keeps s) (fun _ => trivial) (fun _ _ _ => rfl)
      (fun k x u i => (move_kept k s x u i).1) hl e
  have hk (y) : (World.rom.hash y).Calls (fun _ => true) 1 := ⟨le_rfl, fun _ => trivial⟩
  have e : s.forger = fun A k => Prod.fst <$> A.serve (joined s k) (inner₀ s) := funext fun A => funext (forger_eq s A)
  rw [e]
  exact ⟨hosts_kept sends (fun _ => sample (ideal Stock.key)) (oneHost s) s.start (fun a u => won s u.1 a u.2) (fun _ _ => none) (Keys.Short s) (refuse s)
      (short_start s) (oneHost_keeps s) (fun _ _ _ => trivial) (fun _ _ _ => rfl) (fun k x u i => (whole_kept k 1 s x u i).1)
      (fun a u => calls_won s u.1 a u.2) fun A _ => game_whole s A,
    all (fun a _ => pure a) 0 (fun _ _ => trivial) fun _ _ => rfl,
    all (fun r u => accepts World.rom.hash 55 (.of u.1.1 u.1.2) r.1 r.2) 4
      (fun _ _ => law_calls (calls_accepts (c := 1) _ _ _ hk _)) fun A k => Law.map_bind Prod.fst (A.serve (joined s k) _) _,
    all (fun r u => (fun x : Bytes × Vec 6 (ZMod 16) × (Fin 256 → ℤ) => (x.1, x.2.1, r.2.z)) <$> recompute World.rom.hash (.of u.1.1 u.1.2) r.1 r.2) 3
      (fun _ _ => Law.calls_map.2 (law_calls (calls_recompute (c := 1) _ _ _ hk)))
      fun A k => Law.map_bind Prod.fst (A.serve (joined s k) _) _⟩

theorem quantumKeyed (h₀ : AnyGains) : QuantumKeyed := by
  intro G s F q d h m sends B
  refine ⟨⟨?_, fun g => ?_⟩, fun W a ok caps hq hd hh hm => ?_⟩
  · refine hosts_kept sends (fun _ => sample (each G fun _ => ideal Stock.key)) (allHost s) (fun g => (s g).start)
      (fun r u => won (s r.1) (u.1 r.1) r.2 (u.2 r.1)) (fun _ _ => none) (AllShort s) (refuseAll s) (fun _ => short_start _) (all_keeps s)
      (fun _ _ _ => trivial) (fun _ _ _ => rfl) (fun k x u i => (whole_kept _ 1 _ _ _ (i x.1)).1.map) (fun _ _ => calls_won _ _ _ _)
      fun A _ => gameKeyed_eq s A
  · refine hosts_kept (n := 0) (K := Public × (Fin G → Key)) sends (fun k => (k, ·) <$> sample (each G fun _ => ideal Stock.key))
      (fun k x (u : States s × Inner (s g)) => (fun r => (r.1.1, r.1.2, r.2)) <$> (otherHost s g k.2 x u.1).serve (joined (s g) k.1) u.2)
      (fun g => (s g).start, inner₀ (s g)) (fun r _ => pure r.2) (fun u => table (s g) u.2) (fun u => AllShort s u.1 ∧ Fine (s g) u.2) (refuseAll s)
      ⟨fun _ => short_start _, fine₀ _⟩ (fun k x u i => ?_) (fun _ _ _ => trivial) (fun k x u => ?_) (fun k x u i => ?_) (fun _ _ => trivial)
      fun A k => ?_
    · refine leaves_mapped (P := fun r => AllShort s r.1.2 ∧ Fine (s g) r.2) ?_ fun _ h => h
      have keep := other_keeps s g k.2 x u.1 i.1
      generalize otherHost s g k.2 x u.1 = o at keep
      have f := i.2
      generalize u.2 = t at f
      induction o generalizing t with
      | ret r => exact ⟨keep, f⟩
      | draw l c ih => exact fun b => ih b (keep b) t f
      | ask y c ih => exact leaves_then (joined_keeps _ _ y t f) fun r j => ih r.1 (keep r.1) r.2 j
    · simp only [otherHost, serve_map, serve_call, Keys.joined, Functor.map_map]
    · refine (Counted.serve_kept (I := Fine (s g)) (c := fun y => if Sum.isLeft y then 1 else 544) ?_
        (costs_other s g (j := 1) (fun _ => le_rfl) le_rfl (fun _ => le_rfl) _ x _ i.1) _ i.2).map
      rintro (y | y) t j
      · exact ⟨(costs_read _ _).map, joined_keeps _ _ _ _ j⟩
      · exact move_kept _ _ y t j
    · simp only [B, forger_eq, atKey_eq, serve_seq, serve_sample, serve_map, serve_serve_pair, _root_.map_bind, bind_map_left, Functor.map_map]
      simp only [map_eq_pure_bind]
  · refine (eachKey G s (F.shadow ())).1.trans (Finset.sum_le_sum fun g _ => ?_)
    have adv : 0 ≤ World.rom.nma65 true (B g (F.shadow ())) := ENNReal.toReal_nonneg
    have b := MoulinCores.Join.bits_pos 512
    have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    let n : ℝ := 2 ^ 18 * (m + 1) + 544 * m
    have e := h₀ (s g) (atKey s g (F.shadow ())) ((Gains.quantum q d h).under (fun k => k) (544 * m + 0)) m
      (World.rom.nma65 true (B g (F.shadow ())) + (2 * √(2 * (d + h) * (q + h)) + n) ^ 2 * (q + h + n) * bits 512 + bits 512) (ok g)
      (atKey_bounds s g sends ((Hop.meets _ _ _ _ _).2 F q d h caps)) (by simpa using atKey_sends s g sends) (by positivity)
      (le_of_eq (by
        simp only [Gains.quantum, Gains.under, n, B]
        norm_num
        ring))
    refine e.trans (le_trans (le_of_eq ?_) (boundAt_le (ok g) a (n := n) (W := W) (Nat.cast_nonneg q) (Nat.cast_nonneg d)
      (Nat.cast_nonneg h) (by simp only [n]; linarith) (by exact_mod_cast hq) (by exact_mod_cast hd) (by exact_mod_cast hh)
      (by have : (2 ^ 19 * (m + 1) : ℝ) ≤ W := by exact_mod_cast hm
          simp only [n]; linarith) adv))
    congr 1 <;> simp only [Gains.quantum, Gains.under, n] <;> push_cast <;> ring_nf

end MoulinTables
