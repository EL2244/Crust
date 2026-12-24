import Refine.RimeWider.Witness.Rounds
import Refine.RimeWider.Proof.Named.Carries
/-! # Key generation of the translated calls runs to a certified record -/
noncomputable section
namespace Refine.RimeWider.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first unpackAt Picked)
open Rime (Strings gaussianSample xorBytes)
open Rime.Live (fine)
open AllLive (coef)
attribute [local irreducible] gaussianSample Rime.cells AllLive.Row.choose w1Encode Common.sampleInBall fine
open Aeneas.Std.alloc.vec (Vec)

/-- Steps that each keep a property give a run of n steps. -/
theorem chain {σ β : Type} [Inhabited β] {P : ℕ → σ → Prop} {Q : ℕ → σ → β → σ → Prop} {s : σ} (h : P 0 s) : ∀ n,
    (∀ k < n, ∀ x, P k x → ∃ b x', Q k x b x' ∧ P (k + 1) x') →
      ∃ (y : ℕ → σ) (b : ℕ → β), y 0 = s ∧ (∀ k < n, Q k (y k) (b k) (y (k + 1))) ∧ P n (y n)
  | 0, _ => ⟨fun _ => s, default, rfl, fun _ k => absurd k (Nat.not_lt_zero _), h⟩
  | n + 1, step => by
    obtain ⟨y, b, y0, run, last⟩ := chain h n fun k hk => step k (by omega)
    obtain ⟨c, x, e, p⟩ := step n (by omega) _ last
    refine ⟨Function.update y (n + 1) x, Function.update b n c, by rw [Function.update_of_ne (by omega), y0], fun k hk => ?_,
      by rwa [Function.update_self]⟩
    rw [Function.update_of_ne (a := k) (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with c | rfl
    · rw [Function.update_of_ne c.ne, Function.update_of_ne (by omega)]; exact run k c
    · rwa [Function.update_self, Function.update_self]

variable {ρ : Row}
/-- The entries of round r. -/
def entries₀ (ρ : Row) (r : ℕ) : List Bytes := ρ.parties.map fun j => zeros (len ρ r j + 4627)
theorem entries_length (r : ℕ) : (entries₀ ρ r).length = ρ.N := by rw [entries₀, List.length_map, Row.parties, List.length_range']
theorem entries_get (r : ℕ) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ ρ.N) : (entries₀ ρ r)[j - 1]! = zeros (len ρ r j + 4627) := by
  rw [getElem!_pos _ _ (by rw [entries_length]; omega)]
  simp only [entries₀, Row.parties, List.getElem_map, List.getElem_range', show 1 + 1 * (j - 1) = j by omega]
theorem relay₀ (d : Description) (hd : d.ρ = ρ) {n : ℕ} (hn : n < 8) (opens : ∀ u : Run, u.d = d → u.replies = replies₀ ρ 7 →
    ∀ j ∈ ρ.parties, u.Opens (toy ρ) j) : Relay.step (toy ρ) ⟨d, replies₀ ρ n⟩ (entries₀ ρ (n + 1)) =
      .ok (reply₀ ρ (n + 1), ⟨d, replies₀ ρ (n + 1)⟩) := by
  subst hd
  have r : (Relay.seen ⟨d, replies₀ d.ρ n⟩).round = n + 1 := by simp [Relay.seen, Run.round, replies₀]
  have f : (entries₀ d.ρ (n + 1)).flatten = reply₀ d.ρ (n + 1) := by rw [entries₀, ← List.flatMap_def, flatMap_zeros]; rfl
  have g : replies₀ d.ρ n ++ [reply₀ d.ρ (n + 1)] = replies₀ d.ρ (n + 1) := by
    simp only [replies₀, List.range'_1_concat, List.map_append, Nat.add_comm 1 n]; rfl
  refine need_then ⟨entries_length _, by rw [r]; omega⟩ (need_then (fun j hj => ?_) (ok_then (blame_ok fun j hj k => ?_) ?_))
  · have := mem_parties.1 hj
    rw [entries_get (ρ := d.ρ) _ this.1 this.2]
    exact ⟨hj, by rw [r]; omega, by rw [r]; exact List.length_replicate, rfl⟩
  · obtain rfl : n = 6 := by omega
    exact opens _ rfl (by rw [f]; exact g) j hj
  · rw [f, g]; rfl
theorem reply_last : (reply₀ ρ 8).length = 4627 * ρ.N := by
  simp [reply₀, Row.entryAt, Row.bodyLen, Nat.mul_comm]
variable (h : Calm ρ)
include h
theorem len_le (r j : ℕ) : len ρ r j ≤ 2 ^ 28 := by
  have n := h.sizes.1
  have t := tame h.listed
  have g := t.grid
  have a (l) : (ρ.held (toy ρ) l).length ≤ 735471 := (held_length h.listed l).trans t.counts.1
  have s : ρ.sent (toy ρ) j (ρ.N + 1) ≤ 10 * 735471 := by
    refine (List.sum_le_card_nsmul _ 735471 fun x hx => ?_).trans (by simp [n])
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
    exact (List.length_filter_le ..).trans (a l)
  have := a j
  unfold len Row.bodyLen
  split <;> omega
theorem entries_owned (r : ℕ) : owned (toVecs (entries₀ ρ r)).deref.val = entries₀ ρ r :=
  toVecs_owned (by rw [entries_length, h.sizes.1]; norm_num) fun b hb => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hb
    have := len_le h r j
    rw [List.length_replicate]; omega
theorem checked₀ (h9 : ρ ∈ nine) : checkRecord (toy ρ) (descr ρ) (rec₀ ρ (64 * ρ.N)) (zeros 64 ++ reply₀ ρ 8) = .ok (group₀ ρ) :=
  ok_then (describe₀ h h9) (ok_then (comesFrom₀ h.listed (H_mute ..)) (need_then
    (by rw [List.length_append, List.length_replicate, reply_last]; rfl) (need_then (fun _ _ => rfl) (on₀ h.listed))))

theorem keys_run (h9 : ρ ∈ nine) (H : Refines) : KeysRun := by
  let _ := outside (toy ρ)
  have C := computes (sized ρ)
  obtain ⟨R, M, G, -, -⟩ := H (toy ρ) C
  have n := h.sizes.1
  have g := (tame h.listed).grid
  have hd : bytes (toVec (descr ρ)).deref.val = descr ρ := deref_bytes (toVec_bytes (by rw [descr_length h]; norm_num))
  have hr : bytes (toVec (rec₀ ρ (64 * ρ.N))).val = _ := toVec_bytes (by rw [rec_length h.listed]; omega)
  have hc : bytes (toVec (zeros 64 ++ reply₀ ρ 8)).val = _ :=
    toVec_bytes (by rw [List.length_append, List.length_replicate, reply_last]; omega)
  generalize (toVec (descr ρ)).deref = d at hd
  generalize toVec (rec₀ ρ (64 * ρ.N)) = record at hr
  generalize toVec (zeros 64 ++ reply₀ ρ 8) = certificate at hc
  have hm (k : ℕ) := entries_owned h (k + 1)
  generalize e : (fun k => toVecs (entries₀ ρ (k + 1))) = m
  replace hm (k : ℕ) : owned (m k).deref.val = entries₀ ρ (k + 1) := e ▸ hm k
  obtain ⟨y₀, e0, h0⟩ := gives (G.new d (served ρ _)) (b := ⟨d₀ ρ, []⟩) (by rw [hd, describe₀ h h9]; rfl)
  obtain ⟨y, q, rfl, rounds, -⟩ := chain (P := fun k x => R.relay x ⟨d₀ ρ, replies₀ ρ k⟩) (Q := fun k x b x' =>
      keygen.Relay.impl.round x (m k).deref = ok (.Ok b, x') ∧ Same b (reply₀ ρ (k + 1))) h0 8
    fun k hk x hx => by
      obtain ⟨b, x', e, p, r⟩ := moves (G.round x _ (m k).deref hx) (by
        rw [hm]; exact relay₀ (d₀ ρ) rfl hk fun u e1 e2 j hj => Seen.opens (β := false) (i := u.i) ⟨e1, rfl, e2⟩ hj)
      exact ⟨b, x', ⟨e, p⟩, r⟩
  obtain ⟨z, ez, -⟩ := gives (M.check d record.deref certificate.deref (served ρ _))
    (by rw [hd, deref_bytes hr, deref_bytes hc]; exact checked₀ h h9)
  refine ⟨_, toy ρ, C, d, y, q, m, record, certificate, z, e0, fun k hk => (rounds k hk).1, ez, ?_, fun l hl => ?_⟩
  · have := congrArg List.length (hm 0)
    rwa [owned, List.length_map, deref_val, entries_length, n] at this
  obtain ⟨i, hi⟩ := word16 (n := l + 1) (by omega)
  have ip : i.val ∈ ρ.parties := mem_parties.2 (by omega)
  have asked (k : ℕ) (hk : k < 8) : bytes (q k).deref.val = reply₀ ρ (k + 1) := deref_bytes (rounds k hk).2
  have sent (k : ℕ) {v : Vec U8} (hv : Same v (zeros (len ρ (k + 1) i.val + 4627))) : v = (m k).val[l]! := same_vec hv (by
    have := hm k
    rw [deref_val] at this
    rw [owned_get this (by rw [entries_length]; omega), ← entries_get _ (by omega) (by omega), hi]; rfl)
  obtain ⟨u₀, s0, a0⟩ := start₀ h ip h9 (bytes (toArray 32#usize (zeros 32)).val)
  obtain ⟨⟨x₀, m0⟩, r0, p0, b0⟩ := gives (G.start (toArray _ (seedOf i.val)) i d (toArray _ (zeros 32)) (served ρ _))
    (by rw [hd, toArray_bytes (N := 64#usize) (b := seedOf i.val) List.length_replicate]; exact s0)
  obtain ⟨x, -, rfl, steps, u, p, a⟩ := chain (β := Unit) (P := fun k x => ∃ u, R.run x u ∧ At false ρ i.val k u) (Q := fun k x _ x' =>
      x.reply (q k).deref = ok (.Ok (.Send x' (m (k + 1)).val[l]!))) ⟨u₀, p0, a0⟩ 7
    fun k hk x ⟨u, p, a⟩ => by
      obtain ⟨u', e, a'⟩ := step₀ (β := false) h ip h hk a
      obtain ⟨o, eo, ho⟩ := gives (G.reply x u (q k).deref p (by simp [a.d, d₀])) (by rw [asked k (by omega)]; exact e)
      cases o with
      | Send x' v => exact ⟨(), x', sent (k + 1) ho.2 ▸ eo, u', ho.1, a'⟩
      | Done => exact ho.elim
  obtain ⟨w, e⟩ := last₀ ip a
  obtain ⟨o, eo, ho⟩ := gives (G.reply _ u (q 7).deref p (by simp [a.d, d₀])) (by rw [asked 7 (by omega)]; exact e)
  cases o with
  | Send => exact ho.elim
  | Done s r c =>
    rw [same_vec ho.2.1 hr, same_vec ho.2.2 hc] at eo
    rw [sent 0 (v := m0) b0] at r0
    exact ⟨i, hi, _, _, x, s, r0, fun k hk => Heads.on_reply_of (steps k hk), Heads.on_reply_of eo⟩
end Refine.RimeWider.Witness
