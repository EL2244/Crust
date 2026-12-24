import Refine.GyreHelpedBatch.Witness.HashedSigns
/-! # With the keys shown, signers take and sign with no hand-off -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed.Witness
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open _root_.GyreHelped.Engine.Witness (Goes Must Prg KeyDone DrawsKey Off relayKey Fix)
open Refine.GyreHelped.Witness (Can)
open Refine.GyreHelpedBatch.Play.Witness (calm calm_ok calm_off cooked nothing tables_support)
variable {c : Scene} {key : Keys c} {g : (z : Point) → z.V} {ω : Table c.p lock} {st : State c} {r : Run c.p} {pk : Rho × Vec 6 Fq}

theorem some_signer (c : Scene) : ∃ i : Fin c.N, i.val < c.T ∧ i ∉ c.Cs := by
  by_contra no
  have T := c.valid.1.2.1
  have := card_le_card (s := univ.map (Fin.castLEEmb T)) (t := c.Cs) fun a ha => by
    obtain ⟨b, -, rfl⟩ := mem_map.1 ha
    exact not_not.1 fun n => no ⟨_, b.2, n⟩
  rw [card_map, card_univ, Fintype.card_fin] at this
  exact absurd c.few.2.1 (not_lt.2 this)
theorem below_cap {n : ℕ} (h : n ≤ 2 ^ 12) : n < 2 ^ 255 := h.trans_lt (Nat.pow_lt_pow_right (by decide) (by decide))
variable (key g r pk) in
/-- Signer `i` holds the one nonce `ν` and no attempt. -/
def Ready (st : State c) (i : Fin c.N) (ν : Bytes) : Prop := ∃ s, Has g r pk st i s ∧ s.key.me = i ∧
  s.key.helper = (fun a => ofFn (key r (.inr i) (.inl a))) ∧ s.nonces = [ν] ∧ s.held = []
theorem Has.beside {i j : Fin c.N} {s} {st' : State c} (h : Has g r pk st j s) (b : Beside i st st') (n : j ≠ i) : Has g r pk st' j s :=
  let ⟨pub, y, e, h⟩ := h; ⟨pub, y, by rw [b.others j n]; exact e, h⟩
/-- What calls of signers keep. -/
structure Kept (st st' : State c) : Prop where
  record : st'.record = st.record
  flags : (st'.failed ↔ st.failed) ∧ (st'.void ↔ st.void)
  procs : st'.code.procs = st.code.procs
theorem Kept.next {st' st'' : State c} {i} (h : Kept st st') (b : Beside i st' st'') : Kept st st'' :=
  ⟨b.record.trans h.record, ⟨b.flags.1.trans h.flags.1, b.flags.2.trans h.flags.2⟩, b.procs.trans h.procs⟩
/-- Requests to signers. -/
def ToSigner : Query c → Prop | .inl ⟨.enrol .., _⟩ | .inl ⟨.nonce .., _⟩ | .inl ⟨.take .., _⟩ | .inl ⟨.round1 .., _⟩ => True | _ => False
variable [Wide] {K : Query c → Prop} (hK : ∀ q, ToSigner q → K q)
include hK
/-- The honest ones of the first `T` holders are made, and each gives a nonce. -/
theorem all_ready (hp : ∃ pub, IsPublic pub (c.setting r pk)) (hk : ∀ i ∉ c.Cs, ∃ share, holderKey GyreHelped.expand slots ω st.record i r = some (share, pk))
    (no : ∀ i, st.code.signers i r = none) (few : st.helpers ≤ 128 ∧ st.nonces = 0) : Reaches key g ω K st fun s => Kept st s ∧
      ∃ ν : ℕ → Bytes, (∀ p, (ν p).length = 64) ∧ ∀ i ∉ c.Cs, i.val < c.T → Ready key g r pk s i (ν i) := by
  have N := c.valid.1.2.2
  refine (Reaches.each (n := c.N) (fun m s => Kept st s ∧ s.helpers ≤ 128 + 2 * m ∧ s.nonces ≤ 2 * m ∧ ∀ i ∉ c.Cs,
    if i.val < m then ∃ ν, ν.length = 64 ∧ Ready key g r pk s i ν else s.code.signers i r = none) (fun j s ⟨k, h1, h2, h⟩ => ?_)
    ⟨⟨rfl, ⟨.rfl, .rfl⟩, rfl⟩, by omega, by omega, fun i _ => by simp [no]⟩).trans fun s ⟨k, _, _, h⟩ => .here ⟨k, ?_⟩
  · have lt := j.2
    by_cases hj : j ∈ c.Cs
    · refine .here ⟨k, by omega, by omega, fun i hi => ?_⟩
      have : i.val ≠ j.val := fun e => hi (Fin.ext e ▸ hj)
      simpa only [show i.val < j.val + 1 ↔ i.val < j.val by omega] using h i hi
    obtain ⟨share, e⟩ := hk j hj
    obtain ⟨s₁, y, e1, b1, has, me, pair, n0, h0, i0⟩ := enrols (key := key) (g := g) hj (by simpa using h j hj) (k.record ▸ e) hp (below_cap (by omega))
    obtain ⟨s₂, v, seed, e2, b2, has'⟩ := draws (key := key) (ω := ω) has n0 i0 (below_cap (by have := b1.counts.2; omega))
    refine .cons (q := code (.enrol j r)) (hK _ trivial) e1 rfl (.cons (q := code (.nonce j r)) (hK _ trivial) e2 rfl (.here ⟨(k.next b1).next b2, by have := b1.counts.1; have := b2.counts.1; omega,
      by have := b1.counts.2; have := b2.counts.2; omega, fun i hi => ?_⟩))
    by_cases e : i = j
    · subst e
      rw [if_pos (Nat.lt_succ_self _)]
      exact ⟨_, List.length_ofFn, _, has', me, pair, by simp only [Signer.nonce, n0, List.nil_append]; rfl, h0⟩
    · have ne : i.val ≠ j.val := fun n => e (Fin.ext n)
      have := h i hi
      simp only [show i.val < j.val + 1 ↔ i.val < j.val by omega]
      split_ifs at this ⊢
      · obtain ⟨ν, l, y, has, rest⟩ := this
        exact ⟨ν, l, y, (has.beside b1 e).beside b2 e, rest⟩
      · rw [b2.others i e, b1.others i e]; exact this
  · have (p : ℕ) : ∃ ν : Bytes, ν.length = 64 ∧ ∀ i : Fin c.N, i ∉ c.Cs → i.val = p → Ready key g r pk s i ν := by
      by_cases e : ∃ i : Fin c.N, i ∉ c.Cs ∧ i.val = p
      · obtain ⟨i, hi, rfl⟩ := e
        obtain ⟨ν, l, y⟩ := (if_pos i.2).mp (h i hi)
        exact ⟨ν, l, fun j _ e => Fin.ext e ▸ y⟩
      · exact ⟨List.replicate 64 0, by simp, fun i hi n => absurd ⟨i, hi, n⟩ e⟩
    choose ν h1 h2 using this
    exact ⟨ν, h1, fun i hi _ => h2 _ i hi rfl⟩
/-- Each of them takes a message with a live lane and answers round 1, so the message is signed. -/
theorem all_sign {ν : ℕ → Bytes} (hν : ∀ p, (ν p).length = 64) {rid : Bytes} (hr : rid.length = 64) {lane : Fin 1 → Fin c.k → Lane} {x}
    (live : (lane 0 x).1 = false) {msg : Bytes} (hm : msg.length < 2 ^ 31) (h : ∀ i ∉ c.Cs, i.val < c.T → Ready key g r pk st i (ν i)) :
    Reaches key g ω K st fun s => Kept st s ∧ s.Signed r msg ∧ (s.lanes r).Nonempty := by
  let n : GyreHelped.Name := (labelOf (oraclesOf g) (c.setting r pk) rid (wanted (c := c) ν) (shownBytes lane), .ofNat _ 0, .ofNat _ x.val)
  have hS := (wanted_facts (c := c) (r := r) (pk := pk) hν).2.2.1
  refine (Reaches.each (n := c.N) (fun m s => Kept st s ∧ ∀ i ∉ c.Cs, i.val < c.T →
    if i.val < m then (r, n, List.range c.T) ∈ s.taken ∧ (i, r, n, msg) ∈ s.answered else Ready key g r pk s i (ν i)) (fun j s ⟨k, h⟩ => ?_)
    ⟨⟨rfl, ⟨.rfl, .rfl⟩, rfl⟩, fun i hi hT => by simpa using h i hi hT⟩).trans fun s ⟨k, h⟩ => .here ⟨k, ?_⟩
  · by_cases hj : j ∈ c.Cs ∨ ¬ j.val < c.T
    · refine .here ⟨k, fun i hi hT => ?_⟩
      have : i.val ≠ j.val := fun e => hj.elim (fun n => hi (Fin.ext e ▸ n)) fun n => n (e ▸ hT)
      simpa only [show i.val < j.val + 1 ↔ i.val < j.val by omega] using h i hi hT
    obtain ⟨hj, hT⟩ := not_or.1 hj
    obtain ⟨y, has, me, pair, n1, h0⟩ := (if_neg (lt_irrefl _)).mp (h j hj (not_not.1 hT))
    obtain ⟨sm, l, acc, all, some⟩ := offered_taken (g := g) hν hr lane (not_not.1 hT) me pair n1
    have tk : y.take (oraclesOf g) (offered key g r pk ν rid lane j) = (.ok l.length, { y with nonces := [], held := l.reverse.map (·, .held) }) := by
      rw [Signer.take, acc, h0]; rfl
    obtain ⟨s₁, v, e1, b1, has', log⟩ := takes (key := key) (ω := ω) has h0 sm (congrArg Prod.fst tk)
    rw [tk] at has' log
    obtain ⟨a, ha, id⟩ := some x live
    have lt : (l.reverse.map (·, GyreHelped.Stage.held)).findIdx (·.1.id = n) < (l.reverse.map (·, GyreHelped.Stage.held)).length :=
      List.findIdx_lt_length_of_exists ⟨(a, .held), by simpa using ha, decide_eq_true id⟩
    obtain ⟨a', -, e'⟩ := List.mem_map.1 (List.getElem_mem lt)
    obtain ⟨s₂, v', e2, b2, said⟩ := answers (key := key) (ω := ω) has' hm (n := n) (a := a') (by rw [e']; exact List.getElem?_eq_getElem lt)
    refine .cons (q := code (.take j r _)) (hK _ trivial) e1 rfl (.cons (q := code (.round1 j r _ _)) (hK _ trivial) e2 rfl (.here ⟨(k.next b1).next b2, fun i hi hT' => ?_⟩))
    by_cases e : i = j
    · subst e
      rw [if_pos (Nat.lt_succ_self _)]
      have := log (a, .held) (by simpa using ha)
      rw [id, all a ha, hS] at this
      exact ⟨b2.logs.1 this, said⟩
    · have ne : i.val ≠ j.val := fun n => e (Fin.ext n)
      have := h i hi hT'
      simp only [show i.val < j.val + 1 ↔ i.val < j.val by omega]
      split_ifs at this ⊢
      · exact ⟨b2.logs.1 (b1.logs.1 this.1), b2.logs.2 (b1.logs.2 this.2)⟩
      · obtain ⟨y, has, rest⟩ := this
        exact ⟨y, (has.beside b1 e).beside b2 e, rest⟩
  · obtain ⟨i, hT, hi⟩ := some_signer c
    have t := ((if_pos i.2).mp (h i hi hT)).1
    exact ⟨⟨_, t, rfl, fun j hj m => ((if_pos j.2).mp (h j hj (List.mem_range.1 m))).2⟩,
      n, List.mem_toFinset.2 (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨t, by simp⟩, rfl⟩)⟩
omit hK

/-- **Control, and a signed message.** Under each draw, requests that are computed from the function and the hidden keys make the honest
signers of a request take a lane and answer round 1, with no helper of the crate and no hand-off, no failed call and no void key. -/
theorem shown_keys (c : Scene) (named : Keys c) (r : Run c.p) (h : 1 ≤ c.groups) {msg : Bytes} (hm : msg.length < 2 ^ 31) (γ : (z : Seat c) → z.V) :
    ∃ l y, (∀ q ∈ l, ToSigner q) ∧ Can y (sample (tables c.p lock) >>= fun ω =>
      aside Oracle.law ((relay c r >>= fun _ => asks l).serve (host (keysAt named γ) (funAt γ) ω) first)) ∧ y.1 ∧
      ¬ y.2.failed ∧ ¬ y.2.void ∧ r ∈ y.2.record.born ∧ y.2.Signed r msg ∧ (y.2.lanes r).Nonempty ∧ ∀ n, y.2.code.procs n = none := by
  obtain ⟨k, _, _, hk⟩ := Play.Witness.drawn
  obtain ⟨ω, hd⟩ := some_table r h k
  refine can_reach (B := fun s => ¬ s.failed ∧ ¬ s.void ∧ r ∈ s.record.born ∧ s.Signed r msg ∧ (s.lanes r).Nonempty ∧ ∀ n, s.code.procs n = none)
    hd fun s E done => ?_
  obtain ⟨f, -, -, e⟩ := done.holder
  refine (all_ready (fun _ h => h) (hk c r).1 (fun i hi => ⟨_, (if_neg hi).mp (e i)⟩) (fun _ => rfl) ⟨Nat.zero_le _, rfl⟩).trans fun s₁ ⟨k1, ν, hν, ready⟩ =>
    (all_sign (fun _ h => h) hν (rid := List.replicate 64 0) (by simp) (lane := fun _ _ => (false, 0)) (x := ⟨0, c.valid.2.1.1⟩) rfl hm ready).trans
      fun s₂ ⟨k2, signed, lanes⟩ => .here ⟨fun t => k1.flags.1.1 (k2.flags.1.1 t), fun t => k1.flags.2.1 (k2.flags.2.1 t), ?_, signed, lanes,
        fun n => by rw [k2.procs, k1.procs]; rfl⟩
  rw [k2.record, k1.record]
  show r ∈ s.born
  rw [done.rest]; simp
end Refine.GyreHelpedBatch.Play.Hashed.Witness
