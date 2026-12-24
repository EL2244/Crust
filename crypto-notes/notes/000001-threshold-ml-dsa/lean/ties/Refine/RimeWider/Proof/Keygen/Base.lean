import Refine.RimeWider.Proof.Load
/-! # Descriptions, runs and the relay -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)

variable (φ : Fns)
/-- What the code reads of a description before it builds the lists, then with the holders and places, then with the counts. -/
structure IsKeys (x : keygen.Setup) (d : Description) : Prop where
  row : IsRow x.row d.ρ
  read : Description.read φ d.bytes = .ok { d with bound := false }
  fills : Fills φ d.ρ
  did : bytes x.did.val = d.did φ
  description : bytes x.description.val = d.bytes
structure IsPlaced (x : keygen.Setup) (d : Description) : Prop extends IsKeys φ x d where
  holders : IsSets x.holders.val (d.ρ.holders φ)
  places : x.places.val.length = d.ρ.N ∧ ∀ j ∈ d.ρ.parties, (x.places.val[j - 1]!).val.length = (d.ρ.holders φ).length ∧
    ∀ m ∈ d.ρ.held φ j, ((x.places.val[j - 1]!).val[m]!).val = (d.ρ.held φ j).idxOf m
structure IsSetup (x : keygen.Setup) (d : Description) : Prop extends IsPlaced φ x d where
  counts : x.counts.val.length = d.ρ.N ∧ ∀ j ∈ d.ρ.parties,
    (x.counts.val[j - 1]!).1.val = d.ρ.sent φ j (d.ρ.N + 1) ∧ (x.counts.val[j - 1]!).2.val = (d.ρ.held φ j).length
/-- The commitments and the padded values of round 5. -/
def Posted (cs : List (Array U8 64#usize)) (ps : List (alloc.vec.Vec U8)) (u : Run) : Prop :=
  cs.map (bytes ·.val) = u.d.ρ.parties.map (fun j => (u.body φ 5 j).take 64) ∧
    owned ps = u.d.ρ.parties.map (fun j => (u.body φ 5 j).drop 64) ∧
    ∀ j ∈ u.d.ρ.parties, (u.body φ 5 j).length = 64 + 352 * u.d.ρ.grid + 4416
/-- What the relay keeps of the rounds below n. -/
structure Kept (x : keygen.Relay) (u : Run) (n : ℕ) : Prop where
  setup : IsSetup φ x.s u.d
  row : IsRow x.row u.d.row
  first : 2 ≤ n → bytes x.first.val = u.view φ 1
  toss : 5 ≤ n → bytes x.salt.val = u.salt φ ∧ bytes x.rho.val = u.rho φ ∧ bytes x.commit_view.val = u.view φ 4
  posted : 6 ≤ n → Posted φ x.contributions.val x.padded.val u
structure IsRelay (x : keygen.Relay) (t : Relay) : Prop where
  kept : Kept φ x t.seen t.seen.round
  round : x.round.val = t.seen.round ∧ t.seen.round ≤ 9
  view : bytes x.view.val = t.seen.view φ (t.seen.round - 1)
  kid : t.seen.round = 8 → bytes x.kid.val = t.d.kid φ (t.seen.view φ 1) ⟨t.d.ρ, t.seen.record φ⟩
/-- What a run holds once it has made the body of round n, apart from its round, its view and its last body. -/
structure Core (x : keygen.KeyGen) (u : Run) (n : ℕ) : Prop where
  setup : IsSetup φ x.s u.d
  party : x.i.val = u.i ∧ u.i ∈ u.d.ρ.parties
  run : bytes x.run.val = u.run
  kem : bytes x.kem.val = kemSeed φ u.seed
  id : bytes x.id.val = identitySeed φ u.seed
  held : nats x.held.val = u.held φ
  coin : bytes x.coin.val = u.draw φ "coin" 0
  seeds : x.seeds.val.length = 32 * (u.held φ).length ∧ ∀ m ∈ u.held φ, (3 ≤ n ∨ u.d.ρ.Deals φ u.i m) →
    part (bytes x.seeds.val) (32 * (u.held φ).idxOf m) 32 = u.seeds m
  sent : n = 1 → x.sent.val.map (bytes ·.val) = u.others.map u.pair
  pairs : 2 ≤ n → x.pairs.val.length = u.d.ρ.N ∧ ∀ j ∈ u.others, bytes (x.pairs.val[j - 1]!).val = u.pair j
  first : 2 ≤ n → bytes x.first.val = u.view φ 1
  coins : 2 ≤ n → x.coins.val.map (bytes ·.val) = u.d.ρ.parties.map (fun j => (u.body φ 1 j).take 64) ∧
    owned x.cts_of.val = u.d.ρ.parties.map fun j => (u.body φ 1 j).drop 64
  toss : 5 ≤ n → bytes x.salt.val = u.salt φ ∧ bytes x.rho.val = u.rho φ ∧ bytes x.commit_view.val = u.view φ 4 ∧
    bytes x.sd.val = u.sd φ
  contributions : 6 ≤ n → x.contributions.val.map (bytes ·.val) = u.d.ρ.parties.map (fun j => (u.body φ 5 j).take 64) ∧
    owned x.padded.val = u.d.ρ.parties.map (fun j => (u.body φ 5 j).drop 64) ∧
    ∀ j ∈ u.d.ρ.parties, (u.body φ 5 j).length = 64 + 352 * u.d.ρ.grid + 4416
  made : n = 8 → bytes x.record.val = u.record φ ∧ bytes x.kid.val = u.d.kid φ (u.view φ 1) ⟨u.d.ρ, u.record φ⟩ ∧
    Option.Rel (IsSigner φ) x.signer u.signer
structure IsRun (x : keygen.KeyGen) (u : Run) : Prop where
  core : Core φ x u u.round
  round : x.round.val = u.round ∧ u.round ≤ 8
  view : bytes x.view.val = u.view φ (u.round - 1)
  body : bytes x.body.val = u.mine
/-- The bodies of the closed round r, each of its length. -/
def Closed (v : List (alloc.vec.Vec U8)) (u : Run) (r : ℕ) : Prop :=
  owned v = u.d.ρ.parties.map (u.body φ r) ∧ ∀ j ∈ u.d.ρ.parties, (u.body φ r j).length = u.d.ρ.bodyLen φ r j
/-- The run x, which stands for w, has taken the reply of round r, with the bodies v, and has its view. -/
structure Ready (x : keygen.KeyGen) (w : Run) (r : ℕ) (v : List (alloc.vec.Vec U8)) : Prop where
  core : Core φ x w r
  round : w.round = r + 1
  view : bytes x.view.val = w.view φ r
  closed : Closed φ v w r
/-- A step from x, which stands for w, has made the body v of round n and left x'. -/
def Made (x : keygen.KeyGen) (w : Run) (n : ℕ) (x' : keygen.KeyGen) (v : alloc.vec.Vec U8) (z : Run × Bytes) : Prop :=
  Same v z.2 ∧ v.val.length < 2 ^ 31 ∧ Core φ x' z.1 n ∧ x'.view = x.view ∧ z.1.replies = w.replies

variable {φ}
/-- A view reads the replies up to its round. -/
theorem view_congr {u u' : Run} (hd : u'.d = u.d) : ∀ r, (∀ k < r, u'.replies[k]! = u.replies[k]!) → u'.view φ r = u.view φ r
  | 0, _ => by simp only [Run.view, hd]
  | r + 1, h => by
    simp only [Run.view]; rw [view_congr hd r fun k hk => h k (by omega), h r (by omega)]
theorem view_same {u u' : Run} (hd : u'.d = u.d) (h : u'.replies = u.replies) (r : ℕ) : u'.view φ r = u.view φ r :=
  view_congr hd r fun _ _ => by rw [h]
theorem body_same {u u' : Run} (hd : u'.d = u.d) (h : u'.replies = u.replies) (r : ℕ) : u'.body φ r = u.body φ r := by
  funext j; simp only [Run.body, hd, h]
theorem toss_congr {u u' : Run} (hd : u'.d = u.d) (h1 : u'.view φ 1 = u.view φ 1) (h4 : u'.body φ 4 = u.body φ 4) :
    u'.toss φ = u.toss φ := by simp only [Run.toss, hd, h1, h4]
theorem record_congr {u u' : Run} (hd : u'.d = u.d) (ht : u'.toss φ = u.toss φ) (h4 : u'.view φ 4 = u.view φ 4)
    (h5 : u'.body φ 5 = u.body φ 5) (h7 : u'.body φ 7 = u.body φ 7) : u'.record φ = u.record φ := by
  have : u'.opening φ = u.opening φ := by funext j; simp only [Run.opening, Run.pad, hd, h4, h5, h7]
  simp only [Run.record, Run.rho, Run.salt, hd, ht, this]
/-- Core reads the views and bodies of the rounds below n alone, and neither the round, the view nor the last body. -/
theorem Core.congr {x x' : keygen.KeyGen} {u u' : Run} {n : ℕ} (h : Core φ x u n)
    (hx : x' = { x with round := x'.round, view := x'.view, body := x'.body })
    (hu : u' = { u with replies := u'.replies, mine := u'.mine })
    (hv : ∀ r < n, u'.view φ r = u.view φ r) (hb : ∀ r, 1 ≤ r → r < n → u'.body φ r = u.body φ r) : Core φ x' u' n := by
  have hd : u'.d = u.d := by rw [hu]
  have ht : 5 ≤ n → u'.toss φ = u.toss φ := fun c => toss_congr hd (hv 1 (by omega)) (hb 4 (by omega) (by omega))
  have hr : n = 8 → u'.record φ = u.record φ := fun c => record_congr hd (ht (by omega)) (hv 4 (by omega))
    (hb 5 (by omega) (by omega)) (hb 7 (by omega) (by omega))
  rw [hx]
  refine ⟨hd ▸ h.setup, by rw [hu]; exact h.party, by rw [hu]; exact h.run, by rw [hu]; exact h.kem, by rw [hu]; exact h.id,
    by rw [hu]; exact h.held, by rw [hu]; exact h.coin, by rw [hu]; exact h.seeds, by rw [hu]; exact h.sent, by rw [hu]; exact h.pairs,
    fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_⟩
  · rw [hv 1 (by omega)]; exact h.first c
  · rw [hb 1 (by omega) (by omega), hd]; exact h.coins c
  · have k := h.toss c
    have ho : u'.run = u.run := by rw [hu]
    simp only [Run.salt, Run.rho, Run.sd, Run.drawOn] at k ⊢
    rw [ht c, hv 4 (by omega), ho]; exact k
  · rw [hb 5 (by omega) (by omega), hd]; exact h.contributions c
  · have hs : u'.signer = u.signer := by rw [hu]
    rw [hr c, hv 1 (by omega), hd, hs]; exact h.made c
theorem Core.with {x : keygen.KeyGen} {u : Run} {n : ℕ} (h : Core φ x u n) (round : U8) (view : Array U8 64#usize)
    (body : alloc.vec.Vec U8) (mine : Bytes) :
    Core φ { x with round := round, view := view, body := body } { u with mine := mine } n :=
  h.congr rfl rfl (fun r _ => view_same (u := u) (u' := { u with mine := mine }) rfl rfl r) fun _ _ _ => rfl
theorem reply_append (u : Run) (b : Bytes) {k : ℕ} (h : k + 1 < u.round) : (u.replies ++ [b])[k]! = u.replies[k]! := by
  unfold Run.round at h
  simp only [List.getElem!_eq_getElem?_getD]; rw [List.getElem?_append_left (by omega)]
/-- A further reply changes no view and no body of a closed round. -/
theorem view_append (u : Run) (b : Bytes) {r : ℕ} (h : r < u.round) :
    Run.view φ { u with replies := u.replies ++ [b] } r = u.view φ r :=
  view_congr (u := u) (u' := { u with replies := u.replies ++ [b] }) rfl r fun k hk => reply_append u b (k := k) (by omega)
theorem body_append (u : Run) (b : Bytes) {r : ℕ} (h1 : 1 ≤ r) (h : r < u.round) :
    Run.body φ { u with replies := u.replies ++ [b] } r = u.body φ r := by
  funext j; simp only [Run.body]; rw [reply_append u b (by omega)]
theorem Core.append {x : keygen.KeyGen} {u : Run} (h : Core φ x u u.round) (b : Bytes) :
    Core φ x { u with replies := u.replies ++ [b] } u.round :=
  h.congr rfl rfl (fun _ hr => view_append u b hr) fun _ h1 hr => body_append u b h1 hr
theorem Closed.length {v : List (alloc.vec.Vec U8)} {u : Run} {r : ℕ} (h : Closed φ v u r) : v.length = u.d.ρ.N := by
  simpa [owned, Row.parties] using congrArg List.length h.1
theorem Closed.get {v : List (alloc.vec.Vec U8)} {u : Run} {r j : ℕ} (h : Closed φ v u r) (hj : j ∈ u.d.ρ.parties) :
    bytes (v[j - 1]!).val = u.body φ r j ∧ (v[j - 1]!).val.length = u.d.ρ.bodyLen φ r j := by
  have hl := h.length
  have ⟨h1, h2⟩ := mem_parties.1 hj
  have e : bytes (v[j - 1]!).val = u.body φ r j := by
    have k := congrArg (·[j - 1]?) h.1
    simp only [owned, Row.parties, List.getElem?_map, List.getElem?_eq_getElem (show j - 1 < v.length by omega),
      List.getElem?_range' (show j - 1 < u.d.ρ.N by omega), Option.map_some, Option.some.injEq] at k
    rw [getElem!_pos v _ (by omega), k]; congr 1; omega
  exact ⟨e, by rw [← bytes_length, e, h.2 j hj]⟩
theorem mem_others {u : Run} {j : ℕ} : j ∈ u.others ↔ j ∈ u.d.ρ.parties ∧ j ≠ u.i := by
  rw [Run.others, Row.parties, (List.nodup_range' (s := 1) (n := u.d.ρ.N)).mem_erase_iff]; exact and_comm
theorem H_length (label : String) (parts : List Bytes) (n : ℕ) : (φ.H label parts n).length = n := by simp [Fns.H, first]

/-! ## Refusals -/
section
variable {α β : Type} {P : α → β → Prop} {p : Prop} {w : Why} {k : Unit → Except Why β}
theorem need_pos (h : p) : need p w = .ok () := if_pos h
theorem need_neg (h : ¬ p) : need p w = .error w := if_neg h
theorem need_bind_pos (h : p) : (need p w >>= k) = k () := by rw [need_pos h]; rfl
theorem need_bind_neg (h : ¬ p) : (need p w >>= k) = .error w := by rw [need_neg h]; rfl
theorem ok_bind {γ : Type} (a : γ) (f : γ → Except Why β) : (Except.ok a >>= f) = f a := rfl
theorem error_bind {γ : Type} (e : Why) (f : γ → Except Why β) : ((Except.error e : Except Why γ) >>= f) = .error e := rfl
/-- The first party of a list that fails a test, or 0, decides blame. -/
theorem blame_first {l : List ℕ} (h0 : 0 ∉ l) (q : ℕ → Prop) : let j := (l.find? (¬ q ·)).getD 0
    blame l q = if j = 0 then .ok () else .error (.party j) := by
  unfold blame
  cases e : l.find? (¬ q ·) with
  | none => simp
  | some j =>
    have : j ≠ 0 := fun c => h0 (c ▸ List.mem_of_find?_eq_some e)
    simp [this]
theorem zero_not_party (ρ : Row) : 0 ∉ ρ.parties := fun h => by have := mem_parties.1 h; omega
theorem blame_ok {l : List ℕ} {q : ℕ → Prop} (h : blame l q = .ok ()) : ∀ j ∈ l, q j := by
  unfold blame at h
  cases e : l.find? (¬ q ·) with
  | none => simpa using List.find?_eq_none.1 e
  | some j => rw [e] at h; cases h
theorem Gives.cases {r : Res α} {s : Except Why β} (h : Gives P r s) :
    (∃ a b, r = .Ok a ∧ s = .ok b ∧ P a b) ∨ ∃ e, r = .Err e ∧ s = .error (why e) := by
  cases r <;> cases s <;> simp only [Gives] at h
  · exact .inl ⟨_, _, rfl, rfl, h⟩
  · exact .inr ⟨_, rfl, by rw [h]⟩
end
/-- One more turn of a loop that keeps the first party from 1 on that fails a test. -/
theorem first_succ (q : ℕ → Prop) (n : ℕ) : ((List.range' 1 (n + 1)).find? (¬ q ·)).getD 0 =
    let j := ((List.range' 1 n).find? (¬ q ·)).getD 0; if j = 0 ∧ ¬ q (n + 1) then n + 1 else j := by
  rw [List.range'_concat, List.find?_append]
  cases e : (List.range' 1 n).find? (¬ q ·) with
  | none => by_cases c : q (n + 1) <;> simp [c, Nat.add_comm]
  | some j =>
    have := List.mem_range'_1.1 (List.mem_of_find?_eq_some e)
    have : j ≠ 0 := by omega
    simp [this]
end Refine.RimeWider
