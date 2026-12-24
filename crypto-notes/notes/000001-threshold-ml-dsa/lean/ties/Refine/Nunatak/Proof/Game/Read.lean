import Refine.Nunatak.Proof.Game.Good
import Refine.Nunatak.Proof.ItemsFirst
/-! # Reading a MAC back: bytes that pass between two honest signers name the message that the sender's record holds -/
noncomputable section
namespace Refine.Nunatak.Code
open Common _root_.Nunatak _root_.Nunatak.Protocol Wire Classical Function
open nunatak (Abort)

variable {c : Corruption} {K : Keys} {S : ℕ → Signer → Prop} {N : Notes} {st : MState} {r : ARec} {k : NRec}

/-- A sealed entry under a header names the record of that attempt. -/
theorem Links.told (L : Links c K S N st) {sid : Bytes} {num : ℕ} {msg rest : Bytes} {s : String}
    (hid : (sid, num) ∈ N.names.attempts) (hm : msg.length < 2 ^ 30) (he : (sid, s, header sid num msg ++ rest) ∈ N.sealed) :
    ∃ r k, st.find (N.names.attempt (sid, num)) = some (r, k) ∧ Told s rest msg r k := by
  obtain ⟨num', msg', r, k, rest', hid', f, hm', d, t⟩ := L.sealed _ he
  obtain ⟨a, b⟩ := L.ids _ hid
  obtain ⟨-, b'⟩ := L.ids _ hid'
  obtain ⟨-, rfl, rfl, rfl⟩ := header_inj a a (by omega) (by omega) (by omega) (by omega) d
  exact ⟨r, k, f, t⟩
/-- Both signers of an attempt are honest, so the MAC between them is checked for a forgery. -/
theorem pair_of {n : Note} {t : ℕ} {ρ : nunatak.Roles} (hr : n.roles t = some ρ) (hk : IsRoles ρ k.roles)
    (h₁ : ¬ c.At k.roles 1) (h₂ : ¬ c.At k.roles 2) : n.Pair c t := by
  refine ⟨ρ, hr, fun a => ?_⟩
  rw [hk.1]
  have : c.role k.roles = 0 := by
    have x : c.role k.roles ≠ 1 := fun x => h₁ ⟨a, x⟩
    have y : c.role k.roles ≠ 2 := fun y => h₂ ⟨a, y⟩
    revert x y; generalize c.role k.roles = w; revert w; decide
  unfold Corruption.role at this
  rw [← this, Equiv.apply_symm_apply]
theorem sealed_of_flag {p : Party} {t : ℕ} {s : String} {d : Bytes} (f : (N.flag c p t s d).forged = false)
    (h : (N.party p).Pair c t) : (((N.party p).id t).1, s, d) ∈ N.sealed := (flag_forged N p s d c t f).2 h

section Read
variable (L : Links c K S N st) {id : Name} (hid : id ∈ N.names.attempts) {msg : Bytes} (hm : msg.length < 2 ^ 30)
  (f : st.find (N.names.attempt id) = some (r, k))
include L hid hm f
/-- Message 1, at E₂. -/
theorem Links.got1 (x : Bytes) (sealed : ¬ c.At k.roles 1 → (id.1, "1", header id.1 id.2 msg ++ x.take 800) ∈ N.sealed) :
    received (c.At k.roles 1) (read1 x) r.sent1 = some (read1 x) ∧ (c.At k.roles 1 ∨ r.message 0 = some msg) := by
  by_cases hc : c.At k.roles 1
  · exact ⟨if_pos hc, .inl hc⟩
  obtain ⟨r', k', f', t⟩ := L.told hid hm (sealed hc)
  obtain ⟨rfl, rfl⟩ : r = r' ∧ k = k' := by simpa [f] using f'
  obtain ⟨a, m, hm', e⟩ := t.1 rfl
  have : read1 x = m := by rw [← List.take_append_drop 800 x, e, read1_body1]
  rw [this, received, if_neg hc]
  exact ⟨hm', .inr a⟩
/-- Message 2, at E₁. -/
theorem Links.got2 {log : Bytes} (hlog : ∃ y, y.length = 832 ∧ log = header id.1 id.2 msg ++ y) (x : Bytes)
    (sealed : ¬ c.At k.roles 2 → (id.1, "2", log ++ x.take 3872) ∈ N.sealed) :
    received (c.At k.roles 2) (read2 x) r.sent2 = some (read2 x) := by
  by_cases hc : c.At k.roles 2
  · exact if_pos hc
  obtain ⟨y, hy, rfl⟩ := hlog
  rw [List.append_assoc] at sealed
  obtain ⟨r', k', f', t⟩ := L.told hid hm (sealed hc)
  obtain ⟨rfl, rfl⟩ : r = r' ∧ k = k' := by simpa [f] using f'
  obtain ⟨-, m, hm', x', hx', e⟩ := t.2.1 rfl
  have e' := (List.append_inj e (hy.trans hx'.symm)).2
  have : read2 x = m := by rw [← List.take_append_drop 3872 x, e', read2_body2]
  rw [this, received, if_neg hc]; exact hm'
/-- Message 3, at E₂. -/
theorem Links.got3 {log : Bytes} (hlog : ∃ y, y.length = 4736 ∧ log = header id.1 id.2 msg ++ y) (x : Bytes)
    (sealed : ¬ c.At k.roles 1 → (id.1, "3", log ++ x.take 8123) ∈ N.sealed) :
    received (c.At k.roles 1) ((read3 x).getD 0) r.sent3 = some ((read3 x).getD 0) := by
  by_cases hc : c.At k.roles 1
  · exact if_pos hc
  obtain ⟨y, hy, rfl⟩ := hlog
  rw [List.append_assoc] at sealed
  obtain ⟨r', k', f', t⟩ := L.told hid hm (sealed hc)
  obtain ⟨rfl, rfl⟩ : r = r' ∧ k = k' := by simpa [f] using f'
  obtain ⟨-, -, m, hm', x', hx', e⟩ := t.2.2.1 rfl
  have e' := (List.append_inj e (hy.trans hx'.symm)).2
  have : read3 x = some m := by rw [← List.take_append_drop 8123 x, e', read3_body3]
  rw [this, Option.getD_some, received, if_neg hc]; exact hm'
/-- A close, at E₂. -/
theorem Links.gotClose {log : Bytes} (hlog : ∃ y, y.length = 4736 ∧ log = header id.1 id.2 msg ++ y)
    (sealed : ¬ c.At k.roles 1 → (id.1, "close", log) ∈ N.sealed) : c.At k.roles 1 ∨ r.closed = true := by
  by_cases hc : c.At k.roles 1
  · exact .inl hc
  obtain ⟨y, -, rfl⟩ := hlog
  obtain ⟨r', k', f', t⟩ := L.told hid hm (sealed hc)
  obtain ⟨rfl, rfl⟩ : r = r' ∧ k = k' := by simpa [f] using f'
  exact .inr (t.2.2.2.1 rfl)
/-- A skip, at E₁. -/
theorem Links.gotSkip {log : Bytes} (hlog : ∃ y, y.length = 12891 ∧ log = header id.1 id.2 msg ++ y)
    (sealed : ¬ c.At k.roles 2 → (id.1, "skip", log) ∈ N.sealed) : received (c.At k.roles 2) none r.sent4 = some none := by
  by_cases hc : c.At k.roles 2
  · exact if_pos hc
  obtain ⟨y, -, rfl⟩ := hlog
  obtain ⟨r', k', f', t⟩ := L.told hid hm (sealed hc)
  obtain ⟨rfl, rfl⟩ : r = r' ∧ k = k' := by simpa [f] using f'
  rw [received, if_neg hc]; exact (t.2.2.2.2.2 rfl).2
/-- A reject, at E₁. -/
theorem Links.gotReject {log : Bytes} (hlog : ∃ y, y.length = 12891 ∧ log = header id.1 id.2 msg ++ y) (x : Bytes)
    (len : x.length = 33) (sealed : ¬ c.At k.roles 2 → (id.1, "4", log ++ x.take 1) ∈ N.sealed) :
    received (c.At k.roles 2) none r.sent4 = some none := by
  by_cases hc : c.At k.roles 2
  · exact if_pos hc
  obtain ⟨y, hy, rfl⟩ := hlog
  rw [List.append_assoc] at sealed
  obtain ⟨r', k', f', t⟩ := L.told hid hm (sealed hc)
  obtain ⟨rfl, rfl⟩ : r = r' ∧ k = k' := by simpa [f] using f'
  obtain ⟨-, -, o, ho, x', hx', e, -⟩ := t.2.2.2.2.1 rfl
  have e' := (List.append_inj e (hy.trans hx'.symm)).2
  have : o = none := by
    cases o with
    | none => rfl
    | some m => have := congrArg List.length e'; simp [len] at this
  subst this
  rw [received, if_neg hc]; exact ho
end Read

/-- Bytes that begin with a release read back as it, whatever the top bits, once the mask lies in its range. -/
theorem read4_body4_eq {hi : Vec 6 (Fin (2 ^ 16))} {m m' : Msg4} {y : Bytes} (hm : MaskRange m'.2.2.2.2)
    (e : read4 hi (body4 (some m') ++ y) = some m) : m = m' := by
  by_cases hr : InRange hi m'.1
  · rw [read4_body4 hi m' y hr hm] at e; exact (Option.some.inj e).symm
  · exfalso
    obtain ⟨k, hk⟩ : ∃ k, ¬ 128 * (hi k).val + (m'.1 k).val < q := by simpa [InRange] using hr
    obtain ⟨lo, psi, τ, u, mk⟩ := m'
    set A := bitPack 7 fun k => (lo k).val
    set B := bitPack 23 (fun i => (psi i).val) ++ (bitPack 24 (fun r => (τ r).val) ++ (bitPack 3 (fun i => (u i).val) ++
      (bitPack 9 (fun i => (mk i + 171).toNat) ++ y)))
    have e₁ : body4 (some (lo, psi, τ, u, mk)) ++ y = [1] ++ (A ++ B) := by simp [body4, tagBytes, A, B]
    have h1 : bitsAt 7 (body4 (some (lo, psi, τ, u, mk)) ++ y) 1 k = (lo k).val := by
      rw [e₁]; exact bitsAt_pack _ _ _ 1 rfl (fun i => (lo i).isLt) (by norm_num) k
    unfold read4 at e
    rw [if_neg (fun x => hk (h1 ▸ x.1 k))] at e
    cases e
/-- A release, at E₁. -/
theorem Links.gotRelease (L : Links c K S N st) {id : Name} (hid : id ∈ N.names.attempts) {msg : Bytes}
    (hm : msg.length < 2 ^ 30) (f : st.find (N.names.attempt id) = some (r, k)) {log : Bytes}
    (hlog : ∃ y, y.length = 12891 ∧ log = header id.1 id.2 msg ++ y) (hi : Vec 6 (Fin (2 ^ 16))) (x : Bytes) (m : Msg4)
    (len : x.length = 7004) (sealed : ¬ c.At k.roles 2 → (id.1, "4", log ++ x.take 6972) ∈ N.sealed)
    (read : read4 hi x = some m) : received (c.At k.roles 2) (some m) r.sent4 = some (some m) := by
  by_cases hc : c.At k.roles 2
  · exact if_pos hc
  obtain ⟨y, hy, rfl⟩ := hlog
  rw [List.append_assoc] at sealed
  obtain ⟨r', k', f', t⟩ := L.told hid hm (sealed hc)
  obtain ⟨rfl, rfl⟩ : r = r' ∧ k = k' := by simpa [f] using f'
  obtain ⟨-, -, o, ho, x', hx', e, range⟩ := t.2.2.2.2.1 rfl
  have e' := (List.append_inj e (hy.trans hx'.symm)).2
  cases o with
  | none => have := congrArg List.length e'; simp [len] at this
  | some m' =>
    rw [← List.take_append_drop 6972 x, e'] at read
    obtain rfl := read4_body4_eq (range m' rfl) read
    rw [received, if_neg hc]; exact ho

end Refine.Nunatak.Code
