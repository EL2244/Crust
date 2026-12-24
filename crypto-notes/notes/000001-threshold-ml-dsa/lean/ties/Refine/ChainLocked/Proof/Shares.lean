import Refine.ChainLocked.Proof.Session.Marks
import Refine.Freshet.Proof.Progress.Lists
/-! # The marks of finalize votes, and the lengths of rows and shares -/
noncomputable section
namespace Refine.ChainLocked
open Common Rust Spec Classical
open Refine.Freshet hiding Runs
open Refine.Freshet.Spec (Oracles Setting Holding Table Opened mark readClaim)
open Refine.RangeKeys.Spec (zeros)

namespace Shares
variable [Lock] {O : Oracles} {h : Holding} {T : Table} {view p : ℕ} {M : Bytes}
omit [Lock] in
theorem bind_ok {ε α β} {x : Except ε α} {f : α → Except ε β} {b} (e : x >>= f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x
  · cases e
  · exact ⟨_, rfl, e⟩
omit [Lock] in
theorem challenge_place (hp : T.terms.place view = .ok p) {o : Opened} (hM : T.terms.viewOf o.message = .ok view) {ch}
    (e : o.challenge O T = .ok ch) : ch.place = p := by
  unfold Refine.Freshet.Spec.Opened.challenge at e
  split at e
  · cases e
  obtain ⟨k, hk, e⟩ := bind_ok e
  cases e
  rw [Refine.Freshet.Spec.Table.placeOf, hM] at hk
  obtain ⟨j, hj, hk⟩ := bind_ok (show T.terms.place view >>= _ = _ from hk)
  split at hk <;> cases hk
  exact Except.ok.inj (hj.symm.trans hp)
theorem ballot_length (lock : ℕ) (dig : Bytes) (row column : List F) : (h.ballot O T lock dig row column).length =
    (if lock = 0 then 32 else 24) + 16 + 26 * row.length + 10 * T.s.n := by
  have tags := Progress.blocks_length (l := T.s.parties) (m := 10) (f := fun j => Refine.Freshet.Spec.tag O dig lock
    (Refine.Freshet.Spec.spice O (Refine.RangeKeys.Spec.cut h.bytes 65 32) lock dig) h.me j (T.across column j))
    fun _ _ => List.length_ofFn
  have chk : (Refine.Freshet.Spec.check O dig lock h.me (T.across column 0)).length = if lock = 0 then 32 else 24 := by
    rw [Refine.Freshet.Spec.check]; split_ifs <;> exact List.length_ofFn
  have sp : (Refine.Freshet.Spec.spice O (Refine.RangeKeys.Spec.cut h.bytes 65 32) lock dig).length = 16 := List.length_ofFn
  simp only [Refine.Freshet.Spec.Holding.ballot, List.length_append, tags, chk, sp, encs_length]
  rw [Setting.parties, List.length_range']
/-- What a share shows of its making. -/
theorem finalize_parts {o : Opened} {v y} (e : h.finalize O T M o = .ok (v, y)) : o.message = M ∧ v.length = T.s.secondLen ∧
    ∃ ch l, o.challenge O T = .ok ch ∧ mark h.second ch.place ch.mu = .ok l ∧ y = { h with second := l } := by
  unfold Refine.Freshet.Spec.Holding.finalize at e
  obtain ⟨_, -, e⟩ := bind_ok e
  split at e
  · cases e
  obtain ⟨ch, hc, e⟩ := bind_ok e
  obtain ⟨⟨row, column⟩, hr, e⟩ := bind_ok e
  obtain ⟨l, hl, e⟩ := bind_ok e
  cases e
  refine ⟨not_not.1 ‹_›, ?_, ch, l, hc, hl, rfl⟩
  obtain ⟨r, er, hr⟩ := bind_ok hr
  obtain ⟨c, -, hr⟩ := bind_ok hr
  cases hr
  rw [List.length_append, ballot_length, (readElems_ok.1 er).1, Refine.RangeKeys.Spec.pack, le_length, List.length_ofFn]
  simp only [Refine.RangeKeys.Spec.packedLen, Setting.secondLen, Setting.rowLen, Setting.shareLen]
  simp; omega
theorem finalize_mark (hp : T.terms.place view = .ok p) (hM : T.terms.viewOf M = .ok view) {o : Opened} {v y}
    (e : h.finalize O T M o = .ok (v, y)) :
    ∃ ch l, o.challenge O T = .ok ch ∧ mark h.second p ch.mu = .ok l ∧ y = { h with second := l } := by
  obtain ⟨m, -, ch, l, hc, hl, e⟩ := finalize_parts e
  exact ⟨ch, l, hc, challenge_place hp (m ▸ hM) hc ▸ hl, e⟩
omit [Lock] in
theorem passFinal_mark (hp : T.terms.place view = .ok p) {y} (e : h.passFinal T view = .ok y) :
    ∃ l, mark h.second p Refine.Freshet.Spec.plain = .ok l ∧ y = { h with second := l } := by
  unfold Refine.Freshet.Spec.Holding.passFinal at e
  obtain ⟨_, -, e⟩ := bind_ok e
  rw [hp] at e
  obtain ⟨l, hl, e⟩ := bind_ok e
  cases e
  exact ⟨l, hl, rfl⟩
omit [Lock] in
theorem mark_ok {l m : List Bytes} {v : Bytes} (e : mark l p v = .ok m) :
    (l[p]! = zeros 64 ∨ l[p]! = v) ∧ (p < l.length → m[p]! = v ∧ p < m.length) := by
  unfold mark at e
  split at e <;> cases e
  exact ⟨by tauto, fun hp => by simp [hp]⟩
/-- What a call of share can give: a share from two equal results, a plain vote from passFinal, or an error. -/
theorem share_cases {s i known} : (∃ k ∈ known, ∃ c v y z, h.finalize O T M k.2 = .ok (v, y) ∧ y.finalize O T M c = .ok (v, z) ∧
      share O s h T i view M known = (some (some v), z)) ∨
    (∃ y, h.passFinal T view = .ok y ∧ share O s h T i view M known = (some none, y)) ∨ (share O s h T i view M known).1 = none := by
  have pass : (∃ y, h.passFinal T view = .ok y ∧ plainly h (h.passFinal T view) = (some none, y)) ∨
      (plainly h (h.passFinal T view)).1 = none := by
    rcases h.passFinal T view with _ | y
    exacts [.inr rfl, .inl ⟨y, rfl, rfl⟩]
  unfold share
  split
  · exact .inr pass
  rename_i head o hk
  split
  · exact .inr (.inr rfl)
  rename_i c _
  have cases {α} (r : Except Refine.Freshet.Spec.Abort α) : (∃ k, r = .error k) ∨ ∃ a, r = .ok a := by cases r <;> simp
  rcases cases (h.finalize O T M o) with ⟨_, f1⟩ | ⟨⟨v, y⟩, f1⟩
  · rcases cases (h.finalize O T M c.accept) with ⟨_, f2⟩ | ⟨⟨w, z⟩, f2⟩
    · exact .inr (by simpa [tried, f1, f2] using pass)
    · exact .inr (.inr (by simp [tried, f1, f2]))
  · rcases cases (y.finalize O T M c.accept) with ⟨_, f2⟩ | ⟨⟨w, z⟩, f2⟩
    · exact .inr (.inr (by simp [tried, f1, f2]))
    · by_cases e : v = w
      · subst e
        exact .inl ⟨_, (Option.filter_eq_some_iff.1 hk).1, _, v, y, z, f1, f2, by simp [tried, f1, f2]⟩
      · exact .inr (.inr (by simp [tried, f1, f2, e]))
end Shares
open Shares

theorem sized [Lock] (O) : Sized O := by
  intro h T i view M x
  refine ⟨fun k e => ?_, fun s known e => ?_⟩
  · rcases row_cases (O := O) (h := h) (T := T) (view := view) (M := M) (i := i) (k := k) with ⟨v, y, f, r⟩ | ⟨y, -, r⟩ | r <;>
      rw [r] at e <;> cases e
    unfold Refine.Freshet.Spec.Holding.notarize at f
    obtain ⟨_, -, f⟩ := bind_ok f
    obtain ⟨_, -, f⟩ := bind_ok f
    obtain ⟨⟨rows, columns⟩, -, f⟩ := bind_ok f
    obtain ⟨_, -, f⟩ := bind_ok f
    cases f
    rw [ballot_length]
    simp [Refine.Freshet.Spec.mix, Setting.firstLen, Setting.rowLen]
  · obtain ⟨-, k, -, c, y, z, -, f, -⟩ := shareRead O s h T i view M known x e
    exact (finalize_parts f).2.1

end Refine.ChainLocked
