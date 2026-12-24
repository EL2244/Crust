import LargeFew.Witness.Plays.Stock
import LargeFew.Witness.Plays.Serve
import MoulinTables.Witness.Steady

/-! # The ideal steps can be played to a release, also on a freed attempt -/
noncomputable section
namespace LargeFew.Plays
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal)
open MoulinTables (Name Item KeyTest Row)
open MoulinTables.Witness (Steady)
variable {p : Profile} {C : Finset p.Helper} {Cs : Finset p.Signer} {Q : ℕ} {x : p.Req} {H : Bytes → Out} {key : Key} {h : p.Signer} {m m' : Bytes}
  {c c' : Chal} {a κ a' κ' : Name}

variable (C Cs Q H key) in
/-- Some end of the script, beside the true vault and the fixed hash, has a book that meets P. -/
def Ends (l : Steps p) (P : Book p → Prop) : Prop := ∃ e ∈ (fixed H ((around C Cs Q (script l {})).serve (keeper key) {})).support, P e.1.2
theorem Leads.ends {l : Steps p} {P : Book p → Prop} (g : Leads H key C Cs Q l {} {} fun B _ => P B) : Ends C Cs Q H key l P := by
  obtain ⟨r, hr, g⟩ := g
  rw [after_eq] at hr
  obtain ⟨e, he, rfl⟩ := mem_lawWith_map.1 hr
  exact ⟨e, by rwa [fixed_serve], g⟩
/-- The list on the coin n holds the message and these attempts, and its first position has passed, which is a release. -/
def Released (B : Book p) (n : Coin p) (m : Bytes) (attempts : List Name) : Prop :=
  ∃ r ∈ B.records n, r.list.msg = m ∧ r.list.positions.map (·.attempt) = attempts ∧ r.passed = some 0
theorem has_pair (fits : Fits x) (g : x.Pairs a κ) : a ∈ x.allAttempts ∧ κ ∈ x.allKits := by
  obtain ⟨z, hz, s, hs, rfl, rfl⟩ := g
  obtain ⟨b, d⟩ := mem_product.1 (fits.2.2.2 hz)
  exact ⟨mem_image.2 ⟨(z.1, s), mem_product.2 ⟨b, mem_range.2 hs⟩, rfl⟩, mem_image.2 ⟨(z.2, s), mem_product.2 ⟨d, mem_range.2 hs⟩, rfl⟩⟩
theorem Stocked.parts {B V} (s : Stocked Cs x key B V) {j} (hj : j ∈ x.signers \ Cs) : B.took j = 0 ∧ B.called j = ∅ ∧
    (B.mark j = fun y => if x.Has y then .free else .spent) ∧ B.coins j = {n | n.1 = x ∧ n.2 < 2} :=
  let o := s.own j hj; ⟨congrArg Own.took o, congrArg Own.called o, congrArg Own.mark o, congrArg Own.coins o⟩

/-- **One list.** The message is recorded as signed, and some end has a release. -/
theorem signs (ok : Setting C Cs Q x) (hh : h ∈ x.signers \ Cs) (hk : KeyTest key.2) (hc : Steady H key m c) (g : x.Pairs a κ) (said : p.Said) :
    Ends C Cs Q H key (stock C Cs x ++ serve Cs h (x, 0) m [(a, κ)] said) fun B => B.signed = [m] ∧ Released B (x, 0) m [a] := by
  obtain ⟨ha, hκ⟩ := has_pair ok.fits g
  refine Leads.ends (.append ((stocked ok hk).mono fun B V s => (serves (n := (x, 0)) hc hh s.key (fun j hj => (s.parts hj).1) (fun j hj => ?_)
    (by simp [(s.parts hh).2.1]) s.shown s.barred (s.sure κ hκ)).mono ?_))
  · simp [Book.Lists, listOf, s.parts hj, Listing.items, Request.Has, ha, hκ, g, Profile.longest]; split_ifs <;> omega
  · rintro B' V' ⟨-, -, -, -, si, π, D, f, re, -⟩
    exact ⟨by rw [si, s.signed], _, by rw [re]; exact update_self .., rfl, rfl, rfl⟩

theorem own_leave {B B' : Book p} {j n k k'} (o : own B' j = own B j) (e : ∀ y, k y ↔ k' y) : own (B'.leave j n k) j = own (B.leave j n k') j := by
  obtain rfl : k = k' := funext fun y => propext (e y)
  simp only [own, Own.mk.injEq] at o
  have i : B'.In j n = B.In j n := by funext y; simp only [Book.In, o]
  simp only [own, Book.leave, Book.setMarks, update_self, i, o]
/-- All honest signers are shown their keys at the first position. -/
def showing (Cs : Finset p.Signer) (n : Coin p) : Steps p := (n.1.signers \ Cs).toList.map fun j _ => .show j n 0
/-- **A second list on a freed attempt.** On chains, a list of two positions passes at the first one. After the showings the attempt and the kit of the second position stand in
a new list, and some end has a release on both lists. -/
theorem reclaims (ok : Setting C Cs Q x) (chain : p.chain) (hh : h ∈ x.signers \ Cs) (hk : KeyTest key.2) (hc : Steady H key m c) (hc' : Steady H key m' c')
    (g : x.Pairs a κ) (g' : x.Pairs a' κ') (ne : a ≠ a') (ne' : κ ≠ κ') (said : p.Said) :
    Ends C Cs Q H key (stock C Cs x ++ (serve Cs h (x, 0) m [(a, κ), (a', κ')] said ++ (showing Cs (x, 0) ++ serve Cs h (x, 1) m' [(a', κ')] said)))
      fun B => B.signed = [m', m] ∧ Released B (x, 0) m [a, a'] ∧ Released B (x, 1) m' [a'] := by
  obtain ⟨ha, hκ⟩ := has_pair ok.fits g
  obtain ⟨ha', hκ'⟩ := has_pair ok.fits g'
  refine Leads.ends (.append ((stocked ok hk).mono fun B V s => .append ((serves (n := (x, 0)) hc hh s.key (fun j hj => (s.parts hj).1) (fun j hj => ?_)
    (by simp [(s.parts hh).2.1]) s.shown s.barred (s.sure κ hκ)).mono ?_)))
  · simp [Book.Lists, listOf, s.parts hj, Listing.items, Request.Has, ha, hκ, ha', hκ', g, g', Profile.longest, chain, ne, ne']
  rintro B₁ V₁ ⟨kits, k₁, sh₁, ba₁, si₁, π, D, f, re₁, o₁⟩
  let new (j : p.Signer) : Own p := own (B₁.leave j (x, 0) fun y => B₁.mark j y = .listed (x, 0) ∧ (y = .attempt a' ∨ y = .kit κ')) j
  refine .append ((Leads.signers _ new _ fun j hj B' e o _ _ => ?_).mono fun B₂ V₂ ⟨e, s₂, o₂⟩ => ?_)
  · have l₁ := congrArg (·.lists (x, 0)) (o.trans (o₁ j hj)); have same := o
    simp only [shared, own, Prod.mk.injEq, Own.mk.injEq, served, Own.sent, listOf, update_self] at e o l₁
    have gate : B'.Lets C (.show j (x, 0) 0) := by simp [Book.Lets, l₁, e, re₁, listOf]
    rw [one_act (k := key.pub) (e.1.trans (k₁.trans s.key))]
    simp only [Book.act, Book.onList, l₁, Option.elim_some]
    rw [if_pos ⟨chain, by simp [View.answered], gate⟩]
    exact reaches_pure ⟨rfl, rfl, own_leave same fun y => by simp [o], fun i hi => by simp [own, Book.leave, Book.setMarks, hi]⟩
  subst e
  simp only [shared, Prod.mk.injEq] at s₂
  have parts (j) (hj : j ∈ x.signers \ Cs) : B₂.took j = 0 ∧ (∀ v ∈ B₂.called j, v.list.coin = (x, 0)) ∧ B₂.mark j (.attempt a') = .free ∧
      B₂.mark j (.kit κ') = .free ∧ (x, 1) ∈ B₂.coins j := by
    have o := (o₂ j).trans (if_pos hj); have o' := o₁ j hj
    simp only [new, own, Own.mk.injEq, served, Own.sent, Own.masked, Own.listed] at o o'
    simp [o, o', Book.leave, Book.setMarks, Book.In, s.parts hj, listOf, Listing.items, ne'.symm]
  refine (serves (n := (x, 1)) hc' hh (s₂.1.trans (k₁.trans s.key)) (fun j hj => (parts j hj).1) (fun j hj => ?_) (fun e => by simpa [listOf] using (parts h hh).2.1 _ e)
    (s₂.2.2.2.1.trans sh₁) (s₂.2.2.2.2.1.trans (ba₁.trans s.barred)) (kits ▸ s.sure κ' hκ')).mono ?_
  · simp [Book.Lists, listOf, parts j hj, Listing.items, g', Profile.longest, chain]
  · rintro B₃ V₃ ⟨-, -, -, -, si, π', D', f', re, -⟩
    refine ⟨by rw [si, s₂.2.2.2.2.2.2, si₁, s.signed], ⟨⟨listOf (x, 0) m [(a, κ), (a', κ')], 0, f, 1, some 0⟩, ?_, rfl, rfl, rfl⟩, _, by rw [re]; exact update_self .., rfl, rfl, rfl⟩
    rw [re, update_of_ne (by simp), s₂.2.2.2.2.2.1, re₁]; exact update_self ..

/-- A request for each set of T signers and each admitted L and κ: all groups, wires and pairs of two full batches. -/
def whole (S : Finset p.Signer) (L : Finset p.Helper) (κ : ℕ) : p.Req := ⟨S, fun _ => 1, L, κ, 0, 0, univ, univ, univ⟩
theorem setting_whole (b : Bounded C Cs) {S L κ} (hS : #S = p.T) (hL : p.admits #L κ) (one : 1 ≤ κ) (two : 2 ≤ p.most) (cap : p.most * κ ≤ Q)
    (self : ∀ j ∉ Cs, ∀ a ∈ p.self j, a ∉ C) : Setting C Cs Q (whole S L κ) ∧ (S \ Cs).Nonempty ∧
      (whole S L κ).Pairs (nameOf 0 0 0) (nameOf 0 0 0) ∧ (whole S L κ).Pairs (nameOf 0 1 0) (nameOf 0 1 0) ∧ nameOf 0 0 0 ≠ nameOf 0 1 0 := by
  have : Nonempty (Fin p.most) := ⟨⟨0, by omega⟩⟩
  refine ⟨⟨b, ⟨⟨hS, hL⟩, univ_nonempty, univ_nonempty, by simp [whole]⟩, card_image_le.trans (by simpa [whole] using cap), two, fun _ _ => rfl,
    fun j hj => self j (mem_sdiff.1 hj).2⟩, card_pos.1 (by have := le_card_sdiff Cs S; have := b.2.2; omega),
    ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), mem_univ _, 0, one, rfl, rfl⟩, ⟨(⟨1, two⟩, ⟨1, two⟩), mem_univ _, 0, one, rfl, rfl⟩, by decide⟩
/-- Two of three holders sign on chains, and one may be corrupt. -/
abbrev three : Profile where
  N := 3
  f := 1
  N' := 3
  T := 2
  T₁ := 2
  T₂ := 2
  most := 2
  chain := true
  admits M κ := M = 3 ∧ κ = 1
  self := some
  maker _ _ := Fin.castSucc
  dev := (10 ^ 6, 10 ^ 6)
  rank _ _ j := j.castLE (by norm_num)
  Said := Unit
theorem three_ok : three.Ok := by
  have s₁ : Row.three.smooth₁ ≤ 10 ^ 11 := by norm_num [Row.smooth₁, Row.step₁, Row.k₁, Row.k₂, Row.n, q]
  have s₂ : Row.three.smooth₂ ≤ 10 ^ 11 := by norm_num [Row.smooth₂, Row.step₂, Row.k₂, Row.n, q]
  exact ⟨⟨by simp, by simp, fun _ => ⟨fun _ => show #{t : Fin 2 | t.val < 2} = 2 by decide, fun _ => by simp⟩, ⟨by norm_num, by norm_num, by norm_num; linarith, by norm_num; linarith⟩,
    fun _ _ => Fin.castLE_injective (by norm_num)⟩, by norm_num, fun _ _ h => by simp [h.1], fun _ _ => Fin.castSucc_injective _⟩
/-- **The premises hold together,** inside at two of three holders with one corrupt, for a stock key, a fixed hash and two messages. -/
theorem met : ∃ (H : Bytes → Out) (key : Key) (m m' : Bytes) (c c' : Chal) (x : three.Req) (h : three.Signer) (a κ a' κ' : Name),
    key.2 ∈ Stock.key.support ∧ KeyTest key.2 ∧ Steady H key m c ∧ Steady H key m' c' ∧ m ≠ m' ∧ Setting {0} {0} 2 x ∧ h ∈ x.signers \ {0} ∧
      x.Pairs a κ ∧ x.Pairs a' κ' ∧ a ≠ a' ∧ κ ≠ κ' := by
  obtain ⟨H, key, m, m', _, c, a, b, _, _, _, d, e, _, f⟩ := MoulinTables.Witness.steady_met
  obtain ⟨s, ⟨h, hh⟩, g, g', ne⟩ := setting_whole (p := three) (C := {0}) (Cs := {0}) (Q := 2) ⟨three_ok, by simp, by simp⟩ (S := {0, 1}) (L := univ) (κ := 1)
    (by decide) ⟨by simp, rfl⟩ le_rfl le_rfl le_rfl (by simp)
  refine ⟨H, key, m, m', c, -c, _, h, _, _, _, _, a, b, d, e, ?_, s, hh, g, g', ne, ne⟩
  rintro rfl
  exact f (by rw [← (d.2 0).symm.trans (e.2 0), sub_self])

end LargeFew.Plays
