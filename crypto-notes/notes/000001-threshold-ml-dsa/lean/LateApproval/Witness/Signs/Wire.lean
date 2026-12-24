import LateApproval.Proof.Honest.ThreeSigns
import LateApproval.Proof.Gate.Wire
import MoulinTables.Witness.Wire.Signs

/-! # Honest runs on messages sign after a late approval, in three rounds -/
noncomputable section
namespace LateApproval.Three.Wire.Honest
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinTables MoulinTables.Wire MoulinTables.Wire.Witness
open MoulinTables.Wire.Clerk hiding signsTwice
open MoulinCores (Valid commitment)
open MoulinCores.Wire.Witness.Run (Joint)
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {Q : ℕ} {ε : ℝ}

/-- A run on messages behind the gate, under fixed oracles. -/
def run (C C' : Finset p.Party) (Q : ℕ) {α : Type} (H : Bytes → Out) (g : (z : Table R) → z.Val) (key : Key) (A : Late R α) :=
  fixed (oracles H g) (played C C' Q key (door.gated A))
theorem played_prompt {α : Type} (key : Key) (A : Player R α) :
    played C C' Q key A = (fun r => (r.1.1, r.2)) <$> played C C' Q key (door.gated (door.prompt A)) := by
  conv_lhs => rw [← transparent _ _ _ _ door A, Door.shut, Clerk.played, serve_map]
  rfl
/-- The run from key generation on, beside random oracles and behind the gate: both lists give a signature that the stock verifier accepts, and both messages are
signed late and approved. -/
def signsTwice (C C' : Finset p.Party) (Q : ℕ) (R : Rings p) (v : Choices p) (msg msg' : Bytes) : P Prop := do
  let key ← sample (ideal Stock.key)
  let r ← aside Table.law (played C C' Q key (door.gated (door.prompt (onMessages C C' Q R v msg msg'))))
  match r.1.1.first.bind (·.sig), r.1.1.second.bind (·.sig) with
  | some σ, some σ' => do pure ((← accepts call 55 key.pub.pk msg σ) ∧ (← accepts call 55 key.pub.pk msg' σ') ∧
      ∀ ν ≠ .released, Excused C r.2.1.book r.1.2 msg ν ∧ Excused C r.2.1.book r.1.2 msg' ν)
  | _, _ => pure False

section
variable {H : Bytes → Out} {g : (z : Table R) → z.Val} {key : Key}
theorem _root_.MoulinTables.Wire.Witness.Twin.called {B : Book p} {W : Desk R} (h : Twin key C B W) : W.book.called = B.called := by rw [h.book]
/-- Both runs, with the same views sent if the noise is short and the locks stay shut. -/
theorem alongside {v : Choices p} (hp : p.Ok) (hw : Wired (R := R) C C' ε v key) (msg msg' : Bytes) :
    Joint (fun r r' => (Tame r.1.1.sums r.2 ∧ Wide C C' g r.1.2 ↔ Tame r'.1.sums r'.2.2 ∧ Wide C C' g r'.2.1.book) ∧
      (Tame r.1.1.sums r.2 ∧ Wide C C' g r.1.2 → r'.1 = r.1.1 ∧ r'.2.1.book.called = r.1.2.called ∧ r'.2.2 = r.2))
      (honestRun C C' Q v H key msg msg') (wireRun C C' Q H g v key msg msg') := by
  obtain ⟨e1, e2⟩ := early p R ε H g key C C' Q v hp hw
  obtain ⟨hR, hC, hf, -, short⟩ := hw
  have served {β : Type} (e) (A : Adversary p β) (T s) : lawWith (wire H g key C C' Q) (A.serve (clerk C C' Q e) T) s =
      (lawWith (clerkHost H g key C C' Q e) A (T, s)).map fun r => ((r.1, r.2.1), r.2.2) := lawWith_serve ..
  rw [honestRun, MoulinTables.Honest.fixed_serve, MoulinTables.Honest.around_eq, lawWith_serve, wireRun, fixed_played, Clerk.onMessages, lawWith_seq, served, PMF.bind_map,
    ← PMF.map_id (PMF.bind _ _)]
  refine Joint.map _ _ ?_
  rw [coordinate, lawWith_seq]
  refine e1.bind ?_
  rintro ⟨k, s⟩ ⟨_, t⟩ ⟨rfl, f, kk, made⟩
  cases k with
  | none => exact .pure ⟨and_congr (by rw [show Prod.snd s = t.2.2 from f.vault.symm]; rfl) f.twin.wide.symm, fun _ => ⟨rfl, f.twin.called, f.vault⟩⟩
  | some k =>
    obtain rfl := f.twin.keyed k kk
    simp only [comp_apply]
    rw [lawWith_seq, lawWith_seq, served, PMF.bind_map]
    refine (e2 _ s t f kk made).bind ?_
    rintro ⟨sums, s⟩ ⟨_, t⟩ ⟨rfl, f, kk⟩
    simp only [comp_apply]
    rw [lawWith_map, served, PMF.map_comp, ← PMF.map_id (lawWith _ _ s)]
    refine Joint.map _ _ ?_
    change Joint _ (lawWith (idealHost H key C C' Q) (afterStock C v key.pub sums msg msg') s) _
    have a (r : Outcome × Book p × Vault p) (hr : r ∈ (lawWith (idealHost H key C C' Q) (afterStock C v key.pub sums msg msg') s).support) :
        Tame r.1.sums r.2.2 ↔ Tame sums s.2 := by
      rw [lawWith_leaves (after_sums v key.pub sums msg msg') _ r hr, Tame, ideal_nonces (after_late ..) s r hr]; rfl
    have b (r : Outcome × Tally R × Desk R × Vault p)
        (hr : r ∈ (lawWith (clerkHost H g key C C' Q fun a => (sums.getD a 0).1) (afterStock C v key.pub sums msg msg') t).support) :
        Tame r.1.sums r.2.2.2 ↔ Tame sums s.2 := by
      rw [lawWith_leaves (after_sums v key.pub sums msg msg') _ r hr, Tame,
        clerk_nonces (after_late ..) t r hr, f.vault]; rfl
    by_cases tame : Tame sums s.2
    · refine (late_joint (fun x hx => ?_) (after_late ..) (f.tied kk)).mono fun r r' i => i.elim (fun i =>
        ⟨and_congr (by simp only [id, comp_apply, i.1, i.2.vault]) i.2.twin.wide.symm, fun _ => ⟨i.1.symm, i.2.twin.called, i.2.vault⟩⟩)
        fun i => ⟨iff_of_false (fun x => i.1 x.2) fun x => i.2 x.2, fun x => (i.1 x.2).elim⟩
      cases x <;> first | exact hx.elim | skip
      exacts [fun s t i _ => alike_plus _ _ _ s t i, fun s t i _ => alike_list hp hR hC hf _ _ s t i, fun s t i _ => alike_step hp hR hC hf _ _ _ _ _ s t i,
        alike_ask hp hR hC hf short tame _, fun s t i _ => alike_reclaim _ _ _ s t i]
    · exact .indep fun r hr r' hr' => ⟨iff_of_false (fun x => tame ((a r hr).1 x.1)) fun x => tame ((b r' hr').1 x.1), fun x => (tame ((a r hr).1 x.1)).elim⟩
end

/-- **All tests can pass together on messages, after a late approval,** and both messages are then signed late and approved. -/
theorem may_sign (v : Choices p) (H : Bytes → Out) (key : Key) (msg msg' : Bytes) (i : ℕ) (h : Runs C Q v key) (hw : Wired (R := R) C C' ε v key)
    (hp : p.rank = Moulin.ranked) (hr : 11 ≤ v.digits) (hT : p.T₂ ≤ 25) (h2 : size key.2.2 ≤ 4)
    (hc : ∀ m ∈ [msg, msg'], Admitted (sampleInBall (H (commitment H key.pub.pk m 0)))) (hi : i + 1 < v.stock) :
    ∃ g : (z : Table R) → z.Val, ∃ r ∈ (run C C' Q H g key (door.prompt (onMessages C C' Q R v msg msg'))).support,
      let o := r.1.1; let err := digitError v.digits p.T₂
      (∃ x ∈ o.first, ∃ x' ∈ o.second, x.position = i ∧ Met H key r.2.2 (v.first key.1.2 o.sums msg) err o.sums x ∧ Met H key r.2.2 (v.second key.1.2 o.sums x msg') err o.sums x') ∧
      ∀ ν ≠ .released, Excused C r.2.1.book r.1.2 msg ν ∧ Excused C r.2.1.book r.1.2 msg' ν := by
  obtain ⟨g, wide⟩ := wide_met hw.1 hw.2.1 hw.2.2.1
  obtain ⟨u, hu, ⟨G, d, V, hd, mem, en, st⟩, met⟩ :=
    maySign_at (verdict coinTail knownErrors) knownErrors shifts p C C' Q v H key msg msg' i h hp hr hT hw.2.2.2.2 h2 hc hi
  obtain ⟨len, out⟩ := beyond hd v mem
  have tame : Tame u.1.1.sums u.2 := fun a => by
    by_cases c : a < v.stock
    · have := Rate.size_offset 0
      rw [(st a c).1, (st a c).2, show (MoulinTables.Honest.quiet key.1.2 0).1 + (MoulinTables.Honest.calm key (v.cover a)).mask = -offset 0 by simp [MoulinTables.Honest.quiet, MoulinTables.Honest.calm], size_neg]
      omega
    · rw [en, out a (by omega), List.getD_eq_default _ _ (by simp only at len; omega)]
      simp [centred_zero, size_zero]
  obtain ⟨r, hr, -, b⟩ := joint_left (alongside (H := H) (g := g) (Q := Q) h.1 hw msg msg') hu
  obtain ⟨e, called, f⟩ := b ⟨tame, wide _⟩
  rw [wireRun, played_prompt, Three.fixed_fmap] at hr
  obtain ⟨t, ht, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  have kept := Ends.fixed (holds p R C C' Q key _ _) _ t ht
  have late : SignedLate C u.1.2 msg ∧ SignedLate C u.1.2 msg' := by
    obtain ⟨x, hx, x', hx', -⟩ := met
    rw [honestRun, ← run_prompt] at hu
    obtain ⟨w, hw', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
    have ex := (signsLate p C C' Q v H key msg msg' h hw.2.1 hw.2.2.1.le w hw').2.1 .signedLate
    exact ⟨ex.1 (Option.ne_none_iff_exists'.2 ⟨x, hx⟩), ex.2 (Option.ne_none_iff_exists'.2 ⟨x', hx'⟩)⟩
  have move {m} (a : SignedLate C u.1.2 m) : SignedLate C t.2.1.book m := by
    simpa only [SignedLate, Book.Agreed, show t.2.1.book.called = _ from called] using a
  refine ⟨g, t, ht, by rw [show t.1.1 = _ from e, show t.2.2 = _ from f]; exact met, fun ν ne => ?_⟩
  cases ν
  exacts [(ne rfl).elim, ⟨move late.1, move late.2⟩, ⟨kept.2 _ (move late.1), kept.2 _ (move late.2)⟩]

open MoulinTables.Witness (large small rows_ok answer answer_admitted) in
/-- **On both rows two lists sign on messages after a late approval,** beside random oracles and any corrupt set of at most `f` parties that follow the steps. -/
theorem rows_sign : ∀ p ∈ [large, small], ∀ (R : Rings p) (ε : ℝ), R.Ok ε → ∀ (C C' S S' : Finset p.Party) (k : ℕ) (msg msg' : Bytes),
    C ⊆ C' → #C' = p.f → #S = p.T → #S' = p.T → 2 ≤ k → k ≤ 16 →
    ∃ v : Choices p, v.stock = k ∧ v.signers = S ∧ v.signers' = S' ∧ 0 < Pr (signsTwice C C' k R v msg msg') := by
  intro p hp R ε hR C C' S S' k msg msg' hC hf hS hS' k1 k2
  have ⟨ok, u, rk, hT₂⟩ : p.Ok ∧ p.preparers = univ ∧ p.rank = Moulin.ranked ∧ p.T₂ ≤ 25 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    exacts [⟨rows_ok.1, rfl, by rw [large, MoulinTables.Witness.row], by decide⟩,
      ⟨rows_ok.2.1, rfl, by rw [small, MoulinTables.Witness.row], by decide⟩]
  have := ok.sizes.2.2.2
  let v : Choices p := ⟨k, 11, S, S', [k], [], 0, 0, Named.split (R := R) C' {}, 0, fun _ => List.replicate (p.T₂ - 1) 0⟩
  let key : Key := (0, 0)
  have test : KeyTest 0 := by simp [KeyTest, gram, cross, MoulinCores.sideSquares, Negacyclic.mul, Negacyclic.elt]
  obtain ⟨g, r, hr, ⟨x, hx, x', hx', -, ⟨-, -, _, _, _, -, -, -, s, val⟩, -, -, _, _, _, -, -, -, s', val'⟩, ex⟩ :=
    may_sign (R := R) (C := C) (C' := C') (Q := k) v (fun _ => answer) key msg msg' 0
      ⟨ok, (card_le_card hC).trans hf.le, by simp [v, u, hS, hS'], by simp only [v]; omega, k2, le_rfl, by simp [v],
        fun a => ⟨split_sums ok hR hC hf _ a, by simp [v]; omega⟩, test⟩
      ⟨hR, hC, hf, fun a => ⟨fun _ => u ▸ subset_univ _, fun _ => u ▸ subset_univ _, rfl⟩, size_zero.trans_le (by norm_num)⟩ rk le_rfl hT₂
      (size_zero.trans_le (by norm_num)) (fun _ _ => answer_admitted.2) k1
  refine ⟨v, rfl, rfl, rfl, ENNReal.toReal_pos ((PMF.mem_support_iff ..).1 (MoulinCores.Witness.mem_law.2 ⟨fun _ => answer, ?_⟩)) (PMF.apply_ne_top _ _)⟩
  rw [signsTwice, fixed_bind, fixed_sample]
  refine (PMF.mem_support_bind_iff ..).2 ⟨key, ?_, ?_⟩
  · simp only [ideal, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨0, PMF.mem_support_uniformOfFintype _, 0, Threshold.Witness.Diagonal.zero_key, rfl⟩
  · rw [fixed_bind]
    refine (PMF.mem_support_bind_iff ..).2 ⟨r, mem_aside hr, ?_⟩
    rw [show r.1.1.first = some x from hx, show r.1.1.second = some x' from hx', Option.bind_some, Option.bind_some, s, s']
    have ac {m σ} (h : Valid (fun _ => answer) key.pub.pk m σ) : fixed (fun _ => answer) (accepts call 55 key.pub.pk m σ : P Prop) = .pure True := by
      rw [fixed_accepts (f := fun _ => answer) fun _ => rfl, ← fixed_accepts (g := fun _ => answer) (h := fun _ => pure answer) fun _ => rfl, h]; rfl
    dsimp only
    rw [fixed_bind, ac (m := msg) val, PMF.pure_bind, fixed_bind, ac (m := msg') val', PMF.pure_bind, fixed_pure]
    simpa using ex

end LateApproval.Three.Wire.Honest
