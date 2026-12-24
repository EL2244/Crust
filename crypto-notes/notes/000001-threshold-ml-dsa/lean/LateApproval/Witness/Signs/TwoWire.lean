import LateApproval.Proof.Honest.Two
import LateApproval.Proof.Honest.Three
import LateApproval.Proof.Gate.TwoWire
import MoulinTables.Witness.Two.Wire.Signs

/-! # Honest runs on messages sign after a late approval, in two rounds -/
noncomputable section
namespace LateApproval.Two.Wire.Honest
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinTables (Admitted digitError KeyTest gram cross offset coinTail shifts)
open MoulinTables.Two MoulinTables.Two.Wire MoulinTables.Two.Wire.Witness
open MoulinTables.Two.Wire.Clerk hiding signsTwice
open MoulinTables.Honest (only_bind only_map only_call only_each only_mapM only_forM only_pure)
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
  let r ← aside Table.law (played C C' Q key (door.gated (door.prompt (onMessages C Q R v msg msg'))))
  match r.1.1.first.bind (·.sig), r.1.1.second.bind (·.sig) with
  | some σ, some σ' => do pure ((← accepts call 55 key.pub.pk msg σ) ∧ (← accepts call 55 key.pub.pk msg' σ') ∧
      ∀ ν ≠ .released, Excused C r.2.1.book r.1.2 msg ν ∧ Excused C r.2.1.book r.1.2 msg' ν)
  | _, _ => pure False

/-- The call reclaims for no corrupt party. -/
def Fair (C : Finset p.Party) (x : Bytes ⊕ Call p) : Prop := ∀ j n i, x = .inr (.reclaim j n i) → j ∉ C
theorem fair_forM {n i} (l : List p.Party) (h : ∀ j ∈ l, j ∉ C) : Only (Fair C) (l.forM fun j => ask (.reclaim j n i)) := by
  induction l with
  | nil => trivial
  | cons j l ih => exact only_bind (only_call fun _ _ _ e => by cases e; exact h _ (by simp)) fun _ => ih fun j m => h j (by simp [m])
theorem fair_asks (n k i : ℕ) : Only (Fair C) (asks n k i) := by
  induction k generalizing i with
  | zero => trivial
  | succ k ih => exact only_bind (only_call fun _ _ _ e => nomatch e) fun _ => by split; exacts [trivial, ih _]
theorem fair_rounds (S : List p.Party) (n toss plan i) : Only (Fair C) (rounds S n toss plan i) := by
  induction plan generalizing i with
  | nil => trivial
  | cons more plan ih =>
    exact only_bind (only_mapM (fun j => show Only (Fair C) (ask (.step j n toss more)) from only_call fun _ _ _ e => nomatch e) _) fun _ =>
      only_bind (fair_asks ..) fun _ => by split; exacts [trivial, ih ..]
theorem fair_serve (k : Public) (sums) (l : Listing p) (plan) : Only (Fair C) (serveList C k sums l plan) := by
  simp only [serveList, challengeOf, digest, accepts, verify, recompute]
  repeat' first
    | exact only_pure _
    | exact fair_rounds ..
    | exact fair_forM _ fun _ m => (mem_sdiff.1 (mem_toList.1 m)).2
    | exact only_call fun _ _ _ e => nomatch e
    | refine only_each fun _ => ?_
    | refine only_bind ?_ fun _ => ?_
    | refine only_map _ ?_
    | refine only_mapM (fun _ => ?_) _
    | split
theorem fair_coordinate (v : Choices p) (msg msg' : Bytes) : Only (Fair C) (coordinate C v msg msg') := by
  simp only [coordinate, stock]
  repeat' first
    | exact only_pure _
    | exact fair_serve ..
    | exact only_call fun _ _ _ e => nomatch e
    | refine only_bind ?_ fun _ => ?_
    | refine only_map _ ?_
    | refine only_forM (fun _ => ?_) _
    | refine only_mapM (fun _ => ?_) _
    | split
/-- The coordinator reclaims for honest parties alone, so it does not matter whether corrupt parties may reclaim at will. -/
theorem no_reclaim (v : Choices p) (H key msg msg') : honestRun C ∅ Q v H key msg msg' = honestRun C C Q v H key msg msg' := by
  simp only [honestRun, MoulinTables.Two.Honest.fixed_serve, MoulinTables.Two.Honest.around_eq]
  have := fair_coordinate (C := C) v msg msg'
  generalize coordinate C v msg msg' = A at this
  generalize ({} : Book p) = B
  generalize ({} : Vault p) = V
  induction A generalizing B V with
  | ret a => rfl
  | draw l k ih => exact ext_mean fun f => by simp only [Prog.serve, lawWith, mean_bind]; exact mean_congr _ fun b hb => by rw [ih b (this b hb)]
  | ask x k ih =>
    have e : MoulinTables.Two.Honest.parties C ∅ Q x B = MoulinTables.Two.Honest.parties C C Q x B := by
      rcases x with x | x
      · rfl
      cases x with
      | reclaim j n i => simp only [MoulinTables.Two.Honest.parties, Book.step, Book.act, this.1 j n i rfl, notMem_empty]
      | _ => rfl
    rw [Prog.ask_eq, serve_seq, serve_seq, serve_call, serve_call, e, lawWith_seq, lawWith_seq]
    exact congrArg _ (funext fun r => ih _ (this.2 _) _ _)

section
variable {H : Bytes → Out} {g : (z : Table R) → z.Val} {key : Key}
theorem _root_.MoulinTables.Two.Wire.Witness.Twin.called {B : Book p} {W : Desk R} (h : Twin key C B W) : W.book.called = B.called := by rw [h.book]
/-- Both runs, with the same views sent if the noise is short and the locks stay shut. -/
theorem alongside {v : Choices p} (hp : p.Ok) (hw : Wired (R := R) C C' ε v key) (msg msg' : Bytes) :
    Joint (fun r r' => (Tame r.1.1.sums r.2 ∧ Wide C C' g r.1.2 ↔ Tame r'.1.sums r'.2.2 ∧ Wide C C' g r'.2.1.book) ∧
      (Tame r.1.1.sums r.2 ∧ Wide C C' g r.1.2 → r'.1 = r.1.1 ∧ r'.2.1.book.called = r.1.2.called ∧ r'.2.2 = r.2))
      (honestRun C ∅ Q v H key msg msg') (wireRun C C' Q H g v key msg msg') := by
  obtain ⟨e1, e2⟩ := early p R ε H g key C C' Q v hp hw
  obtain ⟨hR, hC, hf, pan, short⟩ := hw
  have served {β : Type} (e) (A : Adversary p β) (T s) : lawWith (wire H g key C C' Q) (A.serve (clerk C Q e) T) s =
      (lawWith (clerkHost H g key C C' Q e) A (T, s)).map fun r => ((r.1, r.2.1), r.2.2) := lawWith_serve ..
  rw [honestRun, MoulinTables.Two.Honest.fixed_serve, MoulinTables.Two.Honest.around_eq, lawWith_serve, wireRun, fixed_played, Clerk.onMessages, lawWith_seq, served, PMF.bind_map,
    ← PMF.map_id (PMF.bind _ _)]
  refine Joint.map _ _ ?_
  rw [coordinate, lawWith_seq]
  refine e1.bind ?_
  rintro ⟨k, s⟩ ⟨_, t⟩ ⟨rfl, f, kk, made, idle⟩
  cases k with
  | none => exact .pure ⟨and_congr (by rw [show Prod.snd s = t.2.2 from f.vault.symm]; rfl) f.twin.wide.symm, fun _ => ⟨rfl, f.twin.called, f.vault⟩⟩
  | some k =>
    obtain rfl := f.twin.keyed k kk
    simp only [comp_apply]
    rw [lawWith_seq, lawWith_seq, served, PMF.bind_map]
    refine (e2 _ s t f kk made idle).bind ?_
    rintro ⟨sums, s⟩ ⟨_, t⟩ ⟨rfl, f, kk⟩
    simp only [comp_apply]
    rw [lawWith_map, served, PMF.map_comp, ← PMF.map_id (lawWith _ _ s)]
    refine Joint.map _ _ ?_
    change Joint _ (lawWith (idealHost H key C Q) (afterStock C v key.pub sums msg msg') s) _
    have a (r : Outcome × Book p × Vault p) (hr : r ∈ (lawWith (idealHost H key C Q) (afterStock C v key.pub sums msg msg') s).support) :
        Tame r.1.sums r.2.2 ↔ Tame sums s.2 := by
      rw [lawWith_leaves (after_sums v key.pub sums msg msg') _ r hr, Tame, ideal_attempts (after_late ..) s r hr]; rfl
    have b (r : Outcome × Tally R × Desk R × Vault p)
        (hr : r ∈ (lawWith (clerkHost H g key C C' Q fun a => (sums.getD a 0).1) (afterStock C v key.pub sums msg msg') t).support) :
        Tame r.1.sums r.2.2.2 ↔ Tame sums s.2 := by
      rw [lawWith_leaves (after_sums v key.pub sums msg msg') _ r hr, Tame,
        clerk_attempts (after_late ..) t r hr, f.vault]; rfl
    by_cases tame : Tame sums s.2
    · refine (late_joint (fun x hx => ?_) (after_late ..) (f.tied kk)).mono fun r r' i => i.elim (fun i =>
        ⟨and_congr (by simp only [id, comp_apply, i.1, i.2.vault]) i.2.twin.wide.symm, fun _ => ⟨i.1.symm, i.2.twin.called, i.2.vault⟩⟩)
        fun i => ⟨iff_of_false (fun x => i.1 x.2) fun x => i.2 x.2, fun x => (i.1 x.2).elim⟩
      cases x <;> first | exact hx.elim | skip
      exacts [fun s t i _ => alike_plus _ _ _ s t i, fun s t i _ => alike_list hp hR hC hf _ _ s t i, fun s t i _ => alike_step hp hR hC hf _ _ _ _ s t i,
        alike_ask hp hR hC hf (fun a => (pan a).2.2.1) short tame _, fun s t i _ => alike_reclaim _ _ _ s t i]
    · exact .indep fun r hr r' hr' => ⟨iff_of_false (fun x => tame ((a r hr).1 x.1)) fun x => tame ((b r' hr').1 x.1), fun x => (tame ((a r hr).1 x.1)).elim⟩
end

/-- **All tests can pass together on messages, after a late approval,** and both messages are then signed late and approved. -/
theorem may_sign (v : Choices p) (H : Bytes → Out) (key : Key) (msg msg' : Bytes) (i : ℕ) (h : Runs C Q v key) (hw : Wired (R := R) C C' ε v key)
    (hp : p.rank = Moulin.ranked) (hr : 11 ≤ v.digits) (hT : p.T₂ ≤ 25) (h2 : size key.2.2 ≤ 4)
    (hc : ∀ m ∈ [msg, msg'], Admitted (sampleInBall (H (commitment H key.pub.pk m 0)))) (hi : i + 1 < v.stock) :
    ∃ g : (z : Table R) → z.Val, ∃ r ∈ (run C C' Q H g key (door.prompt (onMessages C Q R v msg msg'))).support,
      let o := r.1.1; let err := digitError v.digits p.T₂
      (∃ x ∈ o.first, ∃ x' ∈ o.second, x.position = i ∧ Met H key r.2.2 (v.from key.1.2 o.sums v.signers msg 0 0) err o.sums x ∧ Met H key r.2.2 (v.from key.1.2 o.sums v.signers' msg' 1 (i + 1)) err o.sums x') ∧
      ∀ ν ≠ .released, Excused C r.2.1.book r.1.2 msg ν ∧ Excused C r.2.1.book r.1.2 msg' ν := by
  obtain ⟨g, wide⟩ := wide_met hw.1 hw.2.1 hw.2.2.1
  obtain ⟨u, hu, ⟨G, d, V, hd, mem, en, st⟩, met⟩ :=
    maySign_at (verdict coinTail) knownErrors shifts p C ∅ Q v H key msg msg' i h hp hr hT hw.2.2.2.2 h2 hc hi
  obtain ⟨len, out⟩ := beyond hd v mem
  have tame : Tame u.1.1.sums u.2 := fun a => by
    by_cases c : a < v.stock
    · have := MoulinTables.Rate.size_offset 0
      rw [(st a c).1, (st a c).2, show (MoulinTables.Honest.quiet key.1.2 0).1 + 0 = -offset 0 by simp [MoulinTables.Honest.quiet], size_neg]
      omega
    · rw [en, out a (by omega), List.getD_eq_default _ _ (by simp only at len; omega)]
      simp [centred_zero, size_zero]
  obtain ⟨r, hr, -, b⟩ := MoulinTables.Wire.Witness.joint_left (alongside (H := H) (g := g) (Q := Q) h.1 hw msg msg') hu
  obtain ⟨e, called, f⟩ := b ⟨tame, wide _⟩
  rw [wireRun, played_prompt, Three.fixed_fmap] at hr
  obtain ⟨t, ht, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  have kept := Ends.fixed (holds p R C C' Q key _ _) _ t ht
  have late : SignedLate C u.1.2 msg ∧ SignedLate C u.1.2 msg' := by
    obtain ⟨x, hx, x', hx', -⟩ := met
    rw [no_reclaim, run_prompt] at hu
    obtain ⟨w, hw', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
    have ex := (signsLate p C C Q v H key msg msg' h subset_rfl h.2.1 w hw').2.1 .signedLate
    exact ⟨ex.1 (Option.ne_none_iff_exists'.2 ⟨x, hx⟩), ex.2 (Option.ne_none_iff_exists'.2 ⟨x', hx'⟩)⟩
  have move {m} (a : SignedLate C u.1.2 m) : SignedLate C t.2.1.book m := by
    simpa only [SignedLate, Book.Agreed, show t.2.1.book.called = _ from called] using a
  refine ⟨g, t, ht, by rw [show t.1.1 = _ from e, show t.2.2 = _ from f]; exact met, fun ν ne => ?_⟩
  cases ν
  exacts [(ne rfl).elim, ⟨move late.1, move late.2⟩, ⟨kept.2 _ (move late.1), kept.2 _ (move late.2)⟩]

open MoulinTables.Two.Witness (large middle rows_ok) in
open MoulinTables.Witness (answer answer_admitted) in
/-- **On both rows two lists sign on messages after a late approval,** beside random oracles and any corrupt set of at most `f` parties that follow the steps. -/
theorem rows_sign : ∀ p ∈ [large, middle], ∀ (R : Rings p) (ε : ℝ), R.Ok ε → ∀ (C C' S S' : Finset p.Party) (k : ℕ) (msg msg' : Bytes),
    C ⊆ C' → #C' = p.f → #S = p.T → #S' = p.T → 2 ≤ k → k ≤ 16 →
    ∃ v : Choices p, v.stock = k ∧ v.signers = S ∧ v.signers' = S' ∧ 0 < Pr (signsTwice C C' k R v msg msg') := by
  intro p hp R ε hR C C' S S' k msg msg' hC hf hS hS' k1 k2
  have ⟨ok, u, rk, hT₂⟩ : p.Ok ∧ p.preparers = univ ∧ p.rank = Moulin.ranked ∧ p.T₂ ≤ 25 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    exacts [⟨rows_ok.1, rfl, by rw [large, MoulinTables.Two.Witness.row], by decide⟩,
      ⟨rows_ok.2.1, rfl, by rw [middle, MoulinTables.Two.Witness.row], by decide⟩]
  have := ok.sizes.2.2.2
  let v : Choices p := ⟨k, 11, S, S', [k], 0, Named.split (R := R) C' {}, 0, fun _ => List.replicate (p.T₂ - 1) 0⟩
  let key : Key := (0, 0)
  have test : KeyTest 0 := by simp [KeyTest, gram, cross, MoulinCores.sideSquares, Negacyclic.mul, Negacyclic.elt]
  obtain ⟨g, r, hr, ⟨x, hx, x', hx', -, ⟨-, -, _, _, _, -, -, -, s, val⟩, -, -, _, _, _, -, -, -, s', val'⟩, ex⟩ :=
    may_sign (R := R) (C := C) (C' := C') (Q := k) v (fun _ => answer) key msg msg' 0
      ⟨ok, (card_le_card hC).trans hf.le, by simp [v, u, hS, hS'], by simp only [v]; omega, k2, le_rfl, by simp [v],
        fun a => ⟨split_sums ok hR hC hf _ a, by simp [v]; omega⟩, test⟩
      ⟨hR, hC, hf, fun a => ⟨fun _ => u ▸ subset_univ _, fun _ => u ▸ subset_univ _, u ▸ subset_univ _, rfl⟩, size_zero.trans_le (by norm_num)⟩ rk le_rfl hT₂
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

end LateApproval.Two.Wire.Honest
