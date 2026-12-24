import Graupel.Keygen.Links.Proof.Sim.Steps
/-! # The reply that the simulator names passes the tests of the ideal run exactly if the party's own tests pass -/
noncomputable section
namespace Graupel.Keygen.Links
open Classical Finset Function Common Whole
open Whole.Order (Takes)
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {v : Early}

/-- A reply with other private parts moves the view alike. -/
theorem takes_reply {o : Answers} {u w : View} {ι : ℕ} {p : Part} (t : Takes o u ι (p.reply 0 0 0 0 0) w) (x y z h k) (s : Whole.Run)
    (i : Party) : 23 ≤ ι ∧ ι ≤ 31 ∧ Takes o u ι (p.reply x y z h k) (if ι = 30 then { w with commits := z } else w) ∧
    (ι ≠ 31 → s.note i (p.reply x y z h k) = { s with
      named := if ι + 1 = 24 then update s.named i x else s.named, extra := if ι + 1 = 25 then update s.extra i y else s.extra }) ∧
    (ι = 28 → ∃ J, p = .digits J) ∧ (ι = 30 → ∃ c, p = .vows c) ∧ (ι = 31 → w = u ∧ ∃ r, p = .openings r) := by
  cases p <;> dsimp only [Part.reply] at t ⊢ <;> cases t <;>
    refine ⟨by omega, by omega, ?_, fun n => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;>
    first | omega | exact ⟨_, rfl⟩ | exact ⟨rfl, _, rfl⟩ | rfl | (rw [if_neg (by omega)]; constructor <;> assumption) | exact .commits _
theorem Tables.Commits.unique {t : Tables Λ} {h L κ κ'} (a : t.Commits N C h L κ) (b : t.Commits N C h L κ') : κ = κ' := funext fun c => by
  have a := a c; have b := b c
  split_ifs at a b
  · obtain ⟨p, e, a⟩ := a; obtain ⟨p', e', b⟩ := b
    obtain rfl := Option.some.inj (e.symm.trans e'); rw [a, b]
  · rw [a, b]
namespace World
variable {W : World Λ} {i j k : Party} {ι : ℕ} {h : Λ.Hist}
theorem Core.round (c : W.Core T N C v) (r : (W.a i).round ≠ 0) : W.s.round i = (W.a i).round := by
  have := (c.now i).round; rwa [if_neg r] at this
/-- Parties that sent in round 31 on one history hold one list of commitments. -/
theorem Core.vows (c : W.Core T N C v) (e : W.log j 31 = some h) (e' : W.log k 31 = some h) : (W.a j).vows = (W.a k).vows := by
  have := ((c.sent _ _ _ e).opening rfl).1.symm.trans ((c.sent _ _ _ e').opening rfl).1
  simpa using this
/-- Parties that sent on one history sent on one view. -/
theorem Core.alike (c : W.Core T N C v) (e : W.log j ι = some h) (e' : W.log k ι = some h) : W.s.sent j ι = W.s.sent k ι := by
  obtain ⟨w, a, p, q⟩ := (c.sent _ _ _ e).view
  obtain ⟨w', a', p', q'⟩ := (c.sent _ _ _ e').view
  obtain ⟨-, rfl⟩ := a.unique a'
  by_cases n : ι = 31
  · subst n
    obtain ⟨κ, x, y⟩ := q rfl; obtain ⟨κ', x', y'⟩ := q' rfl
    rw [c.vows e e'] at x
    rw [y, y', x.unique x']
  · rw [p n, p' n]
theorem Core.view (c : W.Core T N C v) (l : 23 ≤ (W.a i).round) (l' : (W.a i).round ≤ 31) :
    W.s.sent i (W.a i).round = some (W.s.view i) ∧ ((W.a i).round ≠ 31 → W.s.view i = (W.a i).view) ∧
      ((W.a i).round = 31 → ∃ κ, W.s.view i = { (W.a i).view with commits := κ }) := by
  obtain ⟨e, a⟩ := (c.now i).now l l'
  obtain ⟨w, a', p, q⟩ := (c.sent _ _ _ e).view
  obtain ⟨-, rfl⟩ := a.unique a'
  rw [Run.view, c.round (by omega)]
  by_cases n : (W.a i).round = 31
  · obtain ⟨κ, -, y⟩ := q n
    rw [n, y]; exact ⟨rfl, fun m => (m rfl).elim, fun _ => ⟨κ, rfl⟩⟩
  · rw [p n]; exact ⟨rfl, fun _ => rfl, fun m => (n m).elim⟩
theorem Core.echo (c : W.Core T N C v) (r : (W.a i).round = ι) (l : 23 ≤ ι) (l' : ι ≤ 31)
    (e : ∀ k ∈ honest N C, W.log k ι = some (W.a i).hist) : W.s.Echo N C ι (W.s.view i) := fun k hk => by
  subst r; rw [c.alike (e k hk) ((c.now i).now l l').1, (c.view l l').1]
/-- The tests of the ideal run and of the party agree. -/
theorem Core.passes (c : W.Core T N C v) {p : Part} (heard : W.Heard N C i p) (r : (W.a i).round = ι) (l : 23 ≤ ι) (l' : ι ≤ 31)
    (h₁ : ι = 28 → ∃ J, p = .digits J) (h₂ : ι = 30 → ∃ y, p = .vows y) (h₃ : ι = 31 → ∃ y, p = .openings y) {w w' : View}
    (e : ι < 30 → w' = w) (x : Point) (hx : ι ≠ 28 → x = (W.a i).points) :
    W.s.Passes T N C loads i (W.s.view i) w' ι ↔ Seat.Passes T N loads { W.a i with points := x } w ι := by
  have n := c.now i
  have cases : ι = 23 ∨ ι = 24 ∨ ι = 25 ∨ ι = 26 ∨ ι = 27 ∨ ι = 28 ∨ ι = 29 ∨ ι = 30 ∨ ι = 31 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  iterate 2 rw [e (by omega)]; exact Iff.rfl
  · rw [e (by omega)]
    show (i.val < T → Fits ((W.s.draws i).projected w.bits)) ↔ ((W.a i).me.val < T → Fits ((W.a i).draw.projected w.bits))
    rw [n.me, c.first.1]
    exact imp_congr_right fun u => by rw [n.draw u (by omega), if_neg (by omega)]
  iterate 2 rw [e (by omega)]; exact Iff.rfl
  · obtain ⟨J, rfl⟩ := h₁ rfl
    rw [e (by omega)]; exact and_iff_right (c.echo r l l' fun k hk => (heard.digits J rfl k hk).1)
  · rw [e (by omega)]
    show (w.lists i = (W.s.view i).list (W.s.points T N C i) ∧ _) ↔ (w.lists (W.a i).me = (W.a i).view.list x ∧ _)
    rw [n.me, hx (by omega), n.points (by omega) (by omega), if_neg (by omega), if_neg (by omega), (c.view (by omega) (by omega)).2.1 (by omega)]
  · obtain ⟨y, rfl⟩ := h₂ rfl
    exact iff_of_true (c.echo r l l' fun k hk => ((heard.vows y rfl).1 k hk).1) trivial
  · obtain ⟨y, rfl⟩ := h₃ rfl
    exact iff_of_true ⟨c.echo r l l' fun k hk => ((heard.openings y rfl).1 k hk).1, (heard.openings y rfl).2.2⟩ trivial
end World

theorem readies : Readies := by
  intro Λ T N C loads v W i p sealed w b c hi heard t ι a a' x
  have n := c.now i
  obtain ⟨l, l', t', note, h₁, h₂, h₃⟩ := takes_reply t _ _ _ _ _ W.s i
  obtain ⟨-, v₁, v₂⟩ := c.view l l'
  obtain ⟨e, vs⟩ := n.now l l'
  have me : a'.me = i := n.me
  have pass := fun w' (e : ι < 30 → w' = w) => c.passes (loads := loads) heard rfl l l' h₁ h₂ (fun u => (h₃ u).2) e a.points fun u => if_neg u
  rw [c.round (by omega)]
  by_cases last : ι = 31
  · obtain ⟨rfl, r, rfl⟩ := h₃ last
    refine ⟨_, ?_, pass _ (by omega), fun u => (u last).elim, fun _ => ⟨rfl, rfl, r, rfl⟩⟩
    rw [show (W.a i).round = 31 from last]; exact .store ..
  rw [v₁ last] at pass ⊢
  refine ⟨_, t', pass _ fun u => if_neg (by omega), fun _ => ⟨(note last).trans ?_, hi, ⟨rfl, by omega, by omega⟩, me, n.held,
    ⟨fun _ => rfl, vs.next t⟩, ⟨fun u => if_neg (by omega), fun u => ⟨_, fun y => ?_, if_pos (by omega)⟩⟩, fun u => ?_, ?_,
    ⟨rfl, ?_, fun u => if_neg (show ι ≠ 24 by omega)⟩, fun u => ?_, fun u => ?_⟩, fun u => (last u).elim⟩
  · refine congrArg₂ (fun x y => ({ W.s with named := x, extra := y } : Whole.Run))
      (if_ctx_congr Iff.rfl (fun u => congrArg (update _ i) (funext fun y => ?_)) fun _ => rfl)
      (if_ctx_congr Iff.rfl (fun _ => congrArg (update _ i) ?_) fun _ => rfl)
    · show (W.m.t.known a'.me y (a'.me, y, .point a'.dealt.1 a'.dealt)).2.1 = _
      rw [me, show a'.dealt = a'.hist from if_pos (show ι = 23 by omega)]
    · show W.m.t.added T N C a'.me a'.dealt a'.sealed = _
      rw [me]
  · obtain ⟨y, rfl⟩ := h₂ (by omega)
    have name : a'.dealt.1 = a'.hist.1 := by
      obtain ⟨g, q⟩ := Option.isSome_iff_exists.1 (c.logged (j := i) (ι := 24) (by omega) (by omega) (by omega))
      have : a'.dealt = (W.a i).dealt := if_neg (show ι ≠ 23 by omega)
      rw [this, ((c.sent _ _ _ q).deal rfl).1]; exact (c.sent _ _ _ q).name
    split_ifs with q
    · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 ((heard.vows _ rfl).2 _ q.1 q.2)
      refine ⟨z, hz, congrArg (fun z => (partialInv MoulinUnaided.shareBits (_ - z)).getD 0 + _) ?_⟩
      exact congrArg (·.getD 0) ((congrArg (fun s => W.m.t.pads (Λ.sid s, _, _)) name).trans hz)
    · rfl
  · refine (n.draw u l).trans ?_
    split_ifs <;> first | rfl | omega
  · show (if ι = 28 then _ else _) = _
    rw [n.points (by omega) (by omega)]
    split_ifs <;> first | rfl | omega
  · show (if ι = 23 then _ else _) = _
    split_ifs <;> first | rfl | omega
  · obtain ⟨J, rfl⟩ := h₁ (by omega); exact heard.digits J rfl
  · obtain ⟨y, rfl⟩ := h₂ (by omega); exact ⟨rfl, (heard.vows y rfl).1⟩
end Graupel.Keygen.Links
