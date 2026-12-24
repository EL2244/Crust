import Refine.MoulinBlock.Statement.Played
import Refine.MoulinUnaided.Proof.Played
import Refine.MoulinUnaided.Proof.Bytes
/-! # A block and its requests send what the scheme's party sends -/
noncomputable section
namespace Refine.MoulinBlock
open Common _root_.Moulin Classical
open _root_.MoulinUnaided (Attempt)
open Refine.MoulinUnaided (Gives)
open Refine.MoulinUnaided.Wire hiding M Both play play_ora both_digest both_openV play_given
open _root_.Block (Machine ora act)
open MoulinTracked.Signer (Slot)
variable [set : Grade]

abbrev M := Block.Party
variable (g : (z : IdealSigner.Oracle) → z.Answer)
/-- The scheme's form p and the plain form p' of one program on H give the value a. -/
def Both {α : Type} (p : M α) (p' : Prog Bytes (fun _ => Out) α) (a : α) : Prop :=
  (∀ ok β (k : α → M β), play g ok (p.bind k) = play g ok (k a)) ∧ Gives (fun y => g (.hash y)) p' a
variable {g} {α β : Type}
theorem Both.pure (a : α) : Both g (pure a) (pure a) a := ⟨fun _ _ _ => rfl, rfl⟩
theorem Both.hash (y : Bytes) : Both g (ora (.hash y)) (call y) (g (.hash y)) := ⟨fun _ _ _ => rfl, rfl⟩
theorem Both.bind {p p' a} {f : α → M β} {f' b} (h : Both g p p' a) (h' : Both g (f a) (f' a) b) :
    Both g (p >>= f) (p' >>= f') b := by
  refine ⟨fun ok γ k => ?_, ?_⟩
  · show play g ok ((p.bind f).bind k) = _
    rw [bind_assoc', h.1, h'.1]
  · unfold Gives; rw [_root_.Common.Threshold.Witness.fixed_bind, h.2, PMF.pure_bind]; exact h'.2
theorem Both.map {p p' a} (f : α → β) (h : Both g p p' a) : Both g (f <$> p) (f <$> p') (f a) :=
  h.bind (f := fun a => Pure.pure (f a)) (f' := fun a => Pure.pure (f a)) (.pure _)
theorem Both.each : ∀ (n : ℕ) {f : Fin n → M α} {f' a}, (∀ i, Both g (f i) (f' i) (a i)) → Both g (each n f) (each n f') a
  | 0, _, _, a, _ => by rw [show a = Fin.elim0 from funext (·.elim0)]; exact .pure _
  | n + 1, _, _, a, h => by
    refine (h 0).bind ((Both.each n fun i => h i.succ).bind ?_)
    rw [show (Fin.cons (a 0) fun i => a i.succ : Fin (n + 1) → α) = a from Fin.cons_self_tail a]; exact .pure _
theorem both_digest (pk msg) : ∃ a, Both g (digest (fun y => ora (.hash y)) pk msg) (digest call pk msg) a :=
  ⟨_, (Both.hash _).bind ((Both.hash _).bind (.pure _))⟩
theorem both_openV (a : Attempt) (first ρ d A mu W') :
    ∃ x, Both g (a.openV first (fun y => ora (.hash y)) ρ d A mu W') (a.openV first call ρ d A mu W') x :=
  ⟨_, Both.bind ((Both.each 16 fun _ => (Both.hash _).map _).bind ((Both.each 16 fun _ => (Both.hash _).map _).bind
    (.pure _))) (.pure _)⟩

theorem play_ora {ok z} (k : _ → M α) : play g ok (ora z >>= k) = play g ok (k (g z)) := rfl
theorem Both.play {p p' a ok} (h : Both g p p' a) (k : α → M β) : play g ok (p >>= k) = play g ok (k a) := h.1 _ _ _
theorem plays : Plays := by
  intro g ok i n m sid b a ypub msg hb H A first f t run send next
  refine ⟨fun c => ?_, fun c W' => ?_, fun p W' v' => ?_, fun p W' v' σ' => ?_⟩
  · simp only [run, Machine.online, hb]; rfl
  · obtain ⟨mu, hm⟩ := both_digest (g := g) f.pk msg
    obtain ⟨x, hx⟩ := both_openV (g := g) t.a first MoulinTracked.Signer.row b.D.1 A mu W'
    have e : shareV H f msg t W' = x := by
      unfold shareV Fixed.mu; rw [value_eq hm.2]; exact value_eq hx.2
    rw [e]
    simp only [run, Machine.online, hb, Option.elim]
    rw [play_ora, hm.play, hx.play]
    rcases x with _ | ⟨p, v⟩ <;> rfl
  · simp only [run, Machine.online, hb]; rfl
  · simp only [run, Machine.online, hb]; rfl
theorem play_given (g) (m : Machine) (p k) :
    play g True (m.given (act (.passes p)) k) = (play g True k).map fun r => (r.1, .passes p :: r.2) := by
  show (play g True (@ite _ True (Classical.propDecidable _) k m.quiet)).map _ = _
  rw [if_pos trivial]
theorem playsBlock : PlaysBlock := by
  intro ε ω O ch s g i n m sid t old h p e1 e2 e3 e4 e6 e7
  have e5 : g (.expandA h.key.1) = s.pk.A := by rw [e4]
  refine ⟨fun x e => ⟨_, _, rfl, ?_⟩, fun l live dw => ⟨⟨_, _, rfl, ?_⟩, fun x => ?_, fun r k b e hd => ?_⟩⟩
  · simp only [Blocking.load, p, if_true, e, e1, e2, e3, e5]; rfl
  · simp only [Blocking.checkKey, commits, p, if_true]
    cases Checking.start O ch "load-commit" "load-open" _ <;> rfl
  · exact ⟨_, (play_given ..).trans rfl, rfl, rfl, Function.update_self ..⟩
  · simp only [Blocking.checkKey, p, if_true] at e
    rcases e' : Checking.start O ch "load-commit" "load-open" _ with a | ⟨k', r'⟩ <;> rw [e'] at e
    · cases e
    obtain ⟨-, -, rfl⟩ : r' = r ∧ k' = k ∧ _ = b := by
      have := Except.ok.inj e
      simpa [Blocking.mk.injEq] using this
    refine ⟨by simp [e3, e6, e7], fun a => ?_⟩
    have lt : a.val < 238 := a.isLt
    rw [List.getD_eq_getElem _ _ (by simpa using lt)]
    simp only [List.getElem_map, List.getElem_range]
    split_ifs with c
    · obtain ⟨y, ey⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨a, c, decide_eq_true rfl⟩ : (live.find? (·.val = a.val)).isSome)
      obtain rfl : y = a := Fin.ext (by simpa using List.find?_some ey)
      rw [ey]; simp [e3, hd y c]
    · rw [List.find?_eq_none.2 fun y hy e => c (by rwa [← (Fin.ext (of_decide_eq_true e) : y = a)])]; rfl
omit set in
theorem unset {α} (ns : List ℕ) : ∀ (l : List (Option α)), (ns.foldl (·.set · none) l).length = l.length ∧
    ∀ i, (ns.foldl (·.set · none) l).getD i none = if i ∈ ns then none else l.getD i none := by
  induction ns with
  | nil => exact fun l => ⟨rfl, fun i => by simp⟩
  | cons n ns ih =>
    intro l
    refine ⟨by rw [List.foldl_cons, (ih _).1, List.length_set], fun i => ?_⟩
    rw [List.foldl_cons, (ih _).2]
    by_cases c : i ∈ ns
    · simp [c]
    · by_cases e : i = n
      · subst e; by_cases lt : i < l.length <;> simp [c, lt, List.getD_eq_getElem?_getD]
      · simp [c, e, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e)]
theorem spends : Spends := by
  intro O b sid live m msg ⟨few, left⟩
  have all (listed) : let r := b.spend O listed msg
      if h : ∃ ns, rising listed = some ns ∧ ns ≠ [] ∧ ∀ n ∈ ns, ∃ a : Slot, a.val = n ∧ live a ∧ (sid, a) ∉ m.spent then
        r.1.isOk ∧ Unspent r.2 sid live (m.spent ∪ {x | x.1 = sid ∧ x.2.val ∈ h.choose})
      else r = (.error .Request, b) := by
    intro r
    split_ifs with h
    · obtain ⟨e, ne, each⟩ := h.choose_spec
      generalize h.choose = ns at e ne each ⊢
      have ok : ns ≠ [] ∧ ∀ n ∈ ns, (b.left.getD n none).isSome := ⟨ne, fun n hn => by
        obtain ⟨a, rfl, x⟩ := each n hn; exact (left a).2 x⟩
      simp only [r, Batch.spend, e, if_pos ok]
      refine ⟨rfl, (unset ns _).1.trans_le few, fun a => ?_⟩
      rw [(unset ns _).2]
      split_ifs with c
      · simp [c]
      · rw [left a]; simp [c]
    · simp only [r, Batch.spend]
      split
      · rfl
      · rename_i ns e
        refine if_neg fun ⟨ne, each⟩ => h ⟨ns, e, ne, fun n hn => ?_⟩
        have lt : n < b.left.length := by_contra fun c => by
          have := each n hn; rw [List.getD_eq_default _ _ (by omega)] at this; cases this
        exact ⟨⟨n, lt.trans_le few⟩, rfl, (left ⟨n, lt.trans_le few⟩).1 (each n hn)⟩
  refine ⟨all, fun g ok i n h S a la has => ?_⟩
  intro r
  have lt : a.val < 238 := a.isLt
  have ris : rising (counted [a.val]) = some [a.val] := by
    exact (MoulinUnaided.Wire.inverts).2.2.2.2 _ (by simp) (by simpa using (by omega : a.val < 256)) (by simp)
  generalize er : counted [a.val] = y at ris
  have := all y
  dsimp only at this
  by_cases c : (sid, a) ∈ m.spent
  · rw [dif_neg fun ⟨ns, e, _, each⟩ => by
      obtain rfl : [a.val] = ns := Option.some.inj (ris.symm.trans e)
      obtain ⟨a', e', -, x⟩ := each _ (List.mem_singleton_self _)
      exact x (Fin.ext e' ▸ c)] at this
    refine ⟨(((none, []), m), []), by rw [Block.Machine.start, if_neg fun x => x.2 c]; rfl, ?_⟩
    simp only [r, er, this]
    exact ⟨by simp [Except.isOk, Except.toBool], few, left⟩
  · have h : ∃ ns, rising y = some ns ∧ ns ≠ [] ∧ ∀ n ∈ ns, ∃ a : Slot, a.val = n ∧ live a ∧ (sid, a) ∉ m.spent :=
      ⟨_, ris, by simp, fun n hn => ⟨a, (List.mem_singleton.1 hn).symm, la, c⟩⟩
    rw [dif_pos h, show h.choose = [a.val] from Option.some.inj (h.choose_spec.1.symm.trans ris)] at this
    obtain ⟨L, hL, e⟩ := has
    have run := (plays g ok i n { m with spent := insert (sid, a) m.spent } sid L a 0 msg hL).1 none
    rw [Block.Machine.start, if_pos ⟨⟨L, hL, e⟩, c⟩]
    refine ⟨_, run, by simp [r, er, this.1], ?_⟩
    simp only [r, er]
    refine (congrArg (Unspent _ sid live) (Set.ext fun x => ?_)).mp this.2
    show _ ↔ x ∈ insert (sid, a) m.spent
    simp [Prod.ext_iff, Fin.ext_iff, or_comm]
omit set in
theorem played : Played := ⟨MoulinUnaided.Wire.weighted, ⟨playsBlock, plays, spends⟩⟩
end Refine.MoulinBlock
