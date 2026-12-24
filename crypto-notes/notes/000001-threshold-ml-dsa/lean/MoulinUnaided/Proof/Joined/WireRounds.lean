import MoulinUnaided.Proof.Joined.WirePath
import MoulinUnaided.Witness.Built
/-! # Rounds and checks of two honest parties on real messages, along one path -/
noncomputable section
namespace MoulinUnaided.Joined.WirePath
open Common Common.Threshold Common.Channels Moulin Finset Classical Function Suite
open MoulinUnaided.Witness (mem_unif Shown rankOf)
open _root_.MoulinUnaided.Joined.Path (Pair01 two two_zero two_one two_set)
variable {f : Functions} {α β : Type} {i j n : ℕ}

/-! ## The relay's rounds -/
def padOf (ms : List (suite f).Msg) : Option Val := match ms.getLast? with | some (.padded m) => some m | _ => none
def vowOf : List (suite f).Msg → Option ((suite f).Com × (suite f).Tag) | [.commitment c [t]] => some (c, t) | _ => none
def openingOf : List (suite f).Msg → Option ((suite f).Rnd × (suite f).Tag) | [.opening r [t]] => some (r, t) | _ => none
def passOf : List (suite f).Msg → Option Unit | [.passed _] => some () | _ => none
def pick (a b : β) (j : ℕ) : β := if j = 0 then a else b
theorem pick_self (a : β) : pick a a = fun _ => a := funext fun _ => ite_self _
/-- A step of both parties, and the sum of their padded messages, in which the pads cancel. -/
def round (n : ℕ) (x : Command τ ⊕ In) (e : (suite f).Proof) : Stops f (Shown × Shown × Val) := do
  let y ← go 0 n x e; let y' ← go 1 n x e; let m ← need (padOf y.2); let m' ← need (padOf y'.2); pure (y.1, y'.1, m + m')
/-- A check up to the openings. The relay passes commitments, openings and tags on. -/
def vow (n : ℕ) (x : In) (p : Place) : Stops f (suite f).Proof := do
  let y ← go 0 n (.inr x) .none; let y' ← go 1 n (.inr x) .none; let c ← need (vowOf y.2); let c' ← need (vowOf y'.2)
  let e := Proof.commitments p.at (pick c.1 c'.1) (pick c.2 c'.2)
  let u ← go 0 n (.inr .committed) e; let u' ← go 1 n (.inr .committed) e; let r ← need (openingOf u.2); let r' ← need (openingOf u'.2)
  pure (.openings p.at (pick r.1 r'.1) (pick r.2 r'.2))
/-- The last step of a run, in which both parties say that the check passed. -/
def close (n : ℕ) (x : In) (e : (suite f).Proof) : Stops f Unit := do
  let y ← go 0 n (.inr x) e; let y' ← go 1 n (.inr x) e; need (passOf y.2); need (passOf y'.2)
/-- Both parties answered `x` in their runs `n`, with padded values that sum to `y`. -/
def Answered (w : Log (Real J (suite f))) (n : ℕ) (x : Command τ ⊕ In) (y : Val) : Prop :=
  ∃ z z', y = z + z' ∧ Witness.Sent w 0 n x z ∧ Witness.Sent w 1 n x z'
theorem Answered.mono {w w' : Log (Real J (suite f))} {x y} (h : Answered w n x y) (s : w.events ⊆ w'.events) : Answered w' n x y :=
  let ⟨z, z', e, ⟨a, b, c, m, q⟩, a', b', c', m', q'⟩ := h; ⟨z, z', e, ⟨a, b, c, s m, q⟩, a', b', c', s m', q'⟩

/-! ## Channel code of a pair -/
def sg {M : Type} [AddCommGroup M] (i : ℕ) (x : M) : M := if i = 0 then x else -x
theorem peer (hi : i = 0 ∨ i = 1) : (({0, 1} : Finset ℕ).erase i).sort (· ≤ ·) = [1 - i] := by
  rw [show ({0, 1} : Finset ℕ).erase i = {1 - i} by rcases hi with rfl | rfl <;> decide, sort_singleton]
theorem both_sorted : ({0, 1} : Finset ℕ).sort (· ≤ ·) = [0, 1] := by rw [sort_insert _ (by simp) (by simp), sort_singleton]
theorem cx_bind (p : (suite f).Code α) (k : α → (suite f).Code β) : cx (p >>= k) = cx p >>= fun a => cx (k a) := via_bind ..
theorem cx_map (p : (suite f).Code α) (k : α → β) : cx (k <$> p) = k <$> cx p := via_map ..
section
variable (hi : i = 0 ∨ i = 1)
include hi
theorem cx_zero {M : Type} [AddCommGroup M] (read : (suite f).Stream → M) (lab v) :
    cx (zeroShare i read lab v {0, 1}) = pure (sg i (read (flow f (lab, 0, 1, v)))) := by
  rw [zeroShare, peer hi, List.mapM_cons, List.mapM_nil]
  rcases hi with rfl | rfl
  · exact congrArg Prog.ret (add_zero (read (flow f (lab, 0, 1, v))))
  · exact congrArg Prog.ret (add_zero (-read (flow f (lab, 0, 1, v))))
theorem cx_tags (lab v) : cx (tagsTo i lab v {0, 1}) = pure [(flow f (lab, i, 1 - i, v)).2.2] := by
  rw [tagsTo, peer hi, List.mapM_cons, List.mapM_nil]; rfl
theorem cx_tagged {lab v tags} (hv : v.1.2 = {0, 1}) (h : tags (1 - i) = (flow f (lab (1 - i), 1 - i, i, v)).2.2) :
    cx (tagged i lab v tags) = pure True := by
  rw [tagged, hv, listOf, peer hi, List.mapM_cons, List.mapM_nil]
  exact congrArg Prog.ret (eq_true (show [(flow f (lab (1 - i), 1 - i, i, v)).2.2] = [tags (1 - i)] by rw [h]))
end
/-- Nothing is sent, used or held at the places from rank `k` on. -/
def Idle (l : (suite f).Local) (k : ℕ) : Prop := ∀ a : rounds.At, k ≤ rankOf a.1 →
  ¬ l.sent a ∧ l.own a = none ∧ l.got a = none ∧ ¬ l.dead a ∧ (a.1.attempt = none → ¬ l.used (rounds.ctx a.1))
theorem Idle.mono {l : (suite f).Local} {k k'} (U : Idle l k) (h : k ≤ k') : Idle l k' := fun a e => U a (h.trans e)
/-- The reply `e` lets party `i` pass the check at `a`, after which its runs have the histories `H`. -/
def Ready (i n : ℕ) (a : rounds.At) (l : (suite f).Local) (e : (suite f).Proof) (H : ℕ → (suite f).Hist) (k : ℕ) : Prop :=
  e.passes = some a ∧ i ∈ a.2 ∧ ∃ ok l₁, ok ∧ On (cx (hear i l e)) (ok, l₁) ∧
    (l₁.after i n e (.passes a : Act rounds Val F)).hist = H ∧ Idle (l₁.after i n e (.passes a : Act rounds Val F)) k
variable {l : (suite f).Local} {e : (suite f).Proof} {p : Place} {h : (suite f).Hist}
theorem mem01 (hi : i = 0 ∨ i = 1) : i ∈ ({0, 1} : Finset ℕ) := by simpa using hi
theorem emit_send (hi : i = 0 ∨ i = 1) (hp : Pair01 p) (U : Idle l j) (r : rankOf p = j) (v) :
    On (cx (emit i n e l (.send p.at v))) (.padded (v + sg i (flow f (.pad, 0, 1, p.at, l.hist n)).1), l.after i n e (.send p.at v : Act rounds Val F)) ∧
    Idle (l.after i n e (.send p.at v : Act rounds Val F)) (j + 1) := by
  refine ⟨?_, fun a ha => ⟨fun x => x.elim (U a (by omega)).1 fun x => ?_, (U a (by omega)).2⟩⟩
  · rw [emit, if_pos ⟨hp.member (mem01 hi), (U _ r.ge).1⟩, show p.at.2 = {0, 1} from hp.1, cx_map, cx_zero hi]; exact .pure _
  · rw [x] at ha; exact absurd (r ▸ ha : rankOf p + 1 ≤ rankOf p) (by omega)
theorem emit_passes {a} (ha : i ∈ a.2) : ∃ y, On (cx (emit i n e l (.passes a))) (.passed y, l.after i n e (.passes a : Act rounds Val F)) := by
  simp only [emit, if_pos ha, cx_map]
  exact ⟨_, On.map (PMF.support_nonempty _).some_mem _⟩
theorem all_one {y r} (h : On (cx (emit i n e l y)) r) : On (cx (emitAll (emit i n e) [y] l)) ([r.1], r.2) := by
  rw [emitAll, cx_bind]; exact h.bind (.pure _)
theorem all_two {y y' r r'} (h : On (cx (emit i n e l y)) r) (h' : On (cx (emit i n e r.2 y')) r') :
    On (cx (emitAll (emit i n e) [y, y'] l)) ([r.1, r'.1], r'.2) := by
  rw [emitAll, cx_bind]; refine h.bind ?_
  show On (cx (emitAll (emit i n e) [y'] r.2 >>= _)) _
  rw [cx_bind]; exact (all_one h').bind (.pure _)
/-- The commitment of party `i` to the share `δ`. -/
def sealed (f : Functions) (p : Place) (h : (suite f).Hist) (i : ℕ) (δ : F) : (suite f).Com :=
  (default, 0 + shareBits (δ + sg i (flow f (.check, 0, 1, p.at, h)).2.1))
theorem emit_commit (hi : i = 0 ∨ i = 1) (hp : Pair01 p) (U : Idle l j) (r : rankOf p = j) (a : p.attempt = none) (hh : l.hist n = h) (δ) :
    On (cx (emit i n e l (.commit p.at δ))) (.commitment (sealed f p h i δ) [(flow f (.commitment (sealed f p h i δ), i, 1 - i, p.at, h)).2.2],
      l.vow n p.at (sealed f p h i δ) default) := by
  rw [emit, if_pos ⟨hp.member (mem01 hi), (U _ r.ge).2.2.2.2 a⟩, show p.at.2 = {0, 1} from hp.1, cx_bind, cx_zero hi, hh]
  refine On.draw.2 ⟨default, mem_unif _, ?_⟩
  show On (cx (tagsTo i _ _ _ >>= _)) _
  rw [cx_bind, cx_tags hi]; exact .pure _
/-- After its commitment a party releases on the true list, and the openings then let it pass. -/
theorem check (hi : i = 0 ∨ i = 1) (hp : Pair01 p) (U : Idle l j) (r : rankOf p = j) (a : p.attempt = none) (hh : l.hist n = h) {δ δ' : F}
    (sum : δ + δ' = 0) : let L := pick (sealed f p h 0 δ) (sealed f p h 1 δ'); let h' := h ++ [.inl (listOf p.at.2 L)]
    let e := Proof.commitments p.at L (pick (flow f (.commitment (L 0), 0, 1, p.at, h)).2.2 (flow f (.commitment (L 1), 1, 0, p.at, h)).2.2)
    ∃ ok l₁ l₂, ok ∧ On (cx (hear i (l.vow n p.at (L i) default) e)) (ok, l₁) ∧
      On (cx (emit i n e l₁ (.release p.at))) (.opening default [(flow f (.opening default, i, 1 - i, p.at, h')).2.2], l₂) ∧
      Ready i n p.at l₂ (.openings p.at (fun _ => default)
        (pick (flow f (.opening default, 0, 1, p.at, h')).2.2 (flow f (.opening default, 1, 0, p.at, h')).2.2))
        (update l.hist n (h ++ [.inl (listOf p.at.2 L), .inr (listOf p.at.2 fun _ => default)])) (j + 1) := by
  intro L h' e
  have S : p.at.2 = {0, 1} := hp.1
  obtain ⟨-, -, got, dead, -⟩ := U p.at r.ge
  let l₀ := l.vow n p.at (L i) default
  have own : l₀.own p.at = some (h, L i, default) := by simp only [l₀, Local.vow, update_self, hh]
  let l₁ : (suite f).Local := { l₀ with dead := fun b => l₀.dead b ∨ b = p.at ∧ ¬ (True ∧ True) }
  let l₂ : (suite f).Local := { l₁ with got := update l₁.got p.at (some L), hist := update l₁.hist n h' }
  have after : l₁.after i n e (.release p.at : Act rounds Val F) = l₂ := by simp only [Local.after, show l₁.own p.at = _ from own, e]; rfl
  have basis (D) : ({ l₂ with dead := D } : (suite f).Local).basis i p.at (fun _ => default) = some (h, L) := by
    refine (if_neg (by convert not_lt.2 (hp.member (mem01 hi)).2)).trans ?_
    simp [l₂, show l₁.own p.at = _ from own]
  refine ⟨True ∧ True, l₁, l₂, ⟨trivial, trivial⟩, ?_, ?_, rfl, S ▸ mem01 hi, ?_⟩
  · simp only [e, hear, show (l.vow n p.at (L i) default).own p.at = _ from own]
    have no : ¬ ((l.vow n p.at (L i) default).dead p.at ∨ ((l.vow n p.at (L i) default).got p.at).isSome) := fun q =>
      q.elim dead fun q => by rw [show (l.vow n p.at (L i) default).got p.at = none from got] at q; cases q
    rw [if_neg no, cx_bind, cx_tagged hi S (by rcases hi with rfl | rfl <;> rfl)]
    exact .pure _
  · simp only [emit, show l₁.own p.at = _ from own, after, cx_map, S]
    rw [show l₂.hist n = h' by simp only [l₂, update_self], cx_tags hi]; exact .pure _
  have xs : cx ((p.at.2.sort (· ≤ ·)).mapM fun j => opened p.at j (L j) default) =
      pure [some (δ + (flow f (.check, 0, 1, p.at, h)).2.1), some (δ' + -(flow f (.check, 0, 1, p.at, h)).2.1)] := by
    rw [S, both_sorted, List.mapM_cons, List.mapM_cons, List.mapM_nil]
    refine congrArg Prog.ret (congrArg₂ (fun x y => [x, y]) ?_ ?_) <;> refine (if_pos rfl).trans ?_ <;>
      simp only [L, pick, sealed, sg, tab, if_true, one_ne_zero, if_false, zero_add, sub_zero] <;> exact (suite f).dec_enc _
  refine ⟨_, _, ?_, (by
    simp only [hear, basis l₂.dead]
    rw [if_neg (fun q => q.elim dead fun q => q.2 ⟨trivial, trivial⟩), cx_bind, cx_tagged hi S (by rcases hi with rfl | rfl <;> rfl), pure_bind, cx_bind, xs]
    exact .pure _), ?_, fun y hy => ?_⟩
  · refine ⟨trivial, by simp, ?_⟩
    simp only [List.map_cons, List.map_nil, Option.getD_some, List.sum_cons, List.sum_nil, add_zero]
    rw [add_add_add_comm, sum, add_neg_cancel, add_zero]
  · simp only [Local.after, basis]
    exact update_idem ..
  · have ne : y ≠ p.at := fun e => by rw [e] at hy; exact absurd (r ▸ hy : rankOf p + 1 ≤ rankOf p) (by omega)
    obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := U y (by omega)
    simp only [Local.after, basis]
    refine ⟨g₁, (update_of_ne ne ..).trans g₂, (update_of_ne ne ..).trans g₃, fun q => q.elim (·.elim g₄ fun q => ne q.1) fun q => ne q.1,
      fun e u => u.elim (g₅ e) fun u => ?_⟩
    have h₁ := congrArg Prod.fst u; have h₂ := congrArg Prod.snd u
    simp only [rankOf, e, a, Place.at] at hy r h₁ h₂; omega
end MoulinUnaided.Joined.WirePath
