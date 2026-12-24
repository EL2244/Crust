import Refine.MoulinMajority.Proof.Coordinator.Short
import Refine.MoulinMajority.Witness.Gates
import Refine.MoulinMajority.Witness.Wire
open MoulinMajority
/-! # The online phase, on the code's world -/
noncomputable section
namespace Refine.Moulin.Honest
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Byte moulin_majority
open MoulinMajority.ByteMove MoulinMajority.ByteMove.Run MoulinMajority.ByteMove.Run.Sign
open MoulinMajority.ByteMove.Run.OnBytes (Sup)
open MoulinMajority.Witness (waveQ muAt)

variable {X : Tables} {Ready : sign.Batch → Here Tri → OutputShares → ReadyBatch → Prop} {Signs : Here Tri → OutputShares → ReadyBatch → sign.Signing → Stage Tri (Last Bool) → Prop}
  {o h} {L : Low2 Run.Below o h} {t : MoulinMajority.Task Tri} {own : Sit → OutputShares} {q₀}
theorem online_short (k : Script.Kind t) (s : Sound t) (B : Sit → Message Tri) {n} (u : n < 5) (j) :
    (commonOf t (wf t n) B fun _ => zeros 64).length < 2 ^ 32 ∧ (privateOf t (wf t n) B (fun _ _ => []) j).length ≤ 2 ^ 56 := by
  let l : Link Tri := { party := j, task := t, parts := [], runBelow := .inl 0, first := 0, keys := 0, n := n, attempts := 1, live := 1, taken := 1 }
  have c : l.attempts ≤ 255 ∧ l.live ≤ 255 ∧ l.taken ≤ 255 := by simp [l]
  refine short_of_cut (l := l) (roundOk_online s k.new k.k (by simp [l]) c) (Coordinator.short_online s k.new k.k (by simp [l]) c)
    (Walk.cut_eq (l := l) rfl (by simp [Link.fields, l, wf]) (fun _ => by simp [zeros]) fun a a' i m _ => ?_)
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> simp [wf, onlineRounds] at m
/-- The log of d is that of d₀ and then ph. -/
def Since (X : Tables) (d₀ d : Rl) (ph : Log Tri) : Prop := d.log = ph ++ d₀.log ∧ PlaysOn kit X d₀.w ph d.w
theorem Since.step {d₀ d d' ph x y} (s : Since X d₀ d ph) (mo : Moved X d d' x) (lg : d'.log = ⟨x, y⟩ :: d.log) : Since X d₀ d' (⟨x, y⟩ :: ph) := by
  obtain ⟨u, a, b⟩ := mo
  obtain rfl : y = _ := eq_of_heq (Sigma.mk.inj (List.cons.inj (lg.symm.trans a)).1).2
  exact ⟨by rw [a, s.1]; rfl, b ▸ s.2.step x u⟩
variable (L X Ready Signs) (V : Keyed.Wv o t own q₀) (task request : Bytes) (cl : Sit → ℕ) (no base : ℕ) (past : List (Broadcast Tri)) (z₀ : GameState Tri) (d₀ : Rl)
/-- Reply n + 1 to party j, and its answer. -/
def traded (j : Sit) (n : ℕ) : (Bytes × Bytes) × Option Bytes :=
  ((commonOf t (wf t n) (V.B n) fun _ => zeros 64, privateOf t (wf t n) (V.B n) (fun _ _ => []) j), some (wordOf t (n + 1) (V.B (n + 1) j) j))
/-- Party j's session, link and run of the phase after n replies. -/
def Indexed (d : Rl) (ph : Log Tri) (w : Wires Tri) (m : Run.Below) (j : Sit) (n : ℕ) : Prop :=
  (∃ e ∈ d.t.2[6 + j.val]?, e.party = j ∧ e.task = task ∧ e.dropped = false ∧ e.id ≠ none) ∧
  ((⟨.sign (cl j) request, some (wordOf t 0 (V.B 0 j) j)⟩ ∈ ph ∧ Phasing d.w (6 + j.val) (cl j) ∧ ∃ e ∈ d.w.signed, e.1.party = j ∧ e.2 = request) ∧
    ph.repliesTo (6 + j.val) = (List.range n).map (traded V j)) ∧
  (∃ l ∈ w.links[6 + j.val]?, WLink t j (base + j) n l ∧ l.last = V.B n j ∧ l.isOpen = decide (n ≠ 5)) ∧ Keyed.WRun V no past (L.core m) j (base + j) n
def Phase (n : ℕ) (D : Finset Sit) : Prop := ∃ d ph w m, (Since X d₀ d ph ∧ ph.length ≤ 3 + 3 * n + #D) ∧ Tally (· = request) (151 + 3 * n + #D) d.log ∧ Rch X Ready Signs d (w, m) ∧
  (L.core m).2.stored = z₀.2.stored ∧ ∀ j, Indexed L V task request cl no base past d ph w m j (lvl n D j)
variable {L X Ready Signs V task request cl no base past z₀ d₀} (F : Fit' L X Ready Signs)
include F
theorem phase_all (k : Script.Kind t) (nx : ∀ (l : Link Tri) r p m e y z, l.runBelow = .inr e → Sup o ((StepCall.next e r p).answer (L.core m)) (y, z) →
      ∃ m', L.act (.step l r p) m y m' ∧ L.core m' = z ∧ L.Keeps 0 m m') (tk : ¬ Keying task ∧ part task 1 ≠ [4])
    (H : Phase X Ready Signs L V task request cl no base past z₀ d₀ 0 ∅) : Phase X Ready Signs L V task request cl no base past z₀ d₀ 5 ∅ := by
  refine all_rounds (N := 5) (fun n u D j hj ⟨d, ph, w, m, sn, tl, r, c, q⟩ => ?_)
    (fun n _ ⟨d, ph, w, m, sn, tl, r, c, q⟩ => ⟨d, ph, w, m, sn, tl, r, c, fun j => lvl_next n j ▸ q j⟩) H 5 le_rfl
  obtain ⟨⟨e, he, e1, e2, e3, e4⟩, ⟨b2, b3⟩, ⟨l, hl, W, last, op⟩, R⟩ := q j
  rw [lvl_out hj] at W last op R b3
  obtain ⟨id, hid⟩ := Option.ne_none_iff_exists'.1 e4
  have sh := online_short k ⟨F.env.laid.ok, k.ok, F.env.bits⟩ (V.B n) u j
  obtain ⟨m₁, c₁, -, go⟩ := gate_reply F (id := id) r he e3 sh (by rw [hid]; rfl) (fun z => absurd z e4) (e2 ▸ tk.2)
  rw [← c₁] at R
  obtain ⟨l', m', mv, ⟨kp, R'⟩, W', last', op'⟩ := reply_word (L := L) (s := m₁) (B := V.B) (Q := fun z => WKeeps (base + j) (L.core m₁) z ∧
      Keyed.WRun V no past z j (base + j) (n + 1)) k u hl W (op.trans (by simp; omega)) last (fun _ => ⟨_, V.taken⟩) fun l' s₁ r a cs hr => by
    obtain ⟨z', sp, kp, R', st⟩ := Keyed.wave_next u R hr
    obtain ⟨m', a', cm, -⟩ := nx l' r _ s₁ _ _ z' a (cs ▸ sp)
    exact ⟨m', a', cm ▸ ⟨kp, R'⟩, cm ▸ kp.2.2.2.2.2.1, cm ▸ kp.2.1, cm ▸ st⟩
  obtain ⟨d', r', mo, ⟨q1, q2⟩ | ⟨ky, -⟩⟩ := go _ _ mv
  swap; · exact absurd (e2 ▸ ky) tk.1
  have still {i x} (v : x ∈ ph ∧ Phasing d.w (6 + i.val) (cl i) ∧ ∃ e ∈ d.w.signed, e.1.party = i ∧ e.2 = request) {y} :
      x ∈ y :: ph ∧ Phasing d'.w (6 + i.val) (cl i) ∧ ∃ e ∈ d'.w.signed, e.1.party = i ∧ e.2 = request := by
    obtain ⟨_, -, e'⟩ := mo
    obtain ⟨_, -, T⟩ := r
    exact ⟨List.mem_cons_of_mem _ v.1, e' ▸ v.2.1.reply fun x hx => (T.sessions _ x e hx he).2.2.1 ▸ e4, by rw [e', signed_reply]; exact v.2.2⟩
  refine ⟨d', _, _, m', ⟨sn.1.step mo q2, by have := sn.2; rw [card_insert_of_notMem hj, List.length_cons]; omega⟩, mo.tally tl nofun (by rw [card_insert_of_notMem hj]; omega), r', kp.2.1.trans (c₁ ▸ c), fun i => ?_⟩
  by_cases a : i = j
  · subst a; rw [lvl_self]
    exact ⟨⟨{ e with replies := e.replies + 1, id := id }, q1 ▸ List.getElem?_set_self (List.getElem?_eq_some_iff.1 he).1, e1, e2, e3, by simp⟩,
      ⟨still b2, by rw [repliesTo_reply _ _ _ _ _ _ sh.1, if_pos rfl, b3, List.range_succ, List.map_append]; rfl⟩,
      ⟨l', List.getElem?_set_self (List.getElem?_eq_some_iff.1 hl).1, W', last', op'⟩, R'⟩
  · have ne : j.val ≠ i.val := fun v => a (Fin.ext v.symm)
    obtain ⟨⟨e', a1, a2⟩, ⟨g2, g3⟩, ⟨x, a', b'⟩, x', c'⟩ := q i
    rw [lvl_other a]
    exact ⟨⟨e', q1 ▸ (List.getElem?_set_ne (by omega)).trans a1, a2⟩, ⟨still g2, by rw [repliesTo_reply _ _ _ _ _ _ sh.1, if_neg (by omega), List.append_nil, g3]⟩,
      ⟨x, (List.getElem?_set_ne (by omega)).trans a', b'⟩, x', (kp.2.2.2.2.2.2 _ (by omega)).trans (c₁ ▸ c'.1), c'.2⟩
theorem open_all (k : Script.Kind t) {p : Sit → ReadyBatch} {D₀ : Transcript Tri} {w₀ m₀ msg} {e : Sit → ℕ} {ρ : Bytes} (ht : D₀.task = t) (he : Injective e)
    (hb : base = z₀.2.runs.length) (hq : ∀ j, q₀ j = waveQ t j (p j) [0] msg (muAt o (p j) msg)) (hp : past = { request := ([0], msg) } :: D₀.past)
    (lm : msg.length < 2 ^ 100) (lρ : ρ.length = 64) (rq : request = encode [ρ, counted [0], msg]) (lr : request.length < 2 ^ 60) (first : msg.take 1 ≠ [255])
    (tl : Tally (fun _ => False) 148 d₀.log) (r : Rch X Ready Signs d₀ (w₀, m₀)) (c : L.core m₀ = z₀) (len : w₀.links.length = 6 ∧ d₀.t.2.length = 6) (met : z₀.2.attemptsSpent = 0)
    (all : ∀ j, (∃ x ∈ d₀.t.2[cl j]?, x.party = j ∧ x.task = task ∧ x.dropped = false ∧ x.id ≠ none) ∧
      (∃ l ∈ w₀.links[cl j]?, l.party = j ∧ l.task = t ∧ l.n = 19 ∧ l.runBelow = .inr (e j) ∧ l.sid = ρ) ∧
      ∃ a ∈ z₀.2.runs[e j]?, a.party = j ∧ a.transcript = D₀ ∧ a.own = (no, own j) ∧ a.result = some (some (p j)) ∧ (p j).image 0 ≠ none) :
    Phase X Ready Signs L V task request cl no base past z₀ d₀ 0 ∅ := by
  have step : ∀ n ≤ 3, ∃ d ph w m, ((Since X d₀ d ph ∧ ph.length ≤ n) ∧ ∀ c, ph.repliesTo c = []) ∧ Tally (· = request) (148 + n) d.log ∧ Rch X Ready Signs d (w, m) ∧ ((L.core m).1 = z₀.1 ∧ (L.core m).2.stored = z₀.2.stored) ∧ (L.core m).2.attemptsSpent ≤ n ∧
      (L.core m).2.runs.length = base + n ∧ (∃ A, w.links = w₀.links ++ A ∧ A.length = n) ∧ (∃ A, d.t.2 = d₀.t.2 ++ A ∧ A.length = n) ∧
      ∀ j : Sit, if j.val < n then Indexed L V task request cl no base past d ph w m j 0 else (L.core m).2.runs[e j]? = z₀.2.runs[e j]? := by
    intro n u
    induction n with
    | zero => exact ⟨d₀, [], w₀, m₀, ⟨⟨⟨rfl, .none⟩, le_rfl⟩, fun _ => rfl⟩, ⟨tl.1, fun c r y v => (tl.2 c r y v).elim⟩, r, by simp [c], by simp [c, met], by simp [c, hb], ⟨[], by simp⟩, ⟨[], by simp⟩, fun j => by simp [c]⟩
    | succ n ih =>
      obtain ⟨d, ph, w, m, sn, tl, r, cs, mt, ln, ⟨A, hA, lA⟩, ⟨B, hB, lB⟩, q⟩ := ih (by omega)
      let j : Sit := ⟨n, u⟩
      obtain ⟨⟨τ, hτ, T⟩, ⟨l, hl, l1, l2, l3, l4, l5⟩, a, ha, a1, a2, a3, a4, a5⟩ := all j
      have old (i) : d.t.2[cl i]? = d₀.t.2[cl i]? := by
        obtain ⟨⟨_, v, -⟩, -⟩ := all i; rw [hB, List.getElem?_append_left (List.getElem?_eq_some_iff.1 v).1]
      obtain ⟨m₁, c₁, go⟩ := gate_sign F (request := request) r (by rw [rq, part, small _ _ lρ lm]; show _ + 2 ≤ 32; omega) ((old j).trans hτ) T.2.2.1 lr (by
        rw [rq, part, small _ _ lρ lm]; exact first)
      rw [← c₁] at cs mt ln
      have qj := q j
      rw [if_neg (lt_irrefl _), ← c₁] at qj
      obtain ⟨f, kf, e0, bd, -⟩ := V.flies 0 (by omega) j
      obtain ⟨s', ds, b1, -, b3, b4, b5, b6⟩ := does_open (o := o) (w := (L.core m₁).1) (m := msg) (qj.trans ha) a4 a5 (by show _ ≤ 32; omega)
        (by rw [a2, ht, a1, ← hq, ← V.first]; exact e0)
      have bd' : f.body a.own.2 = V.B 0 j := by rw [a3]; exact bd
      have hl' : w.links[cl j]? = some l := by rw [hA, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hl).1]; exact hl
      obtain ⟨l', m', mv, cm, W, last, op⟩ := opens_word (L := L) (s := m₁) k hl' l4 (l5 ▸ lρ) lm l1 l2 l3 ds
      obtain ⟨d', r', mo, t', lg⟩ := go _ _ (by rw [rq, ← l5]; exact mv)
      rw [bd'] at lg
      have lw : w.links.length = 6 + n := by rw [hA, List.length_append, len.1, lA]
      have ld : d.t.2.length = 6 + n := by rw [hB, List.length_append, len.2, lB]
      have keep {i : ℕ} {x} (v : d.t.2[i]? = some x) : d'.t.2[i]? = some x := by rw [t', List.getElem?_append_left (List.getElem?_eq_some_iff.1 v).1]; exact v
      have pg : ((∀ i b, Phasing d.w i b → Phasing d'.w i b) ∧ d.w.signed ⊆ d'.w.signed) ∧ Phasing d'.w (6 + n) (cl j) ∧ ∃ e ∈ d'.w.signed, e.1.party = j ∧ e.2 = request := by
        obtain ⟨u', -, e'⟩ := mo
        obtain ⟨_, -, T'⟩ := r
        obtain ⟨_, -, T''⟩ := r'
        have := sign_cases (k := kit) (X := X) (w := d.w) (u := u') (c := cl j) (r := request)
        dsimp only at this
        rw [← e', ← T'.seen, ← T''.seen, t', List.length_append, ld] at this
        obtain ⟨a, x, hx, b⟩ := this.2.resolve_left (by simp)
        exact ⟨this.1, a, _, b, (T'.sessions _ x τ hx ((old j).trans hτ)).1.symm.trans T.1, rfl⟩
      refine ⟨d', _, _, m', ⟨⟨sn.1.1.step mo lg, Nat.succ_le_succ sn.1.2⟩, sn.2⟩, mo.tally tl fun _ _ v => (Call.sign.inj v).2.symm, r', by rw [cm]; exact ⟨cs.1, b1.trans cs.2⟩, by rw [cm]; exact b3.trans (by omega), by rw [cm, b4, ln]; rfl,
        ⟨A ++ [l'], by simp [hA], by simp [lA]⟩, ⟨B ++ [_], by rw [t', hB, List.append_assoc], by simp [lB]⟩, fun i => ?_⟩
      have qi := q i
      have el (i) : e i < base := by obtain ⟨-, -, a, ha, -⟩ := all i; exact hb ▸ (List.getElem?_eq_some_iff.1 ha).1
      by_cases c₂ : i.val < n
      · rw [if_pos c₂] at qi; rw [if_pos (by omega)]
        obtain ⟨⟨τ', a, b⟩, ⟨⟨g3, g4, g, g5, g6⟩, g7⟩, ⟨x, a', b'⟩, x', c'⟩ := qi
        exact ⟨⟨τ', keep a, b⟩, ⟨⟨List.mem_cons_of_mem _ g3, pg.1.1 _ _ g4, g, pg.1.2 g5, g6⟩, g7⟩, ⟨x, (List.getElem?_append_left (by omega)).trans a', b'⟩, x',
          by rw [cm]; exact (b5 _ (by have := el j; omega) (by omega)).trans (c₁ ▸ c'.1), c'.2⟩
      by_cases c₃ : i = j
      · subst c₃; rw [if_pos (by simp [j])]
        have b7 := b6; rw [ln, show s' = (L.core m').2 by rw [cm]] at b7
        refine ⟨⟨{ τ with online := true }, by rw [t', ← show d.t.2.length = 6 + j.val from ld]; simp, T⟩,
          ⟨⟨List.mem_cons_self, pg.2⟩, sn.2 _⟩,
          ⟨l', by rw [← show w.links.length = 6 + j.val from lw]; simp, ln ▸ W, last.trans bd', op⟩, _, b7, a1, a3, a2 ▸ ht, by rw [hp, a2]; rfl,
          congrArg (· :: []) bd', f, kf, e0, rfl, congrArg (fun y => some (f, y)) bd'⟩
      · rw [if_neg c₂, ← c₁] at qi; rw [if_neg fun v => c₃ (Fin.ext (by simp [j]; omega)), cm]
        exact (b5 _ (he.ne c₃) (by have := el i; omega)).trans qi
  obtain ⟨d, ph, w, m, sn, tl, r, cs, -, -, -, -, q⟩ := step 3 le_rfl
  exact ⟨d, ph, w, m, sn.1, tl, r, cs.2, fun j => (if_pos j.2).mp (q j)⟩
end Refine.Moulin.Honest
