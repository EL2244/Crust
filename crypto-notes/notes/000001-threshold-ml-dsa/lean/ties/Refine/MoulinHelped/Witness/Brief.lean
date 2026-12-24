import Refine.MoulinHelped.Proof.Coordinator.Short
import Refine.MoulinHelped.Witness.BriefCalls
open MoulinHelped MoulinHelped.Fast.Witness
/-! # The four-round phase, on the code's world -/
noncomputable section
namespace Refine.Helped.Honest
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Byte moulin_majority
open MoulinHelped.ByteMove MoulinHelped.ByteMove.Run MoulinHelped.ByteMove.Run.Sign
open MoulinHelped.ByteMove.Run.OnBytes (Sup)
open MoulinHelped.ByteMove.Run.Ideal (table)
open MoulinHelped.Fast.Witness (shortRun afterW muOf)

variable {X : Tables} {Ready : moulin_helped.deposit.Ready → Here Tri → OutputShares → ReadyBatch → Prop} {Signs : Phases Tri}
  {o} {rid : Common.Dig} {L : Low2 Run.Below o (table rid)} {t : MoulinHelped.Task Tri} {own : Sit → OutputShares}
theorem brief_short (k : Script.Kind t) (_ : t.signers = univ) (s : Sound t) (B : Sit → Message Tri) {n} (u : n < 3) (j) :
    (commonOf t (bf t n) B fun _ => zeros 64).length < 2 ^ 32 ∧ (privateOf t (bf t n) B (fun _ _ => []) j).length ≤ 2 ^ 56 := by
  let l : Link Tri := { party := j, task := t, parts := [], runBelow := .inl 0, first := 0, keys := 0, n := n, attempts := 1, live := 1, fast := true }
  have c : l.attempts ≤ 255 ∧ l.live ≤ 255 := by simp [l]
  refine short_of_cut (l := l) (roundOk_short s k.new (by simp [l]) rfl c) (Coordinator.short_brief s k.new (by simp [l]) rfl c)
    (Walk.cut_eq (l := l) rfl (by simp [Link.fields, l, bf]) (fun _ => by simp [zeros]) fun a a' i m _ => ?_)
  rw [bf_form u.le] at m; simp at m
variable (L X Ready Signs) (V : Bv o t own) (M : MoulinMajority.Vals) (ρ task request : Bytes) (cl : Sit → ℕ) (no base : ℕ) (past : List (Broadcast Tri)) (z₀ : GameState Tri)
  (P : Sit → Refine.Helped.World Tri → Prop)
/-- Reply n + 1 to party j, and its message n + 1. -/
def replyTo (n : ℕ) (j : Sit) : Bytes := framed (commonOf t (bf t n) (V.B n) fun _ => zeros 64) (privateOf t (bf t n) (V.B n) (fun _ _ => []) j)
def sentBy (n : ℕ) (j : Sit) : Bytes := MoulinHelped.pack (sumForm t n) (V.B n j).sum
/-- Party j's session, link and run of the phase after n replies. -/
def Briefly (d : Rl) (w : Wires Tri) (m : Run.Below) (j : Sit) (n : ℕ) : Prop :=
  (∃ e ∈ d.t.2[6 + j.val]?, e.party = j ∧ e.task = task ∧ (n < 3 → e.dropped = false) ∧ e.id ≠ none ∧ e.online ∧ e.replies = n ∧ e.request = request) ∧
  (Briefing d.w (6 + j.val) (cl j) ∧ Made kit X d.log d.w (.sign (cl j) request) (some (sentBy V 0 j)) (P j) ∧ ∀ i < n,
    Made kit X d.log d.w (.reply (6 + j.val) (replyTo V i j)) (some (sentBy V (i + 1) j)) fun w₁ => i = 2 → Accepts X (6 + j.val) (cl j) (replyTo V i j) (sentBy V 3 j) w₁) ∧
  (∃ l ∈ w.links[6 + j.val]?, BLink rid t M V.c₀ ρ j (base + j) n l ∧ l.last = V.B n j ∧ l.isOpen = decide (n ≠ 3)) ∧ BRun V no past (L.core m) j (base + j) n
def Brief (n : ℕ) (D : Finset Sit) : Prop := ∃ d w m, Tally (· = request) (163 + 3 * n + #D) d.log ∧ Rch X Ready Signs d (w, m) ∧ (L.core m).2.stored = z₀.2.stored ∧
  ∀ j, Briefly X L V M ρ task request cl no base past P d w m j (lvl n D j)
variable {L X Ready Signs V M ρ task request cl no base past z₀ P} (F : Fit' L X Ready Signs)
include F
theorem brief_all (k : Script.Kind t) (ks : t.signers = univ)
    (pk : ∀ e r m y, Sup o ((StepCall.move (.online (.peek e r))).answer (L.core m)) (y, L.core m) → L.act (.peek e r) m y m)
    (nx : ∀ (l : Link Tri) r p m e y z, l.runBelow = .inr e → l.fast = true → l.extra = 0 → l.task = t → l.digest = dgm rid 203 →
      Sup o ((StepCall.fastNext e r 0).answer (L.core m)) (y, z) → ∃ m', L.act (.step l r p) m y m' ∧ L.core m' = z)
    (hr : ∀ n, V.r n = sealedOf t M V.c₀ ρ V.B n) (tk : ¬ Keying task ∧ part task 1 ≠ [4]) (brief : part request 3 = [1])
    (hk : ∀ j r y, r.sum = sumOf (bf t 2) (V.B 2) → ∃ f, V.k 2 j r y = .send (V.f 3 j) f)
    (H : Brief X Ready Signs L V M ρ task request cl no base past z₀ P 0 ∅) : Brief X Ready Signs L V M ρ task request cl no base past z₀ P 3 ∅ := by
  refine all_rounds (N := 3) (fun n u D j hj ⟨d, w, m, tl, r, c, q⟩ => ?_) (fun n _ ⟨d, w, m, tl, r, c, q⟩ => ⟨d, w, m, tl, r, c, fun j => lvl_next n j ▸ q j⟩) H 3 le_rfl
  obtain ⟨⟨e, he, e1, e2, e3, e4, e5, e6, e7⟩, ⟨b1, b2, b3⟩, ⟨l, hl, W, last, op⟩, R⟩ := q j
  rw [lvl_out hj] at W last op R e3 e6 b3
  have R₀ := R
  have sh := brief_short k ks ⟨F.env.laid.ok, k.ok, F.env.bits⟩ (V.B n) u j
  obtain ⟨id, hid⟩ := Option.ne_none_iff_exists'.1 e4
  obtain ⟨m₁, c₁, go⟩ := gate_reply F (id := id) r he (e3 u) sh (by rw [hid]; rfl)
    (fun z => absurd z e4) (e2 ▸ tk.2)
  rw [← c₁] at R
  obtain ⟨x, l', m', mv, ⟨kp, ot, R'⟩, W', last', op', bx⟩ := brief_bytes (L := L) (s := m₁) (B := V.B) (Q := fun z => BKeeps j (base + j) (L.core m₁) z ∧
      (∀ e' ≠ base + j, z.2.runs[e']? = (L.core m₁).2.runs[e']?) ∧ BRun V no past z j (base + j) (n + 1)) k ks u hl W (op.trans (by simp; omega)) last
      (fun r' s₁ cs => by
        by_cases c : n = 0 ∧ r' = Run.heard t (bf t n) (V.B n) (fun _ => zeros 64) ρ none
        · obtain ⟨rfl, rfl⟩ := c
          obtain ⟨⟨x, hx, -⟩, wt, -⟩ := R
          exact ⟨_, pk _ _ s₁ _ (by rw [cs]; exact peek_at hx wt (V.first j _ x _ (by rw [hr]; rfl))), fun _ _ => rfl⟩
        · obtain ⟨y, u⟩ := peek_any (o := o) (L.core s₁) (base + j) r'
          exact ⟨y, pk _ _ s₁ y u, fun a b => (c ⟨a, b⟩).elim⟩)
      fun l' s₁ p a sh ex tk dg cs => by
    obtain ⟨z', sp, kp, ln, ot, R'⟩ := brief_next u R
    obtain ⟨m', a', cm⟩ := nx l' _ p s₁ _ _ z' a sh ex tk dg (cs ▸ sp)
    obtain ⟨x, hx, -, -, -, -, hd⟩ := R'.1
    exact ⟨m', hr n ▸ a', cm ▸ ⟨kp, ot, R'⟩, cm ▸ ln, cm ▸ kp.2.1, (V.f (n + 1) j).step, by simp [stepsOf, cm, Option.mem_def.1 hx, hd],
      by simpa using V.gv (n + 1) u j⟩
  have ly : 1 < x.length := bx ▸ sum_long _ _
  obtain ⟨d', r', mo, q2, q1, -⟩ := go x _ mv
  replace q2 := q2 (e2 ▸ tk.1)
  replace q1 : d'.t.2 = d.t.2.set (6 + j.val) { e with replies := n + 1, dropped := n + 1 = 3 } := by
    rw [q1 e5, Seen.answered, if_pos (by simpa using ly), e6, e7, if_pos brief]
  have tl' := mo.tally tl nofun (m := 163 + 3 * n + #(insert j D)) (by rw [card_insert_of_notMem hj]; omega)
  obtain ⟨u', e₁', e₂'⟩ := mo
  have shows : (World.move kit X u' (.reply (6 + j.val) (replyTo V n j)) d.w).1 = some x := eq_of_heq (Sigma.mk.inj (List.cons.inj (e₁'.symm.trans q2)).1).2
  have later {y z Q} (v : Made kit X d.log d.w y z Q) : Made kit X d'.log d'.w y z Q := e₁' ▸ e₂' ▸ v.step _ u'
  have still {i b} (v : Briefing d.w i b) : Briefing d'.w i b := e₂' ▸ reply_briefing v
  refine ⟨d', _, m', tl', r', kp.2.1.trans (c₁ ▸ c), fun i => ?_⟩
  by_cases a : i = j
  · subst a; rw [lvl_self]
    refine ⟨⟨{ e with replies := n + 1, dropped := n + 1 = 3 }, q1 ▸ List.getElem?_set_self (List.getElem?_eq_some_iff.1 he).1, e1, e2,
        fun v => by simp; omega, e4, e5, rfl, e7⟩, ⟨still b1, later b2, fun v hv => (Nat.lt_succ_iff_lt_or_eq.1 hv).elim (fun h => later (b3 v h)) ?_⟩,
      ⟨l', List.getElem?_set_self (List.getElem?_eq_some_iff.1 hl).1, W', last', op'⟩, R'⟩
    rintro rfl
    obtain ⟨_, pl, T⟩ := r
    refine ⟨d.log, d.w, u', pl, ?_, shows.trans (congrArg some bx), by rw [q2, e₂', bx]; exact .refl⟩
    rintro rfl
    exact (show x = sentBy V 3 i from bx) ▸ accepts_at F k ks ⟨_, pl, T⟩ b1 he (e3 u) e5 hl W R₀ (hk i) rfl rfl sh shows ly
  · have ne : j.val ≠ i.val := fun v => a (Fin.ext v.symm)
    obtain ⟨⟨e', a1, a2⟩, ⟨g1, g2, g3⟩, ⟨x, a', b'⟩, c'⟩ := q i
    rw [lvl_other a]
    exact ⟨⟨e', q1 ▸ (List.getElem?_set_ne (by omega)).trans a1, a2⟩, ⟨still g1, later g2, fun v hv => later (g3 v hv)⟩,
      ⟨x, (List.getElem?_set_ne (by omega)).trans a', b'⟩, (c₁ ▸ c' :).frame kp (ot _ (by omega)) (by omega) a⟩
theorem brief_open (k : Script.Kind t) (sg : t.signers = univ) {p : Sit → ReadyBatch} {D₀ : Transcript Tri} {w₀ m₀ d₀ msg} {e : Sit → ℕ} (ht : D₀.task = t) (he : Injective e)
    (hb : base = z₀.2.runs.length) 
    (op : ∀ (l : Link Tri) e ts msg m y z, l.task = t → l.digest = dgm rid 203 → Sup o ((StepCall.fastSign e ts msg 0).answer (L.core m)) (y, z) →
      ∃ m', L.act (.fastSign l e ts msg) m y m' ∧ L.core m' = z) (ks : ∀ j, j ∈ t.signers)
    (hq : ∀ j, V.f 0 j = sentW (p j).A [0] ((p j).on [0]) ∧ V.k 0 j = afterW t j (p j) [0] (muOf o (p j) msg))
    (hp : past = { request := ([0], msg), fast := true } :: D₀.past)
    (lm : msg.length < 2 ^ 100) (lρ : ρ.length = 64) (rq : request = encode [ρ, counted [0], msg, [1]]) (lr : request.length < 2 ^ 60) (first : msg.take 1 ≠ [255])
    (tl : Tally (fun _ => False) 160 d₀.log) (r : Rch X Ready Signs d₀ (w₀, m₀)) (c : L.core m₀ = z₀) (len : w₀.links.length = 6 ∧ d₀.t.2.length = 6) (met : z₀.2.attemptsSpent = 0)
    (all : ∀ j, (∃ x ∈ d₀.t.2[cl j]?, x.party = j ∧ x.task = task ∧ x.dropped = false ∧ x.id ≠ none) ∧
      (∃ l ∈ w₀.links[cl j]?, l.party = j ∧ l.task = t ∧ l.n = 19 ∧ l.runBelow = .inr (e j) ∧ l.sid = ρ ∧ l.attempts = 0 ∧ l.owed = 0 ∧ l.masked = M) ∧
      ∃ a ∈ z₀.2.runs[e j]?, a.party = j ∧ a.transcript = D₀ ∧ a.own = (no, own j) ∧ a.result = some (some (p j)) ∧ (p j).image 0 ≠ none)
    (hold : ∀ j d w m, Rch X Ready Signs d (w, m) → (L.core m).2.stored = z₀.2.stored → d.t.2[cl j]? = d₀.t.2[cl j]? → w.links[cl j]? = w₀.links[cl j]? →
      (L.core m).2.runs[e j]? = z₀.2.runs[e j]? → (∃ x ∈ d.w.sessions[cl j]?, ∃ b, x.stands = .ready b) → P j d.w) :
    Brief X Ready Signs L V M ρ task request cl no base past z₀ P 0 ∅ := by
  have step : ∀ n ≤ 3, ∃ d w m, Tally (· = request) (160 + n) d.log ∧ Rch X Ready Signs d (w, m) ∧ ((L.core m).1 = z₀.1 ∧ (L.core m).2.stored = z₀.2.stored) ∧ (L.core m).2.attemptsSpent ≤ n ∧
      (L.core m).2.runs.length = base + n ∧ (∃ A, w.links = w₀.links ++ A ∧ A.length = n) ∧ (∃ A, d.t.2 = d₀.t.2 ++ A ∧ A.length = n) ∧
      ∀ j : Sit, if j.val < n then Briefly X L V M ρ task request cl no base past P d w m j 0 else (L.core m).2.runs[e j]? = z₀.2.runs[e j]? := by
    intro n u
    induction n with
    | zero => exact ⟨d₀, w₀, m₀, ⟨tl.1, fun c r y v => (tl.2 c r y v).elim⟩, r, by simp [c], by simp [c, met], by simp [c, hb], ⟨[], by simp⟩, ⟨[], by simp⟩, fun j => by simp [c]⟩
    | succ n ih =>
      obtain ⟨d, w, m, tl, r, cs, mt, ln, ⟨A, hA, lA⟩, ⟨B, hB, lB⟩, q⟩ := ih (by omega)
      let j : Sit := ⟨n, u⟩
      obtain ⟨⟨τ, hτ, T⟩, ⟨l, hl, l1, l2, l3, l4, l5, l6, l7, l8⟩, a, ha, a1, a2, a3, a4, a5⟩ := all j
      have old (i) : d.t.2[cl i]? = d₀.t.2[cl i]? := by
        obtain ⟨⟨_, v, -⟩, -⟩ := all i; rw [hB, List.getElem?_append_left (List.getElem?_eq_some_iff.1 v).1]
      obtain ⟨m₁, c₁, go⟩ := gate_sign F (request := request) r (by rw [rq, part, small' _ _ lρ lm]; show _ + 2 ≤ 32; omega) ((old j).trans hτ) T.2.2.1 lr (by
        rw [rq, part, small' _ _ lρ lm]; exact first)
      have qj := q j
      rw [if_neg (lt_irrefl _)] at qj
      have held := hold j d w m r cs.2 (old j) (by rw [hA, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hl).1]) qj
      rw [← c₁] at cs mt ln qj
      have at' : a.transcript.task = t := a2 ▸ ht
      have ds := bare_open (o := o) (w := (L.core m₁).1) (msg := msg) (qj.trans ha) a4 a5 (by show _ ≤ 32; omega) (at' ▸ a1 ▸ ks j)
      dsimp only at ds
      rw [at', a1, ← (hq j).1, ← (hq j).2, show a.own.2 = own j by rw [a3], ← V.body] at ds
      set s' := MoulinHelped.ByteMove.Run.Sign.sentAt (Fast.Witness.opened o (L.core m₁).2 (e j) a (p j) [0] msg) (L.core m₁).2.runs.length (shortRun a [0] msg) (V.f 0 j) (V.k 0 j) with hs'
      have b5 (i) (ne : i ≠ e j) (lt : i < (L.core m₁).2.runs.length) : s'.runs[i]? = (L.core m₁).2.runs[i]? := by
        simp only [hs', MoulinHelped.ByteMove.Run.Sign.sentAt, Fast.Witness.opened]
        rw [List.getElem?_set_ne (by omega), List.getElem?_append_left (by simpa using lt), List.getElem?_set_ne ne.symm]
      have hl' : w.links[cl j]? = some l := by rw [hA, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hl).1]; exact hl
      obtain ⟨l', m', mv, cm, W, last, opn⟩ := opens_bytes (L := L) (s := m₁) (b := V.B 0 j) (z := ((L.core m₁).1, s')) (c₀ := V.c₀) k sg hl' l4 (l5 ▸ lρ) lm l1 l2 l3 l6 l8 l7
        fun l' s₁ a b c => op l' _ _ _ s₁ _ _ a b (by rw [c]; exact ds)
      obtain ⟨d', r', mo, t', lg⟩ := go (sentBy V 0 j) _ (by rw [rq, ← l5]; exact mv)
      have lw : w.links.length = 6 + n := by rw [hA, List.length_append, len.1, lA]
      have ld : d.t.2.length = 6 + n := by rw [hB, List.length_append, len.2, lB]
      have keep {i : ℕ} {x} (v : d.t.2[i]? = some x) : d'.t.2[i]? = some x := by rw [t', List.getElem?_append_left (List.getElem?_eq_some_iff.1 v).1]; exact v
      have tl' := mo.tally tl (m := 160 + (n + 1)) fun _ _ v => (Call.sign.inj v).2.symm
      obtain ⟨u', e₁', e₂'⟩ := mo
      have shows : (World.move kit X u' (.sign (cl j) request) d.w).1 = some (sentBy V 0 j) := eq_of_heq (Sigma.mk.inj (List.cons.inj (e₁'.symm.trans lg)).1).2
      have later {y z Q} (v : Made kit X d.log d.w y z Q) : Made kit X d'.log d'.w y z Q := e₁' ▸ e₂' ▸ v.step _ u'
      have ph : (∀ i b, Briefing d.w i b → Briefing d'.w i b) ∧ Briefing d'.w (6 + n) (cl j) ∧
          Made kit X d'.log d'.w (.sign (cl j) request) (some (sentBy V 0 j)) (P j) := by
        obtain ⟨_, pl, U⟩ := r
        obtain ⟨_, -, T'⟩ := r'
        have := sign_briefing (k := kit) (X := X) (w := d.w) (u := u') (c := cl j) (r := request) (by rw [rq, part, small' _ _ lρ lm]; rfl)
        dsimp only at this
        rw [shows, ← e₂', ← U.seen, ← T'.seen, t', List.length_append, ld] at this
        exact ⟨this.1, this.2.1.resolve_left (by simp), d.log, d.w, u', pl, held (this.2.2 nofun), shows, by rw [lg, e₂']; exact .refl⟩
      refine ⟨d', _, m', tl', r', by rw [cm]; exact cs,
        by rw [cm]; show _ + (if _ then _ else _) ≤ _; split_ifs <;> simp <;> omega, by rw [cm]; simp [hs', MoulinHelped.ByteMove.Run.Sign.sentAt, Fast.Witness.opened, ln]; omega,
        ⟨A ++ [l'], by simp [hA], by simp [lA]⟩, ⟨B ++ [_], by rw [t', hB, List.append_assoc], by simp [lB]⟩, fun i => ?_⟩
      have qi := q i
      have el (i) : e i < base := by obtain ⟨-, -, a, ha, -⟩ := all i; exact hb ▸ (List.getElem?_eq_some_iff.1 ha).1
      by_cases c₂ : i.val < n
      · rw [if_pos c₂] at qi; rw [if_pos (by omega)]
        obtain ⟨⟨τ', a, b⟩, ⟨g1, g2, -⟩, ⟨x, a', b'⟩, c'⟩ := qi
        have ij : i ≠ j := fun v => by rw [v] at c₂; exact lt_irrefl _ c₂
        refine ⟨⟨τ', keep a, b⟩, ⟨ph.1 _ _ g1, later g2, nofun⟩, ⟨x, (List.getElem?_append_left (by omega)).trans a', b'⟩,
          (c₁ ▸ c' :).frame (j := j) (e := base + n) ?_ (by rw [cm]; exact b5 _ (by have := el j; omega) (by omega)) (by omega) ij⟩
        rw [cm]
        refine ⟨rfl, rfl, rfl, fun e' ne => ?_, fun i ne d => ?_⟩ <;> simp only [hs', MoulinHelped.ByteMove.Run.Sign.sentAt, Fast.Witness.opened]
        · rw [List.lookup_cons, ln, beq_false_of_ne ne]
        · rw [List.lookup_cons, beq_false_of_ne (by simp [shortRun, a1, ne])]
      by_cases c₃ : i = j
      · subst c₃; rw [if_pos (by simp [j])]
        refine ⟨⟨{ τ with online := true, replies := 0, request := request }, by rw [t', ← show d.t.2.length = 6 + j.val from ld]; simp,
            T.1, T.2.1, fun _ => T.2.2.1, T.2.2.2, rfl, rfl, rfl⟩,
          ⟨ph.2.1, ph.2.2, nofun⟩,
          ⟨l', by rw [← show w.links.length = 6 + j.val from lw]; simp, l5 ▸ ln ▸ W, last, opn⟩, ?_⟩
        have dg : (shortRun a [0] msg).transcript = ⟨t, V.upto past 0⟩ := by simp only [shortRun, Bv.upto, hp, ← a2, at']
        have bd : V.B 0 j = { sum := (V.f 0 j).shown (((V.f 0 j).body (additiveShares a.transcript.task a.party a.own.2)).sum + 0) } := by rw [V.body, at', a1, a3]
        rw [cm, ← show (L.core m₁).2.runs.length = base + j.val from ln]
        refine ⟨⟨{ shortRun a [0] msg with log := [(V.f 0 j, _)] }, List.getElem?_set_self (by simp [Fast.Witness.opened]), a1, a3, dg,
          congrArg (· :: []) bd.symm, congrArg (fun y => some (V.f 0 j, y)) bd.symm⟩, List.lookup_cons_self, ?_⟩
        simp only [hs', MoulinHelped.ByteMove.Run.Sign.sentAt, dg]
        simp only [shortRun, a1, a3]
        exact List.lookup_cons_self
      · rw [if_neg c₂, ← c₁] at qi; rw [if_neg fun v => c₃ (Fin.ext (by simp [j]; omega)), cm]
        exact (b5 _ (he.ne c₃) (by have := el i; omega)).trans qi
  obtain ⟨d, w, m, tl, r, cs, -, -, -, -, q⟩ := step 3 le_rfl
  exact ⟨d, w, m, tl, r, cs.2, fun j => (if_pos j.2).mp (q j)⟩
end Refine.Helped.Honest
