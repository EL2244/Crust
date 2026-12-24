import Refine.MoulinMajority.Proof.Coordinator.Short
import Refine.MoulinMajority.Witness.Formed
import Refine.MoulinMajority.Witness.Gates
open MoulinMajority MoulinMajority.ByteMove.Run.Ideal
/-! # The starts and the rounds of a key generation and of a batch, on the code's world -/
noncomputable section
namespace Refine.Moulin.Honest
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Byte moulin_majority
open MoulinMajority.ByteMove MoulinMajority.ByteMove.Run MoulinMajority.ByteMove.Run.Sign
open MoulinMajority.Linking (passAt)
open MoulinMajority.ByteMove.Run.OnBytes (does_start)
open MoulinMajority.ByteMove.Run.Ideal (mark table seats begun Fresh')
open MoulinMajority.ByteMove.Run.Walk (shape)

variable {X : Tables} {Ready : sign.Batch → Here Tri → OutputShares → ReadyBatch → Prop} {Signs : Here Tri → OutputShares → ReadyBatch → sign.Signing → Stage Tri (Last Bool) → Prop}
theorem start_all {o h} {L : Low2 Run.Below o h} (F : Fit' L X Ready Signs) (Lg : Long L) {t : MoulinMajority.Task Tri} {parts d} {Q : ℕ → Count → Prop} {w : Wires Tri} {m : Run.Below}
    {z : MoulinMajority.World Tri} {s : State Tri} (gate : ∀ (j : Sit) n, Q j n → n.Admits kit j (encode parts) ∧ Q (j + 1) (n.after j (encode parts)))
    (r : Rch X Ready Signs d (w, m)) (c : L.core m = (z, s)) (q : Q 0 d.t.1) (nm : ∀ j, Run.Names o h w j parts t) (room : t.attempts = 0 → 6 ≤ L.room m)
    (lz : z.runs.length ≤ 3) (old : ∀ a ∈ z.runs, a.transcript.task.cap.1 = 0) (dc : decodeParts (encode parts) = some parts) (ok : t.Ok) (all : t.parties = univ) (sh : ∀ j, (s.share t j).isSome)
    (cap : ∀ a ∈ z.runs, a.transcript.task.cap.1 ≠ t.cap.1) (cap' : 0 < t.cap.2) {R N} (tl : Tally R N d.log) :
    ∃ (d' : Rl) (l : Sit → Link Tri) (m' : Run.Below), Tally R (N + 3) d'.log ∧ Rch X Ready Signs d' ({ w with links := w.links ++ seats.map l }, m') ∧
      L.core m' = ({ z with runs := z.runs ++ seats.map (begun t) }, s) ∧
      d'.t.2 = d.t.2 ++ seats.map (fun j => { party := j, task := encode parts, online := false }) ∧ (∀ j : Sit, Fresh' t parts (z.runs.length + j) j (l j)) ∧
      (d.log ⊆ d'.log ∧ ∀ c, d'.log.repliesTo c = d.log.repliesTo c) ∧ ∀ j, Seeds (L.named m') (l j) ∧
        ∃ y, ⟨.start j (encode parts), some y⟩ ∈ d'.log ∧ Said t 0 (l j).nonce (fun i => ((l j).sent i).1) {} j y := by
  have one (j : Sit) (d : Rl) (A : List (Link Tri)) (B : List (PrepRun Tri)) (m) (lZ : B.length = j) (z0 : j.val = 0 → B = [])
      (r : Rch X Ready Signs d ({ w with links := w.links ++ A }, m)) (c : L.core m = ({ z with runs := z.runs ++ B }, s)) (q : Q j d.t.1)
      (room : t.attempts = 0 → 6 ≤ L.room m + 2 * j) (tl : Tally R (N + j) d.log) :
      ∃ d' l m', Tally R (N + (j + 1)) d'.log ∧ Rch X Ready Signs d' ({ w with links := w.links ++ (A ++ [l]) }, m') ∧ L.core m' = ({ z with runs := z.runs ++ (B ++ [begun t j]) }, s) ∧
        Q (j + 1) d'.t.1 ∧ d'.t.2 = d.t.2 ++ [{ party := j, task := encode parts, online := false }] ∧ Fresh' t parts (z.runs.length + j) j l ∧
        (t.attempts = 0 → 6 ≤ L.room m' + 2 * (j + 1)) ∧ L.named m ≤ L.named m' ∧ Seeds (L.named m') l ∧
        ∃ y, d'.log = ⟨.start j (encode parts), some y⟩ :: d.log ∧ Said t 0 l.nonce (fun i => (l.sent i).1) {} j y := by
    have j3 : j.val < 3 := j.2
    obtain ⟨m₁, c₁, k₁, g⟩ := gate_start F r (j := j) (by
      have e : m.1.2.1.runs = z.runs ++ B := by rw [← F.core, c]
      refine ⟨by show m.1.2.1.runs.length < 64; rw [e]; simp; omega, fun parts' t₀ keys a ld ne => ?_⟩
      obtain ⟨a, kd, kb, ros, sts, nm', more, ρ, e', hρ, u⟩ := tests_names a
      cases dc.symm.trans a
      have r0 : ρ = 0 := by
        obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hρ
        have := List.mem_of_find?_eq_some hx
        rw [show _ = _ from (nm j).2.1] at this; rw [List.mem_singleton.1 this]
      have all' : namedIn (G := Tri) ρ (counted [1, 2, 3]) = univ := by rw [r0, namedIn, Witness.trio_on_zero]; decide
      have one : t₀.parties = univ ∧ 0 < t₀.cap.2 := by
        rcases (nm j).2.2 with ⟨p, -⟩ | ⟨_, _, _, -, -, -, -, p, -⟩ <;> rw [p] at e' <;> simp only [keyTask, batchTask, List.cons.injEq] at e' <;>
          obtain ⟨-, ⟨rfl, -⟩, -, -, rfl, -, rfl⟩ := e'
        · rcases u with ⟨-, -, -, rfl, -⟩ | ⟨_, -, ⟨u, -⟩ | ⟨_, _, u, -⟩ | ⟨_, _, u, -⟩⟩
          exacts [absurd rfl ne, absurd u (by decide), absurd u (by decide), absurd u (by decide)]
        · rcases u with ⟨u, -⟩ | ⟨_, -, ⟨-, -, -, rfl, -⟩ | ⟨_, _, u, -⟩ | ⟨_, _, u, -⟩⟩
          exacts [absurd u (by decide), ⟨all', Nat.one_pos⟩, absurd u (by decide), absurd u (by decide)]
      show List.countP _ m.1.2.1.runs < _
      rw [e, z0 (Run.OnBytes.leads_zero one.1 ld), List.append_nil, List.countP_eq_zero.2 fun a m => by simp [old a m, ne.symm]]
      exact one.2) (gate j _ q).1
    replace c := c₁.trans c
    have st : World.Starts { z with runs := z.runs ++ B } j t (s.share t j).isSome := ⟨ok, by simp [all, show Tri.corrupt = ∅ from rfl],
      by simp only [List.length_append]; show _ < 64; omega, sh j, fun ld => by
        rw [z0 (Run.OnBytes.leads_zero all ld), List.append_nil, List.countP_eq_zero.2 fun a m => by simp [cap a m]]; exact cap'⟩
    obtain ⟨b, _, m', mv, l, rfl, e, kp, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14⟩ := start_said (w := { w with links := w.links ++ A })
      (s := m₁) (b := {}) Lg (nm j) (fun t0 => by have := room t0; have := k₁.1; omega) (c ▸ OnBytes.does_start st)
    obtain ⟨d', r', mo, t', lg⟩ := g b _ mv
    have c' : (L.core m₁).1.runs.length = z.runs.length + j := by simp [c, lZ]
    have c0 (t0 : t.attempts = 0) : t.candidates = 0 := by
      rcases t with ρ | ⟨S, key, ⟨K, kk, ww⟩⟩ | ⟨S, key, ρ⟩
      · rfl
      · exact absurd ok.2.2.2.1 (by simp only [Task.attempts] at t0; omega)
      · rfl
    refine ⟨d', l, m', mo.tally tl nofun, by simpa only [List.append_assoc] using r', by simpa only [World.begun, List.append_assoc, begun] using e, t' ▸ (gate j _ q).2,
      by rw [t'], ⟨l1, l2, l3, c' ▸ l4, c' ▸ l5, l6, l7, l8, l9, l10, l11, fun t0 => ⟨List.length_eq_zero_iff.1 (by rw [l13.1, l2, c0 t0]), l12 t0⟩⟩, fun t0 => ?_, k₁.2.trans kp.2, l13, b, lg, l14⟩
    have := kp.1; have := k₁.1; have := room t0; rw [if_pos t0] at *; omega
  obtain ⟨d₀, l₀, m₀, y₀, r₀, c₀, q₀, t₀, f₀, n₀, -, s₀, x₀, g₀, a₀⟩ := one ⟨0, by decide⟩ d [] [] m rfl (fun _ => rfl) (by simpa using r) (by simpa using c) q room tl
  obtain ⟨d₁, l₁, m₁, y₁, r₁, c₁, q₁, t₁, f₁, n₁, u₁, s₁, x₁, g₁, a₁⟩ := one ⟨1, by decide⟩ d₀ _ _ m₀ rfl (by simp) r₀ c₀ q₀ n₀ y₀
  obtain ⟨d₂, l₂, m₂, y₂, r₂, c₂, -, t₂, f₂, -, u₂, s₂, x₂, g₂, a₂⟩ := one ⟨2, by decide⟩ d₁ _ _ m₁ rfl (by simp) r₁ c₁ q₁ n₁ y₁
  refine ⟨d₂, fun j => [l₀, l₁, l₂].getD j l₀, m₂, y₂, r₂, c₂, by rw [t₂, t₁, t₀]; simp only [List.append_assoc]; rfl, fun j => ?_,
    by rw [g₂, g₁, g₀]; exact ⟨fun _ m => by simp [m], fun _ => rfl⟩, fun j => ?_⟩ <;> rcases j with ⟨_ | _ | _ | j, hj⟩
  exacts [f₀, f₁, f₂, absurd hj (by show ¬ _ < 3; omega), ⟨⟨s₀.1, fun x m => u₂ _ (u₁ _ (s₀.2 x m))⟩, x₀, by simp [g₂, g₁, g₀], a₀⟩,
    ⟨⟨s₁.1, fun x m => u₂ _ (s₁.2 x m)⟩, x₁, by simp [g₂, g₁], a₁⟩, ⟨s₂, x₂, by simp [g₂], a₂⟩, absurd hj (by show ¬ _ < 3; omega)]

variable (sid : Dig) {S : Sc} (L : Low2 Run.Below S.g (table sid)) (X Ready Signs) (ν : Sit → Bytes) (ct : Sit → Sit → Bytes) (parts : List Bytes)
  (f cl : Sit → ℕ) (c : Fin 256) (mk : Bool) (nm' : Bytes) (pk : Sit → Bytes) (ro : List (ℕ × Bytes × Bytes)) (len : ℕ)
/-- What the relay keeps of party j's session after n replies. -/
structure Ent (j : Sit) (n : ℕ) (e : Seen Tri) : Prop where
  (party : e.party = j) (task : e.task = encode parts) (live : e.dropped = false) (id : ∀ i ∈ e.id, i = List.ofFn (Ideal.mark sid c))
  (got : ¬ mk → n ≠ 0 → e.id ≠ none)
structure Gt (n : ℕ) (D : Finset Sit) (l : List (Seen Tri)) (w : Wires Tri) : Prop where
  ents : ∀ j, ∃ e ∈ l[cl j]?, Ent sid parts c mk j (lvl n D j) e
  others : ∀ i e, l[i]? = some e → (∀ j, i ≠ cl j) → e.id ≠ some (List.ofFn (Ideal.mark sid c))
  full : ∀ j, (mk → 27 ≤ lvl n D j) → ∃ x ∈ w.stored, x.1 = j
  recs : ∀ x ∈ w.stored, x.2.1 = nm' ∧ x.2.2.1 = S.key
  wire : w.pk = pk ∧ w.committees = ro ∧ w.links.length = len ∧ l.length = len
variable (S) in
/-- The first n replies to party j, with the messages that they got back. -/
def Heard (j : Sit) (n : ℕ) (I : List ((Bytes × Bytes) × Option Bytes)) : Prop := ∃ y : ℕ → Bytes,
  (∀ k < n, if k + 1 = passAt S.t + S.N then y k = [] else Said S.t (k + 1) (ν j) (ct j) (S.B (k + 1) j) j (y k)) ∧
  I = (List.range n).map fun k => ((commonOf S.t (at' S.t k) (S.B k) ν, privateOf S.t (at' S.t k) (S.B k) ct j), some (y k))
variable {sid}
def At (d₀ : Rl) (base n : ℕ) (D : Finset Sit) : Prop := ∃ d w m, Tally (fun _ => False) (base + 3 * n + #D) d.log ∧ Rch X Ready Signs d (w, m) ∧ Sign.Mid ν ct parts f cl L n D w m ∧
  Gt (S := S) sid parts cl c mk nm' pk ro len n D d.t.2 w ∧ (d₀.log ⊆ d.log ∧ ∀ i, (∀ j, i ≠ cl j) → d.log.repliesTo i = d₀.log.repliesTo i ∧ d.t.2[i]? = d₀.t.2[i]?) ∧
  ∀ j, (∀ l ∈ w.links[cl j]?, Seeds (L.named m) l) ∧ Heard S ν ct j (lvl n D j) (d.log.repliesTo (cl j))
structure Passes : Prop where
  (fit' : Fit' L X Ready Signs) (long : Long L) (fit : Sign.Fit ν parts f cl L) (id : ∀ y, table sid (sessionInput (encode parts) y) = Ideal.mark sid c)
  (sto : ∀ n, passAt S.t ≤ n ∧ S.sto = some (n + 1 - passAt S.t) ↔ mk ∧ n = 26) (keying : Keying (encode parts) → mk)
  (plain : part (encode parts) 1 ≠ [4]) (nm' : mk → Run.dgOf S.t ν S.B (table sid) parts 27 = nm')
variable {L X Ready Signs ν ct parts f cl c mk nm' pk ro len}
theorem move_short (F : Sign.Fit ν parts f cl L) (s : Sound S.t) {w} (mt : Mates ν ct parts f S w) (n j) :
    (commonOf S.t (at' S.t n) (S.B n) ν).length < 2 ^ 32 ∧ (privateOf S.t (at' S.t n) (S.B n) ct j).length ≤ 2 ^ 56 := by
  have sh := shape F.task
  let l : Link Tri := { party := j, task := S.t, parts := [], runBelow := .inl 0, first := 0, keys := 0, n := n }
  refine short_of_cut (l := l) (roundOk_session s rfl) (Coordinator.short_session s rfl)
    (Walk.cut_eq (l := l) rfl (by simp [Link.fields, l, at']) F.nonce fun a a' i m u => ?_)
  cases n with
  | zero => obtain ⟨a, b, -⟩ := sh.caps _ m _ _ u; obtain ⟨_, -, -, v⟩ := mt i; exact ((v a).2 _ b).2
  | succ n => exact ((sh.late _ _ m).2 _ _ rfl).elim
theorem at_step (P : Passes X Ready Signs L ν parts f cl c mk nm') {d₀ base n D j} (u : n < passAt S.t + S.N) (hj : j ∉ D)
    (H : At X Ready Signs L ν ct parts f cl c mk nm' pk ro len d₀ base n D) : At X Ready Signs L ν ct parts f cl c mk nm' pk ro len d₀ base n (insert j D) := by
  obtain ⟨d, w, m, tl, r, md, g, kept, hd⟩ := H
  have F := P.fit
  have sh := move_short F ⟨P.fit'.env.laid.ok, Script.Kind.ok F.task, P.fit'.env.bits⟩ md.1 n j
  obtain ⟨e, he, T⟩ := g.ents j
  rw [lvl_out hj] at T
  obtain ⟨m₁, c₁, k₁, go⟩ := gate_reply P.fit' (id := List.ofFn (Ideal.mark sid c)) r he T.live sh
    (by have := T.id; revert this; cases e.id; exacts [fun _ => by rw [T.task, Option.getD_none, P.id], fun a => a _ rfl]) (fun z e' m' p q => by
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 m'
      by_cases a : ∃ j', i = cl j'
      · obtain ⟨j', rfl⟩ := a
        obtain ⟨e'', h'', T'⟩ := g.ents j'
        cases hi.symm.trans h''
        obtain rfl : j' = j := T'.party.symm.trans (p.trans T.party)
        cases hi.symm.trans he; rw [z] at q; cases q
      · exact g.others i e' hi (fun j' v => a ⟨j', v⟩) q) (T.task ▸ P.plain)
  obtain ⟨y, w', m', l', mv, md', kp, e1, e2, e3, -, e4, -, -, sd, sy⟩ := step_said (s := m₁) P.long F u hj (by unfold Sign.Mid at md ⊢; rw [c₁]; exact md)
    fun l hl => ⟨((hd j).1 l hl).1, fun x v => k₁.2 _ (((hd j).1 l hl).2 x v)⟩
  obtain ⟨d', r', mo, ⟨q, lg⟩ | ⟨-, one⟩⟩ := go y _ mv
  swap
  · split_ifs at sy
    · rw [sy] at one; cases one
    · exact absurd one (sy.length (B := S.B (n + 1)) ⟨F.task, F.nonce, fun a i j ne => let ⟨_, _, _, v⟩ := md.1 i; ((v a).2 j ne).2⟩)
  have lt := (List.getElem?_eq_some_iff.1 he).1
  have old {i} (e' : i ≠ j) : lvl n (insert j D) i = lvl n D i := lvl_other e'
  refine ⟨d', w', m', mo.tally tl nofun (by rw [card_insert_of_notMem hj]; omega), r', md', ⟨fun i => ?_, fun i x hx ne => ?_, fun i a => ?_, fun x mx => ?_, e1.trans g.wire.1, e2.trans g.wire.2.1,
    by rw [e3, List.length_set, g.wire.2.2.1], by simp [q, g.wire.2.2.2]⟩, ⟨lg ▸ fun _ v => List.mem_cons_of_mem _ (kept.1 v), fun i ne => by
      rw [lg, repliesTo_reply _ _ _ _ _ _ sh.1, if_neg (ne j).symm, List.append_nil, q, List.getElem?_set_ne (ne j).symm]; exact kept.2 i ne⟩, fun i => ?_⟩
  · by_cases e' : i = j
    · subst e'; rw [lvl_self]
      rw [q]; exact ⟨_, List.getElem?_set_self lt, T.party, T.task, T.live, fun _ a => (Option.some.inj a).symm, fun _ _ => nofun⟩
    · rw [old e', q, List.getElem?_set_ne (F.apart.ne (Ne.symm e'))]; exact g.ents i
  · exact g.others i x (by rwa [q, List.getElem?_set_ne (ne j).symm] at hx) ne
  · rw [e4]
    by_cases s : mk ∧ n = 26 ∧ i = j
    · rw [if_pos ((P.sto n).2 ⟨s.1, s.2.1⟩)]; exact ⟨_, List.mem_cons_self, s.2.2.symm⟩
    obtain ⟨x, a, b⟩ := g.full i fun v => by
      have := a v
      by_cases e' : i = j
      · subst e'; rw [lvl_self] at this; rw [lvl_out hj]; by_contra z; exact s ⟨v, by omega, rfl⟩
      · rwa [old e'] at this
    exact ⟨x, List.mem_append_right _ a, b⟩
  · rw [e4] at mx
    refine (List.mem_append.1 mx).elim (fun a => ?_) (g.recs x)
    split_ifs at a with s
    · obtain rfl := List.mem_singleton.1 a
      obtain ⟨v, rfl⟩ := (P.sto n).1 s
      exact ⟨P.nm' v, rfl⟩
    · cases a
  · rw [lg, repliesTo_reply _ _ _ _ _ _ sh.1, e3]
    by_cases e' : i = j
    · subst e'
      obtain ⟨ys, a, b⟩ := (hd i).2
      obtain ⟨-, l, hl, -⟩ := md.2.2.choose_spec.2 i
      rw [lvl_out hj] at a b
      rw [lvl_self, if_pos rfl, b, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hl).1]
      refine ⟨fun _ v => Option.some.inj v ▸ sd, update ys n y, fun k hk => ?_, ?_⟩
      · rcases (Nat.lt_succ_iff_lt_or_eq.1 hk) with v | rfl
        exacts [by rw [update_of_ne v.ne]; exact a k v, by rw [update_self]; exact sy]
      · rw [List.range_succ, List.map_append, List.map_singleton, update_self]
        exact congrArg (· ++ _) (List.map_congr_left fun k v => by rw [update_of_ne (List.mem_range.1 v).ne])
    · rw [old e', if_neg (F.apart.ne (Ne.symm e')), List.append_nil, List.getElem?_set_ne (F.apart.ne (Ne.symm e'))]
      exact ⟨fun l hl => ⟨((hd i).1 l hl).1, fun x v => kp.2 _ (k₁.2 _ (((hd i).1 l hl).2 x v))⟩, (hd i).2⟩
theorem at_all (P : Passes X Ready Signs L ν parts f cl c mk nm') {d₀ base} (H : At X Ready Signs L ν ct parts f cl c mk nm' pk ro len d₀ base 0 ∅) :
    At X Ready Signs L ν ct parts f cl c mk nm' pk ro len d₀ base (passAt S.t + S.N) ∅ :=
  all_rounds (fun _ u _ _ hj => at_step P u hj) (fun n _ ⟨d, w, z, tl, r, m, g, a, b⟩ => ⟨d, w, z, tl, r, m.next, ⟨fun j => lvl_next n j ▸ g.ents j, g.others,
    fun j => lvl_next n j ▸ g.full j, g.recs, g.wire⟩, a, fun j => lvl_next n j ▸ b j⟩) H _ le_rfl
/-- In the log, the sessions c of the task t send the messages y and get the N replies that the model's coordinator forms. -/
def Talked (t : MoulinMajority.Task Tri) (N : ℕ) (task : Bytes) (c : Sit → ℕ) (log : Log Tri) (word : ℕ → Bytes) (y : ℕ → Sit → Bytes) : Prop :=
  ∀ j, ⟨.start j task, some (y 0 j)⟩ ∈ log ∧ log.repliesTo (c j) = (List.range N).map fun n => (replyIn t n (word n) (y n) j, some (y (n + 1) j))
theorem talked_of (ok : S.Ok) (Z : Lengths S.t ν ct) (sp : ∀ n, Spread S.t n (S.B n)) {task} {log : Log Tri} {word : ℕ → Bytes}
    (hw : ∀ n, S.t.attempts ≠ 0 → word n = wordFor S.t n) (first : ∀ j, ∃ y, ⟨.start j task, some y⟩ ∈ log ∧ Said S.t 0 (ν j) (ct j) {} j y)
    (hd : ∀ j, Heard S ν ct j (passAt S.t + S.N) (log.repliesTo (cl j))) :
    ∃ y, Talked S.t (passAt S.t + S.N) task cl log word y ∧ ∀ n < passAt S.t + S.N, ∀ j, Said S.t n (ν j) (ct j) (S.B n j) j (y n j) := by
  have l3 := ok.long
  have b0 (j) : S.B 0 j = {} := by
    obtain ⟨m, k, a, -, b, -⟩ := ok.early 0 (by omega) j
    obtain ⟨k', e⟩ := Witness.member_first S.t j
    rw [ok.first, e] at a; cases a
    exact (b ⟨0, 0, 0⟩ ⟨by omega, by omega⟩).symm
  choose y₀ a₀ s₀ using first
  choose ys s a using hd
  let y : ℕ → Sit → Bytes | 0, j => y₀ j | n + 1, j => ys j n
  have said : ∀ n < passAt S.t + S.N, ∀ j, Said S.t n (ν j) (ct j) (S.B n j) j (y n j)
    | 0, _, j => b0 j ▸ s₀ j
    | n + 1, u, j => (if_neg u.ne).mp (s j n (by omega))
  refine ⟨y, fun j => ⟨a₀ j, (a j).trans (List.map_congr_left fun n u => Prod.ext ?_ rfl)⟩, said⟩
  choose p W e using said n (List.mem_range.1 u)
  rw [funext e]; exact (replyIn_parts Z (sp n) W (hw n) j).symm
end Refine.Moulin.Honest
