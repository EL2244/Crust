import Refine.MoulinHelped.Proof.Coordinator.Short
import Refine.MoulinHelped.Witness.Gates
import MoulinHelped.Witness.OnBytes.RunScriptTight
import MoulinHelped.Witness.SigningOnBytes.Lap
open MoulinHelped MoulinHelped.ByteMove.Run.Ideal
/-! # The starts and the rounds of a key generation and of a batch, on the code's world -/
noncomputable section
namespace Refine.Helped.Honest
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Byte moulin_majority
open MoulinHelped.ByteMove MoulinHelped.ByteMove.Run MoulinHelped.ByteMove.Run.Sign
open MoulinHelped.Linking (passAt)
open MoulinHelped.ByteMove.Run.OnBytes (does_start)
open MoulinHelped.ByteMove.Run.Ideal (mark table seats begun Fresh')
open MoulinHelped.ByteMove.Run.Walk (shape)

variable {X : Tables} {Ready : moulin_helped.deposit.Ready → Here Tri → OutputShares → ReadyBatch → Prop} {Signs : Phases Tri}
theorem start_all {o h} {L : Low2 Run.Below o h} (F : Fit' L X Ready Signs) {t : MoulinHelped.Task Tri} {parts d} {Q : ℕ → Count → Prop} {w : Wires Tri} {m : Run.Below}
    {z : MoulinHelped.World Tri} {s : State Tri} (gate : ∀ (j : Sit) n, Q j n → n.Admits kit j (encode parts) ∧ Q (j + 1) (n.after j (encode parts)))
    (r : Rch X Ready Signs d (w, m)) (c : L.core m = (z, s)) (q : Q 0 d.t.1) (nm : ∀ j, Run.Names o h w j parts t) (room : t.attempts = 0 → 6 ≤ L.room m)
    (lz : z.runs.length ≤ 3) (old : ∀ a ∈ z.runs, a.transcript.task.cap.1 = 0) (dc : decodeParts (encode parts) = some parts) (ok : t.Ok) (all : t.parties = univ) (hold : t.holders = univ) (sh : ∀ j, (s.share t j).isSome)
    (cap : ∀ a ∈ z.runs, a.transcript.task.cap.1 ≠ t.cap.1) (cap' : 0 < t.cap.2) {R N} (tl : Tally R N d.log) :
    ∃ (d' : Rl) (l : Sit → Link Tri) (m' : Run.Below), Tally R (N + 3) d'.log ∧ Rch X Ready Signs d' ({ w with links := w.links ++ seats.map l }, m') ∧
      L.core m' = ({ z with runs := z.runs ++ seats.map (begun t) }, s) ∧
      d'.t.2 = d.t.2 ++ seats.map (fun j => { party := j, task := encode parts, online := false, root := d.t.2.length + j }) ∧ ∀ j : Sit, Fresh' t parts (z.runs.length + j) j (l j) := by
  have one (j : Sit) (d : Rl) (A : List (Link Tri)) (B : List (PrepRun Tri)) (m) (lZ : B.length = j) (z0 : j.val = 0 → B = [])
      (r : Rch X Ready Signs d ({ w with links := w.links ++ A }, m)) (c : L.core m = ({ z with runs := z.runs ++ B }, s)) (q : Q j d.t.1)
      (room : t.attempts = 0 → 6 ≤ L.room m + 2 * j) (tl : Tally R (N + j) d.log) :
      ∃ d' l m', Tally R (N + (j + 1)) d'.log ∧ Rch X Ready Signs d' ({ w with links := w.links ++ (A ++ [l]) }, m') ∧ L.core m' = ({ z with runs := z.runs ++ (B ++ [begun t j]) }, s) ∧
        Q (j + 1) d'.t.1 ∧ d'.t.2 = d.t.2 ++ [{ party := j, task := encode parts, online := false, root := d.t.2.length }] ∧ Fresh' t parts (z.runs.length + j) j l ∧
        (t.attempts = 0 → 6 ≤ L.room m' + 2 * (j + 1)) := by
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
      have one : t₀.holders = univ ∧ 0 < t₀.cap.2 := by
        rcases (nm j).2.2 with ⟨p, -⟩ | ⟨_, _, _, -, -, -, -, p, -⟩ <;> rw [p] at e' <;> simp only [keyTask, batchTask, List.cons.injEq] at e' <;>
          obtain ⟨-, ⟨rfl, -⟩, -, -, rfl, -, rfl⟩ := e'
        · rcases u with ⟨-, -, -, rfl, -⟩ | ⟨_, -, ⟨_, u, -⟩ | ⟨_, _, _, u, -⟩ | ⟨_, _, u, -⟩⟩
          exacts [absurd rfl ne, absurd u (by decide), absurd u (by decide), absurd u (by decide)]
        · rcases u with ⟨u, -⟩ | ⟨_, -, ⟨_, -, -, -, -, rfl, -⟩ | ⟨_, _, _, u, -⟩ | ⟨_, _, u, -⟩⟩
          exacts [absurd u (by decide), ⟨all', Nat.one_pos⟩, absurd u (by decide), absurd u (by decide)]
      show List.countP _ m.1.2.1.runs < _
      rw [e, z0 (Run.OnBytes.leads_zero one.1 ld), List.append_nil, List.countP_eq_zero.2 fun a m => by simp [old a m, ne.symm]]
      exact one.2) (gate j _ q).1
    replace c := c₁.trans c
    have st : World.Starts { z with runs := z.runs ++ B } j t (s.share t j).isSome := ⟨ok, by simp [all, show Tri.corrupt = ∅ from rfl],
      by simp only [List.length_append]; show _ < 64; omega, sh j, fun ld => by
        rw [z0 (Run.OnBytes.leads_zero hold ld), List.append_nil, List.countP_eq_zero.2 fun a m => by simp [cap a m]]; exact cap'⟩
    obtain ⟨b, l, m', mv, e, kp, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, -, l12, l13, -, lsh⟩ := walks.2.1 _ o h L.toLow { w with links := w.links ++ A }
      m₁ j parts t {} _ (nm j) (fun t0 => by have := room t0; have := k₁.1; omega) (c ▸ OnBytes.does_start st)
    obtain ⟨d', r', mo, t'⟩ := g b _ mv
    have c' : (L.core m₁).1.runs.length = z.runs.length + j := by simp [c, lZ]
    have c0 (t0 : t.attempts = 0) : t.candidates = 0 := by
      rcases t with ρ | ⟨S, key, ⟨K, kk, ww⟩⟩ | ⟨S, key, ρ⟩
      · rfl
      · exact absurd ok.2.2.2.1 (by simp only [Task.attempts] at t0; omega)
      · rfl
    refine ⟨d', l, m', mo.tally tl nofun, by simpa only [List.append_assoc] using r', by simpa only [World.begun, List.append_assoc, begun] using e, t' ▸ (gate j _ q).2,
      by rw [t'], ⟨l1, l2, l3, c' ▸ l4, c' ▸ l5, l6, l7, l8, l9, l10, l11, lsh, fun t0 => ⟨List.length_eq_zero_iff.1 (by simp [l13, c0 t0]), l12 t0⟩⟩, fun t0 => ?_⟩
    have := kp.1; have := k₁.1; have := room t0; rw [if_pos t0] at *; omega
  obtain ⟨d₀, l₀, m₀, y₀, r₀, c₀, q₀, t₀, f₀, n₀⟩ := one ⟨0, by decide⟩ d [] [] m rfl (fun _ => rfl) (by simpa using r) (by simpa using c) q room tl
  obtain ⟨d₁, l₁, m₁, y₁, r₁, c₁, q₁, t₁, f₁, n₁⟩ := one ⟨1, by decide⟩ d₀ _ _ m₀ rfl (by simp) r₀ c₀ q₀ n₀ y₀
  obtain ⟨d₂, l₂, m₂, y₂, r₂, c₂, -, t₂, f₂, -⟩ := one ⟨2, by decide⟩ d₁ _ _ m₁ rfl (by simp) r₁ c₁ q₁ n₁ y₁
  refine ⟨d₂, fun j => [l₀, l₁, l₂].getD j l₀, m₂, y₂, r₂, c₂, by rw [t₂, t₁, t₀]; simp only [List.append_assoc, List.length_append]; rfl, fun j => ?_⟩
  rcases j with ⟨_ | _ | _ | j, hj⟩; exacts [f₀, f₁, f₂, absurd hj (by show ¬ _ < 3; omega)]

variable (sid : Dig) {S : Sc} (L : Low2 Run.Below S.g (table sid)) (X Ready Signs) (ν : Sit → Bytes) (ct : Sit → Sit → Bytes) (parts : List Bytes)
  (f cl : Sit → ℕ) (c : Fin 256) (mk : Bool) (nm' : Bytes) (pk : Sit → Bytes) (ro : List (ℕ × Bytes × Bytes)) (len : ℕ)
/-- What the relay keeps of party j's session after n replies. -/
structure Ent (j : Sit) (n : ℕ) (e : Seen Tri) : Prop where
  (party : e.party = j) (task : e.task = encode parts) (live : e.dropped = false) (id : ∀ i ∈ e.id, i = List.ofFn (Ideal.mark sid c))
  (got : ¬ mk → n ≠ 0 → e.id ≠ none) (off : e.online = false)
structure Gt (n : ℕ) (D : Finset Sit) (l : List (Seen Tri)) (w : Wires Tri) : Prop where
  ents : ∀ j, ∃ e ∈ l[cl j]?, Ent sid parts c mk j (lvl n D j) e
  others : ∀ i e, l[i]? = some e → (∀ j, i ≠ cl j) → e.id ≠ some (List.ofFn (Ideal.mark sid c))
  full : ∀ j, (mk → 31 ≤ lvl n D j) → ∃ x ∈ w.stored, x.1 = j
  recs : ∀ x ∈ w.stored, x.2.1 = nm' ∧ x.2.2.1 = S.key
  wire : w.pk = pk ∧ w.committees = ro ∧ w.links.length = len ∧ l.length = len
variable {sid}
def At (base n : ℕ) (D : Finset Sit) : Prop := ∃ d w m, Tally (fun _ => False) (base + 3 * n + #D) d.log ∧ Rch X Ready Signs d (w, m) ∧ Sign.Mid ν ct parts f cl L n D w m ∧
  Gt (S := S) sid parts cl c mk nm' pk ro len n D d.t.2 w
structure Passes : Prop where
  (fit' : Fit' L X Ready Signs) (fit : Sign.Fit ν parts f cl L) (id : ∀ y, table sid (sessionInput (encode parts) y) = Ideal.mark sid c)
  (sto : ∀ n, passAt S.t ≤ n ∧ S.sto = some (n + 1 - passAt S.t) ↔ mk ∧ n = 30) (keying : Keying (encode parts) → mk)
  (plain : part (encode parts) 1 ≠ [4]) (nm' : mk → Run.dgOf S.t ν S.B (table sid) parts 31 = nm')
variable {L X Ready Signs ν ct parts f cl c mk nm' pk ro len}
theorem move_short (F : Sign.Fit ν parts f cl L) (s : Sound S.t) {w} (mt : Mates ν ct parts f S w) (n j) :
    (commonOf S.t (at' S.t n) (S.B n) ν).length < 2 ^ 32 ∧ (privateOf S.t (at' S.t n) (S.B n) ct j).length ≤ 2 ^ 56 := by
  have sh := shape F.task
  let l : Link Tri := { party := j, task := S.t, parts := [], runBelow := .inl 0, first := 0, keys := 0, n := n }
  refine short_of_cut (l := l) (roundOk_session s rfl (.inl sh.new)) (Coordinator.short_session s rfl (.inl sh.new))
    (Walk.cut_eq (l := l) rfl (by simp [Link.fields, l, at']) F.nonce fun a a' i m u => ?_)
  cases n with
  | zero => obtain ⟨a, b, -⟩ := sh.caps _ m _ _ u; obtain ⟨_, -, -, v⟩ := mt i; exact ((v a).2 _ b).2
  | succ n => exact ((sh.late _ _ m).2 _ _ rfl).elim
theorem at_step (P : Passes X Ready Signs L ν parts f cl c mk nm') {base n D j} (u : n < passAt S.t + S.N) (hj : j ∉ D)
    (H : At X Ready Signs L ν ct parts f cl c mk nm' pk ro len base n D) : At X Ready Signs L ν ct parts f cl c mk nm' pk ro len base n (insert j D) := by
  obtain ⟨d, w, m, tl, r, md, g⟩ := H
  have F := P.fit
  obtain ⟨e, he, T⟩ := g.ents j
  rw [lvl_out hj] at T
  obtain ⟨m₁, c₁, go⟩ := gate_reply P.fit' (id := List.ofFn (Ideal.mark sid c)) r he T.live
    (move_short F ⟨P.fit'.env.laid.ok, Script.Kind.ok F.task, P.fit'.env.bits⟩ md.1 n j)
    (by have := T.id; revert this; cases e.id; exacts [fun _ => by rw [T.task, Option.getD_none, P.id], fun a => a _ rfl]) (fun z e' m' p q => by
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 m'
      by_cases a : ∃ j', i = cl j'
      · obtain ⟨j', rfl⟩ := a
        obtain ⟨e'', h'', T'⟩ := g.ents j'
        cases hi.symm.trans h''
        obtain rfl : j' = j := T'.party.symm.trans (p.trans T.party)
        cases hi.symm.trans he; rw [z] at q; cases q
      · exact g.others i e' hi (fun j' v => a ⟨j', v⟩) q) (T.task ▸ P.plain)
  obtain ⟨y, w', m', l', mv, md', -, e1, e2, e3, -, e4, -⟩ := Sign.Mid.step (s := m₁) F u hj (by unfold Sign.Mid at md ⊢; rw [c₁]; exact md)
  obtain ⟨d', r', mo, -, -, q⟩ := go y _ mv
  replace q := q T.off
  have lt := (List.getElem?_eq_some_iff.1 he).1
  have old {i} (e' : i ≠ j) : lvl n (insert j D) i = lvl n D i := lvl_other e'
  refine ⟨d', w', m', mo.tally tl nofun (by rw [card_insert_of_notMem hj]; omega), r', md', fun i => ?_, fun i x hx ne => ?_, fun i a => ?_, fun x mx => ?_, e1.trans g.wire.1, e2.trans g.wire.2.1,
    by rw [e3, List.length_set, g.wire.2.2.1], by rcases q with q | ⟨-, q⟩ <;> simp [q, g.wire.2.2.2]⟩
  · by_cases e' : i = j
    · subst e'; rw [lvl_self]
      rcases q with q | ⟨k, q⟩ <;> rw [q]
      exacts [⟨_, List.getElem?_set_self lt, T.party, T.task, T.live, fun _ a => (Option.some.inj a).symm, fun _ _ => nofun, T.off⟩,
        ⟨e, he, T.party, T.task, T.live, T.id, fun a => absurd (P.keying (T.task ▸ k)) a, T.off⟩]
    · rw [old e']
      rcases q with q | ⟨-, q⟩ <;> rw [q]
      exacts [by rw [List.getElem?_set_ne (F.apart.ne (Ne.symm e'))]; exact g.ents i, g.ents i]
  · rcases q with q | ⟨-, q⟩ <;> rw [q] at hx
    exacts [g.others i x (by rwa [List.getElem?_set_ne (ne j).symm] at hx) ne, g.others i x hx ne]
  · rw [e4]
    by_cases s : mk ∧ n = 30 ∧ i = j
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
theorem at_all (P : Passes X Ready Signs L ν parts f cl c mk nm') {base} (H : At X Ready Signs L ν ct parts f cl c mk nm' pk ro len base 0 ∅) :
    At X Ready Signs L ν ct parts f cl c mk nm' pk ro len base (passAt S.t + S.N) ∅ :=
  all_rounds (fun _ u _ _ hj => at_step P u hj) (fun n _ ⟨d, w, z, tl, r, m, g⟩ => ⟨d, w, z, tl, r, m.next, fun j => lvl_next n j ▸ g.ents j, g.others,
    fun j => lvl_next n j ▸ g.full j, g.recs, g.wire⟩) H _ le_rfl
end Refine.Helped.Honest
