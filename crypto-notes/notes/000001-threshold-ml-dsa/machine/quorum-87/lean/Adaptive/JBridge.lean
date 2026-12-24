import Adaptive.JBridgeB
/-! The static reduction of one command runs alike in the game with adaptive corruption. -/
namespace Threshold.Moulin
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AK E2E.AX Fields MM Spec Classical
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {E : Env} {pad : Orc.Pad} {Ω : Pt → Big} {w w' : World Lang.Store}
  {x : Shade} {h0 : ∀ d, (x.W0 d).Fit} {z : ZA K} {b : BK} {gs : List (Option SP)} {fs : List (Id × File)} {u : Lim} {v : Nat} {Z : Size}

/-- What bridge gives for the program T. -/
def Over2 (Z : Size) (E : Env) (Ω : Pt → Big) (x : Shade) (h0 : ∀ d, (x.W0 d).Fit) (z : ZA K) (b : BK) (n : Nat) (T : RC (Threshold.Ans × Shadow)) : Prop :=
  ∀ r t' b₁, Gives Ω (playR codec Z.lim (setup x.W0 h0) E T z.s b) ((r, t'), b₁) → ∃ z' b', z'.s = t' ∧
    Gives Ω (playA Z E (upA T) z b) ((r, z'), b') ∧ Padded b₁ b' ∧ ∀ l, PartySlots { x with s := r.2, acts := l } h0 z' n
theorem over_ret (S : PartySlots x h0 z v) (n a) : Over2 Z E Ω x h0 z b (v + n) (.ret (a, x.s)) := fun _ _ _ g => by
  cases g
  exact ⟨moved z z.s [], b, rfl, rfl, .refl b, S.move (Nat.le_add_right ..) fun _ _ => by simp⟩
/-- One command at most, then queries; keys of honest parties stay. -/
theorem over_give (S : PartySlots x h0 z v) {l n} (h : l = [] ∨ ∃ q, l = [q] ∧ Passes Z E (setup x.W0 h0) z q [] ∧ Br.isFirst q ≤ n) {α : Type}
    {T : RAns K → RC α} (hT : ∀ a, Asks Query (T a)) {f : RAns K → α → Threshold.Ans × Shadow}
    (hf : ∀ a y p, Honest x.W0 p → (f a y).2.w.ek p = x.s.w.ek p) :
    Over2 Z E Ω x h0 z b (v + n) ((give l).bind fun a => (T a).map (f a)) := fun r t' b₁ g => by
  obtain ⟨a, t₁, b₂, g1, g2⟩ := play_bind g
  obtain ⟨k1, k2⟩ := give_one h g1
  obtain ⟨rfl, ⟨y, rfl⟩, b', k3, k4⟩ := tail_map (z := moved z t₁ []) (hT a) g2
  exact ⟨_, b', rfl, upA_then k1 k3, k4, S.move k2 fun p hp => by simp [hf a y p hp]⟩
theorem over_ask (S : PartySlots x h0 z v) {q n} (h : Passes Z E (setup x.W0 h0) z q []) (hq : Br.isFirst q = 0) {k : RAns K → RC (Threshold.Ans × Shadow)}
    (hk : ∀ a t b, PartySlots x h0 (moved z t []) v → t.rids.length ≤ z.s.rids.length → Over2 Z E Ω x h0 (moved z t []) b n (k a)) :
    Over2 Z E Ω x h0 z b n (.ask q k) := fun r t' b₁ g => by
  obtain ⟨a, t₁, b₂, g1, g2⟩ := play_ask g
  have l : t₁.rids.length ≤ z.s.rids.length + 0 := hq ▸ Ty.all_gives (Br.ctrl_rids _ _ _ _) g1
  obtain ⟨z', b', o1, o2, o3⟩ := hk a t₁ b₂ (S.move (s' := x.s) l (fun _ _ => by simp) x.acts) l r t' b₁ g2
  exact ⟨z', b', o1, h.ask g1 o2, o3⟩
theorem cmds_single (U : Setup) (f : Face) (p : Party) (h : Nat) (e : Entry) (inp msg : Bytes) : cmds U f p h e inp msg = [] ∨
    ∃ q, cmds U f p h e inp msg = [q] ∧ (match q with | .ro _ | .ek _ | .setEk .. | .task .. => False | _ => True) ∧
      (∀ p n y, q ≠ .hear p n y) ∧ (∀ s : RWorld K, partySlot s q = s.procs[h]?.map (·.p)) ∧ Br.isFirst q ≤ if e = .first then 1 else 0 := by
  unfold cmds stepCmds
  dsimp only
  repeat' split
  all_goals first | exact .inl rfl | exact .inr ⟨_, rfl, trivial, nofun, fun _ => rfl, by first | exact Nat.zero_le _ | exact Nat.le_refl _ | contradiction⟩
theorem task_nums {e : Entry} {me d d' : Nat} {c c' : Com} {file inp n k} (h : taskOf e me d d' c c' file inp n = some k) :
    (k.1.desc = d ∨ k.1.desc = d') ∧ (k.1.newDesc = d ∨ k.1.newDesc = d') := by
  cases e <;> simp only [taskOf, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, reduceCtorEq] at h
  · obtain ⟨-, h⟩ := h; cases h; simp
  all_goals (obtain ⟨_, -, -, h⟩ := h; cases h; simp)

section
variable (h : RelA code Rep E pad Ω w x h0 z b gs fs u v)
include h
theorem RelA.owner {n : Nat} {P j} (hP : x.s.w.procs[n]? = some P) (hj : x.s.ix.getD n none = some j) (hc : ∀ p ∈ w.procs[n]?.map (·.who), Honest x.W p) :
    ∃ p, z.s.procs[j.1]?.map (·.p) = some p ∧ ¬ Cor z.U p := by
  rw [h.rel.shadow.2.2.2, List.getElem?_map] at hP
  obtain ⟨Q, hQ, -⟩ := Option.map_eq_some_iff.1 hP
  have k := (h.rel.procs n Q hQ).2
  split at k
  · rw [k.1] at hj; cases hj
  · obtain ⟨y, k1, k2⟩ := k
    cases k1.symm.trans hj
    obtain ⟨rp, r1, r2⟩ := k2.box
    refine ⟨rp.p, by rw [r1]; rfl, ?_⟩
    rw [r2.same.1, (st_after_keeps _ _ k2.started.inv).1, k2.started.who.1]
    exact h.partySlots.free h.kept.fit (hc _ (by rw [hQ]; rfl))
theorem RelA.task {p : Id} {e other a c} {inp : Octets} {coins ek y n k} (hp : Honest x.W p) (h1 : x.s.w.ek p = some ek)
    (h2 : x.s.w.input x.W0 p e other inp.nat = some y) (acc : accepted room x.W0 (setup x.W0 h0) x.s.w p e other a c inp.nat coins y.1 n = some k)
    (t : RWorld K) (l1 : t.rids.length ≤ Z.u) (l2 : t.rids.length ≤ Z.n) (per seed) :
    Passes Z E (setup x.W0 h0) (moved z t []) (.task (party p) k.1 k.2 per seed) [] := by
  have hon := h.kept.sub p hp
  rw [st_input_blank h.rel.shadow.1 h.rel.shadow.2.2.1] at h2
  obtain ⟨y', h3, rfl⟩ := Option.map_eq_some_iff.1 h2
  obtain ⟨file, f0, f1, f2, f3, f4, f5⟩ := st_input_given (.replicate 1568 0) h0 hon h.rel.files.1 h3
  have ht : taskOf e p.2 p.1 other (x.W0 p.1) (x.W0 other) file inp.nat n = some k := by
    have := (Option.filter_eq_some_iff.1 acc).1
    cases file with
    | none => rwa [if_neg fun a => nomatch f2.2 a] at this
    | some f =>
      obtain ⟨r, a⟩ := (f1 f rfl).2
      rwa [if_pos (f2.1 rfl), show (y'.1, List.replicate y'.2.length 0).1 = _ from a,
        st_task_read (h.rel.files.2 _ (List.mem_filter.1 (List.mem_of_find?_eq_some (f1 f rfl).1)).1).2] at this
  obtain ⟨-, -, -, a4, -, a6⟩ := st_admit h.rel hon (st_isBytes_nat _) ht (fun v a => (f1 v a).1) f2 f3 f4 f5
  have cm : ∀ d, d = p.1.val ∨ d = other.val → (z.U.less z.gone).com d = (setup x.W0 h0).com d := fun d a => by
    rcases a with rfl | rfl <;> exact h.partySlots.com0 _
  have c1 := cm _ (task_nums ht).1; have c2 := cm _ (task_nums ht).2
  have ky : AX.Keyed (z.U.less z.gone) z.met (party p) k.1 := by
    refine ⟨(h.partySlots.met p hon).2 (by rw [h1]; nofun), fun j hj hb => ?_⟩
    rw [Br.par_congr c1 c2] at hj hb
    simp only [a4] at hj
    obtain ⟨q, -, q2, q3, q4⟩ := a6 j hj
    rw [q2]
    exact (h.partySlots.met q (Classical.not_not.1 fun n => by rw [q3.2 n] at hb; cases hb)).2 (by rw [h.rel.shadow.1, q4 []]; nofun)
  have e1 : rctrl (z.U.less z.gone) Z.cap E Z.n false t (.task (party p) k.1 k.2 per seed) =
      rctrl (setup x.W0 h0) Z.lim.cap E Z.n false t (.task (party p) k.1 k.2 per seed) :=
    (Br.task_congr _ _ _ _ _ _ c1 c2 (cm _ (.inl rfl))).trans (Br.ctrl_cap _ _ _ _ l1 l2)
  unfold Passes
  rw [show (moved z t []).s = t from rfl, ← e1]
  exact (if_neg fun ⟨y, a, c⟩ => by cases a; exact h.partySlots.free h.kept.fit hp c).trans (if_pos ky)
theorem RelA.start {p : Id} (hp : Honest x.W p) (v0 : v + 0 ≤ Z.u) (r0 : z.s.rids.length + 0 ≤ Z.n) {e other a c inp coins} :
    Over2 Z E Ω x h0 z b (v + 0) (red code room x.W0 (setup x.W0 h0) E pad x.s (.start p e other a c inp coins)) := by
  have S := h.partySlots
  have qs := fun {α : Type} (T : Orc α) => Blk.asks_onto _ (query_askR (E := E) (pad := pad)) T
  simp only [red]; split
  · next ek y h1 h2 =>
    rw [if_pos (h.kept.sub p hp), askH, Prog.bind]
    refine over_ask S (pass_hash _) rfl fun a' t b S' l => ?_
    cases a' <;> try exact fun _ _ _ g => g.elim
    next n =>
    have tk := fun k acc => h.task (Z := Z) (room := room) (a := a) (c := c) (coins := coins.nat) (n := num (bytesOf n)) (k := k) hp h1 h2 acc
    have := S.rids
    simp only [Prog.bind]
    generalize accepted _ _ _ _ _ _ _ _ _ _ _ _ _ = o at tk
    cases o with
    | none => exact over_give S' (.inl rfl) (fun _ => qs _) fun _ _ _ _ => rfl
    | some k =>
      simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      split
      · exact over_give S' (.inr ⟨_, rfl, tk k rfl t (by omega) (by omega) _ _, Nat.le_refl _⟩) (fun _ => qs _) fun _ _ _ _ => rfl
      · rw [List.cons_append, List.nil_append, give, Prog.bind]
        · refine over_ask S' (pass_ok (S'.free h.kept.fit hp) _) rfl fun _ t' b S'' l' => ?_
          have l' : t'.rids.length ≤ t.rids.length := l'
          exact over_give S'' (.inr ⟨_, rfl, tk k rfl t' (by omega) (by omega) _ _, Nat.le_refl _⟩) (fun _ => qs _) fun _ _ _ _ => rfl
        · nofun
  · exact over_ret S _ _
theorem RelA.over (c : Cmd XQ) (hc : ∀ p ∈ w.actor c, Honest x.W p) (hv : v + c.isFirst ≤ Z.u) (hu : (u.add c).le Z.lim) :
    Over2 Z E Ω x h0 z b (v + c.isFirst) (red code room x.W0 (setup x.W0 h0) E pad x.s c) := by
  have S := h.partySlots
  have r1 : z.s.rids.length + c.isCall ≤ Z.n := Nat.le_trans (Nat.add_le_add_right h.rel.counts.2.1 _) hu.1
  have r0 : z.s.rids.length + 0 ≤ Z.n := by omega
  have v0 : v + 0 ≤ Z.u := by omega
  have qs := fun {α : Type} (T : Orc α) => Blk.asks_onto _ (query_askR (E := E) (pad := pad)) T
  cases c with
  | xof p => exact over_give (l := []) S (.inl rfl) (fun _ => query_askR p) (f := fun _ y => (.y y, x.s)) fun _ _ _ _ => rfl
  | make p =>
    simp only [red]; split
    · next c =>
      intro r t' b₁ g
      have ps : Passes Z E (setup x.W0 h0) z (.ek (party p)) [party p] := pass_ek (S.free h.kept.fit (h.kept.back p c.1 (h.rel.shadow.1 ▸ c.2)))
      obtain ⟨a, t₁, b₂, g1, g2⟩ := play_ask g
      cases a <;> try exact g2.elim
      obtain ⟨rfl, ⟨y, rfl⟩, b', k3, k4⟩ := tail_map (z := moved z t₁ [party p]) (qs _) g2
      refine ⟨_, b', rfl, ps.ask g1 k3, k4, S.move (Ty.all_gives (Br.ctrl_rids _ _ _ _) g1) fun q hq => ?_⟩
      dsimp only
      by_cases e : q = p
      · subst e; rw [st_upd_eq]; simp
      · rw [st_upd_ne _ _ e]
        exact or_iff_right fun m => e (st_party_inj h0 hq.1 c.1.1 (List.mem_singleton.1 m))
    · exact over_ret S _ _
  | claim p ek =>
    simp only [red]; split
    · next c =>
      refine over_give S ?_ (T := fun _ => .ret ()) (fun _ => trivial) (f := fun _ _ => (_, _)) fun _ _ q hq => st_upd_ne _ _ fun e => c.1 (e ▸ hq)
      split
      · next l =>
        refine .inr ⟨_, rfl, pass_set ?_ _, Nat.le_refl _⟩
        exact (S.cor0 p.1 (party p).2).trans (decide_eq_true (by rw [st_party_val h0 l]; exact Classical.not_not.1 fun n => c.1 ⟨l, n⟩))
      · exact .inl rfl
    · exact over_ret S _ _
  | start p e other a c inp coins => exact h.start (hc p rfl) v0 r0
  | call n e inp msg =>
    simp only [red]; split
    · next P hP =>
      split
      · refine over_give S ?_ (fun _ => qs _) fun _ _ _ _ => rfl
        cases hj : x.s.ix.getD n none with
        | none => exact .inl rfl
        | some j =>
          obtain ⟨p, p1, p2⟩ := h.owner hP hj hc
          simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
          refine (cmds_single ..).imp id fun ⟨q, q1, q2, q3, q4, q5⟩ => ?_
          have q6 : Br.isFirst q ≤ Cmd.isFirst (Cmd.call (Q := XQ) n e inp msg) := by cases e <;> exact q5
          have q7 : Br.isFirst q ≤ 1 := by split at q5 <;> omega
          exact ⟨q, q1, pass_of q2 (fun y a => Option.some.inj (a.symm.trans ((q4 _).trans p1))) p2
            (S.ctrl (fun _ _ _ _ _ e => by subst e; exact q2) q3 (by omega) (Nat.le_trans (Nat.add_le_add_left q7 _) r1)), q6⟩
      · exact over_ret S _ _
    · exact over_ret S _ _
  | copy n kg =>
    simp only [red]; split
    · next P hP =>
      split
      · refine over_give S ?_ (T := fun _ => .ret ()) (fun _ => trivial) (f := fun _ _ => (_, _)) fun _ _ _ _ => rfl
        cases hj : x.s.ix.getD n none with
        | none => exact .inl rfl
        | some j =>
          obtain ⟨p, p1, p2⟩ := h.owner hP hj hc
          exact .inr ⟨_, rfl, pass_of trivial (fun y a => Option.some.inj (a.symm.trans p1)) p2 (S.ctrl (q := .copy j.1) nofun nofun v0 r0), Nat.le_refl _⟩
      · exact over_ret S _ _
    · exact over_ret S _ _
  | hear p inp =>
    have hp := hc p rfl
    simp only [red]; split
    · refine over_give S ?_ (fun _ => qs _) fun _ _ _ _ => rfl
      cases hearRead (x.W0 p.1) p.2 inp.nat with
      | none => exact .inl rfl
      | some y =>
        have fr := S.free h.kept.fit hp
        refine .inr ⟨_, rfl, pass_of trivial (fun _ a => (Option.some.inj a).symm) fr ?_, Nat.le_refl _⟩
        obtain ⟨c, k, e⟩ := S.typ
        rw [e] at fr ⊢
        refine Br.hear_congr _ _ _ _ _ ((Bool.eq_false_iff.2 fr).trans ?_)
        have hon := h.kept.sub p hp
        rw [show (party p).1 = p.1.val from rfl, st_com_at]
        exact (decide_eq_false (by rw [st_party_val h0 hon.1]; exact hon.2)).symm
    · exact over_ret S _ _
end
theorem bridge (h : RelA code Rep E pad Ω w x h0 z b gs fs u v) (c : Cmd XQ) (hc : ∀ p ∈ w.actor c, Honest x.W p) (hv : v + c.isFirst ≤ Z.u)
    (hu : (u.add c).le Z.lim)
    {a s' t' b₁} (g : Gives Ω (playR codec Z.lim (setup x.W0 h0) E (red code room x.W0 (setup x.W0 h0) E pad x.s c) z.s b) (((a, s'), t'), b₁))
    (g1 : Good Ω b₁) : ∃ z' b', z'.s = t' ∧ Gives Ω (playA Z E (upA (red code room x.W0 (setup x.W0 h0) E pad x.s c)) z b) (((a, s'), z'), b') ∧
      Grows b₁ b' ∧ Good Ω b' ∧ ∀ l, PartySlots { x with s := s', acts := l } h0 z' (v + c.isFirst) :=
  let ⟨z', b', o1, o2, o3, o4⟩ := h.over c hc hv hu _ _ _ g
  ⟨z', b', o1, o2, (o3.grows (Ω := Ω)).1, o3.grows.2 g1, o4⟩
end Threshold.Moulin
