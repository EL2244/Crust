import Coordinator.LFormC
import Model.PB.TrLin
/-! Answers of an honest process have the right form. -/
namespace Threshold.Moulin.Out.L
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Lang Classical
variable {o : Ops} {c : Lot} {B B' : Ledger} {P : SP} {x y : Bytes} {f : File}

/-- binds: the end of message 2. -/
theorem binds_true (h : Follows o c B P) (e : B.round = 1) (bx : IsBytes y) (n : note o c B y = some B') :
    let r := call o c.U P .first y []; let a := outOf r.1
    1 < a.length → a.drop (a.length - boundOf c P.i) = bindsOf o c B' P.i r.2.1.seeds r.2.1.rk := by
  intro r a l
  have g := (follows_call (y := y) h (by rw [e]; exact (if_pos rfl).mpr rfl) bx).2.2
  rw [e] at g
  obtain ⟨_, n', g⟩ := g (.inl l)
  cases n.symm.trans n'
  obtain ⟨i1, -, i2⟩ := g.ids (by rw [(note_frame n).1]; omega)
  rcases first_shape (y := y) h e with z | ⟨rid, a1, a2, a3, -, -, a6, a7, z⟩
  · exact absurd l (fb_short (.inl z))
  cases a1.symm.trans i1
  unfold a bindsOf
  rw [show c.nonce B' P.i = P.nonce from a2 ▸ i2.trans a3, show r.1 = _ from z, outOf, List.length_append, hashes_len, a6, a7, boundOf,
    Nat.add_comm (c.seedNo P.i), Nat.add_sub_cancel, List.drop_left]
theorem sealed_formed (p : c.R.pk) (r3 : 3 ≤ B.round ∧ B.round ≤ 20) (hS : 18 < B.round → P.i ∈ c.R.S) {t : Hon.Text} (ft : (c.form B.round P.i).Fits t)
    {tags binds : Bytes} (hk : ∀ z ∈ t.keys, ∃ u, u < 40 ∧ (o.ro (.key z (.seedHash (c.nonce B P.i) P.i u))).take 192 = cut binds (192 * u) 192)
    (calm : CalmT o P (B.ths B.round) false (peers c.U c.hd P.i B.round) tags) :
    ¬ Unformed o c B P.i false (outOf (sealed o P (B.ths B.round) false (peers c.U c.hd P.i B.round)
      (if B.round = 18 ∧ P.i ∉ c.R.S then peers c.U c.hd P.i B.round else []) (t.m, t.tags) t.keys)) tags binds := by
  intro ⟨_, _, u⟩
  generalize peers c.U c.hd P.i B.round = G at u calm
  obtain ⟨p1, p2, -⟩ := sealed_parts (o := o) (P := P) (B.ths B.round) false G (if B.round = 18 ∧ P.i ∉ c.R.S then G else []) (t.m, t.tags) t.keys
  obtain ⟨s1, s2, s3⟩ := text_size p ft
  obtain ⟨h1, h2⟩ := plain_head (t.m, t.tags) t.keys
  have lp : (plain (t.m, t.tags) t.keys).length = 64 + c.size B.round P.i := by
    rw [← s2, plain, List.append_assoc, List.length_append, List.length_replicate]; rfl
  rw [show 64 * G.length + 64 * (if B.round = 18 ∧ P.i ∉ c.R.S then G else []).length = (if B.round = 18 ∧ P.i ∉ c.R.S then 128 else 64) * G.length by
    split
    · omega
    · rfl] at p1 p2
  rw [if_neg nofun, if_neg (by omega), if_neg (by omega), if_neg (fun z => z.elim (by omega) fun z => z.2 (hS z.1)), if_neg (by omega), p2] at u
  obtain ⟨-, u⟩ := u.resolve_left (not_not_intro (by omega))
  by_cases s : tagSum G.length tags = sumKey o P (B.ths B.round) false G
  · rw [s, strip_strip, if_neg (not_not_intro h1), ← List.drop_drop, h2, List.drop_left' s1] at u
    obtain ⟨-, n, hn, u⟩ := u.resolve_left (not_not_intro (List.append_nil (encM _) ▸ s3 []))
    rw [← ft.1] at hn
    obtain ⟨v, hv, e⟩ := hk _ (List.getElem_mem hn)
    refine u v hv ?_
    rw [← e, plain, List.append_assoc, fa_cut_add _ _ List.length_replicate, fa_cut _ (List.getElem?_eq_getElem hn) fun a m => (ft.2.1 a m).1]
  · rw [if_pos fun z => s (calm.1.opens h1 z)] at u
    rw [if_pos u.1] at u
    exact s (calm.meets u.2)
theorem form_true (h : Follows o c B P) (k : Keeps o c P f) (n : Noted c (B.round - 1) y x) (bx : IsBytes x) (e : note o c B x = some B')
    {tags binds : Bytes} (hb : 2 ≤ B.round → binds = bindsOf o c B P.i P.seeds P.rk)
    (calm : CalmT o P (B'.ths B'.round) false (peers c.U c.hd P.i B'.round) tags) :
    ¬ Unformed o c B' P.i false (outOf (call o c.U P (entryAt (B.round - 1)) y []).1) tags binds := by
  obtain ⟨q, ok, kb, p, k10, -, kp, me, -, -, lg⟩ := h.par
  obtain ⟨n1, -, -, n2⟩ := note_frame e
  have g := (follows_call h n bx).2.2
  have r1 := h.round.2.1
  by_cases r2 : 2 ≤ B.round
  · rw [entryAt, if_neg (by omega)] at g ⊢
    rcases step_text (y := y) h k r2 with z | ⟨j, m, z⟩ | ⟨a1, a2, t, ft, sub, z⟩
    · exact fun u => u.2.1 (congrArg outOf z)
    · intro ⟨_, _, u⟩
      rw [z, if_neg nofun, if_pos (by rfl), n1] at u
      exact u ⟨j, m, rfl⟩
    obtain ⟨_, n', g⟩ := g (.inl (by
      rw [z, (sealed_parts ..).1, plain, List.length_append, List.length_append, List.length_replicate]; omega))
    cases e.symm.trans n'
    rw [z, (g.ids (by omega)).2.1, ← n1]
    refine sealed_formed p (by omega) (n1 ▸ a2) (n1 ▸ ft) (fun w hw => ?_) calm
    obtain ⟨u, hu⟩ := List.getElem?_of_mem (sub w hw)
    have l := seeds_len h r2
    have lt := (List.getElem?_eq_some_iff.1 hu).1
    refine ⟨u, by rw [Lot.seedNo] at l; split at l <;> omega, ?_⟩
    rw [hb r2, binds_cut _ _ hu, Lot.nonce, Lot.nonce, (n2 (by omega)).2]
  · have r : B.round = 1 := by omega
    rw [entryAt, if_pos (by omega)]
    rcases first_shape (y := y) h r with z | ⟨rid, -, -, -, -, -, a6, a7, z⟩
    · exact fun u => u.2.1 (congrArg outOf z)
    intro ⟨_, _, u⟩
    rw [z, n1, r, peers_eq h, if_neg (show ¬ 18 < 1 + 1 by decide), lg] at u
    generalize hm : c.R.send _ _ _ _ = m at u
    generalize hx : List.map _ (List.zipIdx _) ++ _ = ex at u
    obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hm ▸ Hon.send_fits ok _ P.share me (tr := []) (r := 0) rfl (by rw [Hon.inner, if_neg (by rw [kb]; decide)]; omega)
    have ft : (c.form 2 P.i).Fits ⟨[], { m with seeds := [] }, []⟩ :=
      ⟨(if_neg fun z => nomatch z.2.1).symm, nofun, m1, m2, m3, m4, m5, rfl, m6, (fc_to p me 0).symm, nofun⟩
    obtain ⟨-, s2, s3⟩ := text_size p ft
    have w := ok.S_len
    have w' := ok.f_pos
    have w'' : c.R.places.length = _ := List.length_append
    have l : (outOf (.msg m [] ex)).length = c.size 2 P.i + 192 * (c.seedNo P.i + (c.R.places.length - 1)) :=
      List.length_append.trans (by rw [← hx, hashes_len, a6, a7, ← s2]; rfl)
    rw [if_neg nofun, if_neg (by omega), if_neg (by decide), if_neg (by omega), if_pos rfl] at u
    exact u.elim (· l) (· (s3 _))
theorem form_false {i : Place} {a a' tags binds : Bytes} (hi : i ∈ c.R.places) (h : ¬ Unformed o c B i false a tags binds) (l : 1 < a.length)
    (d : 1 < a'.length ∧ a'.length ≠ a.length ∨ ∃ j, a' = [j] ∧ ∀ u ∈ c.R.places, u ≠ i → j ≠ u.val) : Unformed o c B i false a' tags binds := by
  rcases d with ⟨l', d⟩ | ⟨j, rfl, d⟩
  · replace h := fun u => h ⟨hi, List.ne_nil_of_length_pos (by omega), u⟩
    refine ⟨hi, List.ne_nil_of_length_pos (by omega), ?_⟩
    rw [if_neg nofun, if_neg (by omega)] at h ⊢
    split
    · next z => rw [if_pos z] at h; exact fun z => h (by omega)
    next z =>
    rw [if_neg z] at h
    split
    · trivial
    next z =>
    rw [if_neg z] at h
    split
    · next z => rw [if_pos z] at h; exact .inl fun z => h (.inl (by omega))
    · next z => rw [if_neg z] at h; exact .inl fun z => h (.inl (by omega))
  · refine ⟨hi, nofun, ?_⟩
    rw [if_neg nofun, if_pos (by rfl)]
    exact fun ⟨u, m, e⟩ => d u (m.2.2.elim (·.2) fun z => List.mem_append_left _ z.2) m.2.1 (List.cons.inj e).1
theorem hand_true (h : Follows o c B P) : (call o c.U P .handed y []).2.2 = none ∧ ¬ Unformed o c B P.i true (outOf (call o c.U P .handed y []).1) [] [] := by
  have e : peers c.U P.hd P.i P.round = peers c.U c.hd P.i B.round := by
    rw [h.task.1, peers_eq h, peers_eq h, h.round.1]
    simp only [show 18 < min B.round 20 ↔ 18 < B.round by omega]
  have kp := h.par.2.2.2.2.2.2.1
  unfold call Spec.handed
  rw [if_neg (by rw [h.live.1]; nofun)]
  dsimp only
  rw [e]
  generalize hz : List.find? _ _ = z
  by_cases a : y.length = 64 * (peers c.U c.hd P.i B.round).length
  case neg => rw [if_neg a]; exact ⟨rfl, fun u => u.2.1 rfl⟩
  rw [if_pos a]
  split
  · exact ⟨rfl, fun u => u.2.1 rfl⟩
  cases z with
  | none => exact ⟨rfl, fun u => u.2.1 rfl⟩
  | some j => exact ⟨rfl, fun u => (if_pos rfl).mp u.2.2 ⟨j, List.mem_of_find?_eq_some hz, congrArg outOf (if_pos kp)⟩⟩
theorem lf_val {F : Type} [Lean.Grind.Field F] {pt : Place → F} {S : List Place} {d n : Nat} {i : Place} {e e' : Place → List F} (hS : Distinct pt S)
    (hl : d + 1 ≤ (S.filter (· ≠ i)).length) (a : FitAll pt d S e 0 n) (b : FitAll pt d S e' 0 n) (h : ∀ j, j ≠ i → e j = e' j) :
    tab n (valAt pt S e) = tab n (valAt pt S e') := List.map_congr_left fun t ht => by
  obtain ⟨g, g1, g2⟩ := a t (Nat.zero_le _) (List.mem_range.1 ht)
  obtain ⟨g', g3, g4⟩ := b t (Nat.zero_le _) (List.mem_range.1 ht)
  refine interp_congr (fun j hj => (g2 j hj).trans (.trans ?_ (g4 j hj).symm)) 0
  refine g1.eq_of_pts g3 (hS.filter _) hl (fun u m => ?_) _
  obtain ⟨m, ne⟩ := List.mem_filter.1 m
  exact (g2 u m).symm.trans ((congrArg (·.getD t 0) (h u (of_decide_eq_true ne))).trans (g4 u m))
theorem load_true (h : Follows o c B P) (n : Noted c (B.round - 1) y x) (bx : IsBytes x) (e : note o c B x = some B') {sum sym : Bytes}
    (calm : CalmS o P (B'.ths 20) false (peers c.U c.hd P.i 20) sum) :
    ¬ Unloaded o c B' P.i y sum (outOf (call o c.U P (entryAt (B.round - 1)) y []).1) sym := by
  intro ⟨r20, mS, _, l, op, g, v, rd, _, _, _, fit, ne⟩
  have ok := h.par.2.1
  have r : B.round = 19 := by have := (note_frame e).1; omega
  obtain ⟨_, n', k⟩ := (follows_call h n bx).2.2 (.inl (by omega))
  cases e.symm.trans n'
  have th := (k.ids (by omega)).2.1
  rw [entryAt, if_neg (by omega)] at l op ne th
  obtain ⟨cs, hc, -⟩ := (h.at (by omega)).resolve_left fun z => by omega
  rcases post_shape (y := y) h hc (by omega) with z | ⟨-, j, -, -, z⟩ | ⟨-, e', g', _, rd', -, -, fit', z⟩
  · exact fb_short (.inl z) (by omega)
  · exact fb_short (.inr ⟨j, z⟩) (by omega)
  cases rd.symm.trans rd'
  have e1 := emit_eq h z ⟨rfl, rfl, rfl, e'.trans r.symm⟩
  have nd : c.R.S.Nodup := ok.S_sorted.imp Fin.ne_of_lt
  have lG : (peers c.U c.hd P.i 20).length = c.R.S.length - 1 := by rw [peers_eq h, if_pos (by decide), fa_ne nd mS]
  have hl : c.R.f + 1 ≤ (c.R.S.filter (· ≠ P.i)).length := by have := ok.S_len; have := ok.f_pos; rw [fa_ne nd mS]; omega
  rw [r, if_neg (by omega), th, r20] at e1
  generalize hw : valV _ _ _ = w at e1
  generalize Spec.tagsFor .. = tg at e1
  have lw : (plain ({ ent := w }, []) []).length = 64 + (lenP c.lens.1 + 3 * c.lens.2) ∧ (plain ({ ent := w }, []) []).drop 64 = body w := by
    have : encM ({ ent := w }, []) = body w := by simp [encM, body, encP, encQ, Vec.nil]
    refine ⟨?_, (plain_head ..).2.trans this⟩
    rw [plain, this, List.length_append, length_body, ← hw, valV, Hon.SF.ltab, Hon.SF.ltab]; rfl
  have p2 := (sealed_parts (o := o) (P := P) (B'.ths 20) false (peers c.U c.hd P.i 20) [] ({ ent := w }, tg) []).2.1
  rw [List.length_nil, Nat.mul_zero, Nat.add_zero, lG, JPf.plain_tags] at p2
  rw [e1, cut, p2, strip_take (sumKey ..) _ _ _ (by rw [List.length_append]; omega), List.take_left' lw.1] at op ne
  rw [calm.opens (plain_head ..).1 op, strip_strip, lw.2, ← hw, valV, valV] at ne
  rw [lf_val (placePt_distinct (lt_P_q (Nat.le_refl 256)).1 nd (.inl ok.S_old)) hl fit'.1 fit.1 fun j m => by simp only [if_neg m],
    lf_val (placePt_distinct (lt_P_q (Nat.le_refl 256)).2 nd (.inl ok.S_old)) hl fit'.2 fit.2 fun j m => by simp only [if_neg m]] at ne
  exact ne rfl
end Threshold.Moulin.Out.L
