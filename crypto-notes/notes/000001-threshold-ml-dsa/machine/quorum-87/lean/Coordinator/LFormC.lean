import Coordinator.LFormB
/-! Lengths of texts, and the text of each message. -/
namespace Threshold.Moulin.Out.L
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Lang Classical
open MM.Share (groups)
variable {o : Ops} {c : Lot} {B B' : Ledger} {P : SP} {x y : Bytes} {f : File}

theorem seeds_len (h : Follows o c B P) (r2 : 2 ≤ B.round) : P.seeds.length = c.seedNo P.i := by
  obtain ⟨q, -, -, -, -, -, kp, -, -, np, -⟩ := h.par
  rw [h.inv.seeds (by rw [(h.ids r2).1]; rfl), q, np, Lot.seedNo]
  simp only [kp, true_and]
theorem fc_all {α β : Type} (l : List α) (l' : List β) (u : α → Big) (v : β → Big) :
    ∀ a ∈ l.map (fun s => (u s).take 192) ++ l'.map fun s => (v s).take 192, a.length = 192 := fun a m => by
  rcases List.mem_append.1 m with m | m <;> (obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact fa_len ..)
theorem hashes_len {α β : Type} (l : List α) (l' : List β) (u : α × Nat → Big) (v : β → Big) :
    (l.zipIdx.map (fun s => (u s).take 192) ++ l'.map fun s => (v s).take 192).flatten.length = 192 * (l.length + l'.length) := by
  rw [fa_flat (fc_all _ _ _ _), List.length_append, List.length_map, List.length_map, List.length_zipIdx]
theorem binds_len (i : Place) (s : List Bytes) (r : List (Place × Bytes)) : (bindsOf o c B i s r).length = 192 * (s.length + r.length) := hashes_len ..
theorem binds_cut (i : Place) {s : List Bytes} (r : List (Place × Bytes)) {u : Nat} {z : Bytes} (h : s[u]? = some z) :
    cut (bindsOf o c B i s r) (192 * u) 192 = (o.ro (.key z (.seedHash (c.nonce B i) i u))).take 192 := by
  rw [← List.append_nil (bindsOf ..)]
  refine fa_cut [] ?_ (fc_all _ _ _ _)
  rw [List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.1 h).1), List.getElem?_map, List.getElem?_zipIdx, h]
  simp only [Option.map_some, Nat.zero_add]
theorem peers_eq (h : Follows o c B P) (i : Place) (n : Nat) : peers c.U c.hd i n = (if 18 < n then c.R.S else c.R.places).filter (· ≠ i) := by
  have k : (c.U.par c.hd).k = 10 := h.par.2.2.2.2.1
  unfold RO.peers RO.listed
  rw [if_neg (fun z => by rw [h.task.2.2.1] at z; cases z.1), k]
  simp only [h.task.2.2.1, true_and]
  rfl
theorem emit_eq (h : Follows o c B P) {Q : SP} {m : Inner} {keys : List Bytes} {r : Res} (z : r = emit o c.U Q m keys)
    (e : Q.hd = P.hd ∧ Q.i = P.i ∧ Q.pk = P.pk ∧ Q.round = B.round) : r.1 = sealed o P r.2.1.th false (peers c.U c.hd P.i (B.round + 1))
      (if B.round + 1 = 18 ∧ P.i ∉ c.R.S then peers c.U c.hd P.i (B.round + 1) else []) m keys := by
  obtain ⟨q, -, -, -, k10, -, kp, -⟩ := h.par
  have l : Spec.Leaves c.U Q ↔ B.round + 1 = 18 ∧ P.i ∉ c.R.S := by
    rw [Spec.Leaves, e.1, e.2.1, e.2.2.2, q, k10, kp]
    exact ⟨fun z => z.elim (nomatch ·.1) fun z => ⟨by omega, z.2.2⟩, fun z => .inr ⟨rfl, by omega, z.2⟩⟩
  subst z
  unfold Spec.emit sealed Spec.tagHashes sumKey
  simp only [l, e.1, e.2.1, e.2.2.1, e.2.2.2, h.task.1]
theorem fc_mk (Q : SP) (th : Y) (l : List Place) (nm : Tn) (v : Place → E2E.Vec) : let t := mkTags o Q th (l.map fun j => (nm, j, v j))
    t.map (·.1) = l ∧ ∀ z ∈ t, Octs 32 z.2 :=
  ⟨by simp only [Spec.mkTags, List.map_map, Function.comp_def, List.map_id'], fun z m => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact Hon.octs_take _ _⟩
theorem tags_fit (h : Follows o c B P) (th : Y) (m : Msg) (n : Nat) : (JPf.tagsOut o c.U P th n m).map (·.1) = (Hon.runForm c.R n P.i).to ∧
    ∀ z ∈ JPf.tagsOut o c.U P th n m, Octs 32 z.2 := by
  unfold JPf.tagsOut Hon.runForm
  rw [h.par.1]
  dsimp only
  generalize c.R.lst n = L
  rcases L with _ | ⟨_ | nm, snd, rcv, len⟩
  · exact ⟨rfl, nofun⟩
  · exact ⟨rfl, nofun⟩
  · dsimp only
    split
    · exact fc_mk P th _ nm fun _ => m.ent
    · exact ⟨rfl, nofun⟩
theorem fc_tags {l : List (Place × Bytes)} (h : ∀ z ∈ l, Octs 32 z.2) : (l.flatMap fun z => z.2.map (· % 256)).length = 32 * (l.map (·.1)).length := by
  rw [List.flatMap_def, fa_flat (n := 32), List.length_map, List.length_map]
  intro a m
  obtain ⟨z, k, rfl⟩ := List.mem_map.1 m
  rw [List.length_map]; exact (h z k).1
theorem fc_lst (p : c.R.pk) {n : Nat} {nm snd rcv len} (e : c.R.lst n = some ⟨some nm, snd, rcv, len⟩) :
    n + 2 ∈ [3, 11, 17, 18] ∧ snd = c.R.places ∧ rcv = c.R.S := by
  rw [Par.lst, if_pos p, Par.lstP] at e
  repeat' split at e
  all_goals cases e
  all_goals subst_vars; exact ⟨by decide, rfl, rfl⟩
theorem fc_to (p : c.R.pk) {i : Place} (me : i ∈ c.R.places) (n : Nat) :
    (Hon.runForm c.R n i).to = if n + 2 ∈ [3, 11, 17, 18] then c.R.S.filter (· ≠ i) else [] := by
  unfold Hon.runForm
  dsimp only
  split
  · next e => obtain ⟨a, rfl, rfl⟩ := fc_lst p e; rw [if_pos me, if_pos a]
  · next z =>
    refine (if_neg fun a => ?_).symm
    rw [Par.lst, if_pos p] at z
    rcases (by simpa using a : n = 1 ∨ n = 9 ∨ n = 15 ∨ n = 16) with rfl | rfl | rfl | rfl <;> exact z _ _ _ _ rfl
theorem tags_len (h : Follows o c B P) (th : Y) (m : Msg) {n : Nat} (hn : n ≤ 15) : ((JPf.tagsOut o c.U P th n m).flatMap fun z => z.2.map (· % 256)).length =
    if n + 2 ∈ [3, 11, 17] then 32 * (c.R.S.filter (· ≠ P.i)).length else 0 := by
  rw [fc_tags (tags_fit h th m n).2, (tags_fit h th m n).1, fc_to h.par.2.2.2.1 h.par.2.2.2.2.2.2.2.1]
  by_cases a : n + 2 ∈ [3, 11, 17]
  · rw [if_pos a, if_pos (by simp at a ⊢; omega)]
  · rw [if_neg a, if_neg (by simp at a ⊢; omega)]; rfl
/-- A text of the form has the size and values in range. -/
theorem text_size (p : c.R.pk) {n : Nat} {i : Place} {t : Hon.Text} (h : (c.form n i).Fits t) :
    t.keys.flatten.length = 64 * (c.form n i).keys ∧ t.enc.length = c.size n i ∧ ∀ r, Vals (c.parts n i) (encM (t.m, t.tags) ++ r) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, -, -, a8, a9⟩ := h
  have z : ∀ j, (c.form n i).plain j = (0, 0) ∧ (c.form n i).kept j = (0, 0) := fun j => by
    unfold Lot.form Hon.postForm
    repeat' split
    · exact ⟨Hon.SF.piece_zero (.inr p) .., Hon.SF.piece_zero (.inr p) ..⟩
    all_goals exact ⟨rfl, rfl⟩
  have e : encM (t.m, t.tags) = [t.m.sum, t.m.ent, t.m.tell, t.m.give].flatMap body ++ t.tags.flatMap fun z => z.2.map (· % 256) := by
    have w : ids.flatMap (fun j => body (t.m.plain j) ++ body (t.m.kept j)) = [] := List.flatMap_eq_nil_iff.2 fun j _ => by
      have := a7 j
      rw [(z j).1, (z j).2] at this
      rw [JPf.nil_of_len this.1, JPf.nil_of_len this.2]; rfl
    rw [encM, w]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  have k : t.keys.flatten.length = 64 * (c.form n i).keys := by rw [fa_flat fun a m => (a2 a m).1, a1]
  refine ⟨k, ?_, fun r => ⟨_, ?_, by rw [e, List.append_assoc]; exact List.prefix_append ..⟩⟩
  · rw [Hon.Text.enc, e, List.length_append, List.length_append, k, fc_tags a9, a8]
    simp only [Lot.size, Lot.parts, List.flatMap_cons, List.flatMap_nil, List.length_append, length_body, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2, a6.1, a6.2,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_nil, Nat.add_assoc]
  · simp only [Lot.parts, List.map_cons, List.map_nil, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2, a6.1, a6.2]
theorem fc_draw {R : Par} {cs : List Common} (w : R.WordP 1 (cs.getD 1 .nil).word) : (R.pDraw cs).1.length = R.task.Ka := by
  unfold Par.pDraw
  cases e : (cs.getD 1 .nil).word <;> rw [e] at w
  case draw b aud rows => dsimp only; rw [if_pos w.2]; exact w.2.2.1
  case none => exact absurd (by simp) w
  case tie => exact w.elim
  case salt => cases w
  case wrnd => exact absurd w.1 (by decide)
  case vals => exact absurd w.1 (by decide)
theorem run_text (h : Follows o c B P) (k : Keeps o c P f) (r2 : 2 ≤ B.round) (v : View) (th : Y) {tr : List Reply} {u : Reply} (hl : tr.length < 16)
    (fm : c.R.Form P.i tr.length u) : let m := c.R.send v P.share P.i (tr ++ [u])
    let keys := if m.seeds = [] then [] else (audOf c.R ((tr ++ [u]).map (·.com))).map fun s => P.seeds.getD s []
    (c.form (tr.length + 3) P.i).Fits ⟨keys, { m with seeds := [] }, JPf.tagsOut o c.U P th (tr.length + 1) m⟩ ∧ ∀ z ∈ keys, z ∈ P.seeds := by
  intro m keys
  obtain ⟨q, ok, kb, p, k10, -, kp, me, ka, np, -⟩ := h.par
  have tl : (tr ++ [u]).length = tr.length + 1 := List.length_append
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := Hon.send_fits ok v P.share me tl (by rw [Hon.inner, if_neg (by rw [kb]; decide)]; omega)
  have sd := SR.send_seeds (R := c.R) (i := P.i) (v := v) P.share (tr ++ [u])
  have sub : ∀ z ∈ keys, z ∈ P.seeds := fun z hz => by
    unfold keys at hz
    split at hz
    · cases hz
    · next ne =>
      obtain ⟨-, b, -, -, d⟩ := sd.resolve_left ne
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hz
      have := d s hs
      have l := seeds_len h r2
      rw [Lot.seedNo, if_pos b] at l
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      exact List.getElem_mem _
  rw [Lot.form, if_pos (by omega), show tr.length + 3 - 2 = tr.length + 1 from rfl]
  refine ⟨⟨?_, fun z hz => (k.run _ (h.ids r2).1).2.1 z (List.mem_append_left _ (sub z hz)), m1, m2, m3, m4, m5, rfl, m6, tags_fit h th m _⟩, sub⟩
  show keys.length = ite _ _ _
  unfold keys
  by_cases a : c.R.pk ∧ tr.length + 1 = 2 ∧ P.i ∈ c.R.D
  · have l1 : tr.length = 1 := by omega
    rw [Par.Form, if_pos p, l1] at fm
    have l : (c.R.pDraw ((tr ++ [u]).map (·.com))).1.length = _ := fc_draw (by
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 l1
      exact fm.2.1)
    have e : m.seeds = _ := Hon.seeds_two p v P.share a.2.2 (tl.trans a.2.1)
    have ne : m.seeds ≠ [] := fun z => by rw [z] at e; have := congrArg List.length e; rw [List.length_map, l, ka] at this; cases this
    rw [if_neg ne, if_pos a, List.length_map, audOf, if_pos p, l]
  · rw [if_neg a, if_pos (sd.elim id fun z => (a ⟨p, tl.symm.trans z.2.2.1, z.2.1⟩).elim)]; rfl
theorem post_text (h : Follows o c B P) {Q : SP} (e : Q.hd = P.hd ∧ Q.i = P.i) (th : Y) (nm : Tn) (s : Place → E2E.Vec) {v : E2E.Vec} {n : Nat}
    (hv : n = 19 ∧ v.Len (3840, 65536) ∨ n = 20 ∧ v.Len c.lens) : (c.form n P.i).Fits ⟨[], { ent := v }, tagsFor o c.U Q th nm s⟩ := by
  obtain ⟨-, -, kb, -, -, k32, -⟩ := h.par
  have t := fc_mk (o := o) Q th (c.R.S.filter (· ≠ P.i)) nm s
  have z := Hon.SF.z
  unfold Spec.tagsFor
  rw [(h.group Q e.1).1, e.2]
  rcases hv with ⟨rfl, hv⟩ | ⟨rfl, hv⟩ <;> (
    rw [Lot.form, if_neg (by decide)]
    unfold Hon.post
    rw [kb, k32]
    exact ⟨rfl, nofun, z, hv, z, z, fun _ => ⟨z, z⟩, rfl, rfl, t⟩)
/-- A step gives silence, a complaint of a sender of tags, or a sealed text of the form. -/
theorem step_text (h : Follows o c B P) (k : Keeps o c P f) (r2 : 2 ≤ B.round) : let r := call o c.U P .step y []; let n := B.round + 1
    r.1 = .quiet ∨ (∃ j, c.Tags B.round j P.i ∧ r.1 = .complaint j) ∨ n ≤ 20 ∧ (18 < n → P.i ∈ c.R.S) ∧ ∃ t, (c.form n P.i).Fits t ∧ (∀ z ∈ t.keys, z ∈ P.seeds) ∧
      r.1 = sealed o P r.2.1.th false (peers c.U c.hd P.i n) (if n = 18 ∧ P.i ∉ c.R.S then peers c.U c.hd P.i n else []) (t.m, t.tags) t.keys := by
  intro r n
  obtain ⟨q, ok, kb, p, k10, -, kp, me, -⟩ := h.par
  rcases h.at r2 with ⟨hc, r18, ln, rn, -⟩ | ⟨cs, hc, mS, r19, -⟩
  · rcases run_shape (y := y) h k r2 hc with z | ⟨j, m, z⟩ | ⟨g, t, -, -, -, lt, fm, -, -, z⟩
    · exact .inl z
    · refine .inr (.inl ⟨j, ?_, z⟩)
      unfold JPf.sendersOf at m
      rw [q] at m
      split at m
      · next e =>
        obtain ⟨a, rfl, rfl⟩ := fc_lst p e
        split at m
        · next b => exact ⟨b, of_decide_eq_true (List.mem_filter.1 m).2, .inl ⟨ln ▸ a, (List.mem_filter.1 m).1⟩⟩
        · cases m
      · cases m
    refine .inr (.inr ⟨by omega, fun a => Classical.byContradiction fun b => ?_, ?_⟩)
    · rw [Par.stop, if_neg (by rw [kb]; decide), if_pos ⟨p, b⟩] at lt; omega
    split at z
    · obtain ⟨cs, w, d, z⟩ := z
      unfold Spec.passed at z
      simp only [kp] at z
      refine ⟨⟨[], _, _⟩, ?_, nofun, emit_eq h z ⟨rfl, rfl, rfl, rn⟩⟩
      refine post_text h (by exact ⟨rfl, rfl⟩) _ _ _ (.inl ⟨by omega, ?_⟩)
      rw [(h.group P rfl).2.2]
      exact PB.form_len _ _ _ _ nofun
    · have a := run_text h k r2 (JPf.viewOf o c.U P B.rid ⟨fun _ => true, fetch o c.R P.i B.rid P.pk P.rk, P.share⟩ g) (JPf.thOf o P g) (by omega) fm
      rw [show (P.t.tr P.i).length + 3 = n by omega] at a
      exact ⟨_, a.1, a.2, emit_eq h z ⟨rfl, rfl, rfl, rn⟩⟩
  · rcases post_shape (y := y) h hc r2 with z | ⟨a, j, m, ne, z⟩ | ⟨e, e', g, _, -, -, -, -, z⟩
    · exact .inl z
    · exact .inr (.inl ⟨j, ⟨mS, ne, .inr ⟨by simp; omega, m⟩⟩, z⟩)
    refine .inr (.inr ⟨by omega, fun _ => mS, ⟨[], _, _⟩, ?_, nofun, emit_eq h z ⟨rfl, rfl, rfl, e'.trans e.symm⟩⟩)
    exact post_text h (by exact ⟨rfl, rfl⟩) _ _ _ (.inr ⟨by omega, Hon.SF.ltab .., Hon.SF.ltab ..⟩)
end Threshold.Moulin.Out.L
