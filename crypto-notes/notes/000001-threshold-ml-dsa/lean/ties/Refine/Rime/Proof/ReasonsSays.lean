import Refine.Rime.Proof.ReasonsModel
/-! # The code's reason is the front's -/
noncomputable section
namespace Rime.Tie.Told
variable [Form]
set_option linter.unusedSectionVars false
open Classical Function Aeneas Aeneas.Std Result Rust rime Rime.Encoding Rime.Masked
open Common hiding fixed
attribute [local irreducible] keyCheck accept
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {α β : Type}

theorem fault_refuses {r : Res α} {w} (h : Refuses r w) : fault r = some w := by obtain ⟨_, rfl, rfl⟩ := h; rfl
theorem fault_gives {r : Res α} {P} (h : Gives r P) : fault r = none := by obtain ⟨_, rfl, -⟩ := h; rfl
theorem fault_matches {r : Res α} {o : Option β} {w P} (h : Matches r o w P) : fault r = if o.isNone then some w else none := by
  cases o; exacts [fault_refuses h, fault_gives h]
theorem map_told {c : Prop} [Decidable c] {v} (w : Option Reasons.Why) : (if c then w else none).map (ofModel v) = if c then w.map (ofModel v) else none := by
  split <;> rfl
/-- The reason that the front gives. -/
def voice (O : Oracles φ κ) (C : Finset (Fin ρ.n)) (τ : Key × Seed) (vk : Model.Keys ρ (φ.world κ)) (y : Call φ κ) (f : Front φ κ) (m : Model.State ρ (φ.world κ)) : Option Why :=
  (trail O C τ (Tie.front vk (.inr y) f) (shape m, none) m).2.elim (alone f (shape m) y) (·.map (ofModel (unname f y)))
variable [X : rime.Ext] {O : Oracles φ κ} {D : Description (G φ κ) → Slice U8} {L : Description (G φ κ) → Links φ κ} {Z : Finset (Fin ρ.n)}
  {vk : Model.Keys ρ (φ.world κ)} {s : State φ κ} {f : Front φ κ} {m : Model.State ρ (φ.world κ)} (C : Finset (Fin ρ.n)) (τ : Key × Seed)
omit X in
theorem onSign_fault {g a st hd z b} {r : Res α} {P} (h : OnSign O g a st hd z b r P) (hb : 64 ≤ b.length → fix 64 b = hd) :
    ((∀ sd, b ≠ signBytes hd z.S sd) → fault r = some .malformed) ∧ ∀ sd, b = signBytes hd z.S sd →
      fault r = if (step O g a () (.sign hd sd) st).1.isNone then some (signBlame O g.gid z sd) else none := by
  refine ⟨fun no => fault_refuses (h.1 fun l => ?_), fun sd e => fault_matches (h.matches e)⟩
  obtain ⟨sd, e⟩ := sign_decodes l z.S
  rw [hb (by omega)] at e; exact no sd e
variable (M : Meets O D L) (h : Sim O L Z vk s f m)
include M h

theorem says_start (i) (hz : i ∉ Z) (hi : i ∈ C ↔ i ∈ κ.C) : reason τ.1 τ.2 (.start i) s = ok (voice O C τ vk (.start i) f m) := by
  simp only [voice, Tie.front, trail_map, Option.elim_some, told, said_start, at_start, hi, reason, h.desc, Reasons.refuses]
  cases hp : m.description with
  | none => simp
  | some p =>
    by_cases c : i ∈ κ.C
    · simp [c]
    obtain ⟨d, K, -⟩ := M p (h.names p hp).1
    obtain ⟨r, e, hr⟩ := WP.spec_imp_exists (K.start i _ (arr 32#usize τ.1) (h.lists hp c hz))
    rw [key_arr, key_arr, h.seed] at hr
    rw [h.seed] at e
    simp only [Option.elim_some, if_neg c, d, bind_tc_ok, h.seed, e, map_ok, fault_matches hr]
    cases run O τ.1 (Model.round1 p (m.seed i) i) <;> simp [c, ofModel]
omit M in
theorem says_ack (A : Acknowledges O) (i gid) (hi : i ∈ C ↔ i ∈ κ.C) : reason τ.1 τ.2 (.ack i gid) s = ok (voice O C τ vk (.ack i gid) f m) := by
  simp only [voice, Tie.front, trail_map, Option.elim_some, told, said_ack, at_ack, hi, reason, Reasons.refuses]
  by_cases c : i ∈ κ.C
  · simp [c]
  obtain ⟨u, c1, c2⟩ := slice_ok (ascii "ack") (by show 3 ≤ _; scalar_tac)
  obtain ⟨g, g1, g2⟩ := slice_ok gid.bytes (by simp only [B.bytes, List.length_ofFn]; scalar_tac)
  obtain ⟨r, e, hr⟩ := WP.spec_imp_exists (A (arr 32#usize (s.seed i)) g (arr 32#usize τ.1) u
    (by simpa [B.bytes] using congrArg List.length g2) c2)
  rw [key_arr, key_arr, h.seed, show fixed 64 g.val = gid by rw [fixed, g2]; exact fix_ofFn _] at hr
  simp only [if_neg c, c1, g1, bind_tc_ok, e, map_ok, fault_matches hr]
  cases run O () (Model.identitySign (m.seed i) "ack" gid τ.1) <;> simp [c, ofModel]
theorem says_deliver (n b) (hi : ∀ x ∈ m.runs[n]?, x.1 ∉ C) : reason τ.1 τ.2 (.deliver n b) s = ok (voice O C τ vk (.deliver n b) f m) := by
  obtain ⟨e1, e2, e3⟩ | ⟨⟨i, x⟩, ⟨i', y⟩, ⟨i'', k⟩, e1, e2, e3, rfl, rfl, p, hp, hr⟩ := h.runs.cases n
  · simp only [voice, Tie.front, e3, Option.elim_none, trail_pure, reason, e1, alone]
  dsimp only at hr e1 e2
  simp only [voice, unname, Tie.front, e3, Option.elim_some, Option.bind_some, trail_map, told, reason, e1]
  cases x <;> cases y <;> try exact hr.elim
  · rw [said_dead O C m n _ (by simp [e2]), ite_self]; rfl
  rename_i a a'
  obtain ⟨hr, rfl⟩ := hr
  obtain ⟨-, K, -⟩ := M p (h.names p hp).1
  obtain ⟨r, e, h1, h2⟩ := WP.spec_imp_exists (K.reply i'' _ a a' b hr)
  simp only [e, map_ok, said_deliver O C m hp e2 (hi _ e2), map_told, Option.map_some]
  erw [at_deliver O τ m n _ p i'' a' hp e2]
  cases hd : decode (ReadsReply i'' (roundOf a') (bytes b.val)) with
  | none =>
    rw [fault_refuses (h1 (reply_none hd))]
    simp only [Option.getD_none, round_junk, Reasons.refuses, Option.map_none, Option.isNone_none, if_true]
    cases a' <;> simp [roundOf, Reasons.Formulas.round, ofModel]
  | some y =>
    rw [fault_matches (h2 y (decode_some hd).1)]
    simp only [Option.getD_some, Reasons.refuses, Option.isNone_map, if_pos (shaped (decode_some hd).1.1), of_round]
theorem says_recover (i b) (hz : i ∉ Z) (hi : i ∈ C ↔ i ∈ κ.C) : reason τ.1 τ.2 (.recover i b) s = ok (voice O C τ vk (.recover i b) f m) := by
  cases hp : m.description with
  | none => simp only [voice, Tie.front, reason, alone, h.desc, h.desc', hp, Option.bind_none, Option.elim_none, trail_pure]
  | some p =>
    obtain ⟨d, K, -⟩ := M p (h.names p hp).1
    obtain ⟨r, e, h0, h1, h2⟩ := WP.spec_imp_exists (K.recover (arr 32#usize (s.seed i)) b)
    simp only [voice, Tie.front, reason, alone, h.desc, h.desc', hp, Option.bind_some, Option.elim_some, d, bind_tc_ok, e, map_ok]
    cases hd : decode (IsRecord p (bytes b.val)) with
    | none =>
      simp only [Option.elim_none, trail_pure]
      split
      · rfl
      · split
        exacts [by rw [fault_refuses (h1 ‹_› (decode_none hd))], by rw [fault_refuses (h0 ‹_›)]]
    | some y =>
      simp only [Option.elim_some, trail_map, told, said_recover O C m hp (decode_some hd), at_recover O τ m i y p hp, hi]
      by_cases c : i ∈ κ.C
      · simp [c]
      have h3 := (h2 y (decode_some hd)).2 i (h.lists hp c hz)
      rw [key_arr, h.seed] at h3
      simp only [if_neg c, fault_matches h3, map_told, Option.map_some, unname, of_recover, Reasons.refuses, Option.not_isSome]

section
variable {n : ℕ} (hi : ∀ x ∈ m.processes[n]?, x.2.i ∉ C)
include hi
omit M hi in
theorem says_offer : reason τ.1 τ.2 (.offer n) s = ok (voice O C τ vk (.offer n) f m) := by
  have : said O C m (.request n .offer) = none := by
    simp only [said, Reasons.why, Reasons.whyWith, Reasons.sessionWhy, run_bind, run_failure, Option.bind_fun_none]
  simp only [voice, Tie.front, trail_map, Option.elim_some, told, this, ite_self, reason, Option.map_none]
theorem says_commit (b) : reason τ.1 τ.2 (.commit n b) s = ok (voice O C τ vk (.commit n b) f m) := by
  have k := (h.kept n).1 (handle b)
  have idle (c : (s.kept n).offered (handle b) = none) : voice O C τ vk (.commit n b) f m = none := by
    rw [c] at k
    have no : ¬ ((m.kept n).offered (handle b) = true ∧ f.dropped n 0 (handle b) = false) := fun a => by simp [Slot, flagged, a.1, a.2] at k
    simp only [voice, Tie.front]; split
    · exact if_neg no
    · rename_i t
      rw [trail_map, Option.elim_some, told]
      cases e : m.processes[n]? with
      | none => rw [said_none O C m _ e, ite_self]; rfl
      | some x => rw [said_commit O C m _ _ e (hi _ e), if_neg fun a => no ⟨a, by simpa using (not_or.1 t).2⟩, ite_self]; rfl
  obtain ⟨e1, e2, -⟩ | ⟨x, g, a, p, e1, e2, -, hp, S⟩ := h.process M n
  · rw [idle (h.empty e2 _).1]; simp only [reason, e1, Option.elim_none]
  cases c : (s.kept n).offered (handle b) with
  | none => rw [idle c]; simp only [reason, e1, Option.elim_some, c, Option.elim_none]
  | some o =>
    rw [c] at k
    obtain ⟨d, u, hu, ho⟩ := k
    have live : (m.kept n).offered (handle b) = true := by by_contra a; simp [flagged, a] at hu
    obtain ⟨r, e, h1, h2⟩ := WP.spec_imp_exists ((S (m.kept n)).commit o _ b (arr 48#usize τ.2) (ho.get hp e2) live)
    simp only [reason, e1, Option.elim_some, c, e, map_ok, voice, Tie.front]
    by_cases l : b.length ≠ 96
    · rw [if_pos (.inl l), trail_pure, Option.elim_none, alone, if_pos ⟨live, d⟩, fault_refuses (h1 l)]
    have l' : b.val.length = 96 := not_not.1 l
    have h3 := h2 (handle b) (fixed 32 (b.val.drop 64)) (by
      rw [bytes_fixed _ (by simp [l']), handle, fixed, bytes_fix _ (by simp [l']), bytes_drop, List.take_append_drop])
    rw [if_neg (not_not.2 rfl), seed_arr] at h3
    rw [if_neg (by simp [l', d]), trail_map, Option.elim_some, told, said_commit O C m _ _ e2 (hi _ e2), if_pos live,
      at_request O τ m n _ g a e2, fault_matches h3, map_told]
    rfl
omit M in
theorem quiet_reveal {hd S cms sum ctx msg} {b : Option Seed} (c : (s.kept n).committed hd = none) (d : f.dropped n 1 hd = false) :
    told O C m (.request n (.reveal hd S cms sum ctx msg)) b = none := by
  have k := (h.kept n).2 hd; rw [c, d] at k
  rw [told]
  cases e : m.processes[n]? with
  | none => rw [said_none O C m _ e, ite_self]
  | some x => rw [said_reveal O C m _ _ _ _ _ _ e (hi _ e), k.resolve_right nofun]; simp
omit M hi in
theorem none_kept {hd} (c : (s.kept n).committed hd = none) : ((shape m).commits n hd).filter (fun _ => !f.dropped n 1 hd) = none := by
  have k := (h.kept n).2 hd; rw [c] at k
  obtain k | k := k <;> simp [shape, k]
theorem says_reveal (b u c e) : reason τ.1 τ.2 (.reveal n b u c e) s = ok (voice O C τ vk (.reveal n b u c e) f m) := by
  have tk : (bytes b.val).take b.length = bytes b.val := List.take_of_length_le (by simp)
  have idle (c0 : (s.kept n).committed (handle b) = none) : voice O C τ vk (.reveal n b u c e) f m = none := by
    simp only [voice, Tie.front, alone, none_kept h c0, Option.map_none]; split
    · rename_i hd S cms sum ctx msg a
      obtain ⟨i, a1, a2⟩ := Option.bind_eq_some_iff.1 a
      obtain rfl : handle b = hd := reveal_handle (l := b.length) (by rw [tk]; exact (decode_some a2).1)
      split
      · rename_i t; rw [trail_map, quiet_reveal C h hi c0 t.2]; rfl
      · rfl
    · rfl
  obtain ⟨e1, e2, -⟩ | ⟨x, g, a, p, e1, e2, e3, hp, S⟩ := h.process M n
  · rw [idle (h.empty e2 _).2.1]; simp only [reason, e1, Option.elim_none]
  cases c0 : (s.kept n).committed (handle b) with
  | none => rw [idle c0]; simp only [reason, e1, Option.elim_some, c0, Option.elim_none]
  | some w =>
    have := (h.kept n).2 (handle b); rw [c0] at this
    obtain ⟨d, v, hv, hw⟩ := this
    have hv : (m.kept n).committed (handle b) = some v := hv
    obtain ⟨r, er, h1, h2⟩ := WP.spec_imp_exists ((S (m.kept n)).read w _ v b (hw.get hp e2))
    have al : alone f (shape m) (.reveal n b u c e) = some (unread f n (bytes b.val) v.commit) := by simp [alone, shape, hv, d]
    simp only [reason, e1, Option.elim_some, c0, er, bind_tc_ok, voice, Tie.front, e3, Option.bind_some, al, unread]
    cases hd : decode (ReadsReveal (φ := φ) (κ := κ) a.i (bytes b.val)) with
    | none => obtain ⟨_, rfl, hy⟩ := h1 (reveal_none hd); simp only [hy]; rfl
    | some y =>
      obtain ⟨hd', T, cms, sum, ctx, msg, rfl, y⟩ := decode_reveal hd
      obtain rfl : handle b = hd' := reveal_handle (l := b.length) (by rw [tk]; exact y)
      have h3 := h2 _ _ _ _ _ _ y
      rw [if_neg (not_not.2 rfl)] at h3
      have st := step_reveal O g a τ.2 (m.kept n) (handle b) T cms sum ctx msg y.1 y.2.1
      rw [hv, Option.elim_some] at st
      have sd := said_reveal O C m (handle b) T cms sum ctx msg e2 (hi _ e2)
      rw [hv, if_pos (show (some v).isSome = true from rfl), if_pos ⟨y.1, y.2.1⟩] at sd
      simp only [d, and_true, Option.map_eq_map, Option.map_some]
      by_cases own : cms a.i = v.commit
      · rw [if_neg (not_not.2 own)] at h3; rw [if_pos own] at st
        obtain ⟨q, rfl, hq⟩ := h3
        obtain ⟨r', er', h4⟩ := WP.spec_imp_exists ((S (m.kept n)).reveal q v _ _ _ _ _ _ (arr 64#usize g.gid) u c e hq hv)
        replace h4 := Tie.own_key (Tie.dig_arr _) h4
        simp only [er', map_ok]
        by_cases ap : Approves u c e T ctx msg
        · rw [if_neg (not_not.2 ap)] at h4
          obtain ⟨_, -, _, -, h4⟩ := h4
          rw [if_pos ap, trail_map, told, at_request O τ m n _ g a e2, st, fault_gives h4]; rfl
        · rw [if_pos ap] at h4; rw [if_neg ap, fault_refuses h4, if_pos own]; rfl
      · rw [if_pos own] at h3; rw [if_neg own] at st
        obtain ⟨_, rfl, hy⟩ := h3
        simp only [hy]
        split
        · rw [trail_map, told, at_request O τ m n _ g a e2, st, sd]; rfl
        · rfl
theorem says_pair (hρ : ρ ∈ served) (b u c e) : reason τ.1 τ.2 (.pair n b u c e) s = ok (voice O C τ vk (.pair n b u c e) f m) := by
  have idle (c0 : (s.kept n).committed (handle b) = none) : voice O C τ vk (.pair n b u c e) f m = none := by
    simp only [voice, Tie.front, alone, none_kept h c0, Option.map_none]; split
    · rename_i i hd S cms sum ctx msg a
      obtain ⟨i', a1, a2⟩ := Option.bind_eq_some_iff.1 a
      obtain ⟨_, a3, a4⟩ := Option.map_eq_some_iff.1 a2
      cases a4
      have y := (decode_some a3).1
      obtain rfl : handle b = hd := reveal_handle y
      split
      · rename_i t; rw [trail_bind, quiet_reveal C h hi c0 t.2.1, h.ignored τ a1 y c0 t.2.1]; rfl
      · rfl
    · rfl
  obtain ⟨e1, e2, -⟩ | ⟨x, g, a, p, e1, e2, e3, hp, S⟩ := h.process M n
  · rw [idle (h.empty e2 _).2.1]; simp only [reason, e1, Option.elim_none]
  cases c0 : (s.kept n).committed (handle b) with
  | none => rw [idle c0]; simp only [reason, e1, Option.elim_some, c0, Option.elim_none]
  | some w =>
    have := (h.kept n).2 (handle b); rw [c0] at this
    obtain ⟨d, v, hv, hw⟩ := this
    have hv : (m.kept n).committed (handle b) = some v := hv
    obtain ⟨r, er, h0⟩ := WP.spec_imp_exists ((S (m.kept n)).readPair w _ v b (hw.get hp e2))
    have al : alone f (shape m) (.pair n b u c e) = some (if ρ.t ≠ 2 ∨ b.length < 48 then .malformed else
        unread f n ((bytes b.val).take (b.length - 48)) v.commit) := by simp only [alone, shape, hv, d]; rfl
    simp only [reason, e1, Option.elim_some, c0, er, bind_tc_ok, voice, Tie.front, e3, Option.bind_some, al, unread]
    by_cases two : ρ.t ≠ 2 ∨ b.length < 48
    · rw [if_pos two] at h0; obtain ⟨_, rfl, hy⟩ := h0
      simp only [hy, if_pos two]; split
      · rw [if_neg fun t => by omega]; rfl
      · rfl
    rw [if_neg two] at h0; obtain ⟨h1, h2⟩ := h0
    have t2 : ρ.t = 2 := by omega
    have l48 : 48 ≤ b.length := by omega
    rw [if_neg two]
    cases hd : decode (ReadsReveal (φ := φ) (κ := κ) a.i ((bytes b.val).take (b.length - 48))) with
    | none => obtain ⟨_, rfl, hy⟩ := h1 (reveal_none hd); simp only [hy]; rfl
    | some y =>
      obtain ⟨hd', T, cms, sum, ctx, msg, rfl, y⟩ := decode_reveal hd
      obtain rfl : handle b = hd' := reveal_handle y
      have h3 := h2 _ _ _ _ _ _ y
      rw [if_neg (not_not.2 rfl)] at h3
      have st {δ : Type} (t : δ) := step_reveal O g a t (m.kept n) (handle b) T cms sum ctx msg y.1 y.2.1
      simp only [hv, Option.elim_some] at st
      have sd := said_reveal O C m (handle b) T cms sum ctx msg e2 (hi _ e2)
      rw [hv, if_pos (show (some v).isSome = true from rfl), if_pos ⟨y.1, y.2.1⟩] at sd
      simp only [d, t2, l48, and_true, Option.map_eq_map, Option.map_some]
      by_cases own : cms a.i = v.commit
      swap
      · rw [if_pos own] at h3; simp only [if_neg own] at st
        obtain ⟨_, rfl, hy⟩ := h3
        simp only [hy]
        split
        · rw [trail_bind, told, at_request O τ m n _ g a e2, st, sd]; rfl
        · rfl
      rw [if_neg (not_not.2 own)] at h3; simp only [if_pos own] at st
      obtain ⟨q, rfl, hq, ho⟩ := h3
      have dv : q.2.deref.val = q.2.val := by simp [alloc.vec.Vec.deref]
      have lo : q.2.deref.length = 48 := by
        have := congrArg List.length ho; simp only [Rust.bytes_length, List.length_drop] at this
        show q.2.deref.val.length = 48; rw [dv, this]; have : b.val.length = b.length := rfl; omega
      have fo : fixed 48 q.2.deref.val = fixed 48 (b.val.drop (b.length - 48)) := by rw [dv, fixed, fixed, ho, bytes_drop]
      have both {γ : Type} {r : Res γ} {μ P} (em : Form.mode = μ) (hr : OnPair O μ g a (m.kept n) v (Approves u c e T ctx msg)
          (.reveal (handle b) T cms sum ctx msg) (handle b) q.2.deref r P) : fault r = if Approves u c e T ctx msg then
            let z := named O g T cms sum ctx msg
            let sd (j : Fin ρ.n) : Seed := if j = a.i then v.sd else fixed 48 (b.val.drop (b.length - 48))
            if (signAt O g a z v sd).isNone then some (signBlame O g.gid z sd) else none else some .refused := by
        rw [OnPair, if_neg (by simp [t2, lo])] at hr
        split
        · rw [if_neg (by simp [*]), st] at hr
          obtain ⟨z, a2, h5⟩ := hr
          dsimp only at a2 h5; rw [update_self] at a2; cases a2
          rw [fo, step_sign] at h5; simp only [update_self, Option.elim_some] at h5
          exact fault_matches h5
        · rw [if_pos (.inl ‹_›)] at hr; exact fault_refuses hr
      have code : (if Form.mode = .flags then fault <$> pair.Signer.reveal_and_flag x q.1 (arr 64#usize g.gid) u c e q.2.deref
          else fault <$> pair.Signer.reveal_and_sign x q.1 (arr 64#usize g.gid) u c e q.2.deref) = ok (if Approves u c e T ctx msg then
            let z := named O g T cms sum ctx msg
            let sd (j : Fin ρ.n) : Seed := if j = a.i then v.sd else fixed 48 (b.val.drop (b.length - 48))
            if (signAt O g a z v sd).isNone then some (signBlame O g.gid z sd) else none else some .refused) := by
        by_cases em : Form.mode = .flags
        · obtain ⟨r, er, hr⟩ := WP.spec_imp_exists ((S (m.kept n)).flagPair q.1 v _ _ _ _ _ _ (arr 64#usize g.gid) u c e q.2.deref hq hv)
          rw [(propext (and_iff_right (Tie.dig_arr g.gid)))] at hr
          rw [if_pos em, er, map_ok, both em hr]
        · have ep : Form.mode = .plain := by
            obtain ⟨a, -⟩ | ⟨-, -, a⟩ := served_cases hρ
            · exact absurd a em
            · cases e : Form.mode
              exacts [rfl, absurd e em, absurd (a e) (by omega)]
          obtain ⟨r, er, hr⟩ := WP.spec_imp_exists ((S (m.kept n)).signPair q.1 v _ _ _ _ _ _ (arr 64#usize g.gid) u c e q.2.deref hq hv)
          rw [(propext (and_iff_right (Tie.dig_arr g.gid)))] at hr
          rw [if_neg em, er, map_ok, both ep hr]
      simp only [code]
      split
      · rw [trail_bind, at_request O τ m n _ g a e2, st]
        simp only [Option.elim_some, trail_map, told]
        rw [said_sign O C (after m n g.gid a.i _ _) _ _ e2 (hi _ e2), at_request O τ (after m n g.gid a.i _ _) n _ g a e2, step_sign]
        simp only [after, update_self, Option.elim_some, Option.map_some, map_told, unname, of_sign, Reasons.refuses]
      · rfl
theorem says_sign (b) : reason τ.1 τ.2 (.sign n b) s = ok (voice O C τ vk (.sign n b) f m) := by
  have k := (h.kept n).3 (handle b)
  have idle (c : (s.kept n).revealed (handle b) = none) : voice O C τ vk (.sign n b) f m = none := by
    rw [c] at k
    simp only [voice, Tie.front]; split
    · rename_i w d _
      rw [trail_map, Option.elim_some, told]
      cases e : m.processes[n]? with
      | none => rw [said_none O C m _ e, ite_self]; rfl
      | some x => rw [said_sign O C m _ _ e (hi _ e), k.resolve_right (by simp [d])]; simp
    · exact if_neg fun a => by obtain k | k := k <;> simp [shape, k] at a
  obtain ⟨e1, e2, -⟩ | ⟨x, g, a, p, e1, e2, -, hp, S⟩ := h.process M n
  · rw [idle (h.empty e2 _).2.2]; simp only [reason, e1, Option.elim_none]
  cases c : (s.kept n).revealed (handle b) with
  | none => rw [idle c]; simp only [reason, e1, Option.elim_some, c, Option.elim_none]
  | some z =>
    rw [c] at k
    obtain ⟨d, ⟨v, cs⟩, hu, rfl, sg, hz⟩ := k
    have hu : (m.kept n).revealed (handle b) = some (v, z.2) := hu
    have hz := hz.get hp e2
    have code : ∃ w, reason τ.1 τ.2 (.sign n b) s = ok w ∧ ((∀ y, ¬ IsSign (handle b) z.2.S (bytes b.val) y) → w = some .malformed) ∧
        ∀ y, IsSign (handle b) z.2.S (bytes b.val) y →
          w = if (step O g a () (.sign (handle b) y.1) (m.kept n)).1.isNone then some (signBlame O g.gid z.2 y.1) else none := by
      simp only [reason, e1, Option.elim_some, c, IsSign]
      cases em : Form.mode
      · obtain ⟨r, er, hr⟩ := WP.spec_imp_exists ((S (m.kept n)).sign z.1 _ _ b hz hu)
        rw [if_neg (by simp [em])] at hr
        have := onSign_fault hr fun _ => rfl
        exact ⟨_, by rw [er, map_ok], fun no => this.1 fun sd a => no (sd, fun _ => true) (by simpa using a), fun y a => this.2 _ (by simpa using a)⟩
      · obtain ⟨r, er, hr⟩ := WP.spec_imp_exists ((S (m.kept n)).flag z.1 _ _ b hz hu)
        rw [if_neg (by simp [em])] at hr
        have := onSign_fault hr fun _ => rfl
        exact ⟨_, by rw [er, map_ok], fun no => this.1 fun sd a => no (sd, fun _ => true) (by simpa using a), fun y a => this.2 _ (by simpa using a)⟩
      · obtain ⟨r, er, hr⟩ := WP.spec_imp_exists ((S (m.kept n)).wants z.1 _ _ b hz hu)
        rw [if_neg (by simp [em])] at hr
        have one (b' want) (e : bytes b.val = b' ++ flagBytes want) := onSign_fault (hr.2 b' want e) fun l => by
          rw [handle, fixed, e, fix_append_left _ _ l]
        refine ⟨_, by rw [er, map_ok], fun no => ?_, fun y a => (one _ y.2 (by simpa using a)).2 _ rfl⟩
        by_cases d : ∃ b' want, bytes b.val = b' ++ flagBytes (K := ρ.K) want
        · obtain ⟨b', want, d⟩ := d
          exact (one b' want d).1 fun sd a => no (sd, want) (by simp [d, a])
        · exact fault_refuses (hr.1 fun b' want a => d ⟨b', want, a⟩)
    obtain ⟨w, e, h1, h2⟩ := code
    simp only [e, voice, Tie.front, d, sg, Option.bind_some]
    cases hd : decode (ReadsSign (handle b) z.2.S (bytes b.val)) with
    | none => rw [h1 (sign_none hd)]; exact congrArg ok (if_pos ⟨by simp [shape, hu], d⟩).symm
    | some y =>
      simp only [trail_map, Option.elim_some, told]
      rw [h2 y (decode_some hd).1, said_sign O C m _ _ e2 (hi _ e2), at_request O τ m n _ g a e2, step_sign, step_sign, hu]
      simp only [Option.elim_some, Option.map_some, Reasons.refuses]
      exact congrArg ok (((map_told _).trans (by rw [Option.map_some, unname, of_sign]; congr)).symm)
omit hi in
theorem says_respond (b) : reason τ.1 τ.2 (.respond n b) s = ok (voice O C τ vk (.respond n b) f m) := by
  have k := h.held n (handle b)
  simp only [voice, Tie.front, trail_pure, Option.elim_none, alone, reason]
  cases c : (s.kept n).flagged (handle b) with
  | none => rw [c] at k; rw [k.resolve_right nofun]; cases s.processes[n]? <;> rfl
  | some z =>
    rw [c] at k
    obtain ⟨-, y, hy, hz⟩ := k
    obtain ⟨e1, e2, -⟩ | ⟨x, g, a, p, e1, e2, -, hp, S⟩ := h.process M n
    · obtain ⟨_, -, _, a, -⟩ := hz; rw [e2] at a; cases a
    obtain ⟨r, e, h1, h2⟩ := WP.spec_imp_exists ((S (m.kept n)).respond z _ y b (hz.get hp e2))
    simp only [e1, Option.elim_some, e, map_ok, show f.held n (handle b) = _ from hy, Option.bind_some]
    cases hd : decode fun want : Fin ρ.K → Bool => bytes b.val = (handle b).bytes ++ flagBytes want with
    | none => rw [fault_refuses (h1 fun hd' want a => decode_none hd want (by rw [handle_eq a]; exact a))]; rfl
    | some want =>
      have := h2 (handle b) want (decode_some (P := fun want : Fin ρ.K → Bool => bytes b.val = (handle b).bytes ++ flagBytes want) hd)
      simp only [ne_eq, not_true, false_or] at this
      rw [Option.elim_some]
      split <;> rename_i t
      · rw [if_pos t] at this; rw [fault_refuses this]
      · rw [if_neg t] at this; rw [fault_gives this]
end

theorem says_all (hρ : ρ ∈ served) (A : Acknowledges O) (y : Call φ κ)
    (hi : ∀ j ∈ Adaptive.party (m.runs.map (·.1)) (m.processes.map (·.2.i)) y,
      if byName y then j ∉ Z ∧ (j ∈ C ↔ j ∈ κ.C) else j ∉ C) :
    reason τ.1 τ.2 y s = ok (voice O C τ vk y f m) := by
  have own {n : ℕ} (e : Adaptive.party (m.runs.map (·.1)) (m.processes.map (·.2.i)) y = (m.processes.map (·.2.i))[n]?)
      (e' : byName y = false) : ∀ x ∈ m.processes[n]?, x.2.i ∉ C := fun x hx => by
    have := hi x.2.i (by rw [e, List.getElem?_map, hx]; rfl)
    rwa [if_neg (by simp [e'])] at this
  cases y with
  | «name» p => simp only [reason, voice, Tie.front, trail_map, Option.elim_some, told, Reasons.refuses]; rfl
  | start i => exact says_start C τ M h i (hi i rfl).1 (hi i rfl).2
  | recover i b => exact says_recover C τ M h i b (hi i rfl).1 (hi i rfl).2
  | ack i gid => exact says_ack C τ h A i gid (hi i rfl).2
  | deliver n b => exact says_deliver C τ M h n b fun x hx => hi x.1 (by rw [Adaptive.party, List.getElem?_map, hx]; rfl)
  | offer n => exact says_offer C τ h
  | commit n b => exact says_commit C τ M h (own rfl rfl) b
  | reveal n b u c e => exact says_reveal C τ M h (own rfl rfl) b u c e
  | pair n b u c e => exact says_pair C τ M h (own rfl rfl) hρ b u c e
  | sign n b => exact says_sign C τ M h (own rfl rfl) b
  | respond n b => exact says_respond C τ M h b
end Rime.Tie.Told
