import Refine.Rime.Proof.Gated.GameSession
/-! # Bound sessions: Reveal, alone and with Sign, keeps the relation -/
noncomputable section
namespace Rime.Tie.Gated.Play
variable [Form]
set_option linter.unusedSectionVars false
open Classical Function Aeneas Aeneas.Std Result Rust rime Rime.Encoding
open Common hiding fixed
attribute [local irreducible] keyCheck accept
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} [X : rime.Ext] {O : Oracles φ κ} {D : Description (G φ κ) → Slice U8}
  {L : Description (G φ κ) → Links φ κ} {vk : Model.Keys ρ (φ.world κ)} {s : Tie.State φ κ} {l : ℕ → Dig → Fin ρ.n → Dig} {f : Front φ κ}
  {m : Table φ κ} (τ : Key × Seed)

omit X in
theorem reveal_no {i : Fin ρ.n} {b} (h : decode (ReadsReveal (φ := φ) (κ := κ) i b) = none) (y : Req φ κ) : ¬ IsReveal i b y := fun a => by
  cases y with
  | reveal hd S cms sum ctx msg => exact reveal_none h (.reveal hd S cms sum ctx msg) a
  | _ => exact a
omit X in
theorem ignored (h : Sim O L vk s l f m) {n i b hd S cms sum ctx msg} (e : f.processes[n]? = some i)
    (y : Tie.IsReveal (φ := φ) (κ := κ) i b (.reveal hd S cms sum ctx msg)) (c : (s.kept n).committed hd = none)
    (d : f.dropped n 1 hd = false) : answerAt O τ (.request n (.reveal hd S cms sum ctx msg)) m = (none, m) := by
  obtain ⟨-, e2, -⟩ | ⟨x, z, j, -, e2, e3, -, -, c3, -⟩ := h.processes.cases n
  · exact at_request_none O τ m n _ e2
  · rw [e] at e3; cases e3; subst c3
    have := (h.kept n).2 hd; rw [c, d] at this
    rw [at_request O τ m n _ z.1 (loose z.2) e2, step_reveal _ _ _ _ _ _ _ _ _ _ _ y.1 y.2.1, this.resolve_right nofun]
    simp only [Option.elim_none, after_nil]
theorem pairing_spec [Gates] {R : Links φ κ} {x g a st q z hd T cms sum ctx msg} (S : Signs O R x g a st)
    (hq : R.asked g a q z (.reveal hd T cms sum ctx msg)) (hv : st.committed hd = some z) (u c e other) (t2 : ρ.t = 2)
    (lo : other.length = 128) : ∃ o, pairing x q (arr 64#usize g.gid) u c e other = ok o ∧ (¬ Approves u c e T ctx msg → o = none) ∧
      (Approves u c e T ctx msg → ∀ w ∈ (step O g a () (.reveal hd T cms sum ctx msg) st).1,
        Shows R.toLinks g a hd (valueBytes a.i T w) (fun _ => true) o (step O g a () (.sign hd (early a.i w (bytes other.val)).1
          (early a.i w (bytes other.val)).2) (step O g a () (.reveal hd T cms sum ctx msg) st).2.1).1) := by
  unfold pairing
  split
  · rename_i em
    obtain ⟨r, er, h⟩ := WP.spec_imp_exists (S.flagPair q z _ _ _ _ _ _ (arr 64#usize g.gid) u c e other hq hv)
    rw [(propext (and_iff_right (Tie.dig_arr g.gid))), OnPair, if_neg (by simp [t2, lo])] at h
    refine ⟨_, by rw [er, map_ok], fun no => ?_, fun ap w hw => ?_⟩
    · rw [if_pos (.inl no)] at h; obtain ⟨_, rfl, -⟩ := h; rfl
    · rw [if_neg (by simp [ap, em])] at h
      obtain ⟨w', hw', _, -, h⟩ := h
      obtain rfl : w' = w := Option.some.inj (hw'.symm.trans hw)
      revert h; dsimp only; generalize (step O g a () (.sign hd _ _) _).1 = v; intro h
      cases v <;> obtain ⟨y, rfl, hy⟩ := h
      · rfl
      · exact ⟨y.2, some y.1, rfl, by simp only [shown, em, hy.1], by simp [Slot, em, hy.2]⟩
  · rename_i em
    have ep : Form.mode = .plain := by
      cases e : Form.mode
      exacts [rfl, absurd e em, absurd e Gates.mode]
    obtain ⟨r, er, h⟩ := WP.spec_imp_exists (S.signPair q z _ _ _ _ _ _ (arr 64#usize g.gid) u c e other hq hv)
    rw [(propext (and_iff_right (Tie.dig_arr g.gid))), OnPair, if_neg (by simp [t2, lo])] at h
    refine ⟨_, by rw [er, map_ok], fun no => ?_, fun ap w hw => ?_⟩
    · rw [if_pos (.inl no)] at h; obtain ⟨_, rfl, -⟩ := h; rfl
    · rw [if_neg (by simp [ap, ep])] at h
      obtain ⟨w', hw', _, -, h⟩ := h
      obtain rfl : w' = w := Option.some.inj (hw'.symm.trans hw)
      revert h; dsimp only; generalize (step O g a () (.sign hd _ _) _).1 = v; intro h
      cases v <;> obtain ⟨y, rfl, hy⟩ := h
      · rfl
      · exact ⟨y, none, rfl, by simp only [shown, ep, hy], by simp [Slot, ep]⟩
omit X in
/-- The host reads the seeds of two signers from the reply. -/
theorem answered_early {g : Group (G φ κ)} {i : Fin ρ.n} {c : Masked.Session ρ (φ.world κ)} (hi : i ∈ c.S.1) (t2 : ρ.t = 2) (w other)
    (out : List U8) (rest : Bytes) (h : bytes out = valueBytes i c.S w ++ rest) :
    answered O g c (early i (fixed 48 out, fun _ => fixed 80 (out.drop 48)) other).1 (bytes (out.drop 128)) =
      answered O g c (early i w other).1 rest := by
  have := beside_length hi
  obtain ⟨j, ej⟩ : ∃ j, beside i c.S = [j] := List.length_eq_one_iff.1 (by omega)
  rw [valueBytes, ej, List.flatMap_singleton] at h
  have o1 : fixed 48 out = w.1 := by rw [fixed, h, List.append_assoc, fix_append]
  have o2 : fixed 80 (out.drop 48) = w.2 j := by rw [fixed, bytes_drop, h, List.append_assoc, List.drop_left' (length_B _), fix_append]
  have o3 : bytes (out.drop 128) = rest := by rw [bytes_drop, h, List.drop_left' (by simp)]
  rw [o1, o2, o3, answered, answered]
  rw [Finset.sum_congr rfl (g := fun k => (Tie.hs O (.commit g.gid k ((early i w other).1 k))).2) fun k hk => ?_]
  by_cases e : k = i
  · simp only [early]; erw [if_pos e, if_pos e]
  · have : k ∈ beside i c.S := (mem_listOf ..).2 (Finset.mem_erase.2 ⟨e, hk⟩)
    rw [ej, List.mem_singleton] at this
    subst this; rfl
variable (M : Meets O D L) (h : Sim O L vk s l f m)
include M h

theorem keeps_reveal (n b u c e) : Keeps O L vk τ (.reveal n b u c e) s l f m := by
  have k := h.kept n
  have tk : (bytes b.val).take b.length = bytes b.val := List.take_of_length_le (by simp)
  have idle (c0 : (s.kept n).committed (handle b) = none) (e0 : serve O τ.1 τ.2 (.reveal n b u c e) (s, l) = ok (none, s, l)) :
      Keeps O L vk τ (.reveal n b u c e) s l f m := by
    have mk := h.mark n 1 (handle b) nofun (fun _ => c0) nofun
    unfold Keeps; simp only [front]; split
    · rename_i i hd S cms sum ctx msg a
      obtain ⟨i', a1, a2⟩ := Option.bind_eq_some_iff.1 a
      obtain ⟨_, a3, a4⟩ := Option.map_eq_some_iff.1 a2
      cases a4
      have y := (decode_some a3).1
      obtain rfl : handle b = hd := reveal_handle (l := b.length) (by rw [tk]; exact y)
      split
      · rename_i t
        rw [under_map, ignored τ h a1 y c0 t.2]; exact ⟨s, l, e0, mk⟩
      · exact ⟨s, l, e0, mk⟩
    · exact ⟨s, l, e0, mk⟩
  obtain ⟨e1, e2, -⟩ | ⟨x, g, a, p, e1, e2, e3, hp, S⟩ := h.process M n
  · exact idle (h.empty e2 _).2.1 (by simp only [serve, e1, Option.elim_none])
  cases c0 : (s.kept n).committed (handle b) with
  | none => exact idle c0 (by simp only [serve, e1, Option.elim_some, c0, Option.elim_none])
  | some w =>
    have := k.2 (handle b); rw [c0] at this
    obtain ⟨d, v, hv, el, hw⟩ := this
    obtain ⟨r, er, h1, h2⟩ := WP.spec_imp_exists ((S (m.kept n)).read w _ v b (hw.get hp e2))
    cases hd : decode (ReadsReveal (φ := φ) (κ := κ) a.i (bytes b.val)) with
    | none =>
      obtain ⟨_, rfl, -⟩ := h1 (reveal_no hd)
      exact .of τ (r := none) (by simp only [serve, e1, Option.elim_some, c0, er, bind_tc_ok])
        (by simp only [front, e3, Option.bind_some, hd, Option.map_eq_map, Option.map_none, under_pure]) (h.dropped' n g.gid a.i (handle b))
    | some y =>
      obtain ⟨hd', T, cms, sum, ctx, msg, rfl, y⟩ := decode_reveal hd
      obtain rfl : handle b = hd' := reveal_handle (l := b.length) (by rw [tk]; exact y)
      have h3 := h2 _ _ _ _ _ _ y
      have st {δ : Type} (t : δ) := step_reveal O g a t (m.kept n) (handle b) T cms sum ctx msg y.1 y.2.1
      simp only [show (m.kept n).committed (handle b) = _ from hv, Option.elim_some, el] at st
      by_cases ap : Approves u c e T ctx msg
      swap
      · refine .of τ (r := none) (l' := l) ?_ (by simp only [front, e3, Option.bind_some, hd, Option.map_eq_map, Option.map_some, ap, false_and,
          if_false, under_pure]) (h.dropped' n g.gid a.i (handle b))
        split at h3
        · obtain ⟨_, rfl, -⟩ := h3; simp only [serve, e1, Option.elim_some, c0, er, bind_tc_ok]
        split at h3
        · obtain ⟨_, rfl, -⟩ := h3; simp only [serve, e1, Option.elim_some, c0, er, bind_tc_ok]
        · obtain ⟨q, rfl, hq⟩ := h3
          obtain ⟨r', er', h4⟩ := WP.spec_imp_exists ((S (m.kept n)).reveal q v _ _ _ _ _ _ (arr 64#usize g.gid) u c e hq hv)
          replace h4 := Tie.own_key (Tie.dig_arr _) h4
          rw [if_pos ap] at h4; obtain ⟨_, rfl, -⟩ := h4
          simp only [serve, e1, Option.elim_some, c0, er, bind_tc_ok, hd, er']
      have dead (hr : ∃ w, Refuses r w) (st' : Store φ κ) (e4 : step O g a τ.2 (.reveal (handle b) T cms sum ctx msg) (m.kept n) = (none, st', []))
          (e5 : st' = m.kept n ∨ st' = { m.kept n with committed := update (m.kept n).committed (handle b) none }) :
          Keeps O L vk τ (.reveal n b u c e) s l f m := by
        obtain ⟨_, _, rfl, -⟩ := hr
        exact .of τ (r := none) (by simp only [serve, e1, Option.elim_some, c0, er, bind_tc_ok])
          (by simp only [front, e3, Option.bind_some, hd, Option.map_eq_map, Option.map_some, ap, d, and_self, if_true, under_map,
            at_request O τ m n _ g a e2]; rw [e4]; rfl) (h.dropped n g.gid a.i (handle b) st' e5)
      by_cases set : v.2.1 = T
      swap
      · rw [if_pos (.inr (Ne.symm set))] at h3
        exact dead ⟨_, h3⟩ _ ((st _).trans (if_neg set)) (.inl rfl)
      rw [if_neg (by simp [set])] at h3; simp only [if_pos set] at st
      by_cases own : cms a.i = v.1.commit
      swap
      · rw [if_pos own] at h3
        exact dead ⟨_, h3⟩ _ ((st _).trans (if_neg own)) (.inr rfl)
      rw [if_neg (not_not.2 own)] at h3; simp only [if_pos own] at st
      obtain ⟨q, rfl, hq⟩ := h3
      obtain ⟨r', er', h4⟩ := WP.spec_imp_exists ((S (m.kept n)).reveal q v _ _ _ _ _ _ (arr 64#usize g.gid) u c e hq hv)
      replace h4 := Tie.own_key (Tie.dig_arr _) h4
      rw [if_neg (not_not.2 ap), st] at h4
      obtain ⟨sd, a1, z, a2, ⟨next, out⟩, rfl, a3, a4⟩ := h4
      cases a1; dsimp only at a2 a3 a4; rw [update_self] at a2; cases a2
      refine .of τ (r := some (bytes out.val)) (by simp only [serve, e1, Option.elim_some, c0, er, bind_tc_ok, hd, er', ap.2.1, ap.2.2])
        (by simp only [front, e3, Option.bind_some, hd, Option.map_eq_map, Option.map_some, ap, d, and_self, if_true, under_map,
          at_request O τ m n _ g a e2, a3]; rw [st]; rfl)
        (h.step n g.gid a.i [.bind T (named O g T cms sum ctx msg (l n (handle b))).ssid (format ctx msg)]
          (k := ⟨(s.kept n).offered, update (s.kept n).committed (handle b) none,
            update (s.kept n).revealed (handle b) (some (next, named O g T cms sum ctx msg (l n (handle b)))), (s.kept n).flagged⟩)
          (st := ⟨(m.kept n).offered, update (m.kept n).committed (handle b) none,
            update (m.kept n).revealed (handle b) (some (v.1, sessionOf O g T cms sum ctx msg (l n (handle b))))⟩)
          (f' := { f.mark n 2 (handle b) false with signers := update f.signers n (update (f.signers n) (handle b) T) })
          rfl rfl rfl (fun n' e => ⟨(mark_other f n 2 _ false n' e).1, update_of_ne e ..⟩) ?_)
      show KeptIs L m n _ _ _ ((f.mark n 2 (handle b) false).dropped n) (update f.signers n _ n)
      rw [mark_self, update_self]
      refine ⟨by rw [update_of_ne (by decide)]; exact k.1, by rw [update_of_ne (by decide)]; exact k.2.both _, ?_⟩
      rw [update_self]
      intro j; by_cases ej : j = handle b
      · subst ej; simp only [update_self]; exact ⟨rfl, _, rfl, rfl, rfl, at_of hp e2 ⟨y.1, a4⟩⟩
      · simp only [update_of_ne ej]; exact k.3 j

theorem keeps_pair [Gates] (n b u c e) : Keeps O L vk τ (.pair n b u c e) s l f m := by
  have k := h.kept n
  have idle (c0 : (s.kept n).committed (handle b) = none) (e0 : serve O τ.1 τ.2 (.pair n b u c e) (s, l) = ok (none, s, l)) :
      Keeps O L vk τ (.pair n b u c e) s l f m := by
    have mk := h.mark n 1 (handle b) nofun (fun _ => c0) nofun
    unfold Keeps; simp only [front]; split
    · rename_i i hd S cms sum ctx msg a
      obtain ⟨i', a1, a2⟩ := Option.bind_eq_some_iff.1 a
      obtain ⟨_, a3, a4⟩ := Option.map_eq_some_iff.1 a2
      cases a4
      have y := (decode_some a3).1
      obtain rfl : handle b = hd := reveal_handle y
      split
      · rename_i t
        rw [under_bind, ignored τ h a1 y c0 t.2.1]; exact ⟨s, l, e0, mk⟩
      · exact ⟨s, l, e0, mk⟩
    · exact ⟨s, l, e0, mk⟩
  obtain ⟨e1, e2, -⟩ | ⟨x, g, a, p, e1, e2, e3, hp, S⟩ := h.process M n
  · exact idle (h.empty e2 _).2.1 (by simp only [serve, e1, Option.elim_none])
  cases c0 : (s.kept n).committed (handle b) with
  | none => exact idle c0 (by simp only [serve, e1, Option.elim_some, c0, Option.elim_none])
  | some w =>
    have := k.2 (handle b); rw [c0] at this
    obtain ⟨d, v, hv, el, hw⟩ := this
    obtain ⟨r, er, h0⟩ := WP.spec_imp_exists ((S (m.kept n)).readPair w _ v b (hw.get hp e2))
    by_cases two : ρ.t ≠ 2 ∨ b.length < 128
    · rw [if_pos two] at h0; obtain ⟨_, rfl, -⟩ := h0
      refine .of τ (r := none) (l' := l) (by simp only [serve, e1, Option.elim_some, c0, er, bind_tc_ok]) ?_ (h.dropped' n g.gid a.i (handle b))
      simp only [front]; split
      · rw [if_neg fun t => by omega]; rfl
      · rfl
    rw [if_neg two] at h0; obtain ⟨h1, h2⟩ := h0
    have t2 : ρ.t = 2 := by omega
    have l128 : 128 ≤ b.length := by omega
    cases hd : decode (ReadsReveal (φ := φ) (κ := κ) a.i ((bytes b.val).take (b.length - 128))) with
    | none =>
      obtain ⟨_, rfl, -⟩ := h1 (reveal_no hd)
      exact .of τ (r := none) (by simp only [serve, e1, Option.elim_some, c0, er, bind_tc_ok])
        (by simp only [front, e3, Option.bind_some, hd, Option.map_eq_map, Option.map_none, under_pure]) (h.dropped' n g.gid a.i (handle b))
    | some y =>
      obtain ⟨hd', T, cms, sum, ctx, msg, rfl, y⟩ := decode_reveal hd
      obtain rfl : handle b = hd' := reveal_handle y
      have h3 := h2 _ _ _ _ _ _ y
      have st {δ : Type} (t : δ) := step_reveal O g a t (m.kept n) (handle b) T cms sum ctx msg y.1 y.2.1
      simp only [show (m.kept n).committed (handle b) = _ from hv, Option.elim_some, el] at st
      have dead (hr : ∃ w, Refuses r w) (st' : Store φ κ) (e4 : step O g a τ.2 (.reveal (handle b) T cms sum ctx msg) (m.kept n) = (none, st', []))
          (e5 : st' = m.kept n ∨ st' = { m.kept n with committed := update (m.kept n).committed (handle b) none }) :
          Keeps O L vk τ (.pair n b u c e) s l f m := by
        obtain ⟨_, _, rfl, -⟩ := hr
        by_cases ap : Approves u c e T ctx msg
        · exact .of τ (r := none) (by simp only [serve, e1, Option.elim_some, c0, er, bind_tc_ok])
            (by simp only [front, e3, Option.bind_some, hd, Option.map_eq_map, Option.map_some, ap, d, t2, l128, and_self, if_true,
              under_bind, at_request O τ m n _ g a e2]; rw [e4]; rfl) (h.dropped n g.gid a.i (handle b) st' e5)
        · exact .of τ (r := none) (by simp only [serve, e1, Option.elim_some, c0, er, bind_tc_ok])
            (by simp only [front, e3, Option.bind_some, hd, Option.map_eq_map, Option.map_some, ap, false_and, if_false, under_pure])
            (h.dropped' n g.gid a.i (handle b))
      by_cases set : v.2.1 = T
      swap
      · rw [if_pos (.inr (Ne.symm set))] at h3
        exact dead ⟨_, h3⟩ _ ((st _).trans (if_neg set)) (.inl rfl)
      rw [if_neg (by simp [set])] at h3; simp only [if_pos set] at st
      by_cases own : cms a.i = v.1.commit
      swap
      · rw [if_pos own] at h3
        exact dead ⟨_, h3⟩ _ ((st _).trans (if_neg own)) (.inr rfl)
      rw [if_neg (not_not.2 own)] at h3; simp only [if_pos own] at st
      obtain ⟨⟨q, other⟩, rfl, hq, ho⟩ := h3
      dsimp only at hq ho
      have dv : other.deref.val = other.val := by simp [alloc.vec.Vec.deref]
      have lo : other.deref.length = 128 := by
        have := congrArg List.length ho; simp only [Rust.bytes_length, List.length_drop] at this
        show other.deref.val.length = 128; rw [dv, this]; have : b.val.length = b.length := rfl; omega
      obtain ⟨o, er', h4, h5⟩ := pairing_spec (S (m.kept n)) hq hv u c e other.deref t2 lo
      by_cases ap : Approves u c e T ctx msg
      swap
      · obtain rfl := h4 ap
        exact .of τ (r := none) (by simp only [serve, e1, Option.elim_some, c0, er, bind_tc_ok, hd, er', if_neg ap])
          (by simp only [front, e3, Option.bind_some, hd, Option.map_eq_map, Option.map_some, ap, false_and, if_false, under_pure])
          (h.dropped' n g.gid a.i (handle b))
      generalize hz : named O g T cms sum ctx msg (l n (handle b)) = z at st
      have zS : z.S = T := by rw [← hz]; rfl
      have zb : bare (sessionOf O g T cms sum ctx msg (l n (handle b))) = z := by rw [← hz]; rfl
      have zs : (sessionOf O g T cms sum ctx msg (l n (handle b))).ssid = z.ssid := by rw [← hz]; rfl
      generalize valueOf O a v.1 T z.ssid = w at st
      replace h5 := h5 ap w (by rw [st]; rfl)
      rw [st, dv, ho] at h5
      generalize hx : early a.i w ((bytes b.val).drop (b.length - 128)) = x' at h5
      generalize hs' : (⟨(m.kept n).offered, update (m.kept n).committed (handle b) none, update (m.kept n).revealed (handle b)
        (some (v.1, sessionOf O g T cms sum ctx msg (l n (handle b))))⟩ : Store φ κ) = st' at st h5
      have sg := step_sign O g a τ.2 st' (handle b) x'.1 x'.2
      rw [show st'.revealed (handle b) = some (v.1, sessionOf O g T cms sum ctx msg (l n (handle b))) by rw [← hs']; exact update_self ..,
        Option.elim_some, zb, zs, show ({ st' with revealed := update st'.revealed (handle b) none } : Store φ κ) = ⟨(m.kept n).offered,
          update (m.kept n).committed (handle b) none, update (m.kept n).revealed (handle b) none⟩ by rw [← hs']; simp only [update_idem]] at sg
      dsimp only at h5
      generalize (step O g a () (.sign (handle b) x'.1 x'.2) st').1 = y' at h5 sg
      have h6 := h.step n g.gid a.i [.bind T z.ssid (format ctx msg)]
        (k := ⟨(s.kept n).offered, update (s.kept n).committed (handle b) none, update (s.kept n).revealed (handle b) none, (s.kept n).flagged⟩)
        (st := ⟨(m.kept n).offered, update (m.kept n).committed (handle b) none, update (m.kept n).revealed (handle b) none⟩)
        (f' := f) rfl rfl rfl (fun _ _ => ⟨rfl, rfl⟩) ⟨k.1, k.2.both _, k.3.both _⟩
      have e' : under O τ (front vk (.inr (.pair n b u c e)) f) m = ((y'.map fun y => valueBytes a.i T w ++ shown (fun _ => true) y,
          y'.elim f fun y => f.hold n (handle b) y), after (after m n g.gid a.i ⟨(m.kept n).offered, update (m.kept n).committed (handle b) none,
            update (m.kept n).revealed (handle b) none⟩ [.bind T z.ssid (format ctx msg)]) n g.gid a.i
            ⟨(m.kept n).offered, update (m.kept n).committed (handle b) none, update (m.kept n).revealed (handle b) none⟩
            (y'.elim [] fun y => [.answer z.ssid (answered O g z x'.1 (answerBytes y))])) := by
        simp only [front, e3, Option.bind_some, hd, Option.map_eq_map, Option.map_some, ap, d, t2, l128, and_self, if_true,
          under_bind, at_request O τ m n _ g a e2]
        rw [st]; simp only [Option.elim_some, under_map]
        erw [hx]
        rw [at_request O τ (after m n g.gid a.i _ _) n _ g a e2, show (after m n g.gid a.i st' _).kept n = st' from update_self .., sg]
        simp only [after, update_idem]
      cases y' with
      | none =>
        obtain rfl : o = none := h5
        refine .of τ (l' := l) (by simp only [serve, e1, Option.elim_some, c0, er, bind_tc_ok, hd, er', if_pos ap, ap.2.1, ap.2.2, hz]; rfl) e' ?_
        simpa only [after, update_idem, Option.elim_none, List.map_nil, List.nil_append] using h6
      | some y' =>
        obtain ⟨out, next, rfl, h7, h8⟩ := h5
        have o2 := answered_early (O := O) (g := g) (c := z) (zS ▸ y.1) t2 w ((bytes b.val).drop (b.length - 128)) out.val _ (zS ▸ h7)
        rw [hx, answered_shown] at o2
        refine .of τ (l' := l) (by simp only [serve, e1, Option.elim_some, c0, er, bind_tc_ok, hd, er', ap.2.1, ap.2.2, hz, o2]; rw [h7]; rfl) e' ?_
        refine h6.move n g.gid a.i _ (l' := l) (f' := f.hold n (handle b) y') rfl rfl rfl (fun _ _ => ⟨rfl, rfl⟩) ?_ (hold_other f n _ _) ?_
          fun _ _ => rfl
        · have := h6.kept n
          simp only [after, update_self] at this
          exact ⟨this.1, this.2, this.3⟩
        · rw [hold_self]; exact (h.held n).swap _ (h8.mono fun _ _ a => at_of hp e2 a)
end Rime.Tie.Gated.Play
