import Refine.RimeSeeded.Proof.GameSession
/-! # Reveal, Sign and Respond keep the relation -/
noncomputable section
namespace Rime.Tie.Seeded.Play
attribute [local instance] flagsForm
open Classical Function Aeneas Aeneas.Std Result Rust rime
open Common hiding fixed
open Rime.Encoding hiding entryBytes publicBytes
open Rime.Estimates.Masked (Wraps Req Session Flagged Link)
open Rime.Estimates.Repair (Plain.step Plain.sign Plain.give Plain.rebox)
open Rime.Estimates.Repair.Model (seen once)
attribute [local irreducible] keyCheck accept gaussianSample
variable {φ : Fns} {ρ : Estimates.Row} {κ : Tie.Caps ρ.n} [X : rime.Ext] {O : Oracles (ρ := ρ.toRow) φ κ}
  {D : Description (G φ κ) → Slice U8} {K : Description (G φ κ) → KeyLinks φ κ} {L : Description (G φ κ) → Links φ κ} {vk : Identities φ κ}
  {s : State φ κ} {f : Front φ κ} {m : Outer φ κ} {d : ℕ} (τ : Fresh)

omit X in
theorem handle_of {b : Slice U8} {l : Bytes} {i : Fin ρ.n} {hd S cms sum ctx msg} (h : IsReveal (φ := φ) (κ := κ) i l (.reveal hd S cms sum ctx msg))
    (e : l <+: bytes b.val) : handle b = hd := by
  obtain ⟨r, e⟩ := e
  exact handle_eq (rest := _) (by rw [← e, h.2.2, revealBytes]; simp only [List.append_assoc]; rfl)
omit X in
theorem read_cases {i : Fin ρ.n} {l : Bytes} (o : Option (Req ρ (world φ κ))) (h : decode (ReadsReveal (φ := φ) (κ := κ) i l) = o) :
    (o = none ∧ ∀ y, ¬ IsReveal (φ := φ) (κ := κ) i l y) ∨ ∃ hd S cms sum ctx msg, o = some (.reveal hd S cms sum ctx msg) ∧
      IsReveal (φ := φ) (κ := κ) i l (.reveal hd S cms sum ctx msg) := by
  cases o with
  | none => exact .inl ⟨rfl, reveal_none h⟩
  | some y => have := (decode_some h).1; cases y <;> first | exact this.elim | exact .inr ⟨_, _, _, _, _, _, rfl, this⟩
variable (E : Meets O D K L) (h : Sim O K L vk s f m)
include h E
theorem keeps_respond (n b) : Keeps O K L vk d τ (.respond n b) s f m := by
  have k0 := (h.kept n).4 (handle b)
  have gone (w) := (h.kept n).set3 (handle b) (y := none) (l := false) w rfl
  have left := gone ((m.kept n).flagged (handle b))
  rw [update_eq_self] at left
  cases hk : (s.kept n).flagged (handle b) with
  | none =>
    rw [hk] at k0
    refine .of τ (r := none) (s' := s) (by simp only [serve, hk, Option.elim_none]; cases s.processes[n]? <;> rfl)
      (by simp only [front, show f.live n 3 (handle b) = false from k0, under_pure]; rfl) ?_
    have := h.drop n 0 κ.h 3 (handle b) left
    rwa [← hk, update_eq_self, note_nil] at this
  | some c =>
    rw [hk] at k0
    obtain ⟨el, ⟨v, z⟩, k1, salt, k2⟩ := k0
    obtain ⟨-, e2, -⟩ | ⟨x, g, a, p, o', e1, e2, e3, e4, hp, -, -, S⟩ := h.process E n
    · cases hk.symm.trans (h.empty e2 _).2.2.2
    replace k2 := k2.get hp e2
    obtain ⟨rfl, k2⟩ := k2
    obtain ⟨r, e, h1, h2⟩ := WP.spec_imp_exists (S.respond c _ z b k2)
    have sv : serve O d τ.1 τ.2 (.respond n b) s = match (generalizing := false) r with
        | .Ok out => ok (bytes out.val, s.note n { s.kept n with flagged := update (s.kept n).flagged (handle b) none } g.gid a.i [])
        | .Err _ => ok (none, s.note n { s.kept n with flagged := update (s.kept n).flagged (handle b) none } g.gid a.i []) := by
      simp only [serve, e1, hk, Option.elim_some, e, bind_tc_ok]; rfl
    cases hd : decode fun want : Fin ρ.K → Bool => bytes b.val = (handle b).bytes ++ flagBytes want with
    | none =>
      obtain ⟨w, rfl, -⟩ := h1 fun hd' want c => decode_none hd want (by rw [handle_eq c]; exact c)
      exact .of τ sv (by simp only [front, hd]; split <;> first | rfl | contradiction) (h.drop n g.gid a.i 3 _ left)
    | some want =>
      have h3 := h2 _ want (decode_some (P := fun want : Fin ρ.K → Bool => bytes b.val = (handle b).bytes ++ flagBytes want) hd)
      have fr : under O d τ (front vk (.inr (.respond n b)) f) m = ((Option.map responsesBytes
          (step O g a () (.answer (handle b) want) ⟨none, some ((handle b, salt), .flagged z)⟩).1, f.put n 3 (handle b) false),
            after m n g.gid a.i { m.kept n with flagged := update (m.kept n).flagged (handle b) none } []) := by
        simp only [front, hd, el]; erw [under_send]
        rw [at_request O d τ m n _ g a e2]; dsimp only; rw [step_answer O g a _ (u := (handle b, salt)) k1]
      generalize (step O g a () _ _).1 = y at h3 fr
      have h' := h.mark n g.gid a.i 3 _ false [] (gone none)
      cases y with
      | none => obtain ⟨w, rfl, -⟩ := h3; exact .of τ sv fr h'
      | some y => obtain ⟨out, rfl, a⟩ := h3; exact .of τ sv (fr.trans (by rw [show bytes out.val = _ from a]; rfl)) h'
omit E X in
/-- Sign on a revealed state of the model, where the code and the front have dropped theirs. -/
theorem signed {n hd salt z sd head g a p r} (hp : m.description = some p) (e2 : m.processes[n]? = some (g, a))
    (k1 : (m.kept n).revealed hd = some (valuesAt O g a (hd, salt), z)) (k2 : (s.kept n).revealed hd = none)
    (hr : OnSeeds O (L p) g a (hd, salt) z sd head r) :
    let y := answerAt O d τ (.request n (.sign hd sd)) m
    match (generalizing := false) r with
    | .Ok (next, out) => ∃ w, y.1 = some w ∧ bytes out.val = head ++ flagBytes w ∧ Sim O K L vk
        (s.note n { s.kept n with flagged := update (s.kept n).flagged hd next } g.gid a.i [.answer z.ssid (answered O g z sd (flagBytes w))])
        (f.put n 3 hd true) y.2
    | .Err _ => y.1 = none ∧ Sim O K L vk s f y.2 := by
  intro y
  have e : y = _ := at_request O d τ m n _ g a e2
  dsimp only at e
  have off : f.live n 2 hd = false := by have := (h.kept n).3 hd; rwa [k2] at this
  have gone := (h.kept n).drop2 hd none
  rw [show update (s.kept n).revealed hd none = (s.kept n).revealed by rw [← k2, update_eq_self],
    show put (f.live n) 2 hd false = f.live n by rw [put, ← off, update_eq_self, update_eq_self]] at gone
  obtain ⟨a1, a2⟩ := step_sign O g a τ.2 (u := (hd, salt)) k1 sd
  dsimp only [OnSeeds] at hr a1 a2
  generalize step O g a () _ _ = v at hr a1 a2
  obtain ⟨_ | w, v2, v3⟩ := v
  · obtain ⟨_, rfl, -⟩ := hr
    rw [a1 rfl] at e
    have := h.move n g.gid a.i [] (f' := f) rfl rfl rfl (fun _ _ => ⟨rfl, rfl⟩) gone
    rw [note_nil] at this
    exact ⟨by rw [e], by rw [e]; exact this⟩
  · obtain ⟨⟨next, out⟩, rfl, b1, u, b2, b3⟩ := hr
    rw [a2 w rfl u b2] at e
    exact ⟨w, by rw [e], b1, by
      rw [e]; exact h.mark n g.gid a.i 3 hd true _ (gone.set3 hd (y := some next) _ ⟨rfl, _, rfl, salt, at_of hp e2 ⟨rfl, b3⟩⟩)⟩
theorem keeps_sign (n b) : Keeps O K L vk d τ (.sign n b) s f m := by
  have k0 := (h.kept n).3 (handle b)
  have left := (h.kept n).drop2 (handle b) ((m.kept n).revealed (handle b))
  rw [update_eq_self] at left
  cases hk : (s.kept n).revealed (handle b) with
  | none =>
    rw [hk] at k0
    refine .of τ (r := none) (s' := s) (by simp only [serve, hk, Option.elim_none]; cases s.processes[n]? <;> rfl)
      (by simp only [front, show f.live n 2 (handle b) = false from k0, under_pure]; rfl) ?_
    have := h.drop n 0 κ.h 2 (handle b) left
    rwa [← hk, update_eq_self, note_nil] at this
  | some c =>
    rw [hk] at k0
    obtain ⟨c, z⟩ := c
    obtain ⟨el, k3, v, k1, salt, k2⟩ := k0
    obtain ⟨-, e2, -⟩ | ⟨x, g, a, p, o', e1, e2, e3, e4, hp, -, -, S⟩ := h.process E n
    · cases hk.symm.trans (h.empty e2 _).2.2.1
    replace k2 := k2.get hp e2
    obtain ⟨rfl, k2⟩ := k2
    obtain ⟨r, e, h1, h2⟩ := WP.spec_imp_exists (S.flag c _ z b k2)
    have h' := h.drop n g.gid a.i 2 _ left
    cases hd : decode (ReadsSign (handle b) z.S (bytes b.val)) with
    | none =>
      obtain ⟨w, rfl, -⟩ := h1 fun l => by
        obtain ⟨sd, c⟩ := sign_decodes (b := bytes b.val) (by simpa using l) z.S
        exact sign_none hd sd c
      exact .of τ (by simp only [serve, e1, hk, Option.elim_some, e, bind_tc_ok]; rfl)
        (by simp only [front, show f.signers n (handle b) = some z.S from k3, Option.bind_some, hd]; split <;> first | rfl | contradiction) h'
    | some sd =>
      have h3 := h2 _ sd (decode_some hd).1
      rw [if_neg (not_not.2 rfl)] at h3
      have := signed (d := d) τ h' hp e2 k1 (by simp only [State.note, update_self]) h3
      have fr : under O d τ (front vk (.inr (.sign n b)) f) m = (fun y : Option (Fin ρ.K → Bool) × Outer φ κ => ((y.1.map flagBytes,
          y.1.elim (f.put n 2 (handle b) false) fun _ => (f.put n 2 (handle b) false).put n 3 (handle b) true), y.2))
          (answerAt O d τ (.request n (.sign (handle b) sd)) m) := by
        simp only [front, show f.signers n (handle b) = some z.S from k3, Option.bind_some, hd, el]; rfl
      generalize answerAt O d τ _ m = y at this fr
      obtain ⟨y, m'⟩ := y
      obtain ⟨next, out⟩ | w := r
      · obtain ⟨w, rfl, a1, a2⟩ := this
        rw [List.nil_append] at a1
        refine .of τ (by simp only [serve, e1, hk, Option.elim_some, e, bind_tc_ok, hd]; rw [a1]; rfl) fr ?_
        simpa only [State.note, update_idem, update_self, List.map_nil, List.nil_append, Option.elim_some] using a2
      · obtain ⟨rfl, a2⟩ := this
        exact .of τ (by simp only [serve, e1, hk, Option.elim_some, e, bind_tc_ok]; rfl) fr a2
omit E X in
theorem uncommitted (n hd) : KeptIs O L m n { s.kept n with committed := update (s.kept n).committed hd none } (m.kept n)
    (put (f.live n) 1 hd false) (f.signers n) := by
  simpa only [update_eq_self] using (h.kept n).set1 hd (y := none) (l := false) ((m.kept n).committed hd) rfl
omit E X in
theorem no_commitment {n hd} (hk : (s.kept n).committed hd = none) : f.live n 1 hd = false ∧ Sim O K L vk s (f.put n 1 hd false) m := by
  have k0 := (h.kept n).2 hd
  rw [hk] at k0
  have := h.drop n 0 κ.h 1 hd (uncommitted h n hd)
  rw [← hk, update_eq_self, note_nil] at this
  exact ⟨k0, this⟩
theorem keeps_reveal (n b u c e₀) : Keeps O K L vk d τ (.reveal n b u c e₀) s f m := by
  cases hk : (s.kept n).committed (handle b) with
  | none =>
    obtain ⟨no, h'⟩ := no_commitment h hk
    refine .of τ (r := none) (by simp only [serve, hk, Option.elim_none]; cases s.processes[n]? <;> rfl) ?_ h'
    simp only [front]; split
    · rename_i hd' T cms sum ctx msg e
      obtain ⟨i, -, e⟩ := Option.bind_eq_some_iff.1 e
      rw [if_neg fun c => by rw [← handle_of (decode_some e).1 List.prefix_rfl, no] at c; cases c.1]; rfl
    · rfl
  | some w =>
    have k0 := (h.kept n).2 (handle b)
    have gone := (h.kept n).set1 (handle b) (y := none) (l := false) none rfl
    rw [hk] at k0
    obtain ⟨el, v, k1, salt, k2⟩ := k0
    obtain ⟨-, e2, -⟩ | ⟨x, g, a, p, o', e1, e2, e3, e4, hp, -, -, S⟩ := h.process E n
    · cases hk.symm.trans (h.empty e2 _).2.1
    replace k2 := k2.get hp e2
    obtain ⟨rfl, k2⟩ := k2
    obtain ⟨r, e, h1, h2⟩ := WP.spec_imp_exists (S.read w _ b k2)
    have h' := h.drop n g.gid a.i 1 _ (uncommitted h n (handle b))
    generalize hd : decode (ReadsReveal (φ := φ) (κ := κ) a.i (bytes b.val)) = o
    obtain ⟨rfl, no⟩ | ⟨hd', T, cms, sum, ctx, msg, rfl, is⟩ := read_cases o hd
    · obtain ⟨_, rfl, -⟩ := h1 no
      exact .of τ (by simp only [serve, e1, hk, Option.elim_some, e, bind_tc_ok]; rfl) (by simp only [front, e3, Option.bind_some, hd]; rfl) h'
    obtain rfl := handle_of is List.prefix_rfl
    have h3 := h2 _ _ _ _ _ _ is
    have can := link_reveal O g a (handle b, salt) T cms sum ctx msg is.1 is.2.1
    rw [if_neg (not_not.2 rfl), can] at h3
    have fr (ap : Approves u c e₀ T ctx msg) : under O d τ (front vk (.inr (.reveal n b u c e₀)) f) m =
        if cms a.i = (valuesAt O g a (handle b, salt)).commit then
          ((some (valuesAt O g a (handle b, salt)).sd.bytes, { (f.put n 1 (handle b) false).put n 2 (handle b) true with
              signers := update f.signers n (update (f.signers n) (handle b) T) }),
            after m n g.gid a.i ⟨(m.kept n).offered, update (m.kept n).committed (handle b) none, update (m.kept n).revealed (handle b)
              (some (valuesAt O g a (handle b, salt), named O g T cms sum ctx msg)), (m.kept n).flagged⟩
              [.bind T (named O g T cms sum ctx msg).ssid (format ctx msg)])
        else ((none, f.put n 1 (handle b) false), after m n g.gid a.i { m.kept n with committed := update (m.kept n).committed (handle b) none } []) := by
      simp only [front, e3, Option.bind_some, hd]; rw [if_pos ⟨el, ap⟩]; erw [under_send]
      rw [at_request O d τ m n _ g a e2]; dsimp only
      rw [step_reveal O g a _ k1 T cms sum ctx msg is.1 is.2.1]
      split <;> rfl
    have fr' (ap : ¬ Approves u c e₀ T ctx msg) : under O d τ (front vk (.inr (.reveal n b u c e₀)) f) m = ((none, f.put n 1 (handle b) false), m) := by
      simp only [front, e3, Option.bind_some, hd]; rw [if_neg fun c => ap c.2]; rfl
    by_cases c1 : cms a.i = (valuesAt O g a (handle b, salt)).commit
    swap
    · rw [if_neg c1] at h3
      obtain ⟨_, rfl, -⟩ := h3
      have sv : serve O d τ.1 τ.2 (.reveal n b u c e₀) s = ok (none, s.note n
          { s.kept n with committed := update (s.kept n).committed (handle b) none } g.gid a.i []) := by
        simp only [serve, e1, hk, Option.elim_some, e, bind_tc_ok]
      by_cases ap : Approves u c e₀ T ctx msg
      exacts [.of τ sv ((fr ap).trans (if_neg c1)) (h.mark n g.gid a.i 1 _ false [] gone), .of τ sv (fr' ap) h']
    rw [if_pos c1] at h3 can
    obtain ⟨q, rfl, hq⟩ := h3
    obtain ⟨r, e', hr⟩ := WP.spec_imp_exists (S.reveal q salt _ T cms sum ctx msg (arr 64#usize g.gid) u c e₀ hq)
    have gk : dig (arr 64#usize g.gid) = g.gid := fixed_arr 64#usize _
    by_cases ap : Approves u c e₀ T ctx msg
    swap
    · rw [if_pos (.inr ap)] at hr; obtain ⟨_, rfl, -⟩ := hr
      exact .of τ (by simp only [serve, e1, hk, Option.elim_some, e, bind_tc_ok, hd, e']) (fr' ap) h'
    rw [if_neg (not_or.2 ⟨not_not.2 gk, not_not.2 ap⟩), show step O g a () (.reveal (handle b) T cms sum ctx msg) _ = _ from can] at hr
    obtain ⟨_, ⟨⟩, _, ⟨⟩, ⟨next, out⟩, rfl, a1, a2⟩ := hr
    refine .of τ (by simp only [serve, e1, hk, Option.elim_some, e, bind_tc_ok, hd, e', ap.2.1, ap.2.2]; rw [a1]) ((fr ap).trans (if_pos c1)) ?_
    refine h.move n g.gid a.i _ rfl rfl rfl (fun _ e => ⟨(put_other _ n 2 _ _ e).trans (put_other _ n 1 _ _ e), update_of_ne e ..⟩) ?_
    dsimp only; rw [put_self, put_self, update_self]
    exact gone.set2 (handle b) (y := some (next, _)) _ _ ⟨rfl, rfl, _, rfl, salt, at_of hp e2 ⟨rfl, a2⟩⟩
theorem keeps_pair (n b u c e₀) : Keeps O K L vk d τ (.pair n b u c e₀) s f m := by
  cases hk : (s.kept n).committed (handle b) with
  | none =>
    obtain ⟨no, h'⟩ := no_commitment h hk
    refine .of τ (r := none) (by simp only [serve, hk, Option.elim_none]; cases s.processes[n]? <;> rfl) ?_ h'
    simp only [front]; split
    · rename_i i hd' T cms sum ctx msg e
      obtain ⟨j, -, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨y, e, ⟨⟩⟩ := Option.map_eq_some_iff.1 e
      rw [if_neg fun c => by rw [← handle_of (decode_some e).1 (List.take_prefix ..), no] at c; cases c.1]; rfl
    · rfl
  | some w =>
    have k0 := (h.kept n).2 (handle b)
    have gone := (h.kept n).set1 (handle b) (y := none) (l := false) none rfl
    rw [hk] at k0
    obtain ⟨el, v, k1, salt, k2⟩ := k0
    obtain ⟨-, e2, -⟩ | ⟨x, g, a, p, o', e1, e2, e3, e4, hp, -, -, S⟩ := h.process E n
    · cases hk.symm.trans (h.empty e2 _).2.1
    replace k2 := k2.get hp e2
    obtain ⟨rfl, k2⟩ := k2
    obtain ⟨r, e, hr⟩ := WP.spec_imp_exists (S.readPair w _ b k2)
    have h' := h.drop n g.gid a.i 1 _ (uncommitted h n (handle b))
    generalize hd : decode (ReadsReveal (φ := φ) (κ := κ) a.i ((bytes b.val).take (b.length - 48))) = o
    by_cases two : ρ.t ≠ 2 ∨ b.length < 48
    · rw [if_pos two] at hr; obtain ⟨_, rfl, -⟩ := hr
      refine .of τ (by simp only [serve, e1, hk, Option.elim_some, e, bind_tc_ok]; rfl) ?_ h'
      simp only [front]; split
      · rw [if_neg fun c => by omega]; rfl
      · rfl
    rw [if_neg two] at hr
    obtain ⟨h1, h2⟩ := hr
    obtain ⟨rfl, no⟩ | ⟨hd', T, cms, sum, ctx, msg, rfl, is⟩ := read_cases o hd
    · obtain ⟨_, rfl, -⟩ := h1 no
      exact .of τ (by simp only [serve, e1, hk, Option.elim_some, e, bind_tc_ok]; rfl) (by simp only [front, e3, Option.bind_some, hd]; rfl) h'
    obtain rfl := handle_of is (List.take_prefix ..)
    have h3 := h2 _ _ _ _ _ _ is
    have can := link_reveal O g a (handle b, salt) T cms sum ctx msg is.1 is.2.1
    rw [if_neg (not_not.2 rfl), can] at h3
    set z := named O g T cms sum ctx msg with hz
    set own := (valuesAt O g a (handle b, salt)).sd with ho
    set sd : Fin ρ.n → Seed := fun j => if j = a.i then own else fixed 48 (b.val.drop (b.length - 48)) with hsd
    set m1 := after m n g.gid a.i ⟨(m.kept n).offered, update (m.kept n).committed (handle b) none, update (m.kept n).revealed (handle b)
      (some (valuesAt O g a (handle b, salt), z)), (m.kept n).flagged⟩ [.bind T z.ssid (format ctx msg)] with hm
    have fr (ap : Approves u c e₀ T ctx msg) : under O d τ (front vk (.inr (.pair n b u c e₀)) f) m =
        if cms a.i = (valuesAt O g a (handle b, salt)).commit then
          (fun y : Option (Fin ρ.K → Bool) × Outer φ κ => ((y.1.map fun f => own.bytes ++ flagBytes f,
            y.1.elim ((f.put n 1 (handle b) false).put n 2 (handle b) false) fun _ =>
              ((f.put n 1 (handle b) false).put n 2 (handle b) false).put n 3 (handle b) true), y.2))
            (answerAt O d τ (.request n (.sign (handle b) sd)) m1)
        else ((none, f.put n 1 (handle b) false), after m n g.gid a.i { m.kept n with committed := update (m.kept n).committed (handle b) none } []) := by
      simp only [front, e3, Option.bind_some, hd, Option.map_eq_map, Option.map_some]
      rw [if_pos ⟨el, ap, by omega, by omega⟩]; erw [under_then]
      rw [at_request O d τ m n _ g a e2]; dsimp only
      rw [step_reveal O g a _ k1 T cms sum ctx msg is.1 is.2.1]
      split <;> rfl
    have fr' (ap : ¬ Approves u c e₀ T ctx msg) : under O d τ (front vk (.inr (.pair n b u c e₀)) f) m = ((none, f.put n 1 (handle b) false), m) := by
      simp only [front, e3, Option.bind_some, hd, Option.map_eq_map, Option.map_some]
      rw [if_neg fun c => ap c.2.1]; rfl
    by_cases c1 : cms a.i = (valuesAt O g a (handle b, salt)).commit
    swap
    · rw [if_neg c1] at h3
      obtain ⟨_, rfl, -⟩ := h3
      have sv : serve O d τ.1 τ.2 (.pair n b u c e₀) s = ok (none, s.note n
          { s.kept n with committed := update (s.kept n).committed (handle b) none } g.gid a.i []) := by
        simp only [serve, e1, hk, Option.elim_some, e, bind_tc_ok]
      by_cases ap : Approves u c e₀ T ctx msg
      exacts [.of τ sv ((fr ap).trans (if_neg c1)) (h.mark n g.gid a.i 1 _ false [] gone), .of τ sv (fr' ap) h']
    rw [if_pos c1] at h3 can
    obtain ⟨⟨q, other⟩, rfl, hq, hb⟩ := h3
    obtain ⟨r, e', hr⟩ := WP.spec_imp_exists (S.flagPair q salt _ T cms sum ctx msg (arr 64#usize g.gid) u c e₀ other.deref hq)
    have gk : dig (arr 64#usize g.gid) = g.gid := fixed_arr 64#usize _
    have eo : other.val = b.val.drop (b.length - 48) := Rust.bytes_injective (hb.trans (bytes_drop ..).symm)
    rw [if_neg (by
      rw [not_or] at two ⊢
      refine ⟨two.1, not_not.2 ?_⟩
      show other.deref.val.length = 48
      rw [show other.deref.val = other.val by simp [alloc.vec.Vec.deref], eo, List.length_drop]
      have := two.2; simp only [Slice.length] at this ⊢; omega)] at hr
    by_cases ap : Approves u c e₀ T ctx msg
    swap
    · rw [if_pos (.inr ap)] at hr; obtain ⟨_, rfl, -⟩ := hr
      exact .of τ (by simp only [serve, e1, hk, Option.elim_some, e, bind_tc_ok, hd, e', if_neg ap]) (fr' ap) h'
    rw [if_neg (not_or.2 ⟨not_not.2 gk, not_not.2 ap⟩), show step O g a () (.reveal (handle b) T cms sum ctx msg) _ = _ from can] at hr
    obtain ⟨_, ⟨⟩, _, ⟨⟩, hr⟩ := hr
    rw [show other.deref.val = other.val by simp [alloc.vec.Vec.deref], eo] at hr
    have h1 : Sim O K L vk _ ((f.put n 1 (handle b) false).put n 2 (handle b) false) m1 :=
      h.move n g.gid a.i [.bind T z.ssid (format ctx msg)] rfl rfl rfl (fun _ e => ⟨(put_other _ n 2 _ _ e).trans (put_other _ n 1 _ _ e), rfl⟩)
        (by rw [put_self, put_self]; exact gone.drop2 (handle b) _)
    have := signed (d := d) τ h1 hp e2 (by simp only [hm, after, update_self]) (by simp only [State.note, update_self]) hr
    have fr := (fr ap).trans (if_pos c1)
    generalize answerAt O d τ _ m1 = y at this fr
    obtain ⟨y, m'⟩ := y
    obtain ⟨next, out⟩ | w := r
    · obtain ⟨w, rfl, a1, a2⟩ := this
      have o1 : fixed 48 out.val = own := by rw [fixed, a1, fix_append]
      have o2 : bytes (out.val.drop 48) = flagBytes w := by rw [bytes_drop, a1, List.drop_left' (length_B _)]
      refine .of τ (by
        simp only [serve, e1, hk, Option.elim_some, e, bind_tc_ok, hd, ← hz, e', ap.2.1, ap.2.2, o1, o2, eo]
        rw [a1]; rfl) fr ?_
      simpa only [State.note, update_self, Option.elim_some] using a2
    · obtain ⟨rfl, a2⟩ := this
      exact .of τ (by simp only [serve, e1, hk, Option.elim_some, e, bind_tc_ok, hd, ← hz, e', if_pos ap, ap.2.1, ap.2.2]; rfl) fr a2
end Rime.Tie.Seeded.Play
