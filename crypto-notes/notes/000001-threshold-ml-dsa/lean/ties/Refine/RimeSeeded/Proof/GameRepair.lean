import Refine.RimeSeeded.Proof.GameKeys
/-! # The calls of repair keep the relation -/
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
theorem word_val (hn : ρ.n ≤ 10) (q : Fin ρ.n) : (word q).val = number (G := G φ κ) q := by
  have := q.isLt
  show (BitVec.ofNat 16 (q.val + 1)).toNat = q.val + 1
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
omit X in
theorem filter_false {α : Type} (o : Option α) : o.filter (fun _ => false) = none := by cases o <;> rfl
omit X in
theorem dig_arr (k : Dig) : dig (arr 64#usize k) = k := fixed_arr 64#usize k
omit X in
theorem number_inj {q q' : Party (G φ κ)} (h : number q = number q') : q = q' := Fin.ext (Nat.succ.inj h)
/-- Process n on the three sides, or on none. -/
theorem Sim.process (E : Meets O D K L) (h : Sim O K L vk s f m) (n : ℕ) :
    (s.processes[n]? = none ∧ m.processes[n]? = none ∧ f.processes[n]? = none) ∨ ∃ x g a p o, s.processes[n]? = some (x, a.i, g, o) ∧
      m.processes[n]? = some (g, a) ∧ f.processes[n]? = some a.i ∧ m.homes[n]? = some o ∧ m.description = some p ∧
      (K p).signer x g a ∧ (K p).seeded x (o.elim m.seed m.devices) ∧ Signs O (L p) x g a := by
  obtain e | ⟨⟨x, i, g, o⟩, ⟨g', a⟩, j, e1, e2, e3, c1, c2, c3, p, hp, hx⟩ := h.processes.cases n
  · exact .inl e
  · dsimp only at c1 c2 c3 hx; subst c1 c2 c3
    exact .inr ⟨x, _, a, p, o, e1, e2, e3, by rw [h.homes, List.getElem?_map, e1]; rfl, hp, hx.1, hx.2, (E p (h.names p hp).1).2.2 x _ a hx.1⟩
variable (hn : ρ.n ≤ 10) (E : Meets O D K L) (h : Sim O K L vk s f m)
include hn E h
theorem keeps_request (k q b) : Keeps O K L vk d τ (.request k q b) s f m := by
  cases hp : m.description with
  | none =>
    exact .of τ (r := none) (by simp only [serve, h.desc, hp, Option.elim_none])
      (by simp only [front, h.desc', hp, Option.bind_none, Option.elim_none, under_pure]) h
  | some p =>
    have e' (y) (hd : decode (ReadsConfirmed p (bytes b.val)) = some y) : under O d τ (front vk (.inr (.request k q b)) f) m =
        ((Option.map (B.bytes (n := 1568)) (answerAt O d τ (.requestRepair k y q) m).1, f), (answerAt O d τ (.requestRepair k y q) m).2) := by
      simp only [front, bind_eq (h.desc'.trans hp), hd, Option.elim_some]; rfl
    have e0 (hd : decode (ReadsConfirmed p (bytes b.val)) = none) : under O d τ (front vk (.inr (.request k q b)) f) m = ((none, f), m) := by
      simp only [front, bind_eq (h.desc'.trans hp), hd, Option.elim_none, under_pure]
    by_cases c : k < d ∧ q ∉ κ.C
    swap
    · refine .of τ (r := none) (by simp only [serve, elim_eq (h.desc.trans hp), if_pos c]) ?_ h
      cases hd : decode (ReadsConfirmed p (bytes b.val)) with
      | none => exact e0 hd
      | some y => rw [e' y hd, at_publish O d τ m k y q p hp]; simp [c]
    obtain ⟨dd, C, -⟩ := E p (h.names p hp).1
    obtain ⟨r, er, h1, h2⟩ := WP.spec_imp_exists (C.confirmed b)
    have rq := C.request (arr 32#usize (s.devices k)) b (word q)
    rw [er, WP.spec_ok] at rq
    obtain ⟨r', e, k1, k2⟩ := WP.spec_imp_exists rq
    have dead {w} (hr : Refuses r w) (hw : checked O p (ReadsConfirmed p (bytes b.val)) = none) :
        serve O d τ.1 τ.2 (.request k q b) s = ok (none, s) := by
      obtain ⟨x, rfl, rfl⟩ := hr
      cases k1 x rfl
      simp only [serve, elim_eq (h.desc.trans hp), if_neg (not_not.2 c), dd, bind_tc_ok, e, hw]
    cases hd : decode (ReadsConfirmed p (bytes b.val)) with
    | none =>
      have : ∃ w, Refuses r w := by
        by_cases c1 : ∀ data rest, data.length < 2 ^ 32 → bytes b.val ≠ confirmedBytes data [rest]
        · exact ⟨_, h1 c1⟩
        push Not at c1
        obtain ⟨data, rest, l, eb⟩ := c1
        have o := h2 data rest l eb
        by_cases c2 : headBytes p <+: data; swap; · exact ⟨_, o.1 c2⟩
        by_cases c3 : ∀ y, ¬ IsRecord p data y; · exact ⟨_, o.2.1 c2 c3⟩
        obtain ⟨y, c3⟩ := Classical.not_forall_not.1 c3
        have := o.2.2 y c3
        dsimp only at this
        revert this; cases run O () (check p y) with
        | none => exact fun a => ⟨_, a⟩
        | some g =>
          rw [Option.elim_some, if_pos fun c4 => decode_none hd y ⟨data, rest, l, eb, c3, c4⟩]
          exact fun a => ⟨_, a⟩
      obtain ⟨w, a1⟩ := this
      exact .of τ (dead a1 (by rw [checked, hd]; rfl)) (e0 hd) h
    | some y =>
      obtain ⟨data, rest, l, eb, c3, c4⟩ := decode_some hd
      have o := (h2 data rest l eb).2.2 y c3
      dsimp only at o
      have e2 := e' y hd
      rw [at_publish O d τ m k y q p hp] at e2
      cases hg : run O () (check p y) with
      | none => rw [hg] at o e2; exact .of τ (dead o (by rw [checked, hd, Option.bind_some, hg])) e2 h
      | some g =>
        rw [hg] at o e2
        rw [Option.elim_some, if_neg (not_not.2 c4)] at o
        simp only [c, Option.filter_some, and_self, not_false_iff, decide_true, if_true, Option.elim_some] at e2
        have h' : Sim O K L vk (s.shows k q g (φ.ek (hk O (.mend (m.devices k) g.gid (.kem (q.val + 1)))))) f
            { m with keys := once m.keys (k, g.gid, q), shown := (g.gid, q, φ.ek (hk O (.mend (m.devices k) g.gid (.kem (q.val + 1))))) :: m.shown } :=
          { h with made := by simp only [State.shows, h.made], shown := by simp only [State.shows, h.shown]
                   kept := fun n => (h.kept n).mono (fun _ a => a) fun _ a => a }
        generalize hb : unnamed _ _ = bad at o
        cases bad with
        | some w =>
          obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hb
          have un : Unacked p g (bytes b.val) := ⟨data, rest, j, l, eb, by simpa using List.find?_some hj⟩
          obtain ⟨x, rfl, ex⟩ := o
          cases k1 x rfl
          cases x <;> try (cases ex; done)
          exact .of τ (by
            simp only [serve, elim_eq (h.desc.trans hp), if_neg (not_not.2 c), dd, bind_tc_ok, e, checked, hd, Option.bind_some, hg, if_pos un]
            rw [h.devices]; rfl) e2 h'
        | none =>
          obtain ⟨x, rfl, hx⟩ := o
          have a := (k2 x g rfl hx).2 q (word_val hn q)
          rw [key_arr, h.devices, show run O () (repairKem (m.devices k) g.gid q) = some _ by simp only [repairKem, run_map, run_H]; rfl] at a
          obtain ⟨⟨gid, ek⟩, rfl, a0, a⟩ := a
          have ek' : fixed 1568 ek.val = φ.ek (hk O (.mend (m.devices k) g.gid (.kem (q.val + 1)))) := by rw [fixed, a]; exact fix_ofFn _
          exact .of τ (by
            simp only [serve, elim_eq (h.desc.trans hp), if_neg (not_not.2 c), dd, bind_tc_ok, e, checked, hd, Option.bind_some, hg, ek',
              if_pos (show dig gid = g.gid from a0)]
            rw [show bytes ek.val = _ from a]; rfl) e2 h'
theorem keeps_give (len : Lengths) (n q ek) : Keeps O K L vk d τ (.give n q ek) s f m := by
  obtain ⟨e1, e2, e3⟩ | ⟨x, g, a, p, o, e1, e2, e3, e4, hp, h1, h2, -⟩ := h.process E n
  · exact .of τ (r := none) (by simp only [serve, e1, Option.elim_none]) (by simp only [front, e3, Option.filter_none, Option.elim_none, under_pure]) h
  obtain ⟨-, C, -⟩ := E p (h.names p hp).1
  obtain ⟨r, e, hr⟩ := WP.spec_imp_exists (C.give x g a _ (arr 64#usize g.gid) (word q) ek (.inl len) h1 h2)
  have idle (c : ek.length ≠ 1568 ∨ q = a.i) : serve O d τ.1 τ.2 (.give n q ek) s = ok (none, s) := by
    rw [if_pos (.inr (.inr (c.imp_right fun c => by rw [word_val (φ := φ) (κ := κ) hn, c])))] at hr
    obtain ⟨_, rfl, -⟩ := hr
    simp only [serve, e1, Option.elim_some, e, bind_tc_ok]
    rw [if_neg (show ¬ (q ∉ κ.C ∧ q ≠ a.i ∧ ek.length = 1568) by tauto), ite_self]
  by_cases l : ek.length = 1568
  swap
  · exact .of τ (idle (.inl l)) (by simp only [front, l, decide_false, filter_false, Option.elim_none, under_pure]) h
  have e' : under O d τ (front vk (.inr (.give n q ek)) f) m = ((Option.map (fun x : Parcel (G φ κ) => le16 (a.i.val + 1) ++ parcelBytes x)
      (answerAt O d τ (.help n q (fixed 1568 ek.val)) m).1, f), (answerAt O d τ (.help n q (fixed 1568 ek.val)) m).2) := by
    simp only [front, e3, Option.filter_some, l, decide_true, if_true, Option.elim_some]; rfl
  rw [at_give O d τ m n q _ g a o e2 e4] at e'
  by_cases own : q = a.i
  · rw [if_neg fun c => c.1 own] at e'; exact .of τ (idle (.inr own)) e' h
  by_cases c : q ∉ κ.C → (g.gid, q, fixed 1568 ek.val) ∈ m.shown
  swap
  · rw [if_neg fun x => c x.2] at e'
    exact .of τ (by simp only [serve, e1, Option.elim_some, h.shown]; rw [if_pos (by tauto)]; rfl) e' h
  rw [if_pos ⟨own, c⟩] at e'
  rw [if_neg (by
    rw [word_val (φ := φ) (κ := κ) hn, dig_arr]
    exact fun a => a.elim (fun a => a q rfl) fun a => a.elim (fun a => a rfl) fun a => a.elim (fun a => a l) fun a => own (number_inj a))] at hr
  have hr := hr q (word_val hn q)
  have h' : Sim O K L vk (if q ∉ κ.C ∧ q ≠ a.i ∧ ek.length = 1568 then { s with helped := once s.helped (o, g.gid, a.i, q, fixed 1568 ek.val) } else s) f
      { m with helped := if q ∉ κ.C then once m.helped (o, g.gid, a.i, q, fixed 1568 ek.val) else m.helped } := by
    by_cases b : q ∉ κ.C
    · rw [if_pos ⟨b, own, l⟩, if_pos b]
      exact { h with helped := by rw [h.helped], kept := fun n => (h.kept n).mono (fun _ a => a) fun _ a => a }
    · rw [if_neg fun x => b x.1, if_neg b]; exact h
  have go : ¬ (q ∉ κ.C ∧ q ≠ a.i ∧ (g.gid, q, fixed 1568 ek.val) ∉ s.shown) := by rw [h.shown]; tauto
  cases ho : run O () (Plain.give (o.elim m.seed m.devices) g.gid q a (fixed 1568 ek.val)) with
  | none =>
    rw [ho] at hr e'; obtain ⟨_, rfl, -⟩ := hr
    exact .of τ (by simp only [serve, e1, Option.elim_some, if_neg go, e, bind_tc_ok]; rfl) e' h'
  | some y =>
    rw [ho] at hr e'; obtain ⟨out, rfl, a⟩ := hr
    exact .of τ (by simp only [serve, e1, Option.elim_some, if_neg go, e, bind_tc_ok]; rw [show bytes out.val = _ from a]; rfl) e' h'
theorem keeps_take (k q b v) : Keeps O K L vk d τ (.take k q b v) s f m := by
  cases hp : m.description with
  | none =>
    exact .of τ (r := none) (by simp only [serve, h.desc, hp, Option.elim_none])
      (by simp only [front, h.desc', hp, Option.bind_none, Option.filter_none, Option.elim_none, under_pure]) h
  | some p =>
    obtain ⟨dd, C, -⟩ := E p (h.names p hp).1
    obtain ⟨r, e, hr⟩ := WP.spec_imp_exists (C.take (arr 32#usize (s.devices k)) b
      (arr 64#usize ((checked O p (IsRecord p (bytes b.val))).elim 0 (·.gid))) (word q) v)
    have dead (hr : ∃ w, Refuses r w) (no : (checked O p (IsRecord p (bytes b.val))).filter (fun _ => v.length ≤ ρ.n) = none) :
        serve O d τ.1 τ.2 (.take k q b v) s = ok (none, s) := by
      obtain ⟨_, w, rfl, -⟩ := hr
      simp only [serve, elim_eq (h.desc.trans hp), dd, bind_tc_ok, e, no, Option.elim_none, ite_self]
    cases hd : decode (IsRecord p (bytes b.val)) with
    | none =>
      exact .of τ (dead (not_record hr hd) (by rw [checked, hd]; rfl))
        (by simp only [front, bind_eq (h.desc'.trans hp), hd, Option.filter_none, Option.elim_none, under_pure]) h
    | some y =>
      have hr := hr.2.2 y (decode_some hd)
      dsimp only at hr
      have ch : checked O p (IsRecord p (bytes b.val)) = run O () (check p y) := by rw [checked, hd]; rfl
      by_cases l : v.length ≤ ρ.n
      swap
      · refine .of τ (dead ?_ (by simp only [l, decide_false, filter_false]))
          (by simp only [front, l, decide_false, filter_false, Option.elim_none, under_pure]) h
        revert hr; cases run O () (check p y) with
        | none => exact fun a => ⟨_, a⟩
        | some g => rw [Option.elim_some, if_pos (.inr (.inr (not_le.1 l)))]; exact fun a => ⟨_, a⟩
      have e' : under O d τ (front vk (.inr (.take k q b v)) f) m =
          ((Option.map boxBytes (answerAt O d τ (.restore k y q ((owned v.val).filterMap (parcelOf q))) m).1, f),
            (answerAt O d τ (.restore k y q ((owned v.val).filterMap (parcelOf q))) m).2) := by
        simp only [front, bind_eq (h.desc'.trans hp), hd, Option.filter_some, l, decide_true, if_true, Option.elim_some]; rfl
      rw [at_take O d τ m k y q p (owned v.val) hp (by simpa [owned] using l)] at e'
      by_cases c : k < d ∧ q ∉ κ.C
      swap
      · simp only [c, decide_false, filter_false] at e'
        exact .of τ (r := none) (by simp only [serve, elim_eq (h.desc.trans hp), if_pos c]) e' h
      cases hg : run O () (check p y) with
      | none => rw [hg] at hr e'; exact .of τ (dead ⟨_, hr⟩ (by rw [ch, hg]; rfl)) e' h
      | some g =>
        rw [ch, hg] at hr e
        rw [hg] at e'
        rw [Option.elim_some, if_neg (by
          rw [word_val (φ := φ) (κ := κ) hn]
          exact fun a => a.elim (fun a => a q rfl) fun a => a.elim (fun a => a (dig_arr _)) fun a => absurd l (by omega)), key_arr, h.devices] at hr
        have hr := hr q (word_val hn q)
        simp only [c, Option.filter_some, and_self, not_false_iff, decide_true, if_true, Option.elim_some] at e'
        have h' : Sim O K L vk { s with keys := once s.keys (k, g.gid, q), restores := s.restores + 1 } f
            { m with keys := once m.keys (k, g.gid, q), restores := m.restores + 1 } :=
          { h with made := by rw [h.made], restores := by rw [h.restores], kept := fun n => (h.kept n).mono (fun _ a => a) fun _ a => a }
        have sv : serve O d τ.1 τ.2 (.take k q b v) s = match (generalizing := false) r with
            | .Ok out => ok (bytes out.val, { s with keys := once s.keys (k, g.gid, q), restores := s.restores + 1 })
            | .Err _ => ok (none, { s with keys := once s.keys (k, g.gid, q), restores := s.restores + 1 }) := by
          simp only [serve, elim_eq (h.desc.trans hp), if_neg (not_not.2 c), dd, bind_tc_ok, ch, hg, e, Option.filter_some, l, decide_true, if_true,
            Option.elim_some]
          cases r <;> rfl
        cases hx : restored O (m.devices k) g y.publicValues q (owned v.val) with
        | none => rw [hx] at hr e'; obtain ⟨_, rfl, -⟩ := hr; exact .of τ sv e' h'
        | some x =>
          rw [hx, Option.elim_some] at hr; rw [hx, Option.bind_some] at e'
          cases ho : run O () (Plain.rebox (m.devices k) g.gid q y.publicValues x) with
          | none => rw [ho] at hr e'; obtain ⟨_, rfl, -⟩ := hr; exact .of τ sv e' h'
          | some w => rw [ho] at hr e'; obtain ⟨out, rfl, a⟩ := hr; exact .of τ sv (e'.trans (by rw [show bytes out.val = _ from a]; rfl)) h'
theorem keeps_reload (k q b c) : Keeps O K L vk d τ (.reload k q b c) s f m := by
  cases hp : m.description with
  | none =>
    exact .of τ (r := none) (by simp only [serve, h.desc, hp, Option.elim_none])
      (by simp only [front, h.desc', hp, Option.bind_none, Option.filter_none, Option.elim_none, under_pure]) h
  | some p =>
    obtain ⟨dd, C, -⟩ := E p (h.names p hp).1
    obtain ⟨r, e, hr⟩ := WP.spec_imp_exists (C.reload (arr 32#usize (s.devices k)) b (word q) c)
    have dead (hr : ∃ w, Refuses r w) : serve O d τ.1 τ.2 (.reload k q b c) s = ok (none, s) := by
      obtain ⟨_, w, rfl, -⟩ := hr
      simp only [serve, elim_eq (h.desc.trans hp), dd, bind_tc_ok, e, ite_self]
    cases hd : decode (IsRecord p (bytes b.val)) with
    | none =>
      exact .of τ (dead (not_record hr hd))
        (by simp only [front, bind_eq (h.desc'.trans hp), hd, Option.filter_none, Option.elim_none, under_pure]) h
    | some y =>
      have hr := hr.2.2 y (decode_some hd)
      dsimp only at hr
      have party : ¬ ∀ q' : Party (G φ κ), (word q).val ≠ number q' := fun a => a q (word_val hn q)
      by_cases l : c.length = 32 * secretLength (G := G φ κ) q + 64
      swap
      · refine .of τ (dead ?_) (by simp only [front, l, decide_false, filter_false, Option.elim_none, under_pure]) h
        revert hr; cases run O () (check p y) with
        | none => exact fun a => ⟨_, a⟩
        | some g => rw [Option.elim_some, if_neg party]; exact fun a => ⟨_, (if_pos l).mp (a q (word_val hn q))⟩
      have e' : under O d τ (front vk (.inr (.reload k q b c)) f) m = ((if (answerAt O d τ (.recoverDevice k y q (boxOf (bytes c.val))) m).1 = true then
          (some [], { f with processes := f.processes ++ [q] }) else (none, f)), (answerAt O d τ (.recoverDevice k y q (boxOf (bytes c.val))) m).2) := by
        simp only [front, bind_eq (h.desc'.trans hp), hd, Option.filter_some, l, decide_true, if_true, Option.elim_some]; rfl
      rw [at_reload O d τ m k y q p _ hp] at e'
      by_cases go : k < d ∧ q ∉ κ.C
      swap
      · exact .of τ (r := none) (by simp only [serve, elim_eq (h.desc.trans hp), if_pos go]) (by rw [e']; simp [go]) h
      have parts : ∀ x ∈ run O () (reopen p (m.devices k) q y (boxOf (bytes c.val))), run O () (check p y) = some x.1 := fun x a => by
        simp only [reopen, run_bind, Option.mem_def, Option.bind_eq_some_iff, run_pure, Option.some.injEq] at a
        obtain ⟨g, a, _, -, _, -, rfl⟩ := a; exact a
      cases hx : run O () (reopen p (m.devices k) q y (boxOf (bytes c.val))) with
      | none =>
        refine .of τ (dead ?_) (by rw [e', hx]; simp) h
        revert hr; cases run O () (check p y) with
        | none => exact fun a => ⟨_, a⟩
        | some g =>
          rw [Option.elim_some, if_neg party]; intro a
          have := (if_neg (not_not.2 l)).mp (a q (word_val hn q))
          rw [key_arr, h.devices, hx] at this; exact ⟨_, this⟩
      | some x =>
        rw [parts x hx, Option.elim_some, if_neg party] at hr
        have hr := (if_neg (not_not.2 l)).mp (hr q (word_val hn q))
        rw [key_arr, h.devices, hx, Option.elim_some] at hr
        cases ho : run O () (load y.publicValues q (keys x.2)) with
        | none => rw [ho] at hr; exact .of τ (dead ⟨_, hr⟩) (by rw [e', hx]; simp [go, Option.filter, ho]) h
        | some a =>
          rw [ho] at hr; obtain ⟨z, rfl, h4⟩ := hr
          exact .of τ (r := some []) (by
            simp only [serve, elim_eq (h.desc.trans hp), if_neg (not_not.2 go), dd, bind_tc_ok, e, checked, hd, Option.bind_some, parts x hx,
              Option.elim_some]) (by rw [e', hx]; simp [go, Option.filter, ho])
            (h.add_process (x := (z, q, x.1, .inr k)) (y := (x.1, a)) (z := q) ⟨(load_party ho).symm, rfl, (load_party ho).symm, p, hp, h4⟩)
end Rime.Tie.Seeded.Play
