import Ml87.ShortLived.Proof.ManyEndPre
-- A copy of `ShortLived.Proof.ManyEndNotes` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The end of the bound for many signers, part 3: what each session read

A run that also keeps, for each new session of a simulated signer, the signer, its key and the message. The notes change
nothing of the run. Under a fixed function `g` in place of `H`, each set point is the point of one session. If the values of
`g` at the points that the notes name differ in their first 64 bytes, and none begins as a key does, then no digest was read
at a set point, so that each session's digest is that of `g` itself. -/
noncomputable section
namespace ShortLived.Many.EndProof
open Common Common.KeyOnly ShortLived ShortLived.Many ShortLived.Many.Plan Classical Finset Function
open scoped ENNReal
variable {S : Signer} (a : Rho × Mat) {α : Type}

/-- What a new session of a simulated signer records. -/
structure Note where (i : ℕ) (pk : PK) (msg : Bytes)
/-- The note of a request, if it opens a new session of a simulated signer. -/
def noteOf (x : Move S.X S.Off) (d : Desk S) : List Note := match x with
  | .signer i (.open k msg _ _) => match d.slots i with
    | some (.sim _ (some T) ss) => if ss k = none ∧ k < S.cap then [⟨i, PK.of a T.1, msg⟩] else []
    | _ => []
  | _ => []
variable (U : ℕ) (make : ℕ → Prg (Slot S × Vec 7 ℤ))
/-- The host that keeps the notes. -/
def gHost (x : Move S.X S.Off) (dn : Desk S × List Note) : Prg (x.Reply × (Desk S × List Note)) :=
  (fun r => (r.1, (r.2, noteOf a x dn.1 ++ dn.2))) <$> simHost S U a make x dn.1
theorem serve_gHost (A : Prog (Move S.X S.Off) Move.Reply α) (d : Desk S) (l : List Note) :
    (fun r => (r.1, r.2.1)) <$> A.serve (gHost a U make) (d, l) = A.serve (simHost S U a make) d := by
  induction A using Prog.induction_do generalizing d l with
  | hp x => rfl
  | hs β p f ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc x f ih => simp only [serve_seq, serve_call, gHost, bind_map_left, _root_.map_bind, ih]

/-! ## The four kinds of step -/
variable (g : Bytes → Out)
/-- A step keeps the state, makes a signer, fixes a key or opens a session. -/
inductive Step (d : Desk S) (l : List Note) : Desk S × List Note → Prop
  | same : Step d l (d, l)
  | made (m) : d.next < U → m ∈ (fixed (V := fun _ => Out) g (make d.next)).support → Step d l (made d m, l)
  | key (i p ss o) : d.slots i = some (.sim p none ss) →
      Step d l ({ d with slots := update d.slots i (some (.sim p (some (p.key o)) ss)) }, l)
  | opened (i p T ss k msg w c y r) : d.slots i = some (.sim p (some T) ss) → k < S.cap → ss k = none →
      Step d l (⟨update d.table (muOf (laid g d.table) (PK.of a T.1) msg ++ w1Encode w) (some (p.outs k)),
        update d.slots i (some (.sim p (some T) (update ss k (some ⟨muOf (laid g d.table) (PK.of a T.1) msg, c, y, r⟩)))),
        d.shifts, d.next⟩, ⟨i, PK.of a T.1, msg⟩ :: l)
theorem desk_same (d : Desk S) (i : ℕ) (p : Fixed) (t) (ss : ℕ → Option Session) (hi : d.slots i = some (.sim p t ss)) :
    (⟨d.table, update d.slots i (some (.sim p t ss)), d.shifts, d.next⟩ : Desk S) = d := by
  rw [← hi, update_eq_self]
theorem step_cases (x : Move S.X S.Off) (d : Desk S) (l : List Note)
    (sim : ∀ i sl, d.slots i = some sl → ∃ p t ss, sl = .sim p t ss) :
    ∀ r ∈ (fixed (V := fun _ => Out) g (gHost a U make x (d, l))).support, Step a U make g d l r.2 := by
  intro r hr
  rw [gHost, fixed_map, PMF.mem_support_map_iff] at hr
  obtain ⟨r0, hr0, rfl⟩ := hr
  cases x with
  | hash y =>
    rw [simHost, fixed_map, Plan.fixed_look, PMF.pure_map, PMF.mem_support_pure_iff] at hr0
    subst hr0; exact .same
  | new =>
    by_cases hU : d.next < U
    · rw [host_new a U make d hU, fixed_bind, PMF.mem_support_bind_iff] at hr0
      obtain ⟨m, hm, hr0⟩ := hr0
      rw [fixed_pure, PMF.mem_support_pure_iff] at hr0
      subst hr0; exact .made m hU hm
    · rw [simHost, if_neg hU, fixed_pure, PMF.mem_support_pure_iff] at hr0
      subst hr0; exact .same
  | signer i m =>
    rcases hi : d.slots i with _ | sl
    · have e : noteOf (S := S) a (.signer i m) d = [] := by
        simp only [noteOf]; cases m <;> simp [hi]
      rw [simHost, hi] at hr0
      rw [fixed_map, PMF.mem_support_map_iff] at hr0
      obtain ⟨v, -, rfl⟩ := hr0
      simp only [e, List.nil_append]; exact .same
    · obtain ⟨p, t, ss, rfl⟩ := sim i sl hi
      simp only [simHost, hi, fixed_map, Plan.fixed_simStep, PMF.pure_map, PMF.mem_support_pure_iff] at hr0
      subst hr0
      cases m with
      | hash y =>
        have e : noteOf (S := S) a (.signer i (.hash y)) d = [] := rfl
        simp only [Plan.simPure, e, List.nil_append, desk_same d i p t ss hi]; exact .same
      | answer k =>
        have e : noteOf (S := S) a (.signer i (.answer k)) d = [] := rfl
        have : (Plan.simPure (S := S) g a p (.answer k) ⟨d.table, t, ss⟩).2 = ⟨d.table, t, ss⟩ := by
          simp only [Plan.simPure]; split <;> [split_ifs <;> rfl; rfl]
        simp only [this, e, List.nil_append, desk_same d i p t ss hi]; exact .same
      | key r o =>
        have e : noteOf (S := S) a (.signer i (.key r o)) d = [] := rfl
        rcases t with _ | T
        · simp only [Plan.simPure, e, List.nil_append]; exact .key i p ss o hi
        · simp only [Plan.simPure, e, List.nil_append, desk_same d i p _ ss hi]; exact .same
      | «open» k msg r o =>
        rcases t with _ | T
        · have e : noteOf (S := S) a (.signer i (.open k msg r o)) d = [] := by simp [noteOf, hi]
          simp only [Plan.simPure, e, List.nil_append, desk_same d i p _ ss hi]; exact .same
        · rcases hs : ss k with _ | e0
          · by_cases hk : k < S.cap
            · have e : noteOf (S := S) a (.signer i (.open k msg r o)) d = [⟨i, PK.of a T.1, msg⟩] := by
                simp [noteOf, hi, hs, hk]
              simp only [Plan.simPure, hs, hk, if_true, e, List.singleton_append]
              exact .opened i p T ss k msg _ _ _ r hi hk hs
            · have e : noteOf (S := S) a (.signer i (.open k msg r o)) d = [] := by simp [noteOf, hi, hs, hk]
              simp only [Plan.simPure, hs, hk, if_false, e, List.nil_append, desk_same d i p _ ss hi]; exact .same
          · have e : noteOf (S := S) a (.signer i (.open k msg r o)) d = [] := by simp [noteOf, hi, hs]
            simp only [Plan.simPure, hs, e, List.nil_append, desk_same d i p _ ss hi]; exact .same

/-! ## The invariant -/
variable (κ : ℕ → Vec 8 Fq) (sh : ℕ → Vec 7 ℤ)
/-- Each entry of the table is at the point of a session; `pt i k` is the part `w₁` of the point of session `k` of signer `i`. -/
def TableOK (d : Desk S) (pt : ℕ → ℕ → Vec 8 (ZMod 16)) : Prop :=
  ∀ x, d.table x ≠ none → ∃ i p t ss k e, d.slots i = some (.sim p t ss) ∧ k < S.cap ∧ ss k = some e ∧ e.mu.length = 64 ∧
    x = e.mu ++ w1Encode (pt i k)
/-- The two points that the digest of each note reads. -/
def pts (l : List Note) : List Bytes := l.flatMap fun n => [n.pk.encode, take 64 (g n.pk.encode) ++ n.msg]
/-- The first 64 bytes of the encoded keys. -/
def heads : Set Bytes := {b | ∃ i < U, b = (PK.of a (κ i)).encode.take 64}
/-- At the points of the notes, the values differ in their first 64 bytes, and none begins as a key does. -/
def Clean (l : List Note) : Prop := (∀ x ∈ pts g l, ∀ x' ∈ pts g l, take 64 (g x) = take 64 (g x') → x = x') ∧
  ∀ x ∈ pts g l, take 64 (g x) ∉ heads a U κ
/-- Signer `i` is simulated, with the key vector `κ i` and the shift `sh i`; the table is at session points; and while the
notes are clean, each session's digest is that of `g` on the key and message of a note. -/
structure InvAt (pt : ℕ → ℕ → Vec 8 (ZMod 16)) (dn : Desk S × List Note) : Prop where
  sim : ∀ i sl, dn.1.slots i = some sl → i < dn.1.next ∧ i < U ∧ dn.1.shifts i = sh i ∧
    ∃ p t ss, sl = .sim p t ss ∧ (∀ o, (p.key o).1 = κ i) ∧ ∀ T, t = some T → T.1 = κ i
  table : TableOK dn.1 pt
  notes : ∀ n ∈ dn.2, n.i < U ∧ n.pk = PK.of a (κ n.i)
  clean : Clean a U g κ dn.2 → ∀ i p t ss k e, dn.1.slots i = some (.sim p t ss) → ss k = some e →
    ∃ n ∈ dn.2, n.i = i ∧ e.mu = muOf g n.pk n.msg
theorem mem_pts {l : List Note} {n : Note} (h : n ∈ l) : n.pk.encode ∈ pts g l ∧ take 64 (g n.pk.encode) ++ n.msg ∈ pts g l :=
  ⟨List.mem_flatMap.2 ⟨n, h, by simp⟩, List.mem_flatMap.2 ⟨n, h, by simp⟩⟩
variable {a U g κ sh}
theorem Clean.tail {n : Note} {l : List Note} (h : Clean a U g κ (n :: l)) : Clean a U g κ l :=
  have sub : ∀ x ∈ pts g l, x ∈ pts g (n :: l) := fun _ hx => List.mem_append_right _ hx
  ⟨fun x hx x' hx' => h.1 x (sub x hx) x' (sub x' hx'), fun x hx => h.2 x (sub x hx)⟩
/-- With a clean note, a digest reads no set point. -/
theorem InvAt.digest {pt} {d : Desk S} {l : List Note} (h : InvAt a U g κ sh pt (d, l)) {n : Note} (hi : n.i < U)
    (hk : n.pk = PK.of a (κ n.i)) (c : Clean a U g κ (n :: l)) : muOf (laid g d.table) n.pk n.msg = muOf g n.pk n.msg := by
  have free1 : d.table n.pk.encode = none := by
    by_contra hx
    obtain ⟨i, p, t, ss, k, e, -, -, -, l, x⟩ := h.table _ hx
    have := congrArg List.length x
    rw [PK.length_encode, List.length_append, l, length_w1Encode] at this
    omega
  have free2 : d.table (take 64 (g n.pk.encode) ++ n.msg) = none := by
    by_contra hx
    obtain ⟨i, p, t, ss, k, e, hs, -, he, len, x⟩ := h.table _ hx
    obtain ⟨n', hn', -, mu⟩ := h.clean c.tail i p t ss k e hs he
    have tr : take 64 (g n.pk.encode) = e.mu := (List.append_inj x ((length_take64 _).trans len.symm)).1
    have m := mem_pts g (List.mem_cons_of_mem n hn')
    have := c.1 _ (mem_pts g List.mem_cons_self).1 _ m.2 (tr.trans mu)
    refine c.2 _ m.1 ⟨n.i, hi, ?_⟩
    rw [← hk, this, List.take_left' (length_take64 _)]
  simp only [muOf, laid, free1, free2, Option.getD_none]
theorem slots_update {d : Desk S} {i : ℕ} {sl : Slot S} {j : ℕ} {sl' : Slot S} (h : update d.slots i (some sl) j = some sl') :
    (j = i ∧ sl' = sl) ∨ (j ≠ i ∧ d.slots j = some sl') := by
  by_cases e : j = i
  · subst e; left; simp only [update_self, Option.some.injEq] at h; exact ⟨rfl, h.symm⟩
  · right; exact ⟨e, by simpa only [update_of_ne e] using h⟩
variable {make}
theorem InvAt.step (hmake : ∀ i, i < U → Leaves (fun m => m.2 = sh i ∧ ∃ p, m.1 = .sim p none (fun _ => none) ∧
    ∀ o, (p.key o).1 = κ i) (make i)) {pt} {d : Desk S} {l : List Note} (h : InvAt a U g κ sh pt (d, l)) {dn}
    (s : Step a U make g d l dn) : ∃ pt', InvAt a U g κ sh pt' dn := by
  cases s with
  | same => exact ⟨pt, h⟩
  | made m hU hm =>
    obtain ⟨hsh, p, hp, hκ⟩ := leaves_fixed g _ (hmake _ hU) m hm
    have old : ∀ i sl, d.slots i = some sl → (made d m).slots i = some sl := fun i sl hi => by
      show update d.slots d.next _ i = _; rw [update_of_ne (h.sim i sl hi).1.ne, hi]
    refine ⟨pt, fun i sl hi => ?_, fun x hx => ?_, h.notes, fun c i q t ss k e hi he => ?_⟩
    · rcases slots_update hi with ⟨rfl, rfl⟩ | ⟨ne, hi⟩
      · exact ⟨Nat.lt_succ_self _, hU, (update_self ..).trans hsh, p, none, _, hp, hκ, fun _ e => nomatch e⟩
      · obtain ⟨h1, h2, h3, h4⟩ := h.sim i sl hi
        exact ⟨Nat.lt_succ_of_lt h1, h2, (update_of_ne ne ..).trans h3, h4⟩
    · obtain ⟨i, q, t, ss, k, e, hi, r⟩ := h.table x hx
      exact ⟨i, q, t, ss, k, e, old i _ hi, r⟩
    · rcases slots_update hi with ⟨-, e'⟩ | ⟨-, hi⟩
      · rw [hp] at e'; cases e'; cases he
      · exact h.clean c i q t ss k e hi he
  | key i p ss o hi =>
    refine ⟨pt, fun j sl hj => ?_, fun x hx => ?_, h.notes, fun c j q t vs k e hj he => ?_⟩
    · rcases slots_update hj with ⟨rfl, rfl⟩ | ⟨-, hj⟩
      · obtain ⟨h1, h2, h3, q, t, vs, e, h4, -⟩ := h.sim _ _ hi
        cases e
        exact ⟨h1, h2, h3, p, _, ss, rfl, h4, fun T e => Option.some.inj e ▸ h4 o⟩
      · exact h.sim j sl hj
    · obtain ⟨j, q, t, vs, k, e, hj, r⟩ := h.table x hx
      by_cases c : j = i
      · subst c; cases hi.symm.trans hj; exact ⟨j, p, _, ss, k, e, update_self .., r⟩
      · exact ⟨j, q, t, vs, k, e, (update_of_ne c ..).trans hj, r⟩
    · rcases slots_update hj with ⟨rfl, e'⟩ | ⟨-, hj⟩
      · cases e'; exact h.clean c _ p _ ss k e hi he
      · exact h.clean c j q t vs k e hj he
  | opened i p T ss k msg w c y r hi hk hs =>
    obtain ⟨h1, h2, h3, q, t, vs, e, h4, h5⟩ := h.sim _ _ hi
    cases e
    refine ⟨fun i' k' => if i' = i ∧ k' = k then w else pt i' k', fun j sl hj => ?_, fun x hx => ?_, fun n hn => ?_,
      fun cl j q t vs k' e hj he => ?_⟩
    · rcases slots_update hj with ⟨rfl, rfl⟩ | ⟨-, hj⟩
      · exact ⟨h1, h2, h3, p, _, _, rfl, h4, h5⟩
      · exact h.sim j sl hj
    · by_cases hP : x = muOf (laid g d.table) (PK.of a T.1) msg ++ w1Encode w
      · exact ⟨i, p, some T, _, k, _, update_self .., hk, update_self .., length_take64 _, by simp only [and_self, if_true, hP]⟩
      · obtain ⟨j, q, t, vs, k', e, hj, hk', he, len, hx'⟩ := h.table x fun c => hx ((update_of_ne hP ..).trans c)
        by_cases cj : j = i
        · subst cj; cases hi.symm.trans hj
          have ne : k' ≠ k := fun c' => by rw [c', hs] at he; cases he
          exact ⟨j, p, _, _, k', e, update_self .., hk', (update_of_ne ne ..).trans he, len, by simp only [ne, and_false, if_false, hx']⟩
        · exact ⟨j, q, t, vs, k', e, (update_of_ne cj ..).trans hj, hk', he, len, by simp only [cj, false_and, if_false, hx']⟩
    · rcases List.mem_cons.1 hn with rfl | hn
      · exact ⟨h2, by rw [h5 T rfl]⟩
      · exact h.notes n hn
    · have old : ∀ j q t vs, d.slots j = some (.sim q t vs) → vs k' = some e →
          ∃ n ∈ (⟨i, PK.of a T.1, msg⟩ :: l : List Note), n.i = j ∧ e.mu = muOf g n.pk n.msg := fun j q t vs hj he =>
        let ⟨n, hn, r⟩ := h.clean cl.tail j q t vs k' e hj he; ⟨n, List.mem_cons_of_mem _ hn, r⟩
      rcases slots_update hj with ⟨rfl, e'⟩ | ⟨-, hj⟩
      · cases e'
        by_cases ck : k' = k
        · subst ck
          rw [update_self, Option.some.injEq] at he
          subst he
          refine ⟨_, List.mem_cons_self, rfl, ?_⟩
          show muOf (laid g d.table) (PK.of a T.1) msg = muOf g (PK.of a T.1) msg
          exact h.digest (n := ⟨j, PK.of a T.1, msg⟩) h2 (by rw [h5 T rfl]) cl
        · exact old _ p _ ss hi ((update_of_ne ck ..).symm.trans he)
      · exact old j q t vs hj he
/-- **The invariant holds at the end of each run.** -/
theorem inv_run (hmake : ∀ i, i < U → Leaves (fun m => m.2 = sh i ∧ ∃ p, m.1 = .sim p none (fun _ => none) ∧
    ∀ o, (p.key o).1 = κ i) (make i)) (A : Prog (Move S.X S.Off) Move.Reply α) :
    ∀ r ∈ (fixed (V := fun _ => Out) g (A.serve (gHost a U make) (.empty, []))).support, ∃ pt, InvAt a U g κ sh pt r.2 :=
  fixed_keeps (V := fun _ => Out) g (gHost a U make) (fun dn => ∃ pt, InvAt a U g κ sh pt dn)
    (fun x dn ⟨_, h⟩ r hr => h.step hmake (step_cases a U make g x dn.1 dn.2
      (fun i sl hi => let ⟨_, _, _, p, t, ss, e, _⟩ := h.sim i sl hi; ⟨p, t, ss, e⟩) r hr)) A _
    ⟨fun _ _ => 0, fun _ _ h => (nomatch h), fun _ h => absurd rfl h, fun _ h => (nomatch h),
      fun _ _ _ _ _ _ _ h => (nomatch h)⟩
end ShortLived.Many.EndProof
