import Honest.Plays
import Honest.BSigns
import Honest.LJob
import Lang.WfSound
/-! Control: a program that takes a request at one signer with no approval loses, and the program itself does not give the replies of this play.
No theorem on security uses it. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Lang Classical Skel Control
noncomputable section

/-- The program whose entry for handed tags has the text of the entry for requests: it answers at a signer that has not approved. -/
def lax (e : Entry) : Lang.Proc := if e = .handed then JCode.entry .begin else JCode.entry e
/-- The calls of phase number t at all signers, with the messages c, where signer i takes the request by the entry e i. -/
def phasePlay (o : Ops) (R : Par) (rs : RS) (t : Nat) (I : List Nat) (M : Bytes) (b : Nat) (e : Place → Entry) (c : Calls) : List Move :=
  calls b R.places R.S e (fun _ => codeBytes I) M c.m1 ++ (calls b R.places R.S (fun _ => .phase) (reply1 o R rs t I M c.m1) [] c.m2 ++
  (calls b R.places R.S (fun _ => .phase) (reply2 R t I c.m2) [] c.m3 ++
    calls b R.places R.S (fun _ => .free) (freeIn o R t I c.m3) [] fun i => (c.x i).out))
/-- What the game records when p answers a request on M in the process with the task t. -/
def approval (p : Moulin.Id) (t : Moulin.Call) (M : Bytes) : Moulin.Id × List Nat × Bytes × Bytes := (p, signers t.inp, (t.msg.drop 1248).take 1952, M)

variable {O : Oracle} {W : Num → Com} {code : Entry → Lang.Proc}
def Unhanded (l : List Move) : Prop := ∀ x ∈ l, ∀ h i m, x.1 ≠ .call h .handed i m
theorem step_unhanded (hc : ∀ e, e ≠ .handed → code e = JCode.entry e) (w : World Store) {c : Moulin.Cmd XQ} (n : ∀ h i m, c ≠ .call h .handed i m) :
    Moulin.step (codeMachine code) W w c = Moulin.step (codeMachine JCode.entry) W w c := by
  have s : see (codeMachine code) = see (codeMachine JCode.entry) := funext fun y => by cases y <;> rfl
  have x : ∀ e, e ≠ .handed → (codeMachine code).exec e = (codeMachine JCode.entry).exec e := fun e z => by simp only [codeMachine, hc e z]
  have b : (codeMachine code).blank = (codeMachine JCode.entry).blank := rfl
  cases c with
  | make p => simp only [Moulin.step, s, b, x .make nofun]
  | start p e d u v inp coins =>
    by_cases z : e = .handed
    · subst z; simp only [Moulin.step, World.input]; split <;> simp_all
    · simp only [Moulin.step, World.run, s, b, x e z]
  | call h e inp msg => simp only [Moulin.step, World.run, s, x e fun z => n h inp msg (by rw [z])]
  | _ => rfl
theorem Runs.unhanded (hc : ∀ e, e ≠ .handed → code e = JCode.entry e) : ∀ {l w w'}, Unhanded l →
    Runs O (codeMachine JCode.entry) W w l w' → Runs O (codeMachine code) W w l w'
  | [], _, _, _, a => a
  | c :: _, w, _, n, ⟨r, x, y, a⟩ => ⟨r, step_unhanded hc w (n c List.mem_cons_self) ▸ x, y, a.unhanded hc fun z m => n z (List.mem_cons_of_mem _ m)⟩
theorem moves_unhanded (J : Job) (o : Ops) (U : Setup) (b : Nat) : ∀ n, Unhanded (J.moves O W o U b n)
  | 0 => fun x m => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; nofun
  | n + 1 => fun x m => by
    rcases List.mem_append.1 m with m | m
    · exact moves_unhanded J o U b n x m
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 m
      intro _ _ _ e
      have := (Moulin.Cmd.call.inj e).2.1
      split at this <;> cases this
theorem opening_unhanded (J : Job) (o : Ops) (U : Setup) : Unhanded (J.opening O W o U) := fun x m => by
  rcases List.mem_append.1 m with m | m
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; nofun
  · exact moves_unhanded J o U 0 28 x m

/-- The approvals of w' are those of w and those with new; those with must are among them. -/
structure Adds (w w' : World Store) (new must : Moulin.Id × List Nat × Bytes × Bytes → Prop) : Prop where
  flag : w'.flag = false
  said : ∀ P ∈ w'.procs, P.said <+: P.calls
  only : ∀ z ∈ w'.begun, z ∈ w.begun ∨ new z
  keep : ∀ z, z ∈ w.begun ∨ must z → z ∈ w'.begun
theorem lax_act {w : World Store} {P : Proc Store} {c : Moulin.Call} {put e} {x : PartyCode} (hs : P.store = x.store)
    (hc : code c.e = JCode.entry e) (cl : (x.act O e c.inp c.msg [] c.coins).clean) (f : w.flag = false) :
    let y := x.act O e c.inp c.msg [] c.coins; let z := approval P.who P.task c.msg
    ∃ r a, Gives O (w.run (codeMachine code) P c [] put) r ∧ Shows r.1 y.out ∧ r.2.flag = false ∧ r.2.ek = w.ek ∧ r.2.secret = w.secret ∧
      r.2.procs = put y.store a ∧ (r.2.begun = w.begun ∧ ¬ (c.e = .begin ∧ P.task.e = .batch ∧ y.out ≠ []) ∨ c.e = .begin ∧ r.2.begun = z :: w.begun) := by
  have g : Gives O ((codeMachine code).exec c.e P.store ⟨c.inp, c.msg, [], c.coins⟩)
      (trace O (JCode.entry e) [x.store.1, x.store.2, c.inp, c.msg, [], c.coins]) := hs ▸ hc ▸ events_gives O (code c.e) _
  obtain ⟨-, c1, c2⟩ := cl
  intro y z
  obtain ⟨t, g, c1, c2, y1, y2⟩ : ∃ t, Gives O ((codeMachine code).exec c.e P.store ⟨c.inp, c.msg, [], c.coins⟩) t ∧ Ev.fault ∉ noLeak t ∧
      orderly (noLeak t) ∧ y.store = (stored t).getD x.store ∧ ∀ r, replies t = [r] → y.out <:+ r.1 :=
    ⟨_, g, c1, c2, by simp only [y, PartyCode.act, marks, stored_noLeak], fun r k => by
      simp only [y, PartyCode.act, marks, replies_noLeak, k, List.headD_cons]
      split
      · exact List.suffix_refl _
      · exact List.drop_suffix ..⟩
  clear_value y
  obtain ⟨r, e1⟩ := List.length_eq_one_iff.1 (orderly_one (orderly_noLeak c2))
  refine ⟨_, _, g.map _, ⟨_, r.1, rfl, by rw [replies_see, e1]; rfl, y2 r e1⟩, f ▸ unflagged c1 c2, rfl, rfl, by rw [hs, y1], ?_⟩
  dsimp only
  split
  · next k => exact .inr ⟨k.1, rfl⟩
  · next k => exact .inl ⟨rfl, fun u => k ⟨u.1, u.2.1, r, by rw [e1]; exact List.mem_singleton_self _, fun v => u.2.2 (List.suffix_nil.1 (v ▸ y2 r e1))⟩⟩

theorem lax_calls {b : Nat} {G : List Place} {who : Place → Moulin.Id} {task : Place → Moulin.Call}
    {e e' : Place → Entry} {inp out : Place → Bytes} {msg : Bytes} (hm : IsBytes msg) : ∀ (L : List Place) (w : World Store) (x : Place → PartyCode),
    L.Nodup → (∀ i ∈ L, i ∈ G ∧ e' i ∈ [Entry.begin, .phase, .handed, .free] ∧ code (e' i) = JCode.entry (e i) ∧ IsBytes (inp i) ∧
      ((x i).act O (e i) (inp i) msg [] []).clean ∧ out i = ((x i).act O (e i) (inp i) msg [] []).out) → w.flag = false →
    (∀ P ∈ w.procs, P.said <+: P.calls) → Mirror w b G who x → (∀ i ∈ G, (tasks w)[b + G.idxOf i]? = some (who i, task i)) →
    ∃ w', Runs O (codeMachine code) W w (calls b G L e' inp msg out) w' ∧ Keeps b w w' ∧
      Mirror w' b G who (fun i => if i ∈ L then (x i).act O (e i) (inp i) msg [] [] else x i) ∧
      Adds w w' (fun z => ∃ i ∈ L, e' i = .begin ∧ z = approval (who i) (task i) msg)
        fun z => ∃ i ∈ L, e' i = .begin ∧ (task i).e = .batch ∧ out i ≠ [] ∧ z = approval (who i) (task i) msg
  | [], w, x, _, _, f, s, M, _ => ⟨w, rfl, ⟨rfl, rfl, rfl, fun _ _ => rfl⟩, by simpa using M, f, s, fun _ => .inl, by simp⟩
  | a :: L, w, x, n, h, f, s, M, T => by
    obtain ⟨na, n⟩ := List.nodup_cons.1 n
    obtain ⟨ga, he, hc, hi, cl, ho⟩ := h a List.mem_cons_self
    obtain ⟨P, hP, pw, ps⟩ := M a ga
    have lt := (List.getElem?_eq_some_iff.1 hP).1
    have pt : P.task = task a := by
      have := T a ga
      rw [tasks, List.getElem?_map, hP] at this
      exact (Prod.mk.inj (Option.some.inj this)).2
    let c : Moulin.Call := ⟨e' a, 0, inp a, msg, []⟩
    obtain ⟨r, an, g, r0, r1, r3, r4, r5, r6⟩ := lax_act (O := O) (code := code) (w := w) (P := P) (c := c) (e := e a) (x := x a)
      (put := fun s z => w.procs.set (b + G.idxOf a) { P with calls := P.calls ++ [c], said := if z then P.calls ++ [c] else P.said, store := s })
      ps hc cl f
    obtain ⟨P', r5, p1, p2, p3, p4⟩ : ∃ P', r.2.procs = w.procs.set (b + G.idxOf a) P' ∧ P'.who = P.who ∧ P'.task = P.task ∧
        P'.store = ((x a).act O (e a) (inp a) msg [] []).store ∧ P'.said <+: P'.calls := by
      refine ⟨_, r5, rfl, rfl, rfl, ?_⟩
      dsimp only; split
      · exact List.prefix_refl _
      · exact (s P (List.mem_of_getElem? hP)).trans (List.prefix_append ..)
    let x' := fun i => if i = a then (x a).act O (e a) (inp a) msg [] [] else x i
    have same : ∀ i ∈ L, x' i = x i := fun i m => if_neg fun (z : i = a) => na (z ▸ m)
    have ne : ∀ i ∈ G, i ≠ a → b + G.idxOf a ≠ b + G.idxOf i := fun i m z k => z (by
      have := congrArg (G[·]?) (Nat.add_left_cancel k)
      simp only [Basics.at_idxOf ga, Basics.at_idxOf m] at this
      exact (Option.some.inj this).symm)
    have tk : tasks r.2 = tasks w := by
      rw [tasks, r5, List.map_set, p1, p2, tasks]
      obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 hP
      exact List.ext_getElem (by simp) fun k _ _ => by rw [List.getElem_set]; split; next z => subst z; simp
                                                       rfl
    obtain ⟨w', a1, a3, a4, a5⟩ := lax_calls hm L r.2 x' n
      (fun i m => by rw [same i m]; exact h i (List.mem_cons_of_mem _ m)) r1
      (fun Q m => by rw [r5] at m; exact (List.mem_or_eq_of_mem_set m).elim (s Q) (· ▸ p4))
      (fun i m => by
        by_cases z : i = a
        · subst z; exact ⟨P', by rw [r5, List.getElem?_set_self lt], p1.trans pw, p3.trans (by simp [x'])⟩
        · obtain ⟨Q, q⟩ := M i m
          exact ⟨Q, by rw [r5, List.getElem?_set_ne (ne i m z)]; exact q.1, q.2.1, by simpa [x', z] using q.2.2⟩) (tk ▸ T)
    have ey : (fun i => if i ∈ L then (x' i).act O (e i) (inp i) msg [] [] else x' i) =
        fun i => if i ∈ a :: L then (x i).act O (e i) (inp i) msg [] [] else x i := funext fun i => by
      by_cases z : i = a
      · subst z; simp [na, x']
      · simp [z, x']
    rw [ey] at a4
    rw [pw, pt] at r6
    refine ⟨w', ⟨r, Gives.may ?_, (show Shows r.1 (out a) from ho ▸ r0), a1⟩,
      Keeps.trans ⟨r3, r4, tk, fun k z => by rw [r5, List.getElem?_set_ne (by omega)]⟩ a3, a4, a5.flag, a5.said, fun z m => ?_, fun z m => a5.keep z ?_⟩
    · simp only [Moulin.step, hP, oct_nat hi, oct_nat hm]
      rw [if_pos (by revert he; generalize e' a = u; cases u <;> simp)]
      exact g
    · rcases a5.only z m with m | ⟨i, m, k⟩
      · rcases r6 with u | u
        · exact .inl (u.1 ▸ m)
        · rw [u.2] at m
          exact (List.mem_cons.1 m).elim (fun k => .inr ⟨a, List.mem_cons_self, u.1, k⟩) .inl
      · exact .inr ⟨i, List.mem_cons_of_mem _ m, k⟩
    · rcases m with m | ⟨i, m, k⟩
      · exact .inl (r6.elim (fun u => u.1 ▸ m) fun u => u.2 ▸ List.mem_cons_of_mem _ m)
      · rcases List.mem_cons.1 m with rfl | m
        · exact .inl (r6.elim (fun u => absurd ⟨k.1, k.2.1, ho ▸ k.2.2.1⟩ u.2) fun u => by rw [u.2, k.2.2.2]; exact List.mem_cons_self)
        · exact .inr ⟨i, m, k⟩
theorem lax_lap {b : Nat} {G L : List Place} {who : Place → Moulin.Id} {task : Place → Moulin.Call} {e : Entry} {e' : Place → Entry} {inp : Place → Bytes}
    {msg : Bytes} (hm : IsBytes msg) {w : World Store} {x : Place → PartyCode} (n : L.Nodup) (s : L ⊆ G)
    (h : ∀ i ∈ L, e' i ∈ [Entry.begin, .phase, .handed, .free] ∧ code (e' i) = JCode.entry e ∧ IsBytes (inp i) ∧ ((x i).act O e (inp i) msg [] []).clean)
    (f : w.flag = false ∧ ∀ P ∈ w.procs, P.said <+: P.calls) (M : ∃ y, Mirror w b G who y ∧ ∀ i ∈ L, y i = x i)
    (T : ∀ i ∈ G, (tasks w)[b + G.idxOf i]? = some (who i, task i)) :
    let out := fun i => ((x i).act O e (inp i) msg [] []).out
    ∃ w', Runs O (codeMachine code) W w (calls b G L e' inp msg out) w' ∧ Keeps b w w' ∧
      (∃ y, Mirror w' b G who y ∧ ∀ i ∈ L, y i = (x i).act O e (inp i) msg [] []) ∧
      Adds w w' (fun z => ∃ i ∈ L, e' i = .begin ∧ z = approval (who i) (task i) msg)
        fun z => ∃ i ∈ L, e' i = .begin ∧ (task i).e = .batch ∧ out i ≠ [] ∧ z = approval (who i) (task i) msg := by
  obtain ⟨y, M, ey⟩ := M
  intro out
  obtain ⟨w', a1, a2, a3, a4⟩ := lax_calls (O := O) (W := W) (code := code) (e := fun _ => e) (e' := e') (inp := inp) (out := out) hm L w y n
    (fun i m => by rw [ey i m]; exact ⟨s m, (h i m).1, (h i m).2.1, (h i m).2.2.1, (h i m).2.2.2, rfl⟩) f.1 f.2 M T
  exact ⟨w', a1, a2, ⟨_, a3, fun i m => by rw [if_pos m, ey i m]⟩, a4⟩
theorem Adds.then {w w' w'' : World Store} {new must new' must'} (a : Adds w w' new must) (b : Adds w' w'' new' must') (n : ∀ z, ¬ new' z) :
    Adds w w'' new must := ⟨b.flag, b.said, fun z m => a.only z ((b.only z m).resolve_right (n z)), fun z m => b.keep z (.inl (a.keep z m))⟩

variable {h : ∀ d, (W d).Fit} {o : Ops} {J J' : Job}
attribute [local irreducible] session Job.run coordinator marks JCode.entry call hello Job.moves Job.made Job.start oct Fips.verify Key.pk
attribute [local irreducible] reply1 reply2 freeIn calls PartyCode.act in
theorem lax_phase (hO : Tied O o) (hc : ∀ e, e ≠ .handed → code e = JCode.entry e) {R : Par} (nd : R.places.Nodup) (rs : RS) {t : Nat} (ht : t < 256)
    {I : List Nat} (hI : Shape I) {M : Bytes} (hM : IsBytes M) {e : Place → Entry}
    (he : ∀ i, e i ∈ [Entry.begin, .handed] ∧ code (e i) = JCode.entry .begin) {b} {w : World Store} (V : Inv w) {x : Place → PartyCode} {P : Place → SP}
    (T : ∀ i ∈ R.S, ∃ a fl, Tie W (setup W h) o J i (x i) (P i) a fl) (m : Mirror w b R.places J.who x)
    (tk : ∀ i ∈ R.places, (tasks w)[b + R.places.idxOf i]? = some (J.who i, J.task O W i)) :
    let c := phaseC O o R rs t I M x
    ∃ w', Runs O (codeMachine code) W w (phasePlay o R rs t I M b e c) w' ∧ Keeps b w w' ∧
      Adds w w' (fun z => ∃ i ∈ R.S, e i = .begin ∧ z = approval (J.who i) (J.task O W i) M)
        fun z => ∃ i ∈ R.S, e i = .begin ∧ (J.task O W i).e = .batch ∧ c.m1 i ≠ [] ∧ z = approval (J.who i) (J.task O W i) M := by
  have nb : IsBytes ([] : Bytes) := ib_nil
  have T1 := fun i hi => (T i hi).elim fun a x => x.elim fun fl y =>
    (⟨_, y.act hO (e := .begin) (by simp) (codeBytes_bytes I) hM⟩ : ∃ fl, Tie W (setup W h) o J i _ _ _ fl)
  have B1 := fun i => (phase_bytes o R rs M ht hI (fun i hi => (T1 i hi).elim fun _ y => y.bytes) i).1
  have T2 := fun i hi => (T1 i hi).elim fun fl y => (⟨_, y.act hO (e := .phase) (by simp) (B1 i) nb⟩ : ∃ fl, Tie W (setup W h) o J i _ _ _ fl)
  have B2 := fun i => (phase_bytes o R rs M ht hI (fun i hi => (T2 i hi).elim fun _ y => y.bytes) i).2.1
  have T3 := fun i hi => (T2 i hi).elim fun fl y => (⟨_, y.act hO (e := .phase) (by simp) (B2 i) nb⟩ : ∃ fl, Tie W (setup W h) o J i _ _ _ fl)
  have B3 := fun i => (phase_bytes o R rs M ht hI (fun i hi => (T3 i hi).elim fun _ y => y.bytes) i).2.2
  have T4 := fun i hi => (T3 i hi).elim fun fl y => (⟨_, y.act hO (e := .free) (by simp) (B3 i) nb⟩ : ∃ fl, Tie W (setup W h) o J i _ _ _ fl)
  have n : R.S.Nodup := nd.sublist (List.sublist_append_left ..)
  have s : R.S ⊆ R.places := List.subset_append_left ..
  obtain ⟨w1, x1, k1, m1, a1⟩ := lax_lap (O := O) (W := W) (code := code) (e := .begin) (e' := e) hM n s
    (fun i hi => ⟨by have := (he i).1; revert this; generalize e i = u; cases u <;> simp, (he i).2, codeBytes_bytes I, (T1 i hi).elim fun _ y => y.clean⟩)
    ⟨V.flag, V.said⟩ ⟨x, m, fun _ _ => rfl⟩ tk
  obtain ⟨w2, x2, k2, m2, a2⟩ := lax_lap (O := O) (W := W) (code := code) (e := .phase) (e' := fun _ => .phase) nb n s
    (fun i hi => ⟨by simp, hc _ nofun, B1 i, (T2 i hi).elim fun _ y => y.clean⟩) ⟨a1.flag, a1.said⟩ m1 (k1.tasks ▸ tk)
  obtain ⟨w3, x3, k3, m3, a3⟩ := lax_lap (O := O) (W := W) (code := code) (e := .phase) (e' := fun _ => .phase) nb n s
    (fun i hi => ⟨by simp, hc _ nofun, B2 i, (T3 i hi).elim fun _ y => y.clean⟩) ⟨a2.flag, a2.said⟩ m2 ((k1.trans k2).tasks ▸ tk)
  obtain ⟨w4, x4, k4, -, a4⟩ := lax_lap (O := O) (W := W) (code := code) (e := .free) (e' := fun _ => .free) nb n s
    (fun i hi => ⟨by simp, hc _ nofun, B3 i, (T4 i hi).elim fun _ y => y.clean⟩) ⟨a3.flag, a3.said⟩ m3 ((k1.trans (k2.trans k3)).tasks ▸ tk)
  exact ⟨w4, x1.append (x2.append (x3.append x4)), k1.trans (k2.trans (k3.trans k4)),
    ((a1.then a2 fun _ ⟨_, _, z, _⟩ => nomatch z).then a3 fun _ ⟨_, _, z, _⟩ => nomatch z).then a4 fun _ ⟨_, _, z, _⟩ => nomatch z⟩

theorem lax_find {α : Type} {p q : α → Bool} {a : α} : ∀ {l : List α}, l.find? p = some a → q a → (l.filter q).find? p = some a
  | x :: l, f, k => by
    by_cases c : p x
    · rw [List.find?_cons_of_pos c] at f; cases f; rw [List.filter_cons_of_pos k, List.find?_cons_of_pos c]
    · rw [List.find?_cons_of_neg c] at f
      by_cases d : q x
      · rw [List.filter_cons_of_pos d, List.find?_cons_of_neg c]; exact lax_find f k
      · rw [List.filter_cons_of_neg d]; exact lax_find f k
/-- J is a key generation with no corrupt party, and J' a batch of the same parties on its stored shares, on other coins. -/
structure Then (O : Oracle) (W : Num → Com) (h : ∀ d, (W d).Fit) (o : Ops) (J J' : Job) : Prop where
  first : Set O W h o J ∧ J.C.hd.kind = .keygen ∧ (W J.old).bad = []
  second : Set O W h o J' ∧ J'.C.hd.kind = .batch
  same : J'.old = J.old ∧ J'.C.kem = J.C.kem ∧ J'.C.hedge = J.C.hedge ∧ J'.C.file = (session o (setup W h) J.C 28).file ∧
    ((setup W h).par J'.C.hd).places ⊆ ((setup W h).par J.C.hd).places ∧ ∀ i, J'.coins i ≠ J.coins i
theorem lax_batch (n : Nat) (S : Then O W h o J J') {fl y k} (rep : Reported W J ((setup W h).par J.C.hd).S (J.run O W o (setup W h) 28).1 fl y k) :
    let U := setup W h; let G := (U.par J'.C.hd).places; let b := (U.par J.C.hd).places.length
    ∃ v, Runs O (codeMachine JCode.entry) W (start _) (J.opening O W o U ++ J'.moves O W o U b n) v ∧ Inv v ∧ Mirror v b G J'.who (J'.run O W o U n).1 ∧
      (∀ i ∈ G, (tasks v)[b + G.idxOf i]? = some (J'.who i, J'.task O W i)) ∧
      ∀ u code, Keeps b v u → u.Born (codeMachine code) k.pk ∧ ((tasks u).map fun t => (t.1, t.2.coins)).Nodup := by
  intro U G b
  obtain ⟨⟨S, hk, hb⟩, ⟨S', hk'⟩, d1, d2, d3, d4, d5, d6⟩ := S
  obtain ⟨w, a1, a2, a3, a4, a5, a6⟩ := opening_run (code := JCode.entry) S hk hb fun _ _ => rfl
  have lb : w.procs.length = b := by simpa [tasks] using congrArg List.length a4
  have em : ∀ i, J'.made O i = J.made O i := fun i => by rw [Job.made, Job.made, d2, d3]
  have ew : J'.who = J.who := funext fun i => by rw [Job.who, Job.who, d1]
  have p := places_facts S (by rw [hk]; nofun); have p' := places_facts S' (by rw [hk']; nofun)
  obtain ⟨v, b1, b2, -, -, b5, b6, b7, -⟩ := moves_run (code := JCode.entry) S' (by rw [hk']; nofun) (d1 ▸ hb) (fun _ _ => rfl) a2
    (fun j m => by rw [em, d1]; exact a3 j (d1 ▸ m)) (fun i m => by
      have en : J'.entry i = .batch := by rw [Job.entry, hk']
      obtain ⟨-, g2, g3, -⟩ := S'.2.2.2.2 i m
      have f := (a6 i (d5 m)).trans ((followsC O W h o J 28 S).2 i (d5 m)).2.2
      rw [Job.added, en] at g2 ⊢
      simp only [given, Option.isSome_map] at g2 ⊢
      obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 g2
      have es : J'.partySlot i = J.partySlot i := by rw [Job.partySlot, Job.partySlot, (p'.2 i m).2.2, (p.2 i (d5 m)).2.2, d1]
      rw [← d4, e, Option.map_some] at f
      obtain ⟨z, f1, f2⟩ := Option.map_eq_some_iff.1 f
      simp only [World.input, ew, e, Option.map_some, es]
      rw [lax_find f1 (decide_eq_true (by
        rw [f2, ← (g3 x e).2, Job.bytesOfFile, filePub]
        simp only [List.append_assoc]
        exact List.take_left' (length_bytesOf _))), Option.map_some, f2]
      rfl) n
  rw [lb] at b1 b7
  refine ⟨v, a1.append b1, b2, b7, fun i m => ?_, fun u code c => ⟨born_of S hk rfl a4 a5 rep fun n z => (c.low n (lb ▸ z)).trans (b6 n z), ?_⟩⟩
  · have l : (tasks w).length = b := by rw [tasks, List.length_map, lb]
    rw [b5, List.getElem?_append_right (by omega), l, Nat.add_sub_cancel_left, List.getElem?_map, Basics.at_idxOf m]; rfl
  rw [c.tasks, b5, a4, List.map_append, List.map_map, List.map_map, ew]
  refine List.nodup_append.2 ⟨Basics.nodup_map p.1 fun i m j m' e => who_inj J i m j m' (Prod.mk.inj e).1,
    Basics.nodup_map p'.1 fun i m j m' e => who_inj J i m j m' (Prod.mk.inj e).1, fun a m a' m' e => ?_⟩
  obtain ⟨i, n, rfl⟩ := List.mem_map.1 m; obtain ⟨j, n', rfl⟩ := List.mem_map.1 m'
  obtain rfl := who_inj J i n j (d5 n') (Prod.mk.inj e).1
  exact d6 i (Prod.mk.inj e).2.symm
/-- The signers in the task are those of the run, and the key in the stored share is that of the head. -/
theorem lax_task (S : Set O W h o J) (hk : J.C.hd.kind = .batch) {i : Place} (m : i ∈ ((setup W h).par J.C.hd).places) :
    signers J.inp = ((setup W h).par J.C.hd).S.map (·.val) ∧ Quorum W J.old (signers J.inp) ∧
    ∀ k, J.C.hd.kh = some k → ((J.task O W i).msg.drop 1248).take 1952 = k.pk := by
  obtain ⟨-, -, -, t⟩ := S.2.2.2.2 i m
  have en : J.entry i = .batch := by rw [Job.entry, hk]
  rw [en, ((places_facts S (by rw [hk]; nofun)).2 i m).2.2] at t
  simp only [taskOf] at t
  obtain ⟨x, hx, t⟩ := Option.bind_eq_some_iff.1 t
  obtain ⟨⟨s, -, -, -, k⟩, t⟩ := Option.ite_none_right_eq_some.1 t
  have e := (Prod.mk.inj (Option.some.inj t)).1
  have sv : (toFin (setOf J.inp)).map (·.val) = setOf J.inp := by
    rw [toFin, List.map_map]
    exact (List.map_congr_left fun i hi => Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (s.2.1 i hi) (h J.old).2.2.2.1)).trans (List.map_id _)
  have nd : (setOf J.inp).Nodup := s.1.imp fun a => Nat.ne_of_lt a
  refine ⟨?_, ?_, fun k c => ?_⟩
  · rw [← e]
    simp only [Setup.par, List.map_map, signers, E2E.Head.W, true_and]
    by_cases z : J.inp.getD 65 0 = 0
    · rw [if_pos z, if_neg (fun c => c z)]; exact sv.symm
    · rw [if_neg z, if_pos z, List.map_take]; exact congrArg _ sv.symm
  · unfold signers Quorum
    by_cases z : J.inp.getD 65 0 = 0
    · rw [if_pos z]; exact ⟨s.2.2.1, nd, s.2.1⟩
    · simp only [if_neg z] at k ⊢
      exact ⟨by rw [List.length_take]; omega, nd.sublist (List.take_sublist ..), fun i x => s.2.1 i (List.mem_of_mem_take x)⟩
  · rw [← e] at c; cases c
    have l : ((J.made O i).1 ++ bytesOf x.name).length = 1248 := by rw [List.length_append, made_eq S.2.1, octs_ek.1, length_bytesOf]
    simp only [Job.task, Job.added, en, given, hx, Option.map_some, Option.getD_some, filePub, List.append_assoc]
    rw [← List.append_assoc, List.drop_left' l]
    exact List.take_left' (by rw [asm_pk, List.length_append, length_rho, Pm.length_pack (by decide)])
theorem may_map {Q A α β : Type} {O : Q → A} {f : α → β} {r : β} {T : Prog Q A α} (m : May O (T.map f) r) : ∃ t, May O T t ∧ r = f t := by
  induction T with
  | ret x => exact ⟨x, rfl, m⟩
  | ask q k ih => exact ih _ m
  | coin d k ih => obtain ⟨b, s, m⟩ := m; obtain ⟨t, u, v⟩ := ih b m; exact ⟨t, ⟨b, s, u⟩, v⟩
theorem may_gives {Q A α : Type} {O : Q → A} {u v : α} {T : Prog Q A α} (g : Gives O T u) (m : May O T v) : v = u := by
  induction T with
  | ret x => exact m.trans g.symm
  | ask q k ih => exact ih _ g m
  | coin d k ih => exact g.elim
/-- Calls stop at a place whose entry gives no reply, where the move names one. -/
theorem calls_stop {b : Nat} {G : List Place} {e : Place → Entry} {inp out : Place → Bytes} {msg : Bytes} (hm : IsBytes msg) {a : Place} (ga : a ∈ G)
    (hi : IsBytes (inp a)) {x : PartyCode}
    (cl : replies (marks O (JCode.entry (e a)) [x.store.1, x.store.2, inp a, msg, [], []]) = [([], [])]) (ho : out a ≠ []) {l w'} : ∀ (L : List Place) (w : World Store), L ⊆ G → a ∈ L →
    (∃ P, w.procs[b + G.idxOf a]? = some P ∧ P.store = x.store) → ¬ Runs O (codeMachine JCode.entry) W w (calls b G L e inp msg out ++ l) w'
  | i :: L, w, s, m, ⟨P, hP, ps⟩, ⟨r, x1, x2, x3⟩ => by
    by_cases z : i = a
    · subst z
      simp only [Moulin.step, hP, oct_nat hi, oct_nat hm] at x1
      obtain ⟨l, y, e1, e2, e3⟩ := x2
      split at x1
      · obtain ⟨t, u, rfl⟩ := may_map x1
        have g : Gives O ((codeMachine JCode.entry).exec (e i) P.store ⟨inp i, msg, [], []⟩)
            (trace O (JCode.entry (e i)) [x.store.1, x.store.2, inp i, msg, [], []]) := ps ▸ events_gives O (JCode.entry (e i)) _
        obtain rfl := may_gives g u
        cases e1
        rw [marks, replies_noLeak] at cl
        rw [replies_see, cl] at e2
        obtain rfl : [] = y := (Prod.mk.inj (List.cons.inj e2).1).1
        exact ho (List.suffix_nil.1 e3)
      · cases x1; cases e1; cases e2
    · have gi := s List.mem_cons_self
      have ne : b + G.idxOf i ≠ b + G.idxOf a := fun k => z (by
        have := congrArg (G[·]?) (Nat.add_left_cancel k)
        simp only [Basics.at_idxOf ga, Basics.at_idxOf gi] at this
        exact Option.some.inj this)
      refine calls_stop hm ga hi cl ho L r.2 (fun _ k => s (List.mem_cons_of_mem _ k)) ((List.mem_cons.1 m).resolve_left (Ne.symm z)) ⟨P, ?_, ps⟩ x3
      simp only [Moulin.step] at x1
      split at x1
      · split at x1
        · obtain ⟨t, -, rfl⟩ := may_map x1
          exact (List.getElem?_set_ne ne).trans hP
        · cases x1; exact hP
      · cases x1; exact hP
variable {k : Key} {x d a rs wh un used t} {I : List Nat} {M : Bytes}
/-- At a ready signer the request is answered, and handed tags are not. -/
theorem ready_answers {U hd P} (r : Ready o U hd k x d a rs wh un used t P) (q : Asked un t I M) {i : Place} (m : i ∈ (U.par hd).S) (inp msg : Bytes) :
    outOf (call o U (P i) .begin (codeBytes I) M).1 ≠ [] ∧ call o U (P i) .handed inp msg = still (P i) := by
  refine ⟨fun z => ?_, ?_⟩
  · rw [ph_begin r q m] at z
    have := congrArg List.length z
    simp only [ans1, sealed, outOf, xorB, plain, Big.take, tab, List.length_append, List.length_zipWith, List.length_replicate, List.length_map,
      List.length_range, List.length_nil] at this
    omega
  · obtain ⟨e1, -, -, -, -, -, ⟨c, c', e7⟩, e8, -⟩ := r.partySlot i m
    have l : ¬ ((P i).cs.getD []).length < (U.par (P i).hd).k + 9 := by
      rw [e7, e1, Option.getD_some, List.length_append, e8, r.pk]; simp
    unfold call handed
    dsimp only
    rw [if_pos (show ¬ (_ ∧ _ ∧ _ ∧ _ ∧ _) from fun z => l z.2.2.2.1), ite_self, ite_self]
theorem lax_wins {m : Machine XQ Store} {w : World Store} {f : Forgery} (hW : ∀ d, (W d).Fit) (fl : w.flag = false) (s : ∀ P ∈ w.procs, P.said <+: P.calls)
    (u : ((tasks w).map fun t => (t.1, t.2.coins)).Nodup) (b : w.Born m f.1.nat) (c : ¬ w.Signed W f.1.nat f.2.1.nat)
    (g : Gives O (Fips.verify f.1.nat f.2.1.nat f.2.2.nat) (some true)) : Gives O (won m W w Fips.verify f) true := by
  have a : ¬ w.NoGood W := fun h => by
    obtain ⟨d, L, q, z⟩ := hits W w hW s h
    obtain ⟨i, m, y⟩ : ∃ i ∈ L, Honest W (d, i) := byContradiction fun n => by
      have := q.2.1.length_le_of_subset (l₂ := (W d).bad) fun i m => byContradiction fun z => n ⟨i, m, q.2.2 i m, z⟩
      have := q.1; have := (hW d).2.1; have := (hW d).2.2.2.2; omega
    obtain ⟨P, p, P', p', e, e', c, d⟩ := z i m y
    exact d (single u P p P' p' (e'.trans e.symm) c)
  rw [won, if_neg (by simp [fl]), if_pos ⟨a, b, c⟩]
  exact g.map _

theorem lax_of (n : Nat) (S : Then O W h o J J') {fl y} (rep : Reported W J ((setup W h).par J.C.hd).S (J.run O W o (setup W h) 28).1 fl y k)
    (r : Ready o (setup W h) J'.C.hd k x d a rs wh un used 0 (session o (setup W h) J'.C n).P) (q : Asked un 0 I M) :
    let U := setup W h; let R := U.par J'.C.hd; let s := J'.run O W o U n; let b := (U.par J.C.hd).places.length
    let pre := J.opening O W o U ++ J'.moves O W o U b n
    let ph := fun e => phasePlay o R s.2 0 I M b e (phaseC O o R s.2 0 I M s.1)
    ∃ v, Runs O (codeMachine JCode.entry) W (start _) pre v ∧ Runs O (codeMachine lax) W (start _) pre v ∧
      (∀ z ∈ R.S, let l := ph fun i => if i = z then .handed else .begin
        (∃ w, Runs O (codeMachine lax) W v l w ∧ w.flag = false ∧ ∀ σ : Octets, Gives O (Fips.verify k.pk M σ.nat) (some true) →
          Gives O (won (codeMachine lax) W w Fips.verify (oct k.pk, oct M, σ)) true) ∧ ¬ ∃ w, Runs O (codeMachine JCode.entry) W v l w) ∧
      ∃ w, Runs O (codeMachine JCode.entry) W v (ph fun _ => .begin) w ∧ w.flag = false ∧
        ∀ σ : Octets, Gives O (won (codeMachine JCode.entry) W w Fips.verify (oct k.pk, oct M, σ)) false := by
  intro U R s b pre ph
  obtain ⟨v, a1, a2, a3, a4, a5⟩ := lax_batch n S rep
  obtain ⟨⟨-, -, hb⟩, ⟨S', hk'⟩, d1, -⟩ := S
  rw [← d1] at hb
  have hc : ∀ e, e ≠ .handed → lax e = JCode.entry e := fun e z => if_neg z
  have p := places_facts S' (by rw [hk']; nofun)
  have sub : R.S ⊆ R.places := List.subset_append_left ..
  have T := fun i (m : i ∈ R.S) => (tie_run S' n).2 i (sub m)
  have bk : (oct k.pk).nat = k.pk := oct_nat (JPf.key_bytes k)
  have ans : ∀ i ∈ R.S, (phaseC O o R s.2 0 I M s.1).m1 i ≠ [] := fun i m z =>
    (ready_answers r q m [] []).1 (((T i m).act S'.1 (e := .begin) (by simp) (codeBytes_bytes I) q.bytes).out.symm.trans z)
  refine ⟨v, a1, a1.unhanded hc fun z m => (List.mem_append.1 m).elim (opening_unhanded J o U z) (moves_unhanded J' o U b n z), fun z hz => ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨w, c1, c2, c3⟩ := lax_phase (code := lax) S'.1 hc p.1 s.2 (t := 0) (by decide) q.shape q.bytes (e := fun i => if i = z then .handed else .begin)
      (fun i => by split; exact ⟨by simp, if_pos rfl⟩; exact ⟨by simp, if_neg nofun⟩) a2 (fun i m => ⟨_, _, T i m⟩) a3 a4
    refine ⟨w, c1, c3.flag, fun σ g => lax_wins h c3.flag c3.said (a5 w lax c2).2 (by dsimp only; rw [bk]; exact (a5 w lax c2).1) (fun ⟨d, L, u, k⟩ => ?_)
      (by dsimp only; rw [bk, oct_nat q.bytes]; exact g)⟩
    have on : ∀ j ∈ L, Honest W (d, j) → ∃ i ∈ R.S, i ≠ z ∧ (d, j) = J'.who i ∧ L = signers J'.inp := fun j m y => by
      obtain ⟨i, m, e, g⟩ := (c3.only _ (k j m y)).resolve_left (by rw [a2.begun]; nofun)
      exact ⟨i, m, fun c => (by rw [if_pos c] at e; cases e), (Prod.mk.inj g).1, (Prod.mk.inj (Prod.mk.inj g).2).1⟩
    obtain ⟨j, m, y⟩ : ∃ j ∈ L, Honest W (d, j) := byContradiction fun n => by
      have := u.2.1.length_le_of_subset (l₂ := (W d).bad) fun i m => byContradiction fun z => n ⟨i, m, u.2.2 i m, z⟩
      have := u.1; have := (h d).2.1; have := (h d).2.2.2.2; omega
    obtain ⟨_, -, -, e, eL⟩ := on j m y
    obtain rfl : d = J'.old := (Prod.mk.inj e).1
    obtain ⟨i, -, ne, e, -⟩ := on z.val (by rw [eL, (lax_task S' hk' (sub hz)).1]; exact List.mem_map_of_mem hz)
      ⟨(p.2 z (sub hz)).2.1, by show _ ∉ (W J'.old).bad; rw [hb]; nofun⟩
    exact ne (Fin.ext (Prod.mk.inj e).2.symm)
  · rintro ⟨w, c⟩
    obtain ⟨P, p1, -, p3⟩ := a3 z (sub hz)
    have t := T z hz
    have A := (repJ.call W h O o S'.1 .handed (by simp) (codeBytes I) M _ (codeBytes_bytes I) q.bytes).2 _ t.rep
    rw [(ready_answers r q hz _ _).2] at A
    exact calls_stop (x := s.1 z) q.bytes (sub hz) (codeBytes_bytes I) (by rw [if_pos rfl]; exact A.reply) (ans z hz) R.S v sub hz ⟨P, p1, p3⟩ c
  · obtain ⟨w, c1, c2, c3⟩ := lax_phase (code := JCode.entry) S'.1 (fun _ _ => rfl) p.1 s.2 (t := 0) (by decide) q.shape q.bytes (e := fun _ => .begin)
      (fun i => ⟨by simp, rfl⟩) a2 (fun i m => ⟨_, _, T i m⟩) a3 a4
    obtain ⟨z, hz⟩ := List.exists_mem_of_length_pos (l := R.S) (Nat.lt_of_lt_of_le (Nat.succ_pos _) S'.2.1.1.1.S_len)
    have g : w.Signed W k.pk M := ⟨J'.old, signers J'.inp, (lax_task S' hk' (sub hz)).2.1, fun j m _ => by
      rw [(lax_task S' hk' (sub hz)).1] at m
      obtain ⟨i, mi, rfl⟩ := List.mem_map.1 m
      refine c3.keep _ (.inr ⟨i, mi, rfl, by rw [Job.task, Job.entry, hk'], ans i mi, ?_⟩)
      rw [approval, (lax_task S' hk' (sub mi)).2.2 k r.ok.2.2]; rfl⟩
    refine ⟨w, c1, c3.flag, fun σ => ?_⟩
    rw [won, if_neg (by simp [c3.flag]), if_neg fun u => u.2.2 (by dsimp only; rw [bk, oct_nat q.bytes]; exact g)]
    rfl
/-- **A program that drops a test loses, and the program itself refuses this play.** J is a key generation that reports k, and J' a batch on its stored shares
that leaves its signers ready (honest_batch); both programs reach the world v. All signers but any one, z, approve M, and z is called by the entry for
handed tags. The program lax gives the replies of the honest phase, from which Assemble forms its signature (honest_signs), and each signature on M
that verifies wins, with the flag down. The program itself does not give these replies; it gives them if z approves too, and then nothing on M wins. -/
theorem lax_loses (S : Then O W h o J J') {fl y} (rep : Reported W J ((setup W h).par J.C.hd).S (J.run O W o (setup W h) 28).1 fl y k)
    (r : Ready o (setup W h) J'.C.hd k x d a rs wh un used 0 (J'.C.after o (setup W h) [])) (q : Asked un 0 I M) :
    let U := setup W h; let R := U.par J'.C.hd; let s := J'.run O W o U 20; let b := (U.par J.C.hd).places.length
    let pre := J.opening O W o U ++ J'.moves O W o U b 20
    let ph := fun e => phasePlay o R s.2 0 I M b e (phaseC O o R s.2 0 I M (J'.after O W o U []))
    ∃ v, Runs O (codeMachine JCode.entry) W (start _) pre v ∧ Runs O (codeMachine lax) W (start _) pre v ∧
      (∀ z ∈ R.S, let l := ph fun i => if i = z then .handed else .begin
        (∃ w, Runs O (codeMachine lax) W v l w ∧ w.flag = false ∧ ∀ σ : Octets, Gives O (Fips.verify k.pk M σ.nat) (some true) →
          Gives O (won (codeMachine lax) W w Fips.verify (oct k.pk, oct M, σ)) true) ∧ ¬ ∃ w, Runs O (codeMachine JCode.entry) W v l w) ∧
      ∃ w, Runs O (codeMachine JCode.entry) W v (ph fun _ => .begin) w ∧ w.flag = false ∧
        ∀ σ : Octets, Gives O (won (codeMachine JCode.entry) W w Fips.verify (oct k.pk, oct M, σ)) false := by
  dsimp only
  rw [Crew.after, List.zipIdx_nil, List.foldl_nil] at r
  rw [Job.after, List.zipIdx_nil, List.foldl_nil]
  exact lax_of _ S rep r q
theorem lax_check : (Program.check [JCode.j_asm]).isOk = true := by decide +kernel
theorem lax_len (f : Nat → Nat) : ∀ l : List Nat, (l.map fun i => le 2 (f i)).flatten.length = 2 * l.length
  | [] => rfl
  | a :: l => by rw [List.map_cons, List.flatten_cons, List.length_append, length_le, lax_len f l, List.length_cons]; omega
/-- Assemble replies bytes. -/
theorem lax_bytes {R ψ m g c σ} (hM : IsBytes M ∧ M.length < 2 ^ 64)
    (e : marks O JCode.j_asm [[], [], asmIn o R k rs wh I M ψ m g c, M, [], []] = [.reply σ []]) : IsBytes σ := by
  have b : IsBytes (asmIn o R k rs wh I M ψ m g c) := ib_app (ib_app (ib_app (JPf.key_bytes k) (ib_le _ _)) fun x hx => by
    obtain ⟨_, a, z⟩ := List.mem_flatten.1 hx
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 a
    exact ib_le _ _ x z) (encQ_lt _)
  have l : (asmIn o R k rs wh I M ψ m g c).length < 2 ^ 64 := by
    unfold asmIn
    simp only [List.length_append, length_le, Moulin.length_encQ, tab, lax_len, List.length_map, List.length_range]
    rw [asm_pk, List.length_append, Pm.length_rho, Pm.length_pack (by decide)]
    decide
  have u : Ev.reply σ [] ∈ marks O JCode.j_asm [[], [], asmIn o R k rs wh I M ψ m g c, M, [], []] := e ▸ List.mem_singleton_self _
  unfold marks at u
  exact ((widths_sound (O := O) (O' := O) lax_check (List.mem_singleton_self _) (by
    simp only [List.forall_mem_cons]
    exact ⟨⟨by decide, nofun⟩, ⟨by decide, nofun⟩, ⟨l, b⟩, ⟨hM.2, hM.1⟩, ⟨by decide, nofun⟩, ⟨by decide, nofun⟩, nofun⟩) fun _ _ _ _ => rfl).2 (.reply σ [])
    (List.mem_filter.1 u).1).1
open Sig.Assemble in
/-- **The program lax loses.** With the premises of lax_loses and those of honest_signs, on a message shorter than 2^64 bytes: the play of lax_loses
ends with the flag down, Assemble forms a signature from the bytes with which the replies of lax end, and this signature verifies and wins. -/
theorem lax_signs (S : Then O W h o J J') {fl y} (rep : Reported W J ((setup W h).par J.C.hd).S (J.run O W o (setup W h) 28).1 fl y k)
    (q : Asked un 0 I M) (hM : M.length < 2 ^ 64) (L g) :
    let U := setup W h; let R := U.par J'.C.hd; let rs := (J'.run O W o U 20).2; let P := J'.C.after o U []
    let b := (U.par J.C.hd).places.length
    Ready o U J'.C.hd k x d a rs wh un used 0 P →
    let s := phaseC O o R rs 0 I M (J'.after O W o U []); let ψ := psiOf o R rs I M s.m1; let A := o.E.xa k.ρ
    evalH o.H (picksOf o.E A R rs.cs wh (evalH o.H (muProg k M)) ψ I) = some L →
    selected x d (withKits I (R.kits rs.cs I) L) = some g → ¬ Stray o R I d P s.m3 (some g) →
    let c := L.getD g 0; let e := (nonces I).getD (g / 2) 0; let wt := wtAt o R k rs wh I ψ g; let κ := offsetOf o k M wt c
    let zz := zOf (polyQ (response o R rs I ψ s.m3 g) 0) (fun _ => 0) κ
    (∀ B, Gives O (Fips.expandA (rhoBytes k.ρ)) B → ∀ r ∈ B, 256 ≤ r.length) → ShortZ zz →
    Sig.Encode.weight (hOf A (high1 k) (toq c) zz (w1Of A wt κ)) ≤ 55 →
    (∀ i, i < 6 → ∀ j, j < 256 → (Sig.cmod (coef (toq c * low0 k i -
      (polyQ (fun n => a.q (2816 * e + n) + ypub R rs.cs rs.h e n) 0 (5 + i) + toq c * polysQ x (5 + i))) j) 8380417).natAbs ≤ 261120) →
    ∀ z ∈ R.S, ∃ w, ∃ σ : Octets, Runs O (codeMachine lax) W (start _) ((J.opening O W o U ++ J'.moves O W o U b 20) ++
        phasePlay o R rs 0 I M b (fun i => if i = z then .handed else .begin) s) w ∧
      w.flag = false ∧ marks O JCode.j_asm [[], [], asmIn o R k rs wh I M ψ s.m3 g c, M, [], []] = [.reply σ.nat []] ∧
      Gives O (Fips.verify k.pk M σ.nat) (some true) ∧ Gives O (won (codeMachine lax) W w Fips.verify (oct k.pk, oct M, σ)) true := by
  have H := honest_signs O W h o J' k x d a wh un used [] I M L g S.second.1
  dsimp only at H ⊢
  intro r e1 e2 e3 b0 b1 b2 b3 z hz
  obtain ⟨-, σ, s1, s2⟩ := H nofun r q.t q.shape q.un q.head q.bytes e1 e2 e3 b0 b1 b2 b3
  obtain ⟨v, -, a0, a, -⟩ := lax_loses S rep r q
  obtain ⟨⟨w, a1, a2, a3⟩, -⟩ := a z hz
  have e := oct_nat (lax_bytes ⟨q.bytes, hM⟩ s1)
  exact ⟨w, oct σ, a0.append a1, a2, by rw [e]; exact s1, by rw [e]; exact s2, a3 _ (by rw [e]; exact s2)⟩
/-- **The premise Then can be met**: after a key generation whose parties hold their stored shares (key_holds), each admissible list of parties has
a batch on them that follows it. Reports and ready stores come from honest_keygen and honest_batch, under their conditions. -/
theorem lax_met (S : Set O W h o J) (hk : J.C.hd.kind = .keygen) (hb : (W J.old).bad = []) {X y}
    (H : Holds o W J.old X (session o (setup W h) J.C 28).file y k x) {L : List Nat} {κ w : Nat} (q : Quor (W J.old) L)
    (c : 2 ≤ κ ∧ 2 * ((W J.old).f + κ - 1) + 1 ≤ L.length ∧ (W J.old).T ≤ w ∧ w ≤ L.length) :
    ∃ J', let R := (setup W h).par J'.C.hd
      Then O W h o J J' ∧ J'.C.hd.kh = some k ∧ J'.C.name = some y ∧ R.places.map (·.val) = L ∧ Kept o R.places R.f J'.C.file y k x := by
  obtain ⟨hd, a, b, s1, s2, s3, s4, s5, -⟩ := batch_job O W h o J.old X _ y k x { J.C with per := fun i => if J.C.per i = 0 then 1 else 0 } L κ w S.1 H
    (fun i _ => by rw [hb]; nofun) ⟨fun i => ⟨(S.2.1.2.2.1 i).1, (S.2.1.2.2.1 i).2.1, by show (if _ then 1 else 0) < _; split <;> decide⟩, S.2.1.2.2.2⟩ q c.1 c.2.1 c.2.2.1 c.2.2.2
  refine ⟨_, ⟨⟨S, hk, hb⟩, ⟨s1, s2⟩, rfl, rfl, rfl, rfl, fun i m => ?_, fun i e => ?_⟩, s3, rfl, s4, s5⟩
  · obtain ⟨j, hj⟩ := List.exists_mem_of_length_pos (l := ((setup W h).par J.C.hd).S) (Nat.lt_of_lt_of_le (Nat.succ_pos _) S.2.1.1.1.S_len)
    have hj : j ∈ ((setup W h).par J.C.hd).places := List.mem_append_left _ hj
    have t := (S.2.2.2.2 j hj).2.2.2
    rw [show J.entry j = .keygen by rw [Job.entry, hk], ((places_facts S (by rw [hk]; nofun)).2 j hj).2.2] at t
    simp only [taskOf] at t
    obtain ⟨-, t⟩ := Option.ite_none_right_eq_some.1 t
    have l : i.val < (W J.old).N := q.2.1 _ (s4 ▸ List.mem_map_of_mem m)
    rw [← (Prod.mk.inj (Option.some.inj t)).1]
    exact List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_map_of_mem (List.mem_range.2 l), old_of (Nat.lt_of_lt_of_le l (h _).2.2.2.1)⟩)
  · have z := congrArg num (List.append_cancel_left e)
    have := (S.2.1.2.2.1 i).2.2
    simp only [num_le] at z
    split at z <;> omega
end
end Threshold.Moulin.Hon

/-- info: 'Threshold.Moulin.Hon.lax_loses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Hon.lax_loses
/-- info: 'Threshold.Moulin.Hon.lax_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Hon.lax_signs
/-- info: 'Threshold.Moulin.Hon.lax_met' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Hon.lax_met
