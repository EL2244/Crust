import EarnedProperties.Proof.SetsTables
import RimeEarned.Proof.Any
/-! # Any signer set: what a party's code calls, reads and keeps -/
noncomputable section
namespace EarnedProperties.Sets
open Classical Finset Function Common RimeCapped Row RimeCapped.Counts
open RimeEarned (Price Purse Answer)
open RimeCapped.Any (Party PieceSet Signers Masked Tag Key Checks Keyed nearest)
open RimeEarned.AnySet (Request Purses turned after)
variable {G : Sharing} {pr : Price} {D : Any.Draws G} {V : PieceSet G} {late : Bool} {a : Rho × Mat} {key key' : Key G} {checks : Checks G} {α β : Type}

/-! ## The bodies of the steps -/
section
variable (D late a key checks) (s : Any.State G) (h : ℕ)
def onOpen (S : Signers G) (list : Fin G.ρ.T → Dig × Dig) (sums : Fin G.ρ.K → G.ρ.Index) (i : Party G) : Any.Session G → Any.Step D (Seed × Any.State G)
  | .committed u => do
    let gid ← need s.gid
    test ((∃ n, S.at n = i ∧ list n = (u.cm, u.cm')) ∧ (late → G.check (key.rest i S) (checks i)))
    let vw ← Any.Code.ask D (.view gid S list sums)
    pure (u.sd, s.put h i (.opened ⟨u, (s.books i).next, S, list, sums, vw⟩) (((s.books i).opened G.ρ.ns).drawn G.ρ.K))
  | _ => failure
def onRefine (sds : Fin G.ρ.T → Seed) (es : Fin G.ρ.K → Option (Fin G.ρ.J)) (i : Party G) :
    Any.Session G → Any.Step D ((Fin G.ρ.K → Option G.ρ.Fine) × Any.State G)
  | .opened u => do let r ← Any.refine D a.2 (← need s.gid) u sds es; pure (r.1, s.put h i (.refined r.2) (s.books i))
  | _ => failure
def onReveal (msg : Bytes) (live : Fin G.ρ.K → Option G.ρ.Fine) (i : Party G) : Any.Session G → Any.Step D ((Seed × (Party G → Tag)) × Any.State G)
  | .refined u => do
    let r ← reveal D i (.of a (← need s.key)) u msg live
    pure ((u.sd', r.1), { s.put h i (.revealed r.2) (s.books i) with approved := msg :: s.approved })
  | _ => failure
def onSign (sds : Fin G.ρ.T → Seed) (tags : Party G → Tag) (i : Party G) : Any.Session G → Any.Step D ((Fin G.ρ.K → Bool) × Any.State G)
  | .revealed u => do
    let r ← sign D i a.2 (← need s.gid) key u sds tags
    pure (fun j => (r j).isSome, s.put h i (.flagged u.toOpened r) (s.books i))
  | _ => failure
def onRespond (t : Prop) (js : List (Fin G.ρ.K)) (i : Party G) : Any.Session G → Any.Step D (List Masked × Any.State G)
  | .flagged v ready => do test (t ∧ ∀ j ∈ js, (ready j).isSome); (js.mapM (give D key h i v ready)).run s
  | _ => failure
variable {D late a key checks s h}
theorem base_open (S list sums) : RimeEarned.AnySet.step D late a key checks (.open h S list sums) s = s.take D h (onOpen D late key checks s h S list sums) := by
  rw [RimeEarned.AnySet.step]; rfl
theorem base_refine (sds es) : RimeEarned.AnySet.step D late a key checks (.refine h sds es) s = s.take D h (onRefine D a s h sds es) := by
  show Any.answer D a key (.refine h sds es) s = _
  rw [Any.answer]; rfl
theorem step_open (S list sums) : step D late a key checks (.open h S list sums) s = s.take D h (onOpen D late key checks s h S list sums) :=
  base_open (a := a) ..
theorem step_refine (sds es) : step D late a key checks (.refine h sds es) s = s.take D h (onRefine D a s h sds es) :=
  base_refine (late := late) (key := key) (checks := checks) ..
theorem step_reveal (msg live) : step D late a key checks (.reveal h msg live) s = s.take D h (onReveal D a s h msg live) := by rw [step]; rfl
theorem step_sign (sds tags) : step D late a key checks (.sign h sds tags) s = s.take D h (onSign D a key s h sds tags) := by rw [step]; rfl
theorem step_expire : step D late a key checks (.expire h) s = (fun r => ((), r.2)) <$> s.take (β := Unit) D h fun _ _ => failure := rfl
theorem party_respond (u js) (p : Purses G Bytes) : party pr D late a key checks (.respond u h js) (s, p) =
    if ¬ p.Owns h u then pure (.refused, s, p) else if p.Short pr u js then pure (.wait, s, p) else
      (fun r => r.1.elim (.refused, r.2, p) fun z => (.sent z, r.2, p.pay pr h u js)) <$> s.take D h (onRespond D key s h (p.Room pr h js) js) := by
  rw [party]; rfl
end

/-! ## Calls -/
section Calls
variable {Q : Type} {R : Q → Type} {c : Q → Bool}
theorem calls_obind {p : OptionT (Prog Q R) α} {f : α → OptionT (Prog Q R) β} (n : ℕ) {k : ℕ} (h : p.run.Calls c n) (h' : ∀ a, (f a).run.Calls c (k - n))
    (l : n ≤ k := by omega) : (p >>= f).run.Calls c k := by
  rw [OptionT.run_bind, Option.elimM]
  exact h.bind_le (fun o => by cases o; exacts [trivial, h' _]) (by omega)
theorem calls_test {p : Prop} {f : Unit → OptionT (Prog Q R) β} {k : ℕ} (h : p → (f ()).run.Calls c k) : (test p >>= f).run.Calls c k := by
  by_cases e : p
  · have : (test p : OptionT (Prog Q R) Unit) = pure () := by simp only [test, e, if_true]; rfl
    rw [this, pure_bind]; exact h e
  · have : (test p : OptionT (Prog Q R) Unit) = failure := by simp only [test, e, if_false]; rfl
    rw [this]; trivial
theorem calls_olift {p : Prog Q R α} {n : ℕ} (h : p.Calls c n) : (liftM p : OptionT (Prog Q R) α).run.Calls c n := h.bind (b := 0) fun _ => trivial
theorem calls_oeach {k n : ℕ} {f : Fin k → OptionT (Prog Q R) α} (h : ∀ i, (f i).run.Calls c n) : (each k f).run.Calls c (k * n) := by
  induction k with
  | zero => trivial
  | succ k ih => exact calls_obind n (h 0) (fun _ => calls_obind (k * n) (ih fun i => h i.succ) (fun _ => trivial) (by rw [Nat.succ_mul]; omega)) (by nlinarith)
theorem calls_odiscard {p : OptionT (Prog Q R) α} {n : ℕ} (h : p.run.Calls c n) : (discard p).run.Calls c n := by
  show ((fun _ => ()) <$> p).run.Calls c n
  rw [← bind_pure_comp]; exact calls_obind n h fun _ => trivial
theorem calls_gives {σ γ : Type} {f : γ → StateT σ (OptionT (Prog Q R)) β} {n : ℕ} (h : ∀ j s, (f j s).run.Calls c n) :
    ∀ (js : List γ) s, ((js.mapM f).run s).run.Calls c (js.length * n)
  | [], _ => trivial
  | j :: js, s => by
    simp only [List.mapM_cons, StateT.run_bind, List.length_cons]
    exact calls_obind n (h j s) (fun r => calls_obind (js.length * n) (calls_gives h js r.2) (fun _ => trivial) (by rw [Nat.succ_mul]; omega)) (by nlinarith)
end Calls
theorem length_le {K : ℕ} {js : List (Fin K)} (h : js.Pairwise (· < ·)) : js.length ≤ K :=
  (List.toFinset_card_of_nodup (h.imp ne_of_lt)).ge.trans ((card_le_univ _).trans_eq (Fintype.card_fin K))

/-- A mark on calls that counts each call of a hash at most k times, and no use of F under a key of a good party. -/
structure Marks (o : Call G → Bool) (k : ℕ) (Good : Party G → Prop) : Prop where
  hash : ∀ y, (o (.inl y)).toNat ≤ k
  cell : ∀ c, (o (.inr (.inl c))).toNat ≤ k
  keyed : ∀ i, Good i → ∀ c, Touches {i} c → o (.inr (.inr c)) = false
section
variable {o : Call G → Bool} {k : ℕ} {Good : Party G → Prop} (M : Marks o k Good) {i : Party G}
include M
theorem Marks.ask (c) : (Any.Code.ask D c).Calls o k := ⟨M.cell c, fun _ => trivial⟩
theorem Marks.hashed (y) : (Any.Code.hash D y).Calls o k := ⟨M.hash y, fun _ => trivial⟩
theorem Marks.use (hi : Good i) {c} (h : Touches {i} c) : (Any.Code.keyed D c).Calls o 0 := Prog.Calls.call_zero (M.keyed i hi c h) 0
theorem Marks.tag {l l' : Party G} (hi : Good i) (h : l = i ∨ l' = i) (vw) : (Any.Code.tag D vw l l').Calls o k :=
  (M.ask _).bind (b := 0) fun _ => M.use hi (touches_tag.2 (by simpa using h))
theorem Marks.masks (hi : Good i) (X vw j ct c) : (masks D i X vw j ct c).Calls o k :=
  (M.ask _).bind (b := 0) fun _ => Prog.Calls.bind_le (a := G.N * 0) (b := 0)
    (.each fun _ => .ite (M.use hi (touches_mask.2 (.inl (mem_singleton_self _)))) trivial) (fun _ => trivial) le_rfl
theorem Marks.take {s : Any.State G} {h n : ℕ} {f : Party G → Any.Session G → Any.Step D (β × Any.State G)} (hs : ∀ y ∈ s.sessions, Good y.1)
    (hf : ∀ i, Good i → ∀ u, (f i u).run.Calls o n) : (s.take D h f).Calls o n := by
  rw [Any.State.take]
  cases e : s.sessions[h]? with
  | none => trivial
  | some y => exact (hf y.1 (hs y (List.mem_of_getElem? e)) y.2).map
theorem Marks.party (hT : G.ρ.T ≤ G.N) (m : Request G Bytes) (hm : Good (target m)) (s : Any.State G) (hs : ∀ y ∈ s.sessions, Good y.1) (p : Purses G Bytes) :
    (party pr D late a key checks m (s, p)).Calls o (k * if m.isOracle then 1 else 2 * G.N + 3 * G.ρ.K + 7) := by
  have a1 := Nat.mul_le_mul_left k hT
  cases m with
  | base u m =>
    rw [Sets.party]
    cases e : turned D p u m with
    | some no => trivial
    | none =>
      refine Prog.Calls.map ?_
      cases m with
      | hash y => exact ((M.hashed y).mono (Nat.mul_one k).ge).map
      | ask c => exact ((M.ask c).mono (Nat.mul_one k).ge).map
      | deal => trivial
      | name => trivial
      | respond => cases e
      | expire => rw [step_expire]; exact (M.take hs fun _ _ _ => by trivial).map
      | commit i =>
        obtain rfl : i = u.1 := by by_contra n; simp [RimeEarned.AnySet.turned, n] at e
        rw [step]
        cases s.gid with
        | none => trivial
        | some g =>
          refine Prog.Calls.map (Prog.Calls.mono (a := G.ρ.K * k + 4 * k) ?_ (by simp only [RimeEarned.AnySet.Request.isOracle, Any.Move.isOracle, Bool.false_eq_true, if_false]; nlinarith))
          exact calls_obind 0 (calls_olift (.sample _ _)) fun _ => calls_obind k (calls_olift (M.ask _)) fun _ =>
            calls_obind 0 (calls_olift (M.use hm (mem_singleton_self _))) fun _ =>
            calls_obind (G.ρ.K * k) (calls_olift (.each fun _ => (M.ask _).map)) fun _ => calls_obind 0 trivial fun _ =>
            calls_obind k (calls_olift (M.ask _)) fun _ => calls_obind k (calls_olift (M.ask _)) fun _ => calls_obind k (calls_olift (M.ask _)) fun _ =>
            calls_obind 0 trivial fun _ => calls_obind 0 trivial fun _ => trivial
      | «open» h S list sums =>
        rw [step_open]
        refine Prog.Calls.mono (a := k) (M.take hs fun i _ u => ?_) (by simp only [RimeEarned.AnySet.Request.isOracle, Any.Move.isOracle, Bool.false_eq_true, if_false]; nlinarith)
        cases u <;> first | trivial | exact calls_obind 0 trivial fun _ => calls_obind 0 trivial fun _ => calls_obind k (calls_olift (M.ask _)) fun _ => trivial
      | refine h sds es =>
        rw [step_refine]
        refine Prog.Calls.mono (a := G.ρ.T * k + G.ρ.K * (2 * k) + k) (M.take hs fun i _ u => ?_)
          (by simp only [RimeEarned.AnySet.Request.isOracle, Any.Move.isOracle, Bool.false_eq_true, if_false]; nlinarith)
        cases u <;> first | trivial | skip
        refine calls_obind 0 trivial fun _ => calls_obind _ (calls_obind (G.ρ.T * k) (calls_oeach fun _ => calls_obind k (calls_olift (M.ask _)) fun _ =>
          calls_obind 0 trivial fun _ => trivial) fun _ => calls_obind (G.ρ.K * (2 * k)) (calls_olift (.each fun _ => ?_)) fun _ =>
          calls_obind k (calls_olift (M.ask _)) fun _ => trivial) (fun _ => trivial) le_rfl
        refine calls_obind 0 trivial fun _ => calls_obind k (calls_olift (M.ask _)) fun _ => ?_
        generalize Row.places a.2 _ _ _ = y
        exact calls_obind 0 trivial fun _ => calls_obind k (calls_olift (M.ask _)) fun _ => calls_obind 0 trivial fun _ => trivial
      | reveal h msg live =>
        rw [step_reveal]
        refine Prog.Calls.mono (a := 3 * k + G.N * k) (M.take hs fun i hi u => ?_) (by simp only [RimeEarned.AnySet.Request.isOracle, Any.Move.isOracle, Bool.false_eq_true, if_false]; nlinarith)
        cases u <;> first | trivial | skip
        exact calls_obind 0 trivial fun _ => calls_obind _ (calls_obind 0 trivial fun _ => calls_obind (2 * k) (calls_olift (.digest M.hashed ..)) fun _ =>
          calls_obind k (calls_olift (M.ask _)) fun _ => calls_obind (G.N * k) (calls_olift (.each fun _ => .ite (M.tag hi (.inl rfl) _) trivial))
          fun _ => trivial) (fun _ => trivial) le_rfl
      | sign h sds tags =>
        rw [step_sign]
        refine Prog.Calls.mono (a := G.ρ.T * k + G.N * k + G.ρ.K * (3 * k)) (M.take hs fun i hi u => ?_)
          (by simp only [RimeEarned.AnySet.Request.isOracle, Any.Move.isOracle, Bool.false_eq_true, if_false]; nlinarith)
        cases u <;> first | trivial | skip
        refine calls_obind 0 trivial fun _ => calls_obind _ (calls_obind (G.ρ.T * k) (calls_oeach fun _ => calls_obind k (calls_olift (M.ask _)) fun _ =>
          calls_obind 0 trivial fun _ => trivial) fun _ => calls_obind (G.N * k) (calls_odiscard (calls_oeach fun _ => ?_)) fun _ =>
          (calls_olift (.each (a := 3 * k) fun _ => ?_)).mono (by omega)) (fun _ => trivial) le_rfl
        · split_ifs; exacts [calls_obind k (calls_olift (M.tag hi (.inr rfl) _)) fun _ => trivial, trivial]
        · exact calls_obind 0 trivial fun _ => calls_obind 0 trivial fun _ => calls_obind (2 * k) (calls_olift (.challengeOf M.hashed ..)) fun _ =>
            calls_obind k (calls_olift (M.ask _)) fun _ => calls_obind 0 trivial fun _ => trivial
  | respond u h js =>
    rw [party_respond]
    refine .ite trivial (.ite trivial (Prog.Calls.map (Prog.Calls.mono (a := G.ρ.K * k) (M.take hs fun i hi v => ?_)
      (by simp only [RimeEarned.AnySet.Request.isOracle, Bool.false_eq_true, if_false]; nlinarith))))
    cases v <;> first | trivial | skip
    exact calls_test fun t => (calls_gives (n := k) (fun _ _ => calls_obind 0 (by trivial) fun _ => calls_obind k (calls_olift (M.masks hi ..)) fun _ => by trivial)
      js s).mono (Nat.mul_le_mul_right _ (length_le t.1.2.1))
  | copy => trivial
end

/-! ## What a request keeps -/
/-- The sessions stay with good parties, attempts rise at Open alone, and copies at a copy alone. -/
theorem party_keeps {Good : Party G → Prop} (m : Request G Bytes) (hm : Good (target m)) (s : Any.State G) (hs : ∀ y ∈ s.sessions, Good y.1)
    (p : Purses G Bytes) : Leaves (fun r => ((∀ y ∈ r.2.1.sessions, Good y.1) ∧ ∀ l, RimeEarned.Rise (m.isOpen (target m)) G.ρ.K (s.books l).att (r.2.1.books l).att) ∧
      RimeEarned.Rise m.isCopy 1 p.copies r.2.2.copies) (party pr D late a key checks m (s, p)) := by
  let I (z : Bool) (s' : Any.State G) := (∀ y ∈ s'.sessions, Good y.1) ∧ ∀ l, RimeEarned.Rise z G.ρ.K (s.books l).att (s'.books l).att
  have s0 {z} : I z s := ⟨hs, fun _ => .inl rfl⟩
  have put {z} {s' : Any.State G} (h' : I false s') {h i u b} (hi : Good i) (e : RimeEarned.Rise z G.ρ.K (s'.books i).att b.att) : I z (s'.put h i u b) := by
    have same (l) : (s'.books l).att = (s.books l).att := (h'.2 l).resolve_right (by simp)
    refine ⟨fun y hy => (List.mem_or_eq_of_mem_set hy).elim (h'.1 y) fun e => e ▸ hi, fun l => ?_⟩
    by_cases c : l = i
    · subst c; simpa only [Any.State.put, update_self, same] using e
    · exact .inl (by simp only [Any.State.put, update_of_ne c, same])
  have take {z} {β : Type} {h : ℕ} {f : Party G → Any.Session G → Any.Step D (β × Any.State G)}
      (yes : ∀ i, Good i → ∀ u, Yields (fun r => I z r.2) (f i u)) : Leaves (fun r => I z r.2) (s.take D h f) := by
    rw [Any.State.take]
    cases e : s.sessions[h]? with
    | none => exact s0
    | some y =>
      have g := hs y (List.mem_of_getElem? e)
      exact leaves_map (leaves_mono (yes y.1 g y.2) fun | none, _ => put s0 g (.inl rfl) | some r, c => c r rfl)
  cases m with
  | base u m =>
    rw [Sets.party]
    cases e : turned D p u m with
    | some no => exact ⟨s0, .inl rfl⟩
    | none =>
      have cp (r) : (after pr D p u m r).copies = p.copies := by cases m <;> first | rfl | (simp only [RimeEarned.AnySet.after]; split_ifs <;> rfl)
      refine leaves_map (leaves_mono (P := fun r => I _ r.2) ?_ fun r c => ⟨c, .inl (cp _)⟩)
      cases m with
      | hash y => exact leaves_map (leaves_all (fun _ => s0) _)
      | ask c => exact leaves_map (leaves_all (fun _ => s0) _)
      | deal => exact s0
      | name => exact s0
      | respond => cases e
      | expire => rw [step_expire]; exact leaves_map (take fun _ _ _ => yields_failure)
      | commit i =>
        obtain rfl : i = u.1 := by by_contra n; simp [RimeEarned.AnySet.turned, n] at e
        rw [step]
        cases s.gid with
        | none => exact s0
        | some g =>
          refine leaves_map (leaves_all (fun r => ⟨fun y hy => (List.mem_append.1 hy).elim (hs y) fun hy => ?_, fun _ => .inl rfl⟩) _)
          cases r with
          | none => exact nomatch hy
          | some r => exact List.mem_singleton.1 hy ▸ hm
      | «open» =>
        rw [step_open]; refine take fun i hi u => ?_
        cases u <;> first | exact yields_failure | skip
        exact yields_any _ fun _ => yields_any _ fun _ => yields_any _ fun _ => yields_pure (put s0 hi (.inr ⟨decide_eq_true rfl, rfl⟩))
      | _ =>
        first | rw [step_refine] | rw [step_reveal] | rw [step_sign]
        refine take fun i hi u => ?_
        cases u <;> first | exact yields_failure | exact yields_any _ fun _ => yields_any _ fun _ => yields_pure (put (b := s.books i) s0 hi (.inl rfl))
  | respond u h js =>
    rw [party_respond]
    split_ifs
    · exact ⟨s0, .inl rfl⟩
    swap; · exact ⟨s0, .inl rfl⟩
    refine leaves_map (leaves_mono (take (z := false) fun i hi v => ?_) fun r e => ?_)
    · cases v <;> first | exact yields_failure | skip
      exact yields_any _ fun _ => gives_keep (I := I false) (fun j s' e => yields_any _ fun _ => yields_any _ fun _ => yields_pure (put e hi (.inl (by rfl)))) js s s0
    · rcases r with ⟨_ | _, _⟩ <;> exact ⟨e, .inl rfl⟩
  | copy u v => exact ⟨s0, .inr ⟨rfl, rfl⟩⟩
theorem noDraw_call (c : Call G) : NoDraw (call c : Any.Code D _) := fun _ => trivial
theorem noDraw_masks (i : Party G) (X vw j ct c) : NoDraw (masks D i X vw j ct c) :=
  noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_each fun _ => noDraw_ite (noDraw_call _) trivial) fun _ => trivial
theorem noDraw_tag (vw) (i l : Party G) : NoDraw (Any.Code.tag D vw i l) := fun _ _ => trivial
/-- Commit alone draws. -/
theorem party_noDraw (m : Request G Bytes) (hm : ∀ u i, m ≠ .base u (.commit i)) (v) : NoDraw (party pr D late a key checks m v) := by
  obtain ⟨s, p⟩ := v
  have take {β : Type} {h : ℕ} {f : Party G → Any.Session G → Any.Step D (β × Any.State G)} (yes : ∀ i u, NoDraw (f i u).run) : NoDraw (s.take D h f) := by
    rw [Any.State.take]
    cases s.sessions[h]? with
    | none => trivial
    | some y => exact noDraw_map _ (yes ..)
  have ask (c) : NoDraw (liftM (Any.Code.ask D c) : Any.Step D _).run := noDraw_lift (noDraw_call _)
  cases m with
  | base u m =>
    rw [Sets.party]
    cases e : turned D p u m with
    | some no => trivial
    | none =>
      refine noDraw_map _ ?_
      cases m with
      | hash y => exact noDraw_map _ (noDraw_call _)
      | ask c => exact noDraw_map _ (noDraw_call _)
      | deal => trivial
      | name => trivial
      | respond => cases e
      | expire => rw [step_expire]; exact noDraw_map _ (take fun _ _ => by trivial)
      | commit i => exact (hm _ _ rfl).elim
      | «open» =>
        rw [step_open]; refine take fun i u => ?_
        cases u <;> first | trivial | exact noDraw_obind trivial fun _ => noDraw_obind trivial fun _ => noDraw_obind (ask _) fun _ => trivial
      | refine =>
        rw [step_refine]; refine take fun i u => ?_
        cases u <;> first | trivial | skip
        refine noDraw_obind trivial fun _ => noDraw_obind (noDraw_obind (noDraw_oeach fun _ => noDraw_obind (ask _) fun _ => noDraw_obind trivial fun _ => trivial)
          fun _ => noDraw_obind (noDraw_lift (noDraw_each fun _ => ?_)) fun _ => noDraw_obind (ask _) fun _ => trivial) fun _ => trivial
        generalize Row.places (ρ := G.ρ) a.2 = y
        exact noDraw_obind (noDraw_need _) fun _ => noDraw_obind (ask _) fun _ => noDraw_obind (noDraw_need _) fun _ => noDraw_obind (ask _) fun _ => noDraw_obind trivial fun _ => trivial
      | reveal =>
        rw [step_reveal]; refine take fun i u => ?_
        cases u <;> first | trivial | skip
        exact noDraw_obind trivial fun _ => noDraw_obind (noDraw_obind trivial fun _ => noDraw_obind (noDraw_lift fun _ _ => trivial) fun _ =>
          noDraw_obind (ask _) fun _ => noDraw_obind (noDraw_lift (noDraw_each fun _ => noDraw_ite (noDraw_tag _ _ _) trivial)) fun _ => trivial) fun _ => trivial
      | sign =>
        rw [step_sign]; refine take fun i u => ?_
        cases u <;> first | trivial | skip
        refine noDraw_obind trivial fun _ => noDraw_obind (noDraw_obind (noDraw_oeach fun _ => noDraw_obind (ask _) fun _ => noDraw_obind trivial fun _ => trivial)
          fun _ => noDraw_obind (noDraw_discard (noDraw_oeach fun _ => ?_)) fun _ => noDraw_lift (noDraw_each fun _ => ?_)) fun _ => trivial
        · split_ifs; exacts [noDraw_obind (noDraw_lift (noDraw_tag _ _ _)) fun _ => trivial, trivial]
        · exact noDraw_obind trivial fun _ => noDraw_obind trivial fun _ => noDraw_obind (noDraw_lift fun _ _ => trivial) fun _ =>
            noDraw_obind (ask _) fun _ => noDraw_obind trivial fun _ => trivial
  | respond u h js =>
    rw [party_respond]
    refine noDraw_ite trivial (noDraw_ite trivial (noDraw_map _ (take fun i v => ?_)))
    cases v <;> first | trivial | skip
    exact noDraw_obind trivial fun _ => noDraw_gives (fun _ _ => noDraw_obind (by trivial) fun _ => noDraw_obind (noDraw_lift (noDraw_masks _ _ _ _ _ _))
      fun _ => by trivial) js s
  | copy => trivial

/-! ## What a party reads of the key -/
/-- The two keys agree on all that i holds. -/
def Agree (key key' : Key G) (i : Party G) : Prop := (∀ U : PieceSet G, i ∉ U.1 → key.piece U = key'.piece U) ∧ key.estimate = key'.estimate
theorem Agree.rest {i} (h : Agree key key' i) (S) : key.rest i S = key'.rest i S := by
  unfold Any.Key.rest
  rw [h.2, sum_congr rfl fun U hU => by rw [h.1 U (mem_filter.1 hU).2]]
theorem Agree.answering {i} (h : Agree key key' i) {S : Signers G} : key.answering i S = key'.answering i S := by
  refine sum_congr rfl fun U hU => ?_
  rw [h.1 U (mem_sdiff.1 (mem_filter.1 hU).2.1).2]
theorem Agree.store {i} (h : Agree key key' i) : store key i = store key' i := by
  unfold Sets.store
  rw [h.2]; congr 1; funext U
  split_ifs with c; exacts [rfl, h.1 U c]
theorem party_agree (m : Request G Bytes) (s : Any.State G) (hs : ∀ y ∈ s.sessions, Agree key key' y.1) (p : Purses G Bytes) :
    party pr D late a key checks m (s, p) = party pr D late a key' checks m (s, p) := by
  have take {β : Type} {h : ℕ} {f f' : Party G → Any.Session G → Any.Step D (β × Any.State G)} (yes : ∀ i, Agree key key' i → ∀ u, f i u = f' i u) :
      s.take D h f = s.take D h f' := by
    rw [Any.State.take, Any.State.take]
    cases e : s.sessions[h]? with
    | none => rfl
    | some y => simp only [Option.elim_some, yes y.1 (hs y (List.mem_of_getElem? e))]
  cases m with
  | base u m =>
    rw [Sets.party, Sets.party]
    cases e : turned D p u m with
    | some no => simp only [Option.elim_some]
    | none =>
      simp only [Option.elim_none]
      refine congrArg _ ?_
      cases m with
      | respond => cases e
      | «open» => rw [step_open, step_open]; refine take fun i hi u => ?_; cases u <;> simp only [onOpen, hi.rest]
      | sign => rw [step_sign, step_sign]; refine take fun i hi u => ?_; cases u <;> simp only [onSign, sign, hi.rest]
      | refine => rw [step_refine, step_refine]
      | reveal => rw [step_reveal, step_reveal]
      | _ => rfl
  | respond u h js =>
    rw [party_respond, party_respond, take (f' := onRespond D key' s h (p.Room pr h js) js) fun i hi v => ?_]
    have e (v ready) : give D key h i v ready = give D key' h i v ready := by funext j s; simp only [give, hi.answering]
    cases v <;> simp only [onRespond, e]
  | copy => rfl
end EarnedProperties.Sets
