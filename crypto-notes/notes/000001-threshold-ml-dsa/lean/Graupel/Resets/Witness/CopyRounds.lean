import Graupel.Resets.Witness.CopyBase
/-! # Graupel under copies: rounds of a coordinator, for fixed answers of the oracles -/
noncomputable section
namespace Graupel.Resets.Copy
open Classical Finset Function Common Graupel.Control Graupel.Resets.Counts
open Graupel.Reuse (Few few_call few_pure PlayerOf roundOf asksOf openRun closeRun prepareOf steal reuse stepCut)
open Graupel.Luck.Quiet (Only only_call only_via)
open Graupel.Proof.Text (via_twice map_then)
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {g : (z : Oracle) → z.Ans} {α β : Type}
  {w : World E} {l l₀ : List Party} {t : Task}

/-! ## Lists with one entry for each signer -/
theorem laid_get (pre post : List α) (q : Party → α) {j} (m : j ∈ l) :
    (pre ++ l.map q ++ post)[pre.length + l.idxOf j]? = some (q j) := by
  induction l generalizing pre with
  | nil => cases m
  | cons i l ih =>
    by_cases e : i = j
    · subst e; simp
    · have := ih (pre ++ [q i]) ((List.mem_cons.1 m).resolve_left (Ne.symm e))
      rw [List.idxOf_cons_ne _ e]
      simpa [Nat.add_assoc, Nat.add_comm 1] using this
theorem laid_set (nd : l.Nodup) (pre post : List α) (q : Party → α) {j} (m : j ∈ l) (a : α) :
    (pre ++ l.map q ++ post).set (pre.length + l.idxOf j) a = pre ++ l.map (update q j a) ++ post := by
  induction l generalizing pre with
  | nil => cases m
  | cons i l ih =>
    obtain ⟨out, nd⟩ := List.nodup_cons.1 nd
    by_cases e : i = j
    · subst e
      have : l.map (update q i a) = l.map q := List.map_congr_left fun k u => update_of_ne (fun e : k = i => out (e ▸ u)) ..
      simp [this]
    · have := ih nd (pre ++ [q i]) ((List.mem_cons.1 m).resolve_left (Ne.symm e))
      rw [List.idxOf_cons_ne _ e, List.map_cons, List.map_cons, update_of_ne e]
      simpa [Nat.add_assoc, Nat.add_comm 1] using this
theorem slot_get (t : Task) (ρ i) (h : i < t.signers.toList.length) : slot t ρ t.signers.toList[i] = ρ * #t.signers + i := by
  rw [slot, t.signers.nodup_toList.idxOf_getElem]
theorem slot_zero (t : Task) (j) : slot t 0 j = ([] : List α).length + t.signers.toList.idxOf j := by simp [slot]

/-! ## Rounds -/
/-- A round of one input to processes that exist. -/
theorem acts_feeds (nd₀ : l₀.Nodup) {pre post} {s : Party → ℕ} (hs : ∀ j, s j = pre.length + l₀.idxOf j) {r x}
    {Q : Party → Output × State E → Prop} (nd : l.Nodup) (sub : ∀ j ∈ l, j ∈ l₀) {q} (e : w.procs = pre ++ l₀.map q ++ post)
    (h : ∀ j ∈ l, Takes ((q j).past.map (·.run)) r x ∧ Sure (answers F g (q j).state.secrets.keys) (step (q j).state r x) (Q j)) :
    Acts F C g (gather (fun j => call (Move.feed (s j) r x)) l) w fun z => ∃ y : Party → Output × State E, (∀ j ∈ l, Q j (y j)) ∧
      z = (fun j => if j ∈ l then some (y j).1 else none,
        { w with procs := pre ++ l₀.map (fun j => if j ∈ l then (q j).after r x (y j) else q j) ++ post }) := by
  induction l generalizing w q with
  | nil => exact ⟨fun j => (.refused, (q j).state), nofun, by simp [← e]⟩
  | cons i l ih =>
    obtain ⟨out, nd⟩ := List.nodup_cons.1 nd
    have other {j} (m : j ∈ l) : j ≠ i := fun e => out (e ▸ m)
    refine (acts_feed (q := q i) (by rw [e, hs]; exact laid_get _ _ _ (sub i (.head _))) (h i (.head _)).1 (h i (.head _)).2).bind ?_
    rintro _ ⟨y₀, hy, rfl⟩
    refine (ih nd (fun j m => sub j (.tail _ m)) (q := update q i ((q i).after r x y₀))
      (by dsimp only; rw [e, hs]; exact laid_set nd₀ _ _ _ (sub i (.head _)) _)
      fun j m => by rw [update_of_ne (other m)]; exact h j (.tail _ m)).bind ?_
    rintro _ ⟨y, hy', rfl⟩
    refine ⟨update y i y₀, fun j m => ?_, Prod.ext (funext fun j => ?_) (congrArg (fun f => ({ w with procs := pre ++ l₀.map f ++ post } : World E))
      (funext fun j => ?_))⟩
    · rcases List.mem_cons.1 m with rfl | m
      exacts [by rwa [update_self], by rw [update_of_ne (other m)]; exact hy' j m]
    all_goals by_cases e : j = i <;> simp [e, out]
/-- A round in which each move makes one process. -/
theorem acts_grow {m : Party → Player Output} {s : Party → ℕ} {Q : Party → Output → Process E → Prop} {base d} (nd : l.Nodup)
    (move : ∀ j ∈ l, ∀ v : World E, v.dealt = d → base <+: v.procs → v.procs.length = s j →
      Acts F C g (m j) v fun z => ∃ q, Q j z.1 q ∧ z.2 = { v with procs := v.procs ++ [q] })
    (hd : w.dealt = d) (hb : base <+: w.procs) (idx : ∀ i (h : i < l.length), s l[i] = w.procs.length + i) :
    Acts F C g (gather m l) w fun z => ∃ (o : Party → Output) (q : Party → Process E), (∀ j ∈ l, Q j (o j) (q j)) ∧
      z = (fun j => if j ∈ l then some (o j) else none, { w with procs := w.procs ++ l.map q }) := by
  induction l generalizing w with
  | nil => exact ⟨fun _ => .refused, fun j => ⟨⟨j, 0, ∅, 0⟩, d j, []⟩, nofun, by simp⟩
  | cons i l ih =>
    obtain ⟨out, nd⟩ := List.nodup_cons.1 nd
    have other {j} (m : j ∈ l) : j ≠ i := fun e => out (e ▸ m)
    refine (move i (.head _) w hd hb (idx 0 (Nat.succ_pos _)).symm).bind ?_
    rintro ⟨o₀, _⟩ ⟨q₀, hq, rfl⟩
    refine (ih (w := { w with procs := w.procs ++ [q₀] }) nd (fun j m => move j (.tail _ m)) hd (hb.trans (List.prefix_append ..)) fun k h =>
      (idx (k + 1) (Nat.succ_lt_succ h)).trans (by simp; omega)).bind ?_
    rintro _ ⟨o, q, hq', rfl⟩
    have same : l.map (update q i q₀) = l.map q := List.map_congr_left fun k u => update_of_ne (other u) ..
    refine ⟨update o i o₀, update q i q₀, fun j m => ?_, Prod.ext (funext fun j => ?_) (by simp [same])⟩
    · rcases List.mem_cons.1 m with rfl | m
      exacts [by rwa [update_self, update_self], by rw [update_of_ne (other m), update_of_ne (other m)]; exact hq' j m]
    · by_cases e : j = i <;> simp [e, out]
theorem only_gather {K : Move → Prop} {m : Party → Player Output} (h : ∀ j ∈ l, Only K (m j)) : Only K (gather m l) := by
  induction l with
  | nil => trivial
  | cons i l ih => exact (h i (.head _)).bind fun _ => (ih fun j u => h j (.tail _ u)).bind fun _ => trivial

/-! ## Steps -/
/-- A step keeps the secrets and the other runs, and a refusal changes nothing. -/
structure Frame (s : State E) (r : ℕ) (y : Output × State E) : Prop where
  (refused : y.1 = .refused → y.2 = s) (secrets : y.2.secrets = s.secrets) (runs : ∀ r' ≠ r, y.2.run r' = s.run r')
theorem step_frame {keys} (s : State E) (r x) : Sure (answers F g keys) (step s r x) (Frame s r) := by
  have no : Frame s r (.refused, s) := ⟨fun _ => rfl, rfl, fun _ _ => rfl⟩
  have put {o u} (h : o ≠ .refused) : Frame s r (o, s.put r u) := ⟨fun e => (h e).elim, rfl, fun _ e => update_of_ne e ..⟩
  have store {o u d b} (h : o ≠ .refused) : Frame s r (o, (s.put r u).store d b) :=
    ⟨fun e => (h e).elim, rfl, fun _ e => update_of_ne e ..⟩
  unfold step
  dsimp only
  split
  all_goals repeat' first
    | with_reducible exact sure_pure.2 no
    | (with_reducible refine sure_pure.2 (put ?_)); nofun
    | (with_reducible refine sure_pure.2 (store ?_)); nofun
    | (with_reducible refine sure_map.2 (sure_all _ fun _ => put ?_)); nofun
    | (with_reducible refine sure_map.2 (sure_all _ fun _ => store ?_)); nofun
    | with_reducible refine sure_skip fun _ => ?_
    | split
variable (F g T N) in
/-- The process of signer j after step B1, on the string u.1 and with the opener u.2. -/
def begun (D : Dealt) (t : Task) (j : Party) (u : Seed × Opener) : Process E :=
  let tid := F.hash (.task D.handle t)
  ⟨⟨j, u.1, t⟩, (D.state E T N j).put 0 (.coinCommitted t u.1 tid u.2 (g (.coinCommit tid j u.2)).1), []⟩
theorem acts_start {D : Dealt} {j s} (hd : w.dealt = D.state E T N) (m : j ∈ t.signers) (many : T ≤ #t.signers)
    (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C) : Acts F C g (call (Move.start ⟨j, s, t⟩)) w fun z => ∃ o,
      z = (.coinCommitment (g (.coinCommit (F.hash (.task D.handle t)) j o)).1,
        { w with procs := w.procs ++ [begun F T N g D t j (s, o)] }) := by
  obtain ⟨_, _, _⟩ := w
  obtain rfl : _ = D.state E T N := hd
  refine acts_call ?_
  simp only [answer, if_neg (good j m).2, begin]
  rw [if_pos ⟨m, many, fun j m => (good j m).1⟩]
  refine ⟨_, Prod.ext rfl ?_⟩
  exact if_neg nofun
/-- Step B1 at all signers, on strings that meet ok. -/
theorem acts_starts {m : Party → Player Output} {ok : Party → Seed → Prop} (D : Dealt) (many : T ≤ #t.signers)
    (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C)
    (hm : ∀ j v P, (∀ s, ok j s → Acts F C g (call (Move.start ⟨j, s, t⟩)) v P) → Acts F C g (m j) v P) :
    Acts F C g (gather m t.signers.toList) (first E T N D) fun z => ∃ u : Party → Seed × Opener, (∀ j ∈ t.signers, ok j (u j).1) ∧
      z = (fun j => if j ∈ t.signers then some (.coinCommitment (g (.coinCommit (F.hash (.task D.handle t)) j (u j).2)).1) else none,
        { first E T N D with procs := t.signers.toList.map fun j => begun F T N g D t j (u j) }) := by
  refine Sure.mono (acts_grow (s := slot t 0) (base := []) (Q := fun j o q => ∃ u : Seed × Opener, ok j u.1 ∧
    o = .coinCommitment (g (.coinCommit (F.hash (.task D.handle t)) j u.2)).1 ∧ q = begun F T N g D t j u) t.signers.nodup_toList
    (fun j m v hd _ _ => hm j v _ fun s u => Sure.mono (acts_start hd (mem_toList.1 m) many good) ?_) rfl (List.nil_prefix)
    fun i h => (slot_get t 0 i h).trans (by simp [first])) ?_
  · rintro _ ⟨o, rfl⟩
    exact ⟨_, ⟨(s, o), u, rfl, rfl⟩, rfl⟩
  rintro _ ⟨o, q, h, rfl⟩
  choose! u ok eo eq using h
  refine ⟨u, fun j m => ok j (mem_toList.2 m), Prod.ext (funext fun j => ?_) ?_⟩
  · by_cases m : j ∈ t.signers <;> simp [m, eo]
  · rw [List.map_congr_left eq]; rfl

/-! ## The coordinator behind the relay -/
theorem round_via (ρ x) (l : List Party) : (roundOf F T N stepCut ρ x l).via (relay F T N t) = gather (hand t ρ x) l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [roundOf, gather, Common.via_bind, Common.via_call, Common.via_pure, ih]
    exact map_then ..
theorem asks_via (p : Prog Oracle Oracle.Ans α) : (asksOf F T N stepCut p).via (relay F T N t) = p.via fun z => call (Move.oracle z) :=
  via_twice ..
variable (C g t) in
def Runs (p : PlayerOf F T N stepCut α) (w : World E) (P : α × World E → Prop) : Prop := Acts F C g (p.via (relay F T N t)) w P
theorem Runs.bind {p : PlayerOf F T N stepCut α} {f : α → PlayerOf F T N stepCut β} {P P'} (h : Runs C g t p w P)
    (h' : ∀ r, P r → Runs C g t (f r.1) r.2 P') : Runs C g t (p >>= f) w P' := by
  rw [Runs, Common.via_bind]; exact Acts.bind h h'
variable {K : Move → Prop} {ρ : ℕ} {pk : PK}
variable (t K) in
/-- Behind the relay, the program makes moves of the class K alone. -/
def Via (p : PlayerOf F T N stepCut α) : Prop := Only K (p.via (relay F T N t))
theorem Via.bind {p : PlayerOf F T N stepCut α} {f : α → PlayerOf F T N stepCut β} (h : Via t K p) (h' : ∀ a, Via t K (f a)) :
    Via t K (p >>= f) := by
  rw [Via, Common.via_bind]; exact Only.bind h h'
theorem via_asks (hK : ∀ z, K (.oracle z)) (p : Prog Oracle Oracle.Ans α) : Via t K (asksOf F T N stepCut p) := by
  rw [Via, asks_via]; exact only_via (V := Move.Reply) (V' := Oracle.Ans) (fun z => only_call (z := Move.oracle z) (hK z)) p
theorem via_round {x} (h : ∀ j ∈ l, Only K (hand t ρ x j)) : Via t K (roundOf F T N stepCut ρ x l) := by
  rw [Via, round_via]; exact only_gather h
theorem via_close (hK : ∀ z, K (.oracle z)) (h : ∀ j v, K (.feed (slot t ρ j) ρ (.values v))) (r) :
    Via t K (closeRun F T N stepCut ρ pk t r) := (via_round fun j _ => only_call (h j _)).bind fun _ => via_asks hK _
theorem runs_open {Inv : World E → Prop} {P : ByParty Output → Prop} {rid x I msg}
    (keep : ∀ x w w', K x → Inv w → Next w x w' → Inv w') (hK : ∀ z, K (.oracle z))
    (h' : ∀ j o, K (.feed (slot t ρ j) ρ (.openers o))) (h : Acts F C g (gather
      (hand t ρ (.inl (.sign ⟨⟨pk, committee T N⟩, t.signers, msg, .inr (rid, I)⟩))) t.signers.toList) w fun r => Inv r.2 ∧ P r.1) :
    Runs C g t (openRun F T N stepCut ρ pk t t.signers rid x I msg) w fun r => Inv r.2 ∧ P r.1.1 := by
  have stay {γ : Type} {p : PlayerOf F T N stepCut γ} (u : Via t K p) {v} (i : Inv v) : Runs C g t p v fun r => Inv r.2 :=
    acts_only keep u i
  unfold openRun
  refine Runs.bind (P := fun r => Inv r.2 ∧ P r.1) (by rw [Runs, round_via]; exact h) fun r u => (stay (via_asks hK _) u.1).bind fun _ v =>
    (stay (via_asks hK _) v).bind fun _ v => (stay (via_asks hK _) v).bind fun _ v =>
    (stay (via_round (x := .inr (.openers _)) fun j _ => only_call (h' j _)) v).bind fun _ v => ⟨v, u.2⟩

/-! ## Counts of moves -/
theorem few_twice {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {r : (x : Q) → Prog Q' R' (R x)} (hr : ∀ x, Few (r x) 2)
    {p : Prog Q R α} {n} (h : Few p n) : Few (p.via r) (2 * n) := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b u => ih b (h b u)
  | ask x k ih =>
    have one : 1 ≤ n := h.1
    exact (Few.bind (p := r x) (hr x) fun y => ih y (h.2 y)).mono (by show 2 + 2 * (n - 1) ≤ _; omega)
theorem few_relay (x) : Few (relay F T N t x) 2 := by
  rcases x with z | ⟨j, ρ, x⟩ | _ | _
  · exact (few_call _).mono (by decide)
  · refine Few.map ?_
    unfold hand
    split
    exacts [fun _ _ => (few_call _).mono (by decide), (few_call _).bind fun _ => few_call _, trivial, (few_call _).mono (by decide)]
  all_goals trivial
open Graupel.Reuse in
theorem few_copier {a m1 m2 m3} (y) : Few (copier F T N t a m1 m2 m3 y) (2 ^ 17) :=
  have few : Few (reuse F T N stepCut y.1.pk t a m1 m2 m3) (2 ^ 16) := (Few.bind (m := 4) (few_prepare.bind fun _ =>
    few_open.bind fun _ => few_close.bind fun _ => few_open.bind fun _ => few_close.bind (m := 0) fun _ => few_pure _)
    fun _ => (few_asks (few_elim (few_pure _) (few_sign _ _))).map).mono (by decide)
  (few_twice few_relay few).map
theorem short : Short := fun _ _ _ _ _ _ _ _ _ y => ⟨(few_copier y).calls, (few_copier y).calls⟩
end Graupel.Resets.Copy
