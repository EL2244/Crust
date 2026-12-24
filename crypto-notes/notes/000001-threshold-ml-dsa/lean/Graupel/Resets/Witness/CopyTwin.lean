import Graupel.Resets.Witness.CopyRefused
/-! # Graupel under copies: the static variant and the game with copies side by side, step by step -/
noncomputable section
namespace Graupel.Resets.Copy
open Classical Finset Function Common Graupel.Control Graupel.Resets.Counts
open Graupel.Reuse hiding serve_asks
variable {E : Evaluator} {F : Primitives E} {T N ρ n : ℕ} {C S : Finset Party} {g : (z : Oracle) → z.Ans} {α β γ δ : Type}
  {t : Task} {D : Dealt} {j : Party} {rid : Digest} {I : Finset Attempt} {msg : Bytes} {s s' b : State E} {keys : Party → Key}

/-! ## Programs side by side -/
section
variable {p : Prog Oracle Oracle.Ans α} {p' : Prog Oracle Oracle.Ans β} {R : α → β → Prop}
theorem fixed_const (p : Prog Oracle Oracle.Ans α) (q : Prog Oracle Oracle.Ans β) : fixed g (p >>= fun _ => q) = fixed g q :=
  (Hop.fixed_bind ..).trans (PMF.bind_const ..)
/-- Each result on the left is related to all values. -/
theorem twin_lost (h : Sure g p fun a => ∀ b, R a b) : Twin g p p' R := fun f f' u => by
  rw [← fixed_const p (p' >>= f')]
  refine fixed_mono (h.mono fun a v => ?_)
  rw [← fixed_const p' (f a)]
  exact fixed_mono (sure_all _ fun b => u a b (v b))
theorem twin_map {φ : α → γ} {ψ : β → δ} {R : γ → δ → Prop} (h : Twin g p p' fun a b => R (φ a) (ψ b)) :
    Twin g (φ <$> p) (ψ <$> p') R := h.bind fun _ _ r => twin_pure r
theorem twin_unit {k : Unit → Prog Oracle Oracle.Ans α} (h : Twin g (k ()) p' R) : Twin g (sample (pure ()) >>= k) p' R :=
  fun f f' u => by
    rw [show fixed g (sample (pure ()) >>= k >>= f) = fixed g (k () >>= f) from PMF.pure_bind () fun a => fixed g (k a >>= f)]
    exact h f f' u
end
variable (F g keys) in
/-- Two pieces of code of one party, side by side. -/
def Along (p : Code E α) (p' : Code E β) (R : α → β → Prop) : Prop := Twin g (p.via (primitives F keys)) (p'.via (primitives F keys)) R
theorem along_bind (p : Code E γ) {f : γ → Code E α} {f' : γ → Code E β} {R} (h : ∀ a, Along F g keys (f a) (f' a) R) :
    Along F g keys (p >>= f) (p >>= f') R := by
  rw [Along, Common.via_bind, Common.via_bind]; exact (twin_self _).bind fun a _ e => e ▸ h a
theorem along_pure {a : α} {b : β} {R : α → β → Prop} (h : R a b) : Along F g keys (pure a) (pure b) R := twin_pure h
theorem along_map (p : Code E γ) {f : γ → α} {f' : γ → β} {R : α → β → Prop} (h : ∀ a, R (f a) (f' a)) :
    Along F g keys (f <$> p) (f' <$> p) R := along_bind p fun a => along_pure (h a)

/-! ## Steps of a signing run -/
/-- The run reads the batch d. -/
def About : Run E → Digest → Prop | .opened _ rid .., d | .told _ rid .., d => rid = d | _, _ => False
variable (ρ s s') in
/-- The two states look alike to run ρ. -/
structure Sees : Prop where
  (secrets : s'.secrets = s.secrets) (run : s'.run ρ = s.run ρ) (alive : ∀ d, About (s.run ρ) d → (s'.Alive d ↔ s.Alive d))
theorem Sees.of {u : Run E} (secrets : s'.secrets = s.secrets) (e : s.run ρ = u) (e' : s'.run ρ = u)
    (alive : ∀ d, About u d → (s'.Alive d ↔ s.Alive d)) : Sees ρ s s' := ⟨secrets, e'.trans e.symm, e ▸ alive⟩
theorem Sees.put (h : Sees ρ s s') {u : Run E} (l : ∀ d, About u d → About (s.run ρ) d) : Sees ρ (s.put ρ u) (s'.put ρ u) :=
  .of h.secrets (update_self ..) (update_self ..) fun d a => h.alive d (l d a)
theorem Sees.drop (h : Sees ρ s s') (d) : Sees ρ ((s.put ρ .idle).store d .dropped) ((s'.put ρ .idle).store d .dropped) :=
  .of h.secrets (update_self ..) (update_self ..) fun _ a => a.elim
theorem along_openers (h : Sees ρ s s') (o) : Along F g keys (step s ρ (.openers o)) (step s' ρ (.openers o))
    fun y y' => y'.1 = y.1 ∧ Sees ρ y.2 y'.2 := by
  unfold step
  rw [h.secrets, h.run]
  cases hr : s.run ρ with
  | opened t rid view μ x kept =>
    dsimp only
    rw [h.alive rid (by rw [hr]; rfl)]
    split_ifs
    all_goals first
      | exact along_pure ⟨rfl, h⟩
      | exact along_pure ⟨rfl, h.drop _⟩
      | refine along_bind _ fun c => ?_
        split_ifs
        all_goals first
          | exact along_pure ⟨rfl, h.drop _⟩
          | exact along_bind _ fun _ => along_map _ fun _ => ⟨rfl, h.put fun _ a => by rw [hr]; exact a⟩
  | _ => exact along_pure ⟨rfl, h⟩
theorem along_values (h : Sees ρ s s') (v) : Along F g keys (step s ρ (.values v)) (step s' ρ (.values v))
    fun y y' => y'.1 = y.1 ∧ Sees ρ y.2 y'.2 := by
  unfold step
  rw [h.secrets, h.run]
  cases hr : s.run ρ with
  | told t rid view live =>
    dsimp only
    rw [h.alive rid (by rw [hr]; rfl)]
    split_ifs
    all_goals first
      | exact along_pure ⟨rfl, h⟩
      | exact along_pure ⟨rfl, h.drop _⟩
      | exact along_bind _ fun _ => along_map _ fun _ => ⟨rfl, h.put fun _ a => a.elim⟩
  | _ => exact along_pure ⟨rfl, h⟩
/-- A request in the variant, beside the real step on a state with the same batch. -/
theorem along_sign (secrets : s'.secrets = s.secrets) (run : s.run ρ = .idle) (run' : s'.run ρ = .idle)
    (batch : s'.batch rid = s.batch rid) : Along F g keys (stepCut s ρ (.sign S rid I msg)) (step s' ρ (.sign S rid I msg))
      fun y y' => y'.1 = y.1 ∧ Sees ρ y.2 y'.2 := by
  have no : Sees ρ s s' := .of secrets run run' fun _ a => a.elim
  rw [stepCut_sign run]
  unfold step
  simp only [run, run', secrets, batch]
  split
  · split_ifs
    · simp only [Proof.Text.then_map]
      refine along_bind _ fun _ => along_bind _ fun _ => along_bind _ fun _ => along_pure
        ⟨rfl, .of secrets (update_self ..) (update_self ..) fun d a => ?_⟩
      obtain rfl : rid = d := a
      exact iff_of_true ⟨_, _, _, _, update_self ..⟩ ⟨_, _, _, _, ‹_›⟩
    · exact along_pure ⟨rfl, no⟩
  · exact along_pure ⟨rfl, no⟩
variable (b ρ s) in
/-- The state has the secrets of b, its batches are those of b or dropped, and the runs from ρ on are idle. -/
structure Behind : Prop where (secrets : s.secrets = b.secrets) (keeps : Keeps b s) (idle : ∀ r ≥ ρ, s.run r = .idle)
theorem Behind.step {y : Output × State E} (h : Behind ρ s b ∨ Behind (ρ + 1) s b) (secrets : y.2.secrets = s.secrets)
    (runs : ∀ r ≠ ρ, y.2.run r = s.run r) (k : Keeps s y.2) : Behind (ρ + 1) y.2 b := by
  have h : Behind (ρ + 1) s b := h.elim (fun h => ⟨h.secrets, h.keeps, fun r l => h.idle r (by omega)⟩) id
  exact ⟨secrets.trans h.secrets, fun d => (k d).elim (fun e => e ▸ h.keeps d) .inr,
    fun r l => (runs r (by omega)).trans (h.idle r l)⟩

/-! ## Rounds side by side -/
variable {x : Threshold.Command types ⊕ Input} {pub : Table} {w : ConfOf F T N stepCut} {v : World E}
  {cmd cmd' : Party → ℕ → Threshold.Command types → Prop}
theorem twin_gather {P : List Party → (Party → State E) → World E → Prop}
    (move : ∀ j l s v, P (j :: l) s v → Twin g (acts F stepCut (s j) ρ x) ((hand t ρ x j).serve (answer F C) v)
      fun y z => z.1 = y.1.1 ∧ P l (update s j y.2) z.2)
    (l : List Party) (nd : l.Nodup) (sh : ShapeOf pub C n cmd w.log) (small : n + l.length ≤ 2 ^ 40) (good : ∀ j ∈ l, j ∉ C)
    (fresh : x.isLeft → ∀ j ∈ l, ∀ c, ¬ cmd j ρ c) (h : P l w.state v) :
    Twin g ((roundOf F T N stepCut ρ x l).serve (modelOf F T N stepCut).answer w) ((gather (hand t ρ x) l).serve (answer F C) v)
      fun r r' => r'.1 = r.1 ∧ P [] r.2.state r'.2 := by
  induction l generalizing w v n cmd with
  | nil => exact twin_pure ⟨rfl, h⟩
  | cons i l ih =>
    obtain ⟨out, nd⟩ := List.nodup_cons.1 nd
    have other {j} (m : j ∈ l) : j ≠ i := fun e => out (e ▸ m)
    simp only [List.length_cons] at small
    unfold roundOf gather
    rw [serve_bindOf, Common.serve_seq]
    refine Twin.bind (R := fun r z => ∃ y : (Output × List (Threshold.Note types)) × State E,
      r = (some y.1, ⟨w.log.add (.step i ρ x y.1.1 y.1.2), update w.state i y.2, ()⟩) ∧
      z.1 = y.1.1 ∧ P l (update w.state i y.2) z.2) ?_ ?_
    · show Twin g ((modelOf F T N stepCut).answer (.step i ρ x) w >>= pure) _ _
      rw [bind_pure, answer_eq ⟨mt (sh.corrupt i).1 (good i (.head _)), allows_shortOf (by have := sh.short; omega) ..,
        fun u c s => fresh u i (.head _) c (sh.started _ _ _ s)⟩, ← bind_pure (Prog.serve _ (hand ..) v)]
      exact twin_unit ((move i l _ v h).bind fun y _ e => twin_pure ⟨y, rfl, e⟩)
    rintro _ ⟨o, v'⟩ ⟨y, rfl, rfl, h'⟩
    rw [serve_bindOf, Common.serve_seq]
    exact (ih nd (cmd := fun j r c => cmd j r c ∨ j = i) ((sh.more le_rfl fun _ _ _ => .inl).add fun _ _ => .inr rfl)
      (by omega) (fun j m => good j (.tail _ m)) (fun u j m c v => v.elim (fresh u j (.tail _ m) c) (other m)) h').bind
      fun r r' e => twin_pure ⟨congrArg (update · i _) e.1, e.2⟩
variable (C g t) in
/-- The coordinator gives the same result in the variant and behind the relay, and the last states are related. -/
def Mirrors (p : PlayerOf F T N stepCut α) (w : ConfOf F T N stepCut) (v : World E) (L : ConfOf F T N stepCut → World E → Prop) : Prop :=
  Twin g (p.serve (modelOf F T N stepCut).answer w) ((p.via (relay F T N t)).serve (answer F C) v) fun r r' => r'.1 = r.1 ∧ L r.2 r'.2
theorem Mirrors.next {p : PlayerOf F T N stepCut α} {k : α → PlayerOf F T N stepCut β} {L R} (h : Mirrors C g t p w v L)
    (h' : ∀ a w v, L w v → Twin g ((k a).serve (modelOf F T N stepCut).answer w) (((k a).via (relay F T N t)).serve (answer F C) v) R) :
    Twin g ((p >>= k).serve (modelOf F T N stepCut).answer w) (((p >>= k).via (relay F T N t)).serve (answer F C) v) R := by
  rw [serve_bindOf, Common.via_bind, Common.serve_seq]
  exact Twin.bind h fun r r' e => e.1 ▸ h' r.1 r.2 r'.2 e.2
theorem Mirrors.bind {p : PlayerOf F T N stepCut α} {k : α → PlayerOf F T N stepCut β} {L L'} (h : Mirrors C g t p w v L)
    (h' : ∀ a w v, L w v → Mirrors C g t (k a) w v L') : Mirrors C g t (p >>= k) w v L' := h.next h'
theorem mirrors_pure {a : α} {L : ConfOf F T N stepCut → World E → Prop} (h : L w v) : Mirrors C g t (pure a) w v L :=
  twin_pure ⟨rfl, h⟩
theorem mirrors_asks (p : Prog Oracle Oracle.Ans α) {L : ConfOf F T N stepCut → World E → Prop} (h : L w v) :
    Mirrors C g t (asksOf F T N stepCut p) w v L := by
  rw [Mirrors, asks_via, Reuse.serve_asks, serve_asks]
  exact twin_map ((twin_self p).mono fun _ _ e => ⟨e.symm, h⟩)
variable (t pub C n cmd) in
/-- The log of the variant is short, and the last processes are related to the states of the signers. -/
def Linked (R : Party → State E → Process E → Prop) (pre : List (Process E)) (w : ConfOf F T N stepCut) (v : World E) : Prop :=
  ShapeOf pub C n cmd w.log ∧ ∃ q, v.procs = pre ++ t.signers.toList.map q ∧ ∀ j ∈ t.signers, R j (w.state j) (q j)
variable {R : Party → State E → Process E → Prop} {pre : List (Process E)}
theorem length_le (S : Finset Party) : S.toList.length ≤ 128 := by simpa using card_le_univ S
theorem mirrors_message {y : Input} (hy : ∀ p, input p (.inr y) = some y) (no : ∀ S rid I m, y ≠ .sign S rid I m)
    (tk : ∀ used, Takes used ρ y) (good : ∀ j ∈ t.signers, j ∉ C) (small : n ≤ 2 ^ 30) (len : pre.length = ρ * #t.signers)
    (one : ∀ j s q, R j s q → q.state.secrets = s.secrets ∧
      Along F g s.secrets.keys (step s ρ y) (step q.state ρ y) fun z z' => z'.1 = z.1 ∧ R j z.2 (q.after ρ y z'))
    (h : Linked n C t pub cmd R pre w v) :
    Mirrors C g t (roundOf F T N stepCut ρ (.inr y) t.signers.toList) w v (Linked (n + 128) C t pub cmd R pre) := by
  have most := length_le t.signers
  rw [Mirrors, round_via]
  refine ((twin_gather (P := fun l s v => (∀ j ∈ l, j ∈ t.signers) ∧ ∃ q, v.procs = pre ++ t.signers.toList.map q ∧
    ∀ j ∈ t.signers, R j (s j) (q j)) ?_ _ t.signers.nodup_toList h.1 (by omega) (fun j m => good j (mem_toList.1 m))
    (fun u => by cases u) ⟨fun _ => mem_toList.1, h.2⟩).sure (round_shapeOf _ h.1 fun _ _ _ u => by cases u) (sure_all (P := fun _ => True) _ fun _ => trivial)).mono
    fun _ _ e => ⟨e.1.1, e.2.1.more (by omega) fun _ _ _ => id, e.1.2.2⟩
  rintro j l s v ⟨sub, q, e, hq⟩
  have m := mem_toList.2 (sub j (.head _))
  obtain ⟨secrets, both⟩ := one j _ _ (hq j (sub j (.head _)))
  have at' : slot t ρ j = pre.length + t.signers.toList.idxOf j := by rw [len, slot]
  have get : v.procs[slot t ρ j]? = some (q j) := by rw [e, at', ← List.append_nil (pre ++ _)]; exact laid_get _ _ _ m
  simp only [acts, hy, Option.elim, hand, Common.serve_call]
  rw [answer_feed get (tk _), stepCut_other no, secrets]
  refine twin_map (Twin.mono both fun z z' u => ⟨u.1, fun i n => sub i (.tail _ n), update q j ((q j).after ρ y z'), ?_, fun i n => ?_⟩)
  · have := laid_set t.signers.nodup_toList pre [] q m ((q j).after ρ y z')
    simpa [e, at'] using this
  · by_cases c : i = j
    · subst c; rw [update_self, update_self]; exact u.2
    · rw [update_of_ne c, update_of_ne c]; exact hq i n
theorem mirrors_grow {Pre : Party → State E → Prop} {base d} (sh : ShapeOf pub C n cmd w.log) (small : n ≤ 2 ^ 30)
    (good : ∀ j ∈ t.signers, j ∉ C) (fresh : ∀ j c, ¬ cmd j ρ c) (more : ∀ i r c, cmd i r c → cmd' i r c) (new : ∀ j c, cmd' j ρ c)
    (one : ∀ j ∈ t.signers, ∀ s (v : World E), Pre j s → v.dealt = d → base <+: v.procs → v.procs.length = slot t ρ j →
      Twin g (acts F stepCut s ρ x) ((hand t ρ x j).serve (answer F C) v)
        fun y z => z.1 = y.1.1 ∧ ∃ q, z.2 = { v with procs := v.procs ++ [q] } ∧ R j y.2 q)
    (before : ∀ j ∈ t.signers, Pre j (w.state j)) (hd : v.dealt = d) (hb : base <+: v.procs) (len : v.procs.length = ρ * #t.signers) :
    Mirrors C g t (roundOf F T N stepCut ρ x t.signers.toList) w v (Linked (n + 128) C t pub cmd' R v.procs) := by
  have most := length_le t.signers
  rw [Mirrors, round_via]
  refine ((twin_gather (P := fun l s v' => ∃ done q, done ++ l = t.signers.toList ∧ v'.procs = v.procs ++ done.map q ∧ v'.dealt = d ∧
    (∀ j ∈ done, R j (s j) (q j)) ∧ ∀ j ∈ l, Pre j (s j)) ?_ _ t.signers.nodup_toList sh (by omega)
    (fun j m => good j (mem_toList.1 m)) (fun _ j _ => fresh j) ⟨[], fun j => ⟨⟨j, 0, t⟩, d j, []⟩, rfl, by simp, hd, nofun,
    fun j m => before j (mem_toList.1 m)⟩).sure (round_shapeOf _ (sh.more le_rfl more) fun j _ c _ => new j c)
    (sure_all (P := fun _ => True) _ fun _ => trivial)).mono ?_
  · rintro j l s v' ⟨done, q, e, procs, hd, old, next⟩
    have nd := e ▸ t.signers.nodup_toList
    have out : j ∉ done := fun m => List.disjoint_of_nodup_append nd m (.head _)
    have out' : j ∉ l := (List.nodup_cons.1 nd.of_append_right).1
    refine (one j (mem_toList.1 (e ▸ List.mem_append_right _ (.head _))) _ v' (next j (.head _)) hd
      (procs ▸ hb.trans (List.prefix_append ..)) (by simp [procs, len, slot, ← e, List.idxOf_append_of_notMem out])).mono ?_
    rintro y ⟨o, _⟩ ⟨u, q', rfl, r⟩
    have same : done.map (update q j q') = done.map q := List.map_congr_left fun k u => update_of_ne (fun e : k = j => out (e ▸ u)) ..
    refine ⟨u, done ++ [j], update q j q', by simpa using e, by simp [procs, same], hd, fun i m => ?_, fun i m => ?_⟩
    · rcases List.mem_append.1 m with m | m
      · have c : i ≠ j := fun c => out (c ▸ m)
        rw [update_of_ne c, update_of_ne c]; exact old i m
      · rw [List.mem_singleton.1 m, update_self, update_self]; exact r
    · rw [update_of_ne fun c : i = j => out' (c ▸ m)]; exact next i (.tail _ m)
  rintro r r' ⟨⟨e, done, q, e', procs, -, old, -⟩, sh, -⟩
  obtain rfl : done = t.signers.toList := by simpa using e'
  exact ⟨e, sh.more (by omega) fun _ _ _ => id, q, procs, fun j m => old j (mem_toList.2 m)⟩
end Graupel.Resets.Copy
