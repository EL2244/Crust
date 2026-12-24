import MoulinTables.Proof.Two.Wire.Ends.Real.Tools
import MoulinTables.Proof.Two.Wire.Ends.Outcomes

/-! # The noises of an attempt may be drawn at its first Commit, in two rounds -/
noncomputable section
namespace MoulinTables.Two.Wire.Ends.Real
open Common Common.KeyOnly Finset Function Classical
open MoulinCores.Wire.Relay (both byG)
open MoulinTables.Wire.Ends.Real (fill fill_congr fill_update fill_last)
open scoped ENNReal
variable {p : Profile} {R : Rings p} (g : Bytes → Out) (C C' : Finset p.Party) (Q : ℕ) (key : Key)

abbrev Low (R : Rings p) := Tab (Table.Val (R := R)) × Unit
abbrev Both (R : Rings p) := Desk R × Vault p
/-- The function `g` and the further oracles. -/
def low := both (Table.law (R := R)) (byG g)
/-- Code on the vault, beside a host under which the hash is `g`. -/
theorem law_early {X τ α : Type} {A : X → Type} {G : (x : X) → τ → PMF (A x × τ)} {hash : Bytes → Prog X A Out}
    (h : ∀ z t, lawWith G (hash z) t = .pure (g z, t)) (c : Code p α) (V : Vault p) (t : τ) :
    lawWith G (c.serve (early hash key) V) t = (lawWith (beside g (half key)) c V).map (·, t) := by
  induction c generalizing V with
  | ret a => exact (PMF.pure_map (fun x : α × Vault p => (x, t)) (a, V)).symm
  | draw l k ih => simp only [Prog.serve, lawWith, PMF.map_bind, ih]
  | ask x k ih =>
    have : lawWith G (early hash key x V) t = (beside g (half key) x V).map (·, t) := by
      rcases x with x | x
      · simp only [early, beside, lawWith_map, h, PMF.pure_map]
      · simp only [early, beside, half]; split
        · rfl
        · rw [lawWith_pure, PMF.pure_map]
    show lawWith G (early hash key x V >>= fun r => (k r.1).serve (early hash key) r.2) t = _
    rw [lawWith_seq, this, PMF.bind_map, lawWith, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem low_hash (z : Bytes) (t : Low R) : low g (.inl z) t = .pure (g z, t) := by simp only [low, both, byG, PMF.pure_map]
theorem law_beside {α : Type} (d : Code p α) (V : Vault p) (t : Low R) :
    lawWith (low g) (Wire.beside key d V) t = (ran g key d V).map (·, t) := by
  rw [ran_eq, ← law_early g key (hash := fun z => call (R := Two (fun _ => Out) Table.Val) (.inl z))
    fun z t => (lawWith_call ..).trans (low_hash g z t)]
  unfold Wire.beside
  congr 2

def wireHost : (x : Bytes ⊕ Move R) → Both R → With R Bytes (fun _ => Out) (Two (fun _ => Out) Move.Reply x × Both R)
  | .inl z, s => (·, s) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z)
  | .inr x, s => move C C' Q key x s
/-- The game as a host. -/
def plain := under (low (R := R) g) (wireHost C C' Q key)
/-- The split that the named points give. -/
def splitOf (W : Desk R) (a : Name) : Split p := (W.at' (some (.attempt a))).split C' a
/-- Commit, where the noise comes from `ν`, with a new value of a further state. -/
def commitBy {σ : Type} (j : p.Party) (a : Name) (s : Both R) (t : Low R) (z : σ) (ν : PMF (Pair × σ)) :
    PMF (Option (Message R) × (Both R × Low R) × σ) :=
  if s.1.Waits j a then (stepped C Q g key C' (.commit a (splitOf C' s.1 a)) s.1.book s.2).bind fun o =>
    if a ∈ o.1.2.committed then ν.bind fun y => (lawWith (low g) (send C C' (s.1.setting []) (values key s.2) y.1 j (.commit a)) t).map fun u =>
      (some ⟨.commit a, u.1⟩, (({ s.1 with book := o.1.2, committed := insert (j, a) s.1.committed }, s.2), u.2), y.2)
    else .pure (none, (s, t), z)
  else .pure (none, (s, t), z)
/-- The game with a further state, which Commit alone reads. -/
def hostBy {σ : Type} (ν : p.Party → Name → Both R → σ → PMF (Pair × σ)) :
    (x : Bytes ⊕ Move R) → (Both R × Low R) × σ → PMF (Two (fun _ => Out) Move.Reply x × (Both R × Low R) × σ)
  | .inr (.commit j a), u => commitBy g C C' Q key j a u.1.1 u.1.2 u.2 (ν j a u.1.1 u.2)
  | x, u => (plain g C C' Q key x u.1).map fun r => (r.1, r.2, u.2)
/-- The law of the noise of one party. -/
def noiseOf (s : Both R) (a : Name) (j : p.Party) : PMF Pair := (splitOf C' s.1 a).noise a (s.2.attempts a).x j
abbrev Noises (p : Profile) := Name → p.Party → Pair
/-- Each party draws as it sends. The values and the list of committed attempts are noted. -/
def late (j : p.Party) (a : Name) (s : Both R) (z : Noises p × List Name) : PMF (Pair × Noises p × List Name) :=
  (noiseOf C' s a j).map fun y => (y, update z.1 a (update (z.1 a) j y), if a ∈ s.1.book.committed then z.2 else a :: z.2)
/-- All noises are drawn at the first Commit. -/
def soon (j : p.Party) (a : Name) (s : Both R) (y : Noises p) : PMF (Pair × Noises p) :=
  (if a ∈ s.1.book.committed then .pure y else (noises C (splitOf C' s.1 a) a (s.2.attempts a).x).map (update y a)).map fun y => (y a j, y)

theorem plain_commit {ε : ℝ} (hR : R.Ok ε) (j a) (u : Both R × Low R) {σ : Type} (z : σ) (f : Pair → σ) :
    plain g C C' Q key (.inr (.commit j a)) u =
      (commitBy g C C' Q key j a u.1 u.2 z ((noiseOf C' u.1 a j).map fun y => (y, f y))).map fun r => (r.1, r.2.1) := by
  obtain ⟨⟨W, V⟩, t⟩ := u
  simp only [plain, under, wireHost, move, commitBy]
  split
  · rw [lawWith_seq, law_beside, PMF.bind_map, PMF.map_bind, PMF.map_bind]
    refine congrArg _ (funext fun o => ?_)
    simp only [comp_apply]
    split
    · rw [lawWith_sample_seq, noiseOf, splitOf, noise_cut C' hR, PMF.map_comp, PMF.bind_map, PMF.map_bind, PMF.map_bind]
      refine congrArg _ (funext fun y => ?_)
      simp only [comp_apply, send_cut, bind_pure_comp, lawWith_map, PMF.map_comp]
      rfl
    · simp only [lawWith_pure, PMF.pure_map]
  · simp only [lawWith_pure, PMF.pure_map]
theorem late_abs {ε : ℝ} (hR : R.Ok ε) (x) (u : (Both R × Low R) × Noises p × List Name) :
    (hostBy g C C' Q key (late C') x u).map (fun r => (r.1, r.2.1)) = plain g C C' Q key x u.1 := by
  have rest : ((plain g C C' Q key x u.1).map fun r => (r.1, r.2, u.2)).map (fun r => (r.1, r.2.1)) = plain g C C' Q key x u.1 := by
    rw [PMF.map_comp]; exact PMF.map_id _
  rcases x with x | x
  · exact rest
  · cases x with
    | commit j a => exact (plain_commit g C C' Q key hR j a u.1 u.2 _).symm
    | _ => exact rest

/-! ## What the moves keep -/
/-- The desk and the vault are those of a state of the caller. -/
def Good (s : Both R) : Prop := ∃ y B, Inv C g key ⟨s.1, s.2, y⟩ B
/-- No Commit was sent, and the laws of the noises stand. -/
def Still (s s' : Both R) : Prop := s'.1.committed = s.1.committed ∧ s'.1.book.committed = s.1.book.committed ∧
  ∀ a ∈ s.1.book.committed, noiseOf C' s' a = noiseOf C' s a
variable {g C C' Q key}
theorem goes_still {F B V x r B' V'} (h : Goes g key (half key) C F Q B V x r B' V') (hx : ∀ a s, x ≠ .commit a s) :
    B'.committed = B.committed ∧ ∀ a, .attempt a ∈ B.made → V'.attempts a = V.attempts a := by
  have gr {V V' : Vault p} (e : Grown V V') (a) : V'.attempts a = V.attempts a := by rw [e.1]
  cases h with
  | attempt _ h => exact ⟨rfl, fun a m => update_of_ne (fun e => by subst e; exact h m) ..⟩
  | commit => exact (hx _ _ rfl).elim
  | plus _ e | shut _ _ e | step _ _ e | ready _ _ e => exact ⟨rfl, fun a _ => gr e a⟩
  | _ => exact ⟨rfl, fun _ _ => rfl⟩
theorem note_facts (W : Desk R) (named B x r) : (W.note named B x r).1.book = B ∧ (W.note named B x r).1.committed = W.committed ∧
    ∀ k, W.named k ≠ none → (W.note named B x r).1.named k = W.named k := by
  unfold Desk.note
  split
  · refine ⟨rfl, rfl, fun k h => ?_⟩
    obtain ⟨m, e⟩ := Option.ne_none_iff_exists'.1 h
    dsimp only; split
    · rw [e]; rfl
    · rfl
  all_goals exact ⟨rfl, rfl, fun _ _ => rfl⟩
theorem Kept.held {s : State R} (k : Kept C g key s) {a} (h : a ∈ s.desk.book.committed) :
    .attempt a ∈ s.desk.book.made ∧ s.desk.named (some (.attempt a)) ≠ none := by
  obtain ⟨j, e⟩ := k.committed.2 a h
  have := k.marks j _ (k.committed.1 j a e).2
  exact ⟨this.2.1, this.2.2.1⟩
theorem plain_keeps (K : Keeps (R := R) C C' Q g key) {x} (hx : ∀ j a, x ≠ .inr (.commit j a)) {u : Both R × Low R} (h : Good g C key u.1) :
    ∀ r ∈ (plain g C C' Q key x u).support, Good g C key r.2.1 ∧ Still C' u.1 r.2.1 := by
  obtain ⟨⟨W, V⟩, t⟩ := u
  have same : Good g C key (W, V) ∧ Still C' (W, V) (W, V) := ⟨h, rfl, rfl, fun _ _ => rfl⟩
  obtain ⟨y, B, i⟩ := h
  intro r hr
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  clear hr
  rcases x with z | x
  · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hw; exact same
  cases x with
  | hash z => obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hw; exact same
  | commit j a => exact (hx j a rfl).elim
  | «show» j n k c =>
    simp only [wireHost, move] at hw
    cases e : W.sentAt j n k with
    | none => rw [e] at hw; rw [mem_lawWith_pure.1 hw]; exact same
    | some κ =>
      rw [e, Option.elim] at hw
      obtain ⟨s, -, hw⟩ := mem_lawWith_seq.1 hw
      split at hw
      · obtain ⟨o, ho, rfl⟩ := mem_lawWith_map.1 hw
        rw [law_beside] at ho
        obtain ⟨o', ho', rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
        obtain ⟨-, -, z⟩ := K.shows _ B j n k κ i e
        exact ⟨⟨y, B, z o' ho'⟩, rfl, (goes_still (goes_stepped i.1.keyed _ _ ho') fun _ _ => nofun).1, fun _ _ => rfl⟩
      · rw [mem_lawWith_pure.1 hw]; exact same
  | call x named =>
    simp only [wireHost, move] at hw
    split at hw
    swap
    · rw [mem_lawWith_pure.1 hw]; exact same
    rename_i ad
    obtain ⟨o', ho', hw⟩ := mem_lawWith_seq.1 hw
    rw [law_beside] at ho'
    obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho'
    have c := K.call _ B x named i ad o ho
    have s := goes_still (goes_stepped i.1.keyed _ _ ho) fun a s e => by subst e; exact ad
    have n := note_facts W named o.1.2 x o.1.1
    have still : Still C' (W, V) ((W.note named o.1.2 x o.1.1).1, o.2) := ⟨n.2.1, by rw [n.1]; exact s.1, fun a ha => by
      have := Kept.held i.1 ha
      have e₁ := n.2.2 _ this.2
      have e₂ : o.2.attempts a = V.attempts a := s.2 a this.1
      funext j
      simp only [noiseOf, splitOf, Desk.at', e₁, e₂]⟩
    dsimp only at c hw
    generalize W.note named o.1.2 x o.1.1 = m at c hw still
    obtain ⟨W', _ | ⟨j, l⟩⟩ := m
    · rw [mem_lawWith_pure.1 hw]; exact ⟨⟨y, B, c⟩, still⟩
    · obtain ⟨d', hd, hw⟩ := mem_lawWith_seq.1 hw
      rw [law_beside] at hd
      obtain ⟨d, hd', rfl⟩ := (PMF.mem_support_map_iff ..).1 hd
      obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hw
      obtain ⟨c₁, -, c₂⟩ := c d hd'
      exact ⟨⟨y, _, c₂ { who := update B.who l (insert j (B.who l)) } rfl⟩, by dsimp only; rw [c₁]; exact still⟩

/-! ## From late to early draws -/
variable (C C') in
/-- The law of the noises of an attempt, given those that were sent. -/
def pending (s : Both R) (y : Noises p) (a : Name) : PMF (p.Party → Pair) :=
  each p.N fun j => if (j, a) ∈ s.1.committed then pure (y a j) else if j ∈ C then pure 0 else noiseOf C' s a j
variable (C C') in
def complete (u : (Both R × Low R) × Noises p × List Name) : PMF ((Both R × Low R) × Noises p) :=
  (fill (pending C C' u.1.1 u.2.1) u.2.1 u.2.2).map (u.1, ·)
variable (g C key) in
def Listed (u : (Both R × Low R) × Noises p × List Name) : Prop :=
  Good g C key u.1.1 ∧ u.2.2.Nodup ∧ ∀ a, a ∈ u.2.2 ↔ a ∈ u.1.1.1.book.committed

theorem commit_book {s : State R} (k : Kept C g key s) {a split o} (ho : o ∈ (stepped C Q g key C' (.commit a split) s.desk.book s.vault).support)
    (ha : a ∈ o.1.2.committed) : o.1.2.committed = if a ∈ s.desk.book.committed then s.desk.book.committed else insert a s.desk.book.committed := by
  have h := goes_stepped k.keyed _ _ ho
  generalize o.1.1 = r, o.1.2 = B', o.2 = V' at h ha
  cases h with
  | refused => rw [if_pos ha]
  | commit _ _ h => rw [if_neg h]
theorem late_keeps (K : Keeps (R := R) C C' Q g key) (x : Bytes ⊕ Move R) (u) (h : Listed g C key u) :
    ∀ r ∈ (hostBy g C C' Q key (late C') x u).support, Listed g C key r.2 := by
  have rest (hx : ∀ j a, x ≠ .inr (.commit j a)) :
      ∀ r ∈ ((plain g C C' Q key x u.1).map fun r => (r.1, r.2, u.2)).support, Listed g C key r.2 := fun r hr => by
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    have := plain_keeps K hx h.1 w hw
    exact ⟨this.1, h.2.1, fun a => by rw [this.2.2.1]; exact h.2.2 a⟩
  rcases x with x | x
  · exact rest fun _ _ => nofun
  cases x with
  | commit j a =>
    intro r hr
    simp only [hostBy, commitBy] at hr
    split at hr
    swap
    · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact h
    rename_i w
    obtain ⟨o, ho, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    split at hr
    swap
    · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact h
    rename_i ha
    obtain ⟨z, hz, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨m, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hz
    obtain ⟨⟨y, B, i⟩, n, l⟩ := h
    have c := commit_book i.1 ho ha
    refine ⟨⟨y, _, (K.commit _ B j a i w o ho ha y (.inl rfl)).2 { who := update B.who _ (insert j (B.who _)) } rfl⟩, ?_, fun b => ?_⟩ <;>
      dsimp only at c ⊢
    · split
      · exact n
      · rename_i e; exact List.nodup_cons.2 ⟨fun m => e ((l a).1 m), n⟩
    · rw [c]; split
      · exact l b
      · rw [List.mem_cons, Set.mem_insert_iff, l b]
  | _ => exact rest fun _ _ => nofun

/-- The noise of the sender, and then all others, or all noises first. -/
theorem late_soon {s : Both R} {y : Noises p} {L : List Name} {j a} {B : Book p} (hj : j ∉ C) (new : (j, a) ∉ s.1.committed) (n : L.Nodup)
    (l : ∀ a, a ∈ L ↔ a ∈ s.1.book.committed) (sent : ∀ i, (i, a) ∈ s.1.committed → a ∈ s.1.book.committed) :
    ((late C' j a s (y, L)).bind fun z => (fill (pending C C' ({ s.1 with book := B, committed := insert (j, a) s.1.committed }, s.2) z.2.1)
      z.2.1 z.2.2).map (z.1, ·)) = (fill (pending C C' s y) y L).bind (soon C C' j a s) := by
  set s' : Both R := ({ s.1 with book := B, committed := insert (j, a) s.1.committed }, s.2)
  have other (z) {b} (e : b ≠ a) : pending C C' s' (update y a z) b = pending C C' s y b := by
    simp only [pending, s', Set.mem_insert_iff, Prod.mk.injEq, e, and_false, false_or, update_of_ne e]; rfl
  let f (i : p.Party) : PMF Pair := if (i, a) ∈ s.1.committed then pure (y a i) else if i ∈ C then pure 0 else noiseOf C' s a i
  have fj : f j = noiseOf C' s a j := by simp only [f, if_neg new, if_neg hj]
  have here (z) : pending C C' s' (update y a (update (y a) j z)) a = (each p.N f).map (update · j z) := by
    rw [← Ladder.each_update_pure]
    refine congrArg _ (funext fun i => ?_)
    by_cases e : i = j
    · subst e; simp [s']
    · simp only [s', Set.mem_insert_iff, Prod.mk.injEq, e, false_and, false_or, update_self, update_of_ne e, f]; rfl
  have key (M : List Name) (hM : a ∉ M) : ((noiseOf C' s a j).bind fun z =>
      ((fill (pending C C' s' (update y a (update (y a) j z))) (update y a (update (y a) j z)) M).bind fun w =>
        (pending C C' s' (update y a (update (y a) j z)) a).map (update w a)).map (z, ·)) =
      (fill (pending C C' s y) y M).bind fun w => (each p.N f).map fun v => (v j, update w a v) := by
    have e (z) : fill (pending C C' s' (update y a (update (y a) j z))) (update y a (update (y a) j z)) M =
        (fill (pending C C' s y) y M).map (update · a (update (y a) j z)) := by
      rw [fill_update _ _ _ _ hM, fill_congr fun b hb => other _ fun u => hM (u ▸ hb)]
    simp only [e, here, PMF.bind_map, PMF.map_bind, PMF.map_comp]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun w => ?_)
    conv_rhs => rw [Ladder.each_resample f j, fj, PMF.map_bind]
    refine congrArg _ (funext fun z => ?_)
    simp only [comp_apply, PMF.map_comp]
    congr 1
    exact funext fun v => by simp
  rw [late, PMF.bind_map]
  by_cases h : a ∈ s.1.book.committed
  · have m := (l a).2 h
    simp only [comp_def, if_pos h, soon, PMF.pure_map, fill_last _ _ n m]
    rw [key _ n.not_mem_erase, PMF.bind_bind]
    refine congrArg _ (funext fun w => ?_)
    rw [PMF.bind_map, ← PMF.bind_pure_comp]
    exact congrArg _ (funext fun v => by simp [soon, h, PMF.pure_map])
  · simp only [comp_def, if_neg h, MoulinTables.Wire.Ends.Real.fill]
    rw [key _ fun m => h ((l a).1 m)]
    refine congrArg _ (funext fun w => ?_)
    rw [soon, if_neg h, PMF.map_comp]
    refine congrArg₂ _ (funext fun v => by simp) (congrArg _ (funext fun i => ?_))
    simp only [f, if_neg fun e => h (sent i e)]; rfl

theorem late_step (K : Keeps (R := R) C C' Q g key) (x : Bytes ⊕ Move R) (u) (h : Listed g C key u) (F : _ → ℝ≥0∞) :
    mean (hostBy g C C' Q key (late C') x u) (fun r => mean (complete C C' r.2) fun t => F (r.1, t)) =
      mean (complete C C' u) fun t => mean (hostBy g C C' Q key (soon C C') x t) F := by
  obtain ⟨⟨s, t⟩, y, L⟩ := u
  have rest (hx : ∀ j a, x ≠ .inr (.commit j a)) :
      mean ((plain g C C' Q key x (s, t)).map fun r => (r.1, r.2, y, L)) (fun r => mean (complete C C' r.2) fun t => F (r.1, t)) =
      mean (complete C C' ((s, t), y, L)) fun t => mean ((plain g C C' Q key x t.1).map fun r => (r.1, r.2, t.2)) F := by
    simp only [complete, mean_map]
    rw [mean_comm]
    refine mean_congr _ fun r hr => ?_
    have st := (plain_keeps K hx h.1 r hr).2
    rw [fill_congr (ν' := pending C C' s y) fun a ha => by simp only [pending, st.1, st.2.2 a ((h.2.2 a).1 ha)]]
  rcases x with x | x
  · exact rest fun _ _ => nofun
  cases x with
  | commit j a =>
    simp only [hostBy, complete, mean_map, commitBy]
    split
    swap
    · simp only [mean_pure]
    rename_i w
    simp only [mean_bind]
    rw [mean_comm]
    refine mean_congr _ fun o _ => ?_
    split
    swap
    · simp only [mean_pure]
    obtain ⟨⟨y₀, B, i⟩, n, l⟩ := h
    have e := late_soon (C' := C') (y := y) (B := o.1.2) (mem_sdiff.1 (i.1.marks j _ (by rw [w.1]; nofun)).1).2 w.2 n l
      fun k hk => (i.1.committed.1 k a hk).1
    rw [← mean_bind, ← PMF.bind_bind, ← e]
    simp only [mean_bind, mean_map]
    exact mean_congr _ fun z _ => mean_comm ..
  | _ => exact rest fun _ _ => nofun

/-- **The game with late draws is the game with early draws.** -/
theorem plain_soon {ε : ℝ} (hR : R.Ok ε) (K : Keeps (R := R) C C' Q g key) {α : Type} (A : Player R α) (t : Low R) (φ : α × Both R → ℝ≥0∞) :
    mean (lawWith (plain g C C' Q key) A (({}, {}), t)) (fun r => φ (r.1, r.2.1)) =
      mean (lawWith (hostBy g C C' Q key (soon C C')) A ((({}, {}), t), 0)) fun r => φ (r.1, r.2.1.1) := by
  have a := MoulinTables.Wire.Ends.Real.ahead (late_keeps K) (late_step K) (fun r => φ (r.1, r.2.1.1)) A ((({}, {}), t), 0, []) ⟨⟨0, _, K.first⟩, List.nodup_nil, by simp⟩
  simp only [complete, mean_map, mean_const, MoulinTables.Wire.Ends.Real.fill, mean_pure] at a
  rw [← a, ← lawWith_abs Prod.fst (late_abs g C C' Q key hR) A ((({}, {}), t), 0, []), mean_map]

end MoulinTables.Two.Wire.Ends.Real
