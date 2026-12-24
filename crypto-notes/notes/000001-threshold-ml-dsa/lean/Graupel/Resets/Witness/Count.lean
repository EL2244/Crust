import Graupel.Resets.Witness.CountBatch
/-! # Graupel under copies: the rule on signed messages, proved -/
noncomputable section
namespace Graupel.Resets.Counts
open Classical Finset Function Common Graupel.Control Graupel.Resets.Copy
open Graupel.Reuse (Few few_call few_pure few_sign signedZero sure_signZero signedZero_accepted random_mono fixed_mono)
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C S : Finset Party} {g : (z : Oracle) → z.Ans}
  {w : World E} {t : Task} {σ : Party → Seed} {D : Dealt} {i j : Party} {q q' : Process E} {b : Party → Process E}
  {extra : List (Process E)} {rid view : Digest} {I : Finset Attempt} {msg other target : Bytes} {pk : PK} {k : Count}

/-! ## The forger -/
variable (g) in
def forged (pk : PK) (msg : Bytes) : Bytes × Sig := (msg, signedZero g pk msg (epsilon (Opens pk)))
theorem acts_breaker {P} (h : P (forged g pk msg, w)) : Acts F C g (breaker pk msg) w P := by
  rw [Acts, breaker, Common.serve_map, serve_asks]
  exact sure_map.2 (sure_map.2 ((sure_signZero _).mono fun _ e => e ▸ h))
theorem sure_counts {keep} {A : Adversary E} (few : ∀ y, Few (A y) (2 ^ 17)) (h : ∀ g (D : Dealt) y,
      Acts F C g (A (D.table, y)) (first E T N D) fun r => r.1 = forged g D.table.pk target ∧ ¬ r.2.Signed F C k target ∧
        (Capped r.2 → keep r.2)) : (gameWith F T N C keep k).chance A = 1 := by
  rw [chance_eq]
  refine chance_one _ fun g => sure_played fun D y opens => Sure.mono (Sure.and (h g D y) (Sure.and (acts_capped (few _) D)
    (acts_only (Inv := fun w => w.table = D.table) (fun _ _ _ _ i n => by cases n <;> exact i) (only_all _) rfl))) ?_
  rintro ⟨_, w⟩ ⟨⟨rfl, new, keeps⟩, capped, table⟩
  refine sure_map.2 ?_
  dsimp only at table ⊢
  rw [table]
  exact (signedZero_accepted (epsilon_spec opens)).mono fun _ ok => ⟨ok, new, keeps capped⟩
theorem never_counts {A : Adversary E} (h : ∀ g (D : Dealt) y, Acts F C g (A (D.table, y)) (first E T N D) fun r =>
    r.2.Signed F C k r.1.1) : forge F T N C k A = 0 := by
  rw [forge, ← same, chance_eq]
  exact chance_zero _ fun g => sure_played fun D y _ => Sure.mono (h g D y) fun _ u => sure_map.2 (sure_all _ fun _ v => v.2.1 u)
theorem few_gather {m : Party → Player Output} (h : ∀ j, Few (m j) 1) (S : Finset Party) : Few (gather m S.toList) 128 := by
  have each (l : List Party) : Few (gather m l) l.length := by
    induction l with
    | nil => trivial
    | cons j l ih => exact ((h j).bind fun _ => ih.bind (m := 0) fun _ => few_pure _).mono (by simp only [List.length_cons]; omega)
  exact (each _).mono (by simpa using card_le_univ S)
theorem few_round {r x} : Few (round t r x S) 128 := few_gather (fun _ => few_call _) S
theorem few_commit : Few (commit t σ) 384 :=
  (few_gather (fun _ => few_call _) _).bind fun _ => few_round.bind fun _ => few_round.bind (m := 0) fun _ => few_pure _
theorem few_breaker : Few (breaker pk msg) 4 := Few.map (Few.via (fun z => few_call (Move.oracle z)) (few_sign ..))

/-! ## The last state -/
variable (t σ) in
/-- The process has the start of signer i. Each request that it took names all signers, and meets A. -/
def Obeys (A : Party → Bytes → Output → Prop) (i : Party) (p : Process E) : Prop := p.start = ⟨i, σ i, t⟩ ∧
  ∀ e ∈ p.past, ∀ S rid I m, e.input = .sign S rid I m → S = t.signers ∧ A i m e.output
variable {A : Party → Bytes → Output → Prop}
theorem Calm.obeys (h : Calm T N t σ D j q) : Obeys t σ A j q := ⟨h.start, fun e m _ _ _ _ u => (h.quiet e m _ _ _ _ u).elim⟩
theorem Asked.obeys (h : Asked F g t D q rid view I msg q') (calm : Calm T N t σ D j q)
    (ok : ∀ u v, A j msg (.openers (F.hash (.request view I (digestOf g D.table.pk msg))) u v)) : Obeys t σ A j q' := by
  obtain ⟨start, e, past, -, input, u, v, output⟩ := h
  refine ⟨start.trans calm.start, fun e' m _ _ _ _ z => ?_⟩
  rcases List.mem_cons.1 (past ▸ m) with rfl | m
  · cases input.symm.trans z
    exact ⟨rfl, output ▸ ok u v⟩
  · exact (calm.quiet e' m _ _ _ _ z).elim
/-- The part of the shared inputs that the opening reads. -/
def shared (view : Digest) : Shared := ⟨view, fun _ _ => none, fun _ => none, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩
theorem Asked.opened (h : Asked F g t D q rid view I msg q') (calm : Calm T N t σ D j q) (m : q' ∈ w.procs) :
    ∃ p ∈ w.procs, p.start.party = j ∧ ∃ r, p.Opened ⟨t.signers, rid, I, msg⟩
      (shared (F.hash (.request view I (digestOf g D.table.pk msg)))) r := by
  obtain ⟨start, e, past, rest⟩ := h
  exact ⟨q', m, start ▸ calm.root.party, 1, e, past ▸ .head _, rest⟩
theorem first_mem (e : w.procs = t.signers.toList.map b ++ extra) (m : j ∈ t.signers) : b j ∈ w.procs :=
  e ▸ List.mem_append_left _ (List.mem_map_of_mem (mem_toList.2 m))
theorem unsigned (e : w.procs = t.signers.toList.map b ++ extra) (hb : ∀ i ∈ t.signers, Obeys t σ A i (b i))
    (hx : ∀ p ∈ extra, Obeys t σ A j p) (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C)
    (miss : ∀ view, ∃ j ∈ t.signers, ∀ u v, ¬ A j target (.openers view u v)) : ¬ w.Signed F C k target := by
  have all p (m : p ∈ w.procs) : Obeys t σ A p.start.party p := by
    rcases List.mem_append.1 (e ▸ m) with n | n
    · obtain ⟨i, u, rfl⟩ := List.mem_map.1 n
      rw [(hb i (mem_toList.1 u)).1]; exact hb i (mem_toList.1 u)
    · rw [(hx p n).1]; exact hx p n
  rintro ⟨q, y, rfl, ⟨i, m⟩, h⟩
  have each i (m : i ∈ q.signers \ C) : q.signers = t.signers ∧ ∃ u v, A i q.msg (.openers y.view u v) := by
    obtain ⟨p, n, rfl, r, z⟩ := h i m
    obtain ⟨e, a, -, input, u, v, output⟩ := reached_opened z
    exact ⟨((all p n).2 e a _ _ _ _ input).1, u, v, output ▸ ((all p n).2 e a _ _ _ _ input).2⟩
  obtain ⟨j, n, no⟩ := miss y.view
  obtain ⟨u, v, z⟩ := (each j (mem_sdiff.2 ⟨(each i m).1 ▸ n, (good j n).2⟩)).2
  exact no u v z
/-- A signer with one process is good. -/
theorem budget (e : w.procs = t.signers.toList.map b ++ extra) (hb : ∀ i ∈ t.signers, Obeys t σ A i (b i))
    (hx : ∀ p ∈ extra, Obeys t σ A j p) (m : i ∈ t.signers \ C) (alone : extra = [] ∨ i ≠ j) : w.Budget C := by
  have all p (n : p ∈ w.procs) : p.start.task = t ∧ (p.start.party = i → p = b i) := by
    rcases List.mem_append.1 (e ▸ n) with n | n
    · obtain ⟨i, u, rfl⟩ := List.mem_map.1 n
      rw [(hb i (mem_toList.1 u)).1]
      exact ⟨rfl, congrArg b⟩
    · rw [(hx p n).1]
      exact ⟨rfl, fun z => alone.elim (fun u => by cases u ▸ n) fun u => (u z.symm).elim⟩
  rintro t' L ⟨⟨j', n⟩, h⟩
  obtain ⟨s, p, u, start, -⟩ := h j' n
  obtain rfl : t = t' := (all p u).1.symm.trans (congrArg Start.task start)
  obtain ⟨s, keeps⟩ := h i m
  refine ⟨i, m, s, keeps, fun p u p' u' v v' => .inl ?_⟩
  rw [(all p u).2 (congrArg Start.party v), (all p' u').2 (congrArg Start.party v')]

/-! ## The three adversaries -/
variable (D) (passes : ∀ table streams, E.passes (E.eval table streams)) (few : #C < T) (many : T ≤ #t.signers)
  (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C) (any : I.Nonempty) (has : ∀ a ∈ I, t.Has a)
include passes few many good any has
theorem acts_plain (sub : S ⊆ t.signers) (y : Party → Option (State E)) :
    Acts F C g (plain t σ I msg S target (D.table, y)) (first E T N D) fun r =>
    r.1 = forged g D.table.pk target ∧ ∃ rid view, ∃ b b' : Party → Process E, r.2.procs = t.signers.toList.map b' ++ [] ∧
      (∀ j ∈ t.signers, Calm T N t σ D j (b j)) ∧ (∀ j ∈ S, Asked F g t D (b j) rid view I msg (b' j)) ∧ ∀ j ∉ S, b' j = b j :=
  (acts_commit (fun _ => passes ..) few many good).bind fun _ ⟨_, e, h⟩ => (acts_bodies e h).bind fun _ ⟨b, e, h⟩ =>
    (acts_asked e sub any has fun j m => h j (sub m)).bind fun _ ⟨b', e, h'⟩ => acts_breaker
      ⟨rfl, _, _, b, b', e, fun j m => (h j m).calm, h'⟩
theorem acts_split (m : j ∈ t.signers) (y : Party → Option (State E)) :
    Acts F C g (split t σ I msg j other target (D.table, y)) (first E T N D) fun r =>
    r.1 = forged g D.table.pk target ∧ ∃ rid view, ∃ b b' : Party → Process E, ∃ c, r.2.procs = t.signers.toList.map b' ++ [c] ∧
      (∀ i ∈ t.signers, Calm T N t σ D i (b i)) ∧ Asked F g t D (b j) rid view I msg c ∧
      (∀ i ∈ t.signers.erase j, Asked F g t D (b i) rid view I msg (b' i)) ∧ Asked F g t D (b j) rid view I other (b' j) := by
  unfold split
  refine (acts_commit (fun _ => passes ..) few many good).bind fun _ ⟨_, e, h⟩ => (acts_bodies e h).bind fun _ ⟨b, e, h⟩ =>
    (acts_twin e m).bind fun _ e => (acts_extra e ((h j m).step any has)).bind fun _ ⟨c, e, hc⟩ =>
    (acts_asked e (erase_subset ..) any has fun i n => h i (mem_of_mem_erase n)).bind fun _ ⟨b₁, e, yes, no⟩ => ?_
  have same := no j (notMem_erase _ _)
  exact (acts_asked e (singleton_subset_iff.2 m) any has fun i n => by rw [mem_singleton.1 n, same]; exact h j m).bind
    fun _ ⟨b₂, e, yes', no'⟩ => acts_breaker ⟨rfl, _, _, b, b₂, c, e, fun j m => (h j m).calm, hc,
      fun i n => no' i (notMem_singleton.2 (ne_of_mem_erase n)) ▸ yes i n, same ▸ yes' j (mem_singleton_self j)⟩
theorem acts_apart (m : j ∈ t.signers) (y : Party → Option (State E)) :
    Acts F C g (apart t σ I msg j (D.table, y)) (first E T N D) fun r =>
    r.1 = forged g D.table.pk msg ∧ ∃ rid x, ∃ b b' : Party → Process E, ∃ c c', r.2.procs = t.signers.toList.map b' ++ [c'] ∧
      (∀ i ∈ t.signers, Calm T N t σ D i (b i)) ∧ Calm T N t σ D j c ∧ Asked F g t D c rid (F.hash (.bodies rid (bump x))) I msg c' ∧
      (∀ i ∈ t.signers.erase j, Asked F g t D (b i) rid (F.hash (.bodies rid x)) I msg (b' i)) ∧ b' j = b j :=
  (acts_commit (fun _ => passes ..) few many good).bind fun _ ⟨_, e, h⟩ => (acts_twin e m).bind fun _ e =>
    (acts_extra (Q := fun c => Holds T N t σ D j c _ _) e (h j m).bump.step).bind fun _ ⟨c, e, hc⟩ =>
    (acts_bodies e h).bind fun _ ⟨b, e, h⟩ => (acts_extra e (hc.step any has)).bind fun _ ⟨c', e, hc'⟩ =>
    (acts_asked e (erase_subset ..) any has fun i n => h i (mem_of_mem_erase n)).bind fun _ ⟨b', e, yes, no⟩ =>
    acts_breaker ⟨rfl, _, _, b, b', c, c', e, fun j m => (h j m).calm, hc.calm, hc', yes, no j (notMem_erase _ _)⟩
omit passes few many good any has

/-! ## The claims -/
theorem plains : Plain := fun E F T N C t σ I msg passes few many good any has => by
  obtain ⟨i, m⟩ : t.signers.Nonempty := card_pos.1 (by omega)
  have counts k S target (sub : S ⊆ t.signers) (miss : ∃ j ∈ t.signers, ¬ (j ∈ S ∧ target = msg)) :
      forge F T N C k (plain t σ I msg S target) = 1 := by
    refine sure_counts (target := target) (keep := (·.Within C)) (fun _ => (few_commit.bind fun _ => few_round.bind fun _ => few_round.bind fun _ =>
      few_breaker).mono (by decide)) fun g D y => Sure.mono (acts_plain D passes few many good any has sub y) ?_
    rintro r ⟨e, rid, view, b, b', procs, calm, yes, no⟩
    have hb j (n : j ∈ t.signers) : Obeys t σ (fun j m _ => j ∈ S ∧ m = msg) j (b' j) := by
      by_cases u : j ∈ S
      exacts [(yes j u).obeys (calm j n) fun _ _ => ⟨u, rfl⟩, no j u ▸ (calm j n).obeys]
    exact ⟨e, unsigned (j := i) procs hb nofun good fun _ => miss.imp fun _ u => ⟨u.1, fun _ _ => u.2⟩,
      fun capped => ⟨budget (j := i) procs hb nofun (mem_sdiff.2 ⟨m, (good i m).2⟩) (.inl rfl), capped⟩⟩
  refine ⟨never_counts fun g D y => Sure.mono (acts_plain D passes few many good any has subset_rfl y) ?_,
    fun k target ne => counts k _ _ subset_rfl ⟨i, m, fun u => ne u.2⟩,
    fun k j n => counts k _ _ (erase_subset ..) ⟨j, n, fun u => notMem_erase _ _ u.1⟩⟩
  rintro ⟨_, w⟩ ⟨rfl, rid, view, b, b', procs, calm, yes, -⟩
  exact ⟨⟨t.signers, rid, I, msg⟩, _, rfl, ⟨i, mem_sdiff.2 ⟨m, (good i m).2⟩⟩, fun j n =>
    (yes j (mem_sdiff.1 n).1).opened (calm j (mem_sdiff.1 n).1) (first_mem procs (mem_sdiff.1 n).1)⟩
theorem splits : Split := fun E F T N C t σ I msg passes few many good any has j m two other ne => by
  obtain ⟨i, n, apart⟩ := exists_mem_ne (show 1 < #t.signers from two) j
  refine ⟨never_counts fun g D y => Sure.mono (acts_split D passes few many good any has m y) ?_, fun k target new =>
    sure_counts (target := target) (fun _ => (few_commit.bind fun _ => few_round.bind fun _ => (few_call _).bind fun _ => (few_call _).bind fun _ =>
      few_round.bind fun _ => few_round.bind fun _ => few_breaker).mono (by decide))
      fun g D y => Sure.mono (acts_split D passes few many good any has m y) ?_⟩
  · rintro ⟨_, w⟩ ⟨rfl, rid, view, b, b', c, procs, calm, copy, yes, -⟩
    refine ⟨⟨t.signers, rid, I, msg⟩, shared (F.hash (.request view I (digestOf g D.table.pk msg))), rfl,
      ⟨j, mem_sdiff.2 ⟨m, (good j m).2⟩⟩, fun l u => ?_⟩
    have u := (mem_sdiff.1 u).1
    by_cases e : l = j
    exacts [e ▸ copy.opened (calm j m) (procs ▸ by simp), (yes l (mem_erase.2 ⟨e, u⟩)).opened (calm l u) (first_mem procs u)]
  rintro r ⟨e, rid, view, b, b', c, procs, calm, copy, yes, own⟩
  have hb l (u : l ∈ t.signers) : Obeys t σ (fun l m _ => m = msg ∨ l = j) l (b' l) := by
    by_cases e : l = j
    exacts [by rw [e]; exact own.obeys (calm j m) fun _ _ => .inr rfl,
      (yes l (mem_erase.2 ⟨e, u⟩)).obeys (calm l u) fun _ _ => .inl rfl]
  have hx p (u : p ∈ [c]) : Obeys t σ (fun l m _ => m = msg ∨ l = j) j p :=
    List.mem_singleton.1 u ▸ copy.obeys (calm j m) fun _ _ => .inl rfl
  refine ⟨e, unsigned procs hb hx good fun _ => ⟨i, n, fun _ _ u => u.elim new apart⟩,
    fun capped => ⟨⟨budget procs hb hx (mem_sdiff.2 ⟨n, (good i n).2⟩) (.inr apart), capped⟩, ?_⟩⟩
  obtain ⟨s, x, past, -, input, -⟩ := copy
  obtain ⟨s', x', past', -, input', -⟩ := own
  refine Has.fork (e := x) (e' := x') (l := (b j).past) ⟨c, procs ▸ by simp, s.trans (calm j m).start, past ▸ List.suffix_rfl⟩
    ⟨b' j, first_mem procs m, s'.trans (calm j m).start, past' ▸ List.suffix_rfl⟩ fun z => ne ?_
  cases input.symm.trans ((congrArg Prod.snd z).trans input')
  rfl
theorem aparts : Apart := fun E F T N C t σ I msg passes few many good any has j m two separates k => by
  obtain ⟨i, n, apart⟩ := exists_mem_ne (show 1 < #t.signers from two) j
  refine sure_counts (target := msg) (fun _ => (few_commit.bind fun _ => (few_call _).bind fun _ => (few_call _).bind fun _ =>
    few_round.bind fun _ => (few_call _).bind fun _ => few_round.bind fun _ => few_breaker).mono (by decide))
    fun g D y => Sure.mono (acts_apart D passes few many good any has m y) ?_
  rintro r ⟨e, rid, x, b, b', c, c', procs, calm, calm', copy, yes, own⟩
  let A (l : Party) (_ : Bytes) (o : Output) : Prop := ∃ u v,
    o = .openers (F.hash (.request (F.hash (.bodies rid (if l = j then bump x else x))) I (digestOf g D.table.pk msg))) u v
  have hb l (u : l ∈ t.signers) : Obeys t σ A l (b' l) := by
    by_cases e : l = j
    exacts [e ▸ own ▸ (calm j m).obeys, (yes l (mem_erase.2 ⟨e, u⟩)).obeys (calm l u) fun u v => ⟨u, v, by rw [if_neg e]⟩]
  have hx p (u : p ∈ [c']) : Obeys t σ A j p := List.mem_singleton.1 u ▸ copy.obeys calm' fun u v => ⟨u, v, by rw [if_pos rfl]⟩
  refine ⟨e, unsigned procs hb hx good fun view => ?_,
    fun capped => ⟨⟨budget procs hb hx (mem_sdiff.2 ⟨n, (good i n).2⟩) (.inr apart), capped⟩, rid, fun l u => ?_⟩⟩
  · by_cases same : view = F.hash (.request (F.hash (.bodies rid x)) I (digestOf g D.table.pk msg))
    · refine ⟨j, m, fun _ _ ⟨_, _, z⟩ => separates rid x I _ (Eq.trans ?_ same)⟩
      rw [if_pos rfl] at z
      exact (Output.openers.inj z).1.symm
    · refine ⟨i, n, fun _ _ ⟨_, _, z⟩ => same ?_⟩
      rw [if_neg apart] at z
      exact (Output.openers.inj z).1
  · by_cases e : l = j
    · exact e ▸ (copy.opened calm' (procs ▸ by simp)).imp fun _ v => ⟨v.1, v.2.1, _, v.2.2⟩
    · exact ((yes l (mem_erase.2 ⟨e, u⟩)).opened (calm l u) (first_mem procs u)).imp fun _ v => ⟨v.1, v.2.1, _, v.2.2⟩
theorem won : Wins := fun E F T N C P k A => by
  rw [forgeAnd, forge, ← same, chance_eq, chance_eq]
  refine random_mono fun g => fixed_mono (sure_all _ fun d => fixed_mono (sure_all _ fun r => fixed_mono (sure_all _ fun ok => ?_)))
  by_cases h : ok ∧ ¬ r.2.Signed F C k r.1.1 ∧ r.2.Within C
  · exact (PMF.coe_le_one ..).trans_eq (Live.fixed_one (p := pure _) h).symm
  · exact (Live.fixed_zero (p := pure _) fun u => h ⟨u.1, u.2.1, u.2.2.1⟩).trans_le zero_le
theorem met : Met := by
  refine ⟨{ Live.inClear with passes := fun _ => True }, ⟨fun | .bodies _ x => fun _ => .ofNat 256 ((x 0).1 0).val | .request v .. => v | _ => 0,
    (Live.silentPrimitives Live.inClear).prf⟩, fun _ _ => trivial, fun rid x I μ e => ?_⟩
  have z : ((x 0).1 0 + 1).val % 256 = ((x 0).1 0).val % 256 := congrArg Fin.val (congrFun e 0)
  have one : (1 : ZMod (2 ^ 14)).val = 1 := rfl
  rw [ZMod.val_add, one] at z
  omega
theorem claims : Claims := ⟨plains, splits, aparts, won, met⟩
end Graupel.Resets.Counts
