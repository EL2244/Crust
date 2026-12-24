import Refine.Graupel.Proof.DeliverPlain
/-! # The online rounds of the two coordinators -/
noncomputable section
namespace Refine.Graupel.Deliver
open Classical Finset Function Common Common.Threshold Rust _root_.Graupel _root_.Graupel.Control _root_.Graupel.Live
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {O : Table'} {t : Task} {msg : Bytes} {C : Finset Party}
  {I : Finset Attempt} (D : Dealt)

variable (F T N t) in
/-- The model's coordinator from W2 on. -/
def liveClose (pk : PK) (rid : Digest) (c : ByAttempt (Rounded × Fin 8192 × Pick)) (o : Attempt → ByParty Opener) :
    Player F T N Ends := Control.round F T N 1 (.inr (.openers o)) t.signers.toList >>= fun r =>
  lastRound' F T N t pk ⟨rid, c, fun a => (c a).map fun _ =>
    Fin.ofNat P4 (((∑ j, (sharesIn (r j) a).getD 0 : ValueShare).val + 2 ^ 7) / 2 ^ 8)⟩
variable (F t msg I) in
/-- The picks of the model's coordinator. -/
def picking (pk : PK) (rid : Digest) (x : Bodies) (o : Attempt → ByParty Opener) (μ : Bytes) :
    Code E (ByAttempt (Rounded × Fin 8192 × Pick)) := each 56 fun a => if a ∈ I then
  openAll t.signers (fun j o => oracle (.wCommit rid a j o)) (x a).2 (o a) >>= fun
    | none => pure none
    | some streams => let w := (x a).1 - ∑ j ∈ t.signers, (streams j).getD 0
      Option.map (w, ·) <$> pickOffset pk.A μ w
  else pure none
variable (F T N t msg I) in
/-- The model's coordinator from B5 on. -/
def liveOpen (pk : PK) (rid : Digest) (x : Bodies) : Player F T N Ends :=
  Control.round F T N 0 (.inr (.bodies x)) t.signers.toList >>= fun _ =>
  Control.round F T N 1 (.inl (.sign (request T N pk t rid I msg))) t.signers.toList >>= fun r =>
  asks F T N ((each 56 fun a => each 128 fun j => unmask r j a).via (primitives F fun _ => 0)) >>= fun o =>
  asks F T N ((digest shake pk msg).via (primitives F fun _ => 0)) >>= fun μ =>
  asks F T N ((picking (E := E) t I pk rid x o μ).via (primitives F fun _ => 0)) >>= fun c => liveClose F T N t pk rid c o

variable {w : Conf F T N} {rid view : Digest} {x : Bodies} {k : Party → ByAttempt (Kept E)} {o : Attempt → ByParty Opener}
attribute [local irreducible] Refine.Graupel.chosen picked openedW pickOffset offsetOf in
theorem sure_picking (F : Primitives E) (pk : PK) {keys}
    (fit : ∀ a ∈ I, ∀ j ∈ t.signers, (x a).2 j = some (O (.wCommit rid a j ((o a j).getD 0))).1) :
    Sure (Control.answers F O keys) (picking t I pk rid x o (digestOf O pk msg)) (· = fun a =>
      (livePicks O t msg pk I rid x o a).map fun p => (p.1, picked O pk.A (digestOf O pk msg) p.1 p.2)) := by
  unfold picking
  refine sure_each_eq fun a => ?_
  unfold livePicks
  split_ifs with u
  · with_reducible refine Sure.next (sure_openAll (fun _ _ => sure_oracle _) (fit a u)) ?_
    have e' : (x a).1 - ∑ j ∈ t.signers, (streamsOf t.signers (fun j o => O (.wCommit rid a j o)) (o a) j).getD 0 =
        openedW O t rid x o a := by
      unfold openedW
      exact congrArg _ (sum_congr rfl fun i n => by rw [streamsOf, if_pos n]; rfl)
    dsimp only
    rw [e', Option.map_map]
    have := Sure.image (f := Option.map (openedW O t rid x o a, ·))
      (sure_offset (F := F) (g := O) (keys := keys) pk.A (digestOf O pk msg) (openedW O t rid x o a))
    rw [offsetOf_eq F, Option.map_map] at this
    exact this
  · rfl
attribute [local irreducible] pickOffset in
theorem sure_picking_none (F : Primitives E) (pk : PK) {keys μ j₀} (m₀ : j₀ ∈ t.signers) (hx : ∀ a, (x a).2 j₀ = none) :
    Sure (Control.answers F O keys) (picking t I pk rid x o μ) (· = fun _ => none) := by
  unfold picking
  refine sure_each_eq fun a => ?_
  split_ifs
  swap; · rfl
  with_reducible refine Sure.next (v := none) ?_ ?_
  swap; · rfl
  unfold openAll
  refine sure_map.2 ((sure_each (P := fun j y => j ∈ t.signers → Option.isSome y) fun j => ?_).mono fun y hy => if_neg fun e => ?_)
  · split
    · exact sure_map.2 (sure_all _ fun _ _ => rfl)
    · exact fun m => absurd m ‹_›
  · have := congrArg Option.isSome (e j₀ m₀)
    rw [hx a, Option.isSome_map, hy j₀ m₀] at this
    exact nomatch this
attribute [local irreducible] Refine.Graupel.chosen picked openedW in
theorem close_le {cmd V} (hV : Encodes O D.table.pk msg V) (bad : ∀ j ∈ t.signers, j ∉ C) (sh : Shape D.table C 768 cmd w.log)
    (secrets : ∀ j ∈ t.signers, (w.state j).secrets = (D.state E T N j).secrets)
    (alive : ∀ j ∈ t.signers, State.Alive (w.state j) rid)
    (run : ∀ j ∈ t.signers, (w.state j).run 1 = .opened t rid view (digestOf O D.table.pk msg) x (k j))
    (has : ∀ j ∈ t.signers, ∀ a, (k j a).isSome ↔ a ∈ I) (ho : ∀ a, ∀ j ∈ t.signers, o a j = (k j a).map (·.opener))
    (ho' : ∀ a, ∀ j ∉ t.signers, o a j = none)
    (fit : ∀ a ∈ I, ∀ j ∈ t.signers, (x a).2 j = some (O (.wCommit rid a j ((o a j).getD 0))).1) :
    chance F T N O (strong F T N O msg D.table.pk) (liveClose F T N t D.table.pk rid (fun a => (livePicks O t msg D.table.pk I rid x o a).map
      fun p => (p.1, picked O D.table.pk.A (digestOf O D.table.pk msg) p.1 p.2)) o) w ≤
    chance F T N O (listWin F T N O msg D.table.pk) (closing F T N O t msg V D.table.pk I rid x o) w := by
  unfold liveClose closing
  dsimp only
  generalize el : livePicks O t msg D.table.pk I rid x o = live
  have some_live j (m : j ∈ t.signers) a : ((k j a).bind fun v => (Control.chosen O (State.secrets (w.state j)).table.A
      (digestOf O D.table.pk msg) t.signers rid x o a).map (v, ·)).isSome ↔ (live a).isSome := by
    by_cases n : a ∈ I
    · obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 ((has j m a).2 n)
      have e' : (x a).1 - ∑ j ∈ t.signers, (streamsOf t.signers (fun j o => O (.wCommit rid a j o)) (o a) j).getD 0 =
          openedW O t rid x o a := by
        unfold openedW
        exact congrArg _ (sum_congr rfl fun i n => by rw [streamsOf, if_pos n]; rfl)
      rw [e, Option.bind_some, Option.isSome_map, secrets j m, Control.chosen, e', pickOf_eq, offsetOf_eq F, ← el, livePicks,
        if_pos n]
      simp only [Option.isSome_map]
      rfl
    · rw [Option.not_isSome_iff_eq_none.1 (mt (has j m a).1 n), ← el, livePicks, if_neg n]; rfl
  refine chance_heard (round_message sh (by omega) bad fun j m => ⟨_, rfl, step_values (run j m) (alive j m)
    (fun a => ⟨fun i => ?_, fun v e => ?_⟩) fun a u => fit a ((has j m a).1 u)⟩) ?_
  · by_cases n : i ∈ t.signers
    · simp [ho a i n, has i n, has j m, n]
    · simp [ho' a i n, n]
  · rw [secrets j m]; exact (ho a j m).trans (by rw [e]; rfl)
  rintro ⟨r, w'⟩ ⟨sh', yes, no, -⟩
  have one j (m : j ∈ t.signers) : ∃ v : ByAttempt ValueShare, r j = some (.valueShares v) ∧
      On (fun a => (live a).isSome) v ∧ State.Alive (w'.state j) rid ∧
      ∃ view' l, (w'.state j).run 1 = .told t rid view' l ∧ ∀ a, (l a).isSome ↔ (live a).isSome := by
    obtain ⟨_, e', e, -⟩ := yes j m
    have e2 : w'.state j = _ := congrArg (·.2) e
    refine ⟨_, e'.trans (congrArg (some ·.1) e), fun a => ?_, ?_, F.hash (.openers view o), _, ?_, some_live j m⟩
    · dsimp only; rw [Option.isSome_map]; exact some_live j m a
    · rw [e2]; exact alive j m
    · rw [e2]; rfl
  choose! v hv shaped alive' told using one
  refine .inr ⟨⟨fun j => if j ∈ t.signers then v j else fun a => (live a).map fun _ => 0,
    listed_of (fun j m => by dsimp only; rw [if_pos m]; exact hv j m) no, fun j => ?_⟩, ?_⟩
  · dsimp only; split
    exacts [shaped j ‹_›, fun a => by simp only [Option.isSome_map]]
  rintro v ⟨rfl, -⟩
  have sums (a : Attempt) : ∑ j, (sharesIn (listed t (fun j => Output.valueShares (v j)) j) a).getD 0 =
      ∑ j ∈ t.signers, (v j a).getD 0 := Match.sum_listed _ (fun r => (sharesIn r a).getD 0) rfl
  dsimp only
  simp only [sums, Option.map_map]
  rw [lastRound', lastRound, _root_.map_bind]
  refine chance_heard (x := .inr (.values fun a => (live a).map fun _ => returned t v a)) (round_message sh' (by omega) bad
    fun j m => ⟨_, rfl, step_told (told j m).choose_spec.choose_spec.1 (alive' j m) fun a => ?_⟩) ?_
  · rw [Option.isSome_map]; exact ((told j m).choose_spec.choose_spec.2 a).symm
  rintro ⟨r, w''⟩ ⟨-, yes, no, -⟩
  have two j (m : j ∈ t.signers) : ∃ z, r j = some (.responseShares z) ∧ On (fun a => (live a).isSome) z := by
    obtain ⟨_, e', ⟨z, rfl, hon⟩, -⟩ := yes j m
    exact ⟨z, e', fun a => (hon a).trans (by simp only [Option.isSome_map])⟩
  choose! z hz shaped using two
  refine .inr ⟨⟨fun j => if j ∈ t.signers then z j else fun a => (live a).map fun _ => 0,
    listed_of (fun j m => by dsimp only; rw [if_pos m]; exact hz j m) no, fun j => ?_⟩, ?_⟩
  · dsimp only; split
    exacts [shaped j ‹_›, fun a => by simp only [Option.isSome_map]]
  rintro z ⟨rfl, -⟩
  dsimp only
  rw [map_eq_pure_bind]
  refine (chance_asks (v := candidates O t msg D.table.pk rid live z) ((sure_candidates F D.table.pk
    ⟨rid, _, fun _ => none⟩ z).mono fun _ e => e.trans (funext fun a => ?_))).trans (chance_list hV ..)
  unfold candidates
  dsimp only
  cases live a <;> rfl

variable {k : Party → ByAttempt (Kept E × Digest × Rounded)}
attribute [local irreducible] Refine.Graupel.chosen picked openedW in
theorem open_le {V} (hV : Encodes O D.table.pk msg V) (bad : ∀ j ∈ t.signers, j ∉ C) (any : I.Nonempty) (has : ∀ a ∈ I, t.Has a)
    (sh : Shape D.table C 512 (Began t) w.log)
    (secrets : ∀ j ∈ t.signers, (w.state j).secrets = (D.state E T N j).secrets)
    (run : ∀ j ∈ t.signers, (w.state j).run 0 = .bound rid ∧ (w.state j).run 1 = .idle)
    (batch : ∀ j ∈ t.signers, (w.state j).batch rid = some (.committed t fun a => (k j a).map fun v => (v.1, v.2.1)))
    (hk : ∀ j ∈ t.signers, ∀ a, ((k j a).isSome ↔ t.Has a) ∧ ∀ v ∈ k j a, v.2.1 = (O (.wCommit rid a j v.1.opener)).1)
    (hx : ∀ a, ∀ j ∈ t.signers, (x a).2 j = (k j a).map (·.2.1)) (hx' : ∀ a, ∀ j ∉ t.signers, (x a).2 j = none)
    (zero : ∀ a, ¬ t.Has a → (x a).1 = 0) :
    chance F T N O (strong F T N O msg D.table.pk) (liveOpen F T N t msg I D.table.pk rid x) w ≤
    chance F T N O (listWin F T N O msg D.table.pk) (opening F T N O t msg V D.table.pk I rid x) w := by
  unfold liveOpen Deliver.opening
  dsimp only
  refine chance_heard (round_message (Q := fun j y => y = (.done, (State.put (w.state j) 0 .idle).store rid
      (.ready t (F.hash (.bodies rid x)) x fun a => (k j a).map (·.1)))) sh (by omega) bad
    fun j m => ⟨_, rfl, (step_bodies (t := t) (kept := fun a => (k j a).map fun v => (v.1, v.2.1)) (run j m).1
      (batch j m) fun a => ⟨fun i => ?_, ?_⟩).mono (by simp [Function.comp_def])⟩) ?_
  · by_cases n : i ∈ t.signers
    · simp [hx a i n, (hk i n a).1, n]
    · simp [hx' a i n, n]
  · rw [secrets j m]
    cases e : k j a with
    | some v => exact (hx a j m).trans (by rw [e]; rfl)
    | none => exact zero a fun h => by simpa [e] using (hk j m a).1.2 h
  rintro ⟨r, w'⟩ ⟨sh', yes, no, -⟩
  have hw j (m : j ∈ t.signers) : w'.state j = (State.put (w.state j) 0 .idle).store rid
      (.ready t (F.hash (.bodies rid x)) x fun a => (k j a).map (·.1)) := (yes j m).elim fun _ u => congrArg (·.2) u.2.1
  refine .inr ⟨⟨(), listed_of (fun j m => (yes j m).elim fun _ u => u.1.trans (congrArg (some ·.1) u.2.1)) no⟩, fun _ _ => ?_⟩
  have same j (m : j ∈ t.signers) : (w'.state j).secrets = (D.state E T N j).secrets := by rw [hw j m]; exact secrets j m
  generalize ev : F.hash (.request (F.hash (.bodies rid x)) I (digestOf O D.table.pk msg)) = view
  refine chance_heard (round_all (cmd' := Asked T N D.table.pk t rid I msg t.signers) sh' (by omega) bad
    (fun _ _ _ u => by cases u.1) (fun _ _ _ => .inl) (fun _ m _ e => .inr ⟨m, (Sum.inl.inj e).symm⟩)
    fun j m => ⟨.sign t.signers rid I msg, by rw [same j m]; exact if_pos rfl, step_sign (μ := digestOf O D.table.pk msg)
      (view' := view) (kept := fun a => (k j a).map (·.1)) (by rw [hw j m]; exact (run j m).2)
      (by rw [hw j m]; exact update_self ..) ⟨any, fun a u => by simpa using (hk j m a).1.2 (has a u)⟩
      (by rw [same j m]; rfl) ev.symm⟩) ?_
  rintro ⟨r, v⟩ ⟨sh, yes, no, -⟩
  obtain ⟨k', ek⟩ : ∃ k' : Party → ByAttempt (Kept E), k' = fun j a => if a ∈ I then (k j a).map (·.1) else none := ⟨_, rfl⟩
  have h j (m : j ∈ t.signers) : Opened F T N O D t I msg rid view x j (k' j) (r j) v := by
    obtain ⟨_, e, q, ev⟩ := yes j m
    obtain ⟨rfl, q'⟩ := Prod.mk.inj q
    dsimp only at q' e ev ⊢
    rw [ek]
    refine ⟨by rw [q']; exact same j m, by rw [q']; exact ⟨_, _, _, _, update_self ..⟩, by rw [q']; rfl,
      fun a => ?_, fun a y u => ?_, by rw [same j m] at e; exact e, j, rfl, 1, ⟨_, _, ev⟩, _, _, _, ev, .head _⟩
    · by_cases u : a ∈ I
      · simp only [if_pos u, Option.isSome_map, (hk j m a).1]; exact iff_of_true (has a u) u
      · simp [u]
    · dsimp only at u
      split at u
      · obtain ⟨z, mz, rfl⟩ := Option.map_eq_some_iff.1 u
        rw [hx a j m, mz]; exact congrArg some ((hk j m a).2 z mz)
      · exact nomatch u
  have opens {y : Party → ByAttempt Opener × ByParty Key} (e : r = listed t fun j => .openers view (y j).1 (y j).2) (a j) :
      unmasked O t view y a j = if j ∈ t.signers then (k' j a).map (·.opener) else none := by
    rw [← Match.value_unmask (F := F) (fun _ => 0), ← e, ← answers_eq]
    exact (plain_unmask ..).eq (sure_unmask D no h j a)
  have fits {y : Party → ByAttempt Opener × ByParty Key} (e : r = listed t fun j => .openers view (y j).1 (y j).2) (a j) :
      ∀ u ∈ unmasked O t view y a j, (x a).2 j = some (O (.wCommit rid a j u)).1 := fun u hu => by
    rw [opens e] at hu
    split at hu
    · obtain ⟨z, mz, rfl⟩ := Option.map_eq_some_iff.1 hu
      exact (h j ‹_›).fit a z mz
    · exact nomatch hu
  let y₀ (j : Party) : ByAttempt Opener × ByParty Key := let keys := (D.state E T N j).secrets.keys
    (if j ∈ t.signers then fun a => ((k' j a).map (·.opener)).map (_root_.Graupel.xor · (maskOf F O keys j t.signers view a))
      else fun a => if a ∈ I then some 0 else none, gates F keys j t.signers view id)
  have e₀ : r = listed t fun j => .openers view (y₀ j).1 (y₀ j).2 :=
    listed_of (fun j m => by simp only [y₀, if_pos m]; exact (h j m).reply) no
  refine .inr ⟨⟨y₀, e₀, fun j => ⟨fun a => ?_, fun i => ?_⟩, fits e₀⟩, ?_⟩
  · simp only [y₀]
    split
    · simp only [Option.isSome_map]; exact (h j ‹_›).has a
    · by_cases n : a ∈ I <;> simp [n]
  · simp only [y₀, gates, Option.isSome_map]
    split <;> simp_all
  rintro y ⟨e, -, -⟩
  dsimp only at e ⊢
  have ho a j (m : j ∈ t.signers) : unmasked O t view y a j = (k' j a).map (·.opener) := (opens e a j).trans (if_pos m)
  have fit a (u : a ∈ I) j (m : j ∈ t.signers) :
      (x a).2 j = some (O (.wCommit rid a j ((unmasked O t view y a j).getD 0))).1 := by
    obtain ⟨z, mz⟩ := Option.isSome_iff_exists.1 (((h j m).has a).2 u)
    rw [ho a j m, mz]; exact (h j m).fit a z mz
  refine (chance_asks (v := unmasked O t view y) (sure_code (sure_each_eq fun a => sure_each_eq fun j =>
    opens e a j ▸ sure_unmask D no h j a))).trans ?_
  refine (chance_asks (sure_code (sure_digest ..))).trans ?_
  exact (chance_asks (sure_code (sure_picking F _ fit))).trans (close_le D hV bad sh (fun j m => (h j m).secrets)
    (fun j m => (h j m).alive) (fun j m => (h j m).run) (fun j m => (h j m).has) ho
    (fun a j m => (opens e a j).trans (if_neg m)) fit)

theorem plays_all {α : Type} (p : Player F T N α) (w) : Plays O p w fun _ => True := sure_all _ fun _ => trivial
theorem plays_skip {α β : Type} {p : Player F T N α} {f : α → Player F T N β} {P} (h : ∀ a w, Plays O (f a) w P) :
    Plays O (p >>= f) w P := (plays_all p w).bind fun r _ => h r.1 r.2
theorem close_none (pk : PK) : Plays O (liveClose F T N t pk rid (fun _ => none) o) w
    fun r => Sure O (strong F T N O msg pk r.1 r.2) Not := by
  unfold liveClose lastRound'
  with_reducible refine plays_skip fun _ _ => ?_
  rw [map_eq_pure_bind]
  with_reducible refine plays_skip fun _ w => ?_
  exact fun ⟨_, _, _, h, _⟩ => nomatch h
/-- If the bodies list no commitment for some signer, the model's coordinator picks nothing. -/
theorem open_none {j₀} (m₀ : j₀ ∈ t.signers) (pk : PK) (hx : ∀ a, (x a).2 j₀ = none) :
    chance F T N O (strong F T N O msg pk) (liveOpen F T N t msg I pk rid x) w = 0 := by
  refine chance_none ?_
  unfold liveOpen
  with_reducible refine plays_skip fun _ _ => plays_skip fun _ _ => plays_skip fun o _ => plays_skip fun μ w => ?_
  with_reducible refine Plays.bind (plays_asks (sure_code (sure_picking_none F pk m₀ hx)) w) ?_
  rintro ⟨_, _⟩ ⟨rfl, rfl⟩
  exact close_none pk
end Refine.Graupel.Deliver
