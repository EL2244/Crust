import Graupel.Moves.Witness.Claims
import Graupel.Witness.IdealKeygen.Game
/-! # The controls: a committee outside the key, entered keys, and what a fall shows -/
noncomputable section
namespace Graupel.Reshare.Moves.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure sure_map sure_bind sure_skip sure_pure chance_one)
open Graupel.Adaptive.After.Control (passes Keyed)
open Graupel.Reshare.Control (Acts Rings Matched In requestedAt requestAt sure_rings acts_greet capsulesIn marked_pos seat_old seat_new
  old_iff new_iff party_old new_high coinAt)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {S : Source} {α β : Type} {g : (z : Query kem.CT) → z.Ans} {w : Conf F}
attribute [local irreducible] rings Tamper.Short Verdict chance varied ends passes

/-- The state after the run from outside, where cmd gives the earlier commands. -/
def Signed (y : Given L kem) (cmd : Orders L kem) (o r : L.Place) (P : Finset Party) (t : Task) (I : Finset Attempt) (msg : Bytes)
    (w w' : Conf F) : Prop := Sound w'.log (coresOf w') ∧ ∃ D w₀ rid, (∀ s, s ∈ D → s.1 = o) ∧ w.log.events ⊆ Log.events w₀ ∧ Requested y D
      (fun i n c => cmd i n c ∨ c = asked y.1.pk ⟨o, 0, P, r⟩) r t.signers (requestAt y.1.pk r t rid I msg) w₀ w'.log
theorem plays_outside {y : Given L kem} {n cmd o r P} {t : Task} {I msg} (st : Stand y ∅ ∅ n cmd w fun _ => none) (small : n ≤ 2 ^ 19)
    (sound : Sound w.log (coresOf w)) (placed : ∀ s, Placed y s (w.state s).1) (empty : ∀ s : Seat L, 0 < s.1 → (w.state s).1.1.held = none)
    (late : ∀ i n x, cmd i n x → (3 ≤ n ∧ ∀ q, x ≠ .sign q) ∧ n ≠ runTo r) (short : ∃ x, Opening y.1 x) (key : ∃ s, Graupel.Control.Opens y.1.pk s)
    (sized : Sized L) (later : 0 < o) (ok : (Request.mk o 0 P r).Admits) (most : #P ≤ 121) (pass : ∀ table streams, E.passes (E.eval table streams))
    (many : L.t r ≤ #t.signers) (inside : ∀ i ∈ t.signers, i.val < L.n r) (any : I.Nonempty) (has : ∀ a ∈ I, t.Has a) :
    Plays g (outside F y o r P t I msg) w fun u => u.1.1 = msg ∧ Verdict g y.1.pk u.1 id ∧ Signed y cmd o r P t I msg w u.2 := by
  let C : Finset (Seat L) := {s | s.1 = o ∧ s.2 ∉ P}
  refine Plays.bind (Sure.and (plays_takes _ st) (plays_sound sound)) ?_
  rintro ⟨z, w₁⟩ ⟨⟨st, same, grow⟩, sound⟩
  generalize hD : ∅ ∪ (P.toList.map (o, ·)).toFinset = D at st
  have mem {s : Seat L} : s ∈ D ↔ s.1 = o ∧ s.2 ∈ P := by
    rw [← hD]; simp [Prod.ext_iff, eq_comm, and_comm]
  let z' (s) := (z s).map (dressed y.1 s)
  have st' : Stand y ∅ D n cmd w₁ z' :=
    ⟨st.1, st.2, st.3, st.4, st.5, fun s v => (congrArg (· = true) Option.isSome_map).to_iff.trans (st.side s v)⟩
  have first (s) : now z w₁ s = (w.state s).1 := same s
  have now' (s) : now z' w₁ s = if s ∈ D then dressed y.1 s (now z w₁ s) else now z w₁ s := by
    have := st.side s (notMem_empty s)
    unfold now z'
    cases e : z s <;> simp [e] at this <;> simp [this]
  have held : Holder y C (epsilon (Opening y.1)) o 0 (now z' w₁) := by
    have dress (i : Party) (v : (o, i) ∉ C) := (now' (o, i)).trans (if_pos (mem.2 ⟨rfl, by simpa [C] using v⟩))
    refine ⟨fun s _ => ?_, ⟨_, low_const (sized o).1 _, rfl, fun i _ v => by rw [dress i v]; rfl⟩,
      fun i j _ _ v v' _ => by rw [dress i v, dress j v']; rfl, fun s _ lt => ?_⟩
    · rw [now', first]; split_ifs <;> exact placed s
    · rw [now', if_neg fun v => lt.ne' (mem.1 v).1, first]; exact empty s (later.trans lt)
  have ready u := (held.ready (F := under F g) (u := u) (run := runTo r) sized (epsilon_spec short) ok most
    (fun j v x => (mem_filter.1 x).2.2 v) fun i x => ok.2.2.ne' (mem_filter.1 x).2.1).1
  refine Plays.bind (Sure.and (plays_moving (l := ⟨P, r, fun _ => ∅⟩) st' (by omega) (ready 0) (fun _ _ => notMem_empty _)
    fun _ _ v => (late _ _ _ v).2 rfl) (plays_sound sound)) ?_
  rintro ⟨⟨_, z₂⟩, w₂⟩ ⟨⟨st, grow', u, -, e⟩, sound⟩
  have good (j) (v : j ∈ t.signers) : j.val < L.n r ∧ (r, j) ∉ (∅ : Finset (Seat L)) ∧ (r, j) ∉ C ∧ (r, j) ∉ D ∪ univ.sup fun _ : Fin 7 => ∅ :=
    ⟨inside j v, notMem_empty _, fun x => ok.2.2.ne' (mem_filter.1 x).2.1, by simpa using fun x => ok.2.2.ne' (mem.1 x).1⟩
  refine Plays.bind (Sure.and (plays_request (msg := msg) st sound (by omega)
    (by rintro _ _ _ (x | ⟨-, rfl, rfl⟩); exacts [(late _ _ _ x).1, ⟨Nat.le_add_left .., nofun⟩])
    (e.holder (ready u) held.placed fun i v lt => held.later i v (ok.2.2.trans lt)) (sized r).1 many good any has pass Subset.rfl)
    (plays_sound sound)) fun x ⟨q, sound⟩ => Sure.mono (plays_forger rfl key) fun _ ⟨a, e, v⟩ => ⟨a, v, e ▸ ⟨sound, _, _, _,
      fun s m => (mem.1 (by simpa using m)).1, (grow.trans grow').1, q.pub, q.corrupt, q.grows, fun _ _ _ _ _ s =>
        (q.moves _ _ _ _ _ s).imp fun _ => .imp fun _ => .imp_right (·.2.2), q.signs, q.opened⟩⟩
theorem outer : Outer := fun E L kem F _ c d o r P t I msg sized opened miss later ok most pass many inside any has => by
  have run {g k κ a w} (m : Matched k) (key : Keyed κ) (short : Short (d.moved κ)) (at' : Changed ∅ d k κ a w) :
      Plays g (outside F ((d.moved κ).table, k.1) o r P t I msg) w fun u => u.1.1 = msg ∧ Verdict g κ.table.pk u.1 id ∧ Fit u.2.log ∧
        Fresh u.2.log msg ∧ ∃ view, (model F).Trivial u.2.log (u.2.log.Released view) true (holding u.2.log r) msg 4 := by
    refine Sure.mono (plays_outside at'.stand (by omega) at'.sound (fun s => at'.state ▸ ⟨rfl, rfl, m.1 s⟩)
      (fun s lt => at'.state ▸ congrArg (Option.map _) (if_neg lt.ne')) nofun ⟨_, opening_key E short⟩ ⟨_, key.opens⟩ sized later ok most pass
      many inside any has) fun x ⟨a, v, sound, D, _, _, mem, _, q⟩ => ⟨a, v, ?_⟩
    have only {c} (u : Covered x.2.log c) : c = 0 := by
      have stay {h} (l : (model F).Reach x.2.log false (holding x.2.log 0) h) : h = holding x.2.log 0 := by
        induction l with
        | first => rfl
        | next _ s ih =>
          obtain ⟨_, _, -, _, -, _, s⟩ := s
          obtain ⟨_, _, v | v⟩ := q.moves _ _ _ _ _ s
          exacts [v.elim, (later.ne (committee_inj (congrArg (·.com) (ih.symm.trans (Command.reshare.inj v).1)))).elim]
      exact committee_inj (congrArg (·.com) (stay (sound.log.covered u)))
    have fit := fit_of (V := (· = 0)) q.corrupt (fun _ => only) fun c e => (card_eq_zero.2 (filter_eq_empty_iff.2 fun j _ v =>
      later.ne (e.symm.trans (mem _ v)))).trans_lt (sized c).1
    obtain ⟨view, all⟩ := q.opened
    exact ⟨fit, fresh_of fit fun c u i _ _ e s => ((later.trans ok.2.2).ne ((only u).symm.trans (e.symm.trans (q.signs _ _ _ s).2.1))).elim,
      view, q.trivial many inside all⟩
  refine ⟨Eq.trans (varied_sure ∅ c d (fun _ => sure_rings opened) _ miss False _ _ fun _ _ _ _ _ m key short at' => ?_) (if_neg id),
    always_won (fun _ => sure_rings opened) miss fun _ _ _ _ _ m key short at' => ?_⟩ <;> refine Sure.mono (run m key short at') ?_
  · rintro ⟨⟨_, _⟩, _⟩ ⟨rfl, -, -, -, view, u⟩
    exact verdict_all fun _ => iff_false_intro fun v => v.2.2 view u
  · rintro ⟨⟨_, _⟩, _⟩ ⟨rfl, a, b, u, -⟩
    exact ⟨b, u, a⟩

/-! ## Entered keys -/
/-- Old signer j holds a share under the name, it has taken n steps at most, and it has begun no run from this number on. -/
def Able (w : Conf F) (j : Party) (pk : PK) (name : Digest) (run n : ℕ) : Prop := ¬ w.log.Corrupt (0, j) ∧ count w.log ≤ n ∧
  (∀ n c, run ≤ n → ¬ w.log.Started (0, j) n c) ∧ let c : Core E L := (w.state (0, j)).1.1
    c.table.pk = pk ∧ c.seat = (0, j) ∧ c.held.map (·.secrets.handle) = some name ∧ c.runs 2 = .idle
theorem plays_order {j pk name run n P r} (h : Able w j pk name run n) (few : run ≤ 1 ∧ n ≤ 2) (ok : (Request.mk 0 name P r).Admits) (m : j ∈ P) :
    Plays g (say F (0, j) run (order pk ⟨0, name, P, r⟩)) w fun u => (∀ i : Party, i.val < L.n r →
      ∃ x, capsulesIn u.1 (newNo i) = some (kem.encaps (w.shared.1 (r, i)) x).1) ∧ Able u.2 j pk name (run + 1) (n + 1) ∧
      (u.2.shared.1 = w.shared.1 ∧ ∀ c, c ∈ u.2.shared.2 ↔ c ∈ w.shared.2 ∨ c = 0 ∨ c = r) ∧ u.2.log.pub = w.log.pub ∧
      ∀ s, u.2.log.Corrupt s ↔ w.log.Corrupt s := by
  obtain ⟨good, short, free, table, seat, held, idle⟩ := h
  let q : Request L := ⟨0, name, P, r⟩
  refine sure_bind.2 ((answer_step (Q := fun y => (∀ i : Party, i.val < L.n r → ∃ x, capsulesIn (some y.1) (newNo i) =
    some (kem.encaps (w.shared.1 (r, i)) x).1) ∧ y.2.1.table.pk = pk ∧ y.2.1.seat = (0, j) ∧ y.2.1.held.map (·.secrets.handle) = some name ∧
      y.2.1.runs 2 = .idle) ⟨good, allows_few (by omega) .., fun _ c => free _ c le_rfl⟩ ?_).mono ?_)
  · have table : (knowing F w.shared.1 (w.state (0, j)).1.1).table.pk = pk := table
    have role : (knowing F w.shared.1 (w.state (0, j)).1.1).role q = some (oldNo j) := by
      rw [Core.role, show (knowing F w.shared.1 (w.state (0, j)).1.1).seat = (0, j) from seat]; exact if_pos ⟨rfl, m, held⟩
    unfold Does
    simp only [Core.step, action_order ⟨0, name, P, r⟩ table]
    rw [if_pos ok, role]
    refine Acts.next (acts_greet q _) fun y ⟨u, e, _⟩ => ?_
    rw [e]
    refine ⟨fun i v => ?_, table, seat, held, (update_of_ne (by omega) ..).trans idle⟩
    have keyed : q.Keyed (oldNo j) (newNo i) := ⟨fun e => (new_high i).not_gt (e ▸ j.2), .inl (new_iff.2 v)⟩
    rw [← seat_new (q := q) i]
    exact ⟨_, if_pos keyed⟩
  rintro _ ⟨o, m, ⟨a, b⟩, rfl⟩
  have z (p : L.Place) : Fin.ofNat (L.last + 1) (committee (EK := kem.EK) p).label = p := Fin.ofNat_val_eq_self p
  exact ⟨a, ⟨corrupt_add.not.2 good, (List.countP_cons_of_pos rfl).trans_le (Nat.succ_le_succ short), fun n c le s => (started_add s).elim
    (free n c (by omega)) fun e => by omega, stepped_same ▸ b⟩, ⟨rfl, fun c => mem_union.trans (or_congr_right (mem_insert.trans
      (or_congr (congrArg (c = ·) (z 0)).to_iff (mem_singleton.trans (congrArg (c = ·) (z r)).to_iff))))⟩, rfl, fun _ => corrupt_add⟩
theorem enters : Enters := fun _ L kem F _ c d P r' r a b s k' j m ok' ok ne => ends_sure ∅ c d _ (M := fun _ => True)
  (fun _ => Graupel.Control.sure_all _ fun _ => trivial) _ fun g k κ x w _ _ _ at' => by
    let name := F.hash (AfterKeygen.title d.handle (d.moved κ).table)
    let pk := (d.moved κ).table.pk
    have able : Able w j pk name 0 0 := ⟨(at'.stand.corrupt _).not.2 (notMem_empty _), at'.stand.short, fun _ _ _ => at'.stand.started _ _ _,
      by rw [at'.state]; exact ⟨rfl, rfl, rfl, rfl⟩⟩
    have shared : w.shared = (k.1, ∅) := Prod.ext at'.stand.keys at'.open'
    let I (n : ℕ) (u : Conf F) := Able u j pk name 1 n ∧ u.shared.1 = k.1 ∧ (s.1 ∈ u.shared.2 ↔ b ∧ (s.1 = 0 ∨ s.1 = r')) ∧ u.log.pub.2 = k.1 ∧
      (u.log.Corrupt s ↔ a)
    unfold entering
    refine Plays.bind (P := fun u => Able u.2 j pk name 0 0 ∧ u.2.shared = (k.1, ∅) ∧ u.2.log.pub.2 = k.1 ∧ (u.2.log.Corrupt s ↔ a)) ?_
      fun u ⟨h₁, h₂, h₃, h₄⟩ => Plays.bind (P := fun u => I 1 u.2) ?_ fun u h => Plays.bind (P := fun u => I 2 u.2) ?_ ?_
    · have good : ¬ w.log.Corrupt s := (at'.stand.corrupt _).not.2 (notMem_empty _)
      cases a
      · exact ⟨able, shared, congrArg (·.2) at'.stand.pub, iff_of_false good nofun⟩
      refine (bind_pure (fall F s)) ▸ plays_fall (fun x => (good x).elim) fun _ => ⟨⟨fun x => (corrupt_fall.1 x).elim (ne ·.symm) able.1, able.2.1,
        fun n c l s => able.2.2.1 n c l (started_fall.1 s), able.2.2.2⟩, shared, congrArg (·.2) at'.stand.pub,
          iff_of_true (corrupt_fall.2 (.inl rfl)) rfl⟩
    · cases b
      · exact ⟨⟨h₁.1, h₁.2.1.trans (by omega), fun n c _ => h₁.2.2.1 n c (Nat.zero_le _), h₁.2.2.2⟩, congrArg (·.1) h₂,
          iff_of_false (h₂ ▸ notMem_empty _) nofun, h₃, h₄⟩
      exact Sure.mono (plays_order h₁ (by omega) ok' m) fun _ ⟨_, p₁, p₂, p₃, p₄⟩ => ⟨p₁, p₂.1.trans (congrArg (·.1) h₂),
        (p₂.2 _).trans ((or_iff_right (h₂ ▸ notMem_empty _)).trans (and_iff_right rfl).symm), (congrArg (·.2) p₃).trans h₃, (p₄ _).trans h₄⟩
    · obtain ⟨⟨good, short, free, core⟩, h₂, h₃, h₄, h₅⟩ := h
      refine sure_bind.2 ((answer_step (Q := fun y => y.2.1 = knowing F u.2.shared.1 (u.2.state (0, j)).1.1)
        ⟨good, allows_few (by omega) .., fun e => by cases e⟩ ?_).mono ?_)
      · have idle : (knowing F u.2.shared.1 (u.2.state (0, j)).1.1).runs 2 = .idle := core.2.2.2
        unfold Does
        simp only [Core.step, action, advance, idle]
        rfl
      rintro _ ⟨o, m, e, rfl⟩
      exact ⟨⟨corrupt_add.not.2 good, (List.countP_cons_of_pos rfl).trans_le (Nat.succ_le_succ short), fun n c le s => (started_add s).elim
        (free n c le) fun e => (nomatch e.2.2), by erw [stepped_same, show m.1 = _ from e]; exact core⟩, h₂, (mem_union.trans (or_iff_left (notMem_empty _))).trans h₃,
          h₄, corrupt_add.trans h₅⟩
    rintro ⟨_, u⟩ ⟨h₁, h₂, h₃, h₄, h₅⟩
    let z := Roll.after u.log.Corrupt u.shared (.inl (s, k'))
    have list : z.1 = if a ∧ ¬ (b ∧ (s.1 = 0 ∨ s.1 = r')) then update k.1 s k' else k.1 := by
      by_cases v : a ∧ ¬ (b ∧ (s.1 = 0 ∨ s.1 = r'))
      · exact (congrArg Prod.fst (if_pos ⟨h₅.2 v.1, h₃.not.2 v.2⟩)).trans ((congrArg (update · s k') h₂).trans (if_pos v).symm)
      · exact (congrArg Prod.fst (if_neg fun e => v ⟨h₅.1 e.1, h₃.not.1 e.2⟩)).trans (h₂.trans (if_neg v).symm)
    have entry {γ : Type} {x} {u : Conf F} {f : Option (Seat L → kem.EK) → Player F γ} {P} (h : Plays g (f (some (Roll.after u.log.Corrupt u.shared x).1))
        { u with shared := Roll.after u.log.Corrupt u.shared x } P) : Plays g (call (Move.ideal (S := scheme F) none x) >>= f) u P := by
      refine sure_bind.2 ?_
      erw [Model.answer.eq_4, if_pos (fun _ => nofun)]
      exact h
    refine entry (entry ?_)
    refine Plays.map (Sure.mono (plays_order (w := { u with shared := (z.1, z.2 ∪ ∅) }) h₁ (by omega) ok m) fun _ ⟨p₁, _, _, p₃, _⟩ _ _ => ?_)
    dsimp only
    rw [p₃, show u.log.pub.2 = k.1 from h₄, ← list]
    exact ⟨rfl, p₁⟩

/-! ## What a fall shows -/
theorem plays_look {s run o tid u} (good : ¬ w.log.Corrupt s) (h : ∃ m ∈ (w.state s).2, m.1.runs run = .greeted o tid u)
    (e : u = prfOf g (coinAt (w.state s).1.2 s.2 o.me) (.draw o.me o.fresh .nonce tid)) :
    Plays g (fall F s >>= fun h => (h, ·) <$> h.elim (pure False) (recomputes F s run)) w fun r =>
      r.1.1 = some (w.state s) ∧ r.1.2 ∧ r.2 = { w with log := w.log.add (.corrupt s) } := by
  have all {w : Conf F} {f : Machine E L kem → Player F Prop} {m} (l : List (Machine E L kem)) (a : ∀ m, Plays g (f m) w (·.2 = w))
      (b : Plays g (f m) w (·.1)) : Plays g (l.mapM f) w fun r => (m ∈ l → True ∈ r.1) ∧ r.2 = w := by
    induction l with
    | nil => exact ⟨nofun, rfl⟩
    | cons x l ih =>
      rw [List.mapM_cons]
      refine Plays.bind (P := fun r => (m = x → r.1) ∧ r.2 = w) ?_ fun r u => Plays.bind (u.2 ▸ ih) fun r' v =>
        ⟨fun i => (List.mem_cons.1 i).elim (fun i => eq_true (u.1 i) ▸ .head _) fun i => .tail _ (v.1 i), v.2.trans u.2⟩
      by_cases i : m = x
      exacts [Sure.mono (Sure.and (i ▸ b) (a x)) fun _ u => ⟨fun _ => u.1, u.2⟩, Sure.mono (a x) fun _ u => ⟨(i · |>.elim), u⟩]
  obtain ⟨m, i, run'⟩ := h
  refine plays_fall (fun c => (good c).elim) fun _ => Plays.map (Plays.map (Sure.mono (all (m := m) _ (fun m => ?_) ?_) fun _ u => ⟨rfl, u.1 i, u.2⟩))
  · split <;> exact rfl
  · rw [run']; exact e.symm
theorem shows : Shows := fun E L _ F _ C c d _ _ sized opened aligned path _ few x e j m i v good good' => by
  subst e
  refine ends_sure C c d _ (fun _ => sure_rings opened) _ fun g k κ _ w mk _ short at' => ?_
  have fell : C ∪ univ.sup x.falls = fallen C [x] := by simp [fallen]
  refine Plays.bind (Plays.bind (plays_leg (A := fallen C [x]) (at'.between sized mk aligned) sized (opening_key E short :) path (by omega) fell.le
    (few 0 (.inl rfl))) (P' := fun r => ∃ n cmd name u, Stand _ C _ n cmd r.2 r.1 ∧ Ended g ⟨_, ⟨0, name, x.signers, x.new⟩, _, u, _⟩ _ r.2 r.1)
      fun r ⟨a, _, u, b⟩ => ⟨_, _, _, u, a.stand, b⟩) ?_
  rintro ⟨z, w'⟩ ⟨_, _, name, u, st, e⟩
  rw [fell] at st e
  dsimp only at st e
  have out {s} (h : s ∉ fallen C [x]) := st.now (fun c => h (mem_union_left _ c)) h
  have a := e.began _ (.inl (old_iff.2 m)); have a' := e.began _ (.inr (new_iff.2 v))
  have b := (e.old _ (old_iff.2 m)).1; have b' := e.new _ (new_iff.2 v)
  simp only [seat_old, seat_new] at a a' b b'
  rw [out good] at b
  rw [out good'] at b'
  obtain ⟨ρ, b, lasts⟩ := b
  refine Plays.bind (plays_look ((st.corrupt _).not.2 good) (a good).2.2 ?_) ?_
  · rw [b, lasts.coin, Scene.nonce, party_old]; rfl
  rintro ⟨⟨_, _⟩, _⟩ ⟨rfl, p, rfl⟩
  refine Plays.bind (plays_look (fun y => (corrupt_fall.1 y).elim (fun y => path.1.2.2.ne' (congrArg (·.1) y)) ((st.corrupt _).not.2 good'))
    (a' good').2.2 ?_) ?_
  · exact congrArg (prfOf g · _) ((if_neg (new_high i).not_gt).trans (b'.2.2.1.symm.trans (if_neg (new_high i).not_gt).symm))
  rintro ⟨⟨_, _⟩, _⟩ ⟨rfl, p', rfl⟩ _ _
  obtain ⟨y, my, e⟩ := (b'.2.2.2.2 good').2
  exact ⟨p, p', _, _, rfl, rfl, (congrArg (fun m : Machine E L _ => m.1.runs _) b).trans (put_run ..), (congrArg (Core.runs · _) b'.1).trans (put_run ..),
    y, my, _, _, _, _, e, (congrArg shareOf b'.1).symm⟩
theorem early' : Early := fun _ _ _ F S test c d i j x ne => chance_one _ fun g => by
  refine sure_map.2 (sure_skip fun k => sure_skip fun ⟨κ, y⟩ => ?_)
  have step {γ : Type} {x} {f : Replies F S x → Prog (Call F S) (Replies F S) γ} {s P} (r) (e : answer F S test y x s = pure r)
      (h : Sure g ((f r.1).serve (answer F S test y) r.2) P) : Sure g ((Prog.ask x f).serve (answer F S test y) s) P := sure_bind.2 (e ▸ h)
  have pick {γ : Type} {f : Replies F S (.inr c) → Prog (Call F S) (Replies F S) γ} {w P} (h : ∀ z : _ × _ × _, Sure g ((f (some z.1)).serve
      (answer F S test y) ⟨true, false, withParts κ z, none, w, [], []⟩) P) :
      Sure g ((Prog.ask (.inr c) f).serve (answer F S test y) ⟨false, false, κ, none, w, [], []⟩) P := fun z _ => h z
  let w₀ := opening F k κ y
  let w₁ : Conf F := { w₀ with log := w₀.log.add (.corrupt (0, i)) }
  have bad (s) : w₁.log.Corrupt s ↔ s = (0, i) := corrupt_fall.trans (or_iff_left List.not_mem_nil)
  have good : ¬ w₁.log.Corrupt (0, j) := fun u => ne (congrArg (·.2) ((bad _).1 u)).symm
  refine step (none, _) rfl (step (some (bare (w₀.state (0, i))), ⟨false, false, κ, none, w₁, [], []⟩) ?_ ?_)
  · exact congrArg (_ <$> _ <$> ·) ((answer_fall w₀ _).trans (congrArg _ (if_neg List.not_mem_nil)))
  refine pick fun z => ?_
  let w₂ := changed F d (withParts κ z).table y w₁
  refine step (x := .inl (.inr d)) ((), ⟨true, true, _, _, w₂, [], []⟩) rfl ?_
  refine step (x := .inl (.inl (.corrupt (0, j)))) _ (congrArg (_ <$> ·) ((answer_fall w₂ _).trans (congrArg _ (if_neg good)))) ?_
  exact ⟨rfl, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, if_pos ⟨rfl, fun u => good (u.2 ((bad _).2 rfl))⟩⟩
theorem met : Met := fun E => by
  let L : Line := ⟨3, fun r => if r = 1 then 3 else 2, fun r => if r = 1 then 5 else 3⟩
  let kem : Kem := ⟨Bool, Unit, Key, unif _, fun _ c => (c, c), fun _ c => c, fun _ => []⟩
  let F (y : Digest) : Prims E L kem.CT := ⟨fun _ => y, fun _ x => x.dist.support_nonempty.some⟩
  let x : Leg L := ⟨{0, 1}, 1, fun n => if n = 0 then univ.filter (·.1 = 3) else ∅⟩
  let x' : Leg L := ⟨{0, 1, 2}, 2, fun n => if n = 2 then {(1, 0)} else if n = 4 then {(2, 0)} else ∅⟩
  have mem (s : Seat L) : s ∈ fallen {(0, 2)} [x, x'] → s.1 = 3 ∨ s.2 = if s.1 = 0 then 2 else 0 := by
    simp only [fallen, mem_union, mem_singleton, mem_sup, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
    rintro (u | ⟨_, rfl | rfl, n, -, u⟩)
    · exact u ▸ .inr rfl
    · dsimp only [x] at u
      split_ifs at u
      exacts [.inl (mem_filter.1 u).2, nomatch u]
    · dsimp only [x'] at u
      split_ifs at u
      exacts [mem_singleton.1 u ▸ .inr rfl, mem_singleton.1 u ▸ .inr rfl, nomatch u]
  refine ⟨L, kem, {(0, 2)}, x, x', 3, fun r => ?_, rfl, fun _ _ _ => rfl, ⟨(true, ()), PMF.mem_support_uniformOfFintype _,
    (false, ()), PMF.mem_support_uniformOfFintype _, nofun⟩,
    ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, fun i => by simp [x], ⟨by decide, by decide, by decide⟩, by decide,
      fun i _ => by simp [x], fun i m => absurd (Prod.mk.inj (mem_singleton.1 m)).1 (show (2 : L.Place) ≠ 0 by decide), trivial⟩, fun r v => ?_,
    ⟨2, by decide, mem_singleton_self _⟩, ⟨⟨{1, 2}, 0⟩, 0, by decide, fun i v => ⟨by revert i; decide, fun u => (mem _ u).elim
      (show (2 : L.Place) ≠ 3 by decide) fun e => by rw [show i = 0 from e] at v; revert v; decide⟩, show 0 < 7 * (0 + 1) by decide⟩,
    ⟨0, by decide, by simp [x, x']⟩, ⟨0, by decide, by simp [x']⟩, fun i => by simp [x],
    ⟨⟨by decide, by decide, by decide⟩, by decide, fun _ _ => notMem_empty _, fun _ => notMem_empty _, trivial⟩,
    Luck.Every.everyBlock.imp fun _ u _ _ => u.1 _, fun h keys b =>
      ⟨⟨⟨_, _, 0, ⟨0, by simp⟩, false, _, keys, h⟩, ⟨rfl, rfl, rfl⟩, (Adaptive.After.Control.passes_eq.1 _).symm ▸
        Tamper.Control.often 0 _ 0 _ _ _ _ (fun _ => by simp [Tamper.NormLe]) (by simp)⟩, ?_, ?_, F (h.getD 0), by rintro _ rfl _ _; rfl⟩⟩
  · simp only [L]; split_ifs <;> omega
  · refine (card_le_one.2 fun a u b u' => ?_).trans_lt (by simp only [L]; split_ifs <;> omega)
    have ne : r ≠ 3 := by
      simp only [Visits, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, x, x'] at v
      rcases v with rfl | rfl | rfl <;> decide
    exact ((mem _ (mem_filter.1 u).2).resolve_left ne).trans ((mem _ (mem_filter.1 u').2).resolve_left ne).symm
  · obtain ⟨c, -, often⟩ := IdealKeygen.Control.often ⟨0, by simp⟩
    obtain ⟨d, -, pass⟩ := often ⟨0, by simp⟩
    exact ⟨c, { d with handle := h, keys, shares := _ }, ⟨rfl, rfl, rfl⟩, (Adaptive.After.Control.passes_eq.2 ..).symm ▸ pass⟩
  · exact (exists_ne (h.getD 0)).elim fun y ne => ⟨F y, by rintro _ rfl _ _; exact ne⟩
end Graupel.Reshare.Moves.Control
