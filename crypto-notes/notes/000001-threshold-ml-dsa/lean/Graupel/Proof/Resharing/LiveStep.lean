import Graupel.Proof.Resharing.BookStep
import Graupel.Proof.Resharing.Live
/-! # Graupel across resharing: each step keeps what holds of live runs and shares -/
noncomputable section
namespace Graupel.Reshare.Runs
open Classical Finset Function Common Common.Threshold
open Graupel.Reshare.Out (hashed drawn Hid)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)} {f f' : Flags L} {P P' : Past L}
  {core : Seat L → Core E L} {l l' : Trace E L} {v v' : Vault L kem.CT} {table : Table} {Begun Begun' : Seat L → ℕ → Prop}
  {s : Seat L} {r : ℕ} {c' : Core E L} {a : Now E L kem.CT} {α : Type}

/-! ## The forms of a step -/
theorem Paths.and {p : Steps E L kem.CT α} {Q Q'} (h : Paths F C s p a Q) (h' : Paths F C s p a Q') :
    Paths F C s p a fun y b => Q y b ∧ Q' y b := by
  induction p generalizing a with
  | ret y => exact ⟨h, h'⟩
  | draw _ _ ih => exact fun y m => ih y (h y m) (h' y m)
  | ask _ _ ih => exact fun y b e => ih y (h y b e) (h' y b e)
theorem paths_more (p : Steps E L kem.CT α) : ∀ a, Grown l a.trace → Paths F C s p a fun _ b => Grown l b.trace := by
  induction p with
  | ret => exact fun _ h => h
  | draw _ _ ih => exact fun a h b _ => ih b a h
  | ask x _ ih =>
    refine fun a h y b e => ih y b ?_
    have more {l' : Trace E L} (g : Grown a.trace l') : Grown l l' := ⟨List.Subset.trans h.1 g.1, h.2.trans g.2⟩
    cases x with
    | oracle => exact e ▸ h
    | hash x =>
      rw [e.2]
      cases x; exacts [more ⟨List.subset_cons_self .., List.suffix_refl _⟩, more ⟨List.Subset.refl _, List.suffix_cons ..⟩]
    | key x =>
      rw [e.1]
      unfold Out.drawn; split; exacts [more ⟨List.Subset.refl _, List.suffix_cons ..⟩, h]
theorem paths_any (p : Steps E L kem.CT α) : Paths F C s p a fun _ _ => True := (paths_more p a (.refl _)).mono fun _ _ _ => trivial
variable (F C P) in
/-- A step leaves the flags alone, or it begins a run, joins it or stores its share. -/
def Form (s : Seat L) (c : Core E L) (r : ℕ) (x : Command (types L kem.EK) ⊕ Input ⊕ Msg kem.CT) (a : Now E L kem.CT)
    (y : (Output ⊕ Reply kem.CT) × Core E L) (b : Now E L kem.CT) : Prop := (∀ r' ≠ r, y.2.runs r' = c.runs r') ∧
  ((∀ f : Flags L, f.after C c r x y = f) ∧ y.2.held.isSome = c.held.isSome ∧ (y.2.runs r = c.runs r ∨ y.2.runs r = .idle ∨
      (P.joined s r).isSome ∧ ∀ o t u, y.2.runs r ≠ .greeted o t u) ∨
    (∃ o tid u caps, y = (.inr (.greeting u caps), c.put r (.greeted o tid u)) ∧ P.nonce s r = none ∧
      b.trace.runs = .inr u :: .inl (o.q.task c.names) :: a.trace.runs) ∨
    (∃ o tid u w caps d t, c.runs r = .greeted o tid u ∧ x = .inr (.inr (.greetings w caps)) ∧
      y = (.inr (.tags t), c.put r (.joined o d)) ∧ Listed F b.trace (.run tid w) d) ∨
    ∃ o d w z z' t st, c.runs r = .listed o d w z z' ∧ c.held = none ∧ y = (.inr (.stored t), { c.put r .idle with held := some st }) ∧
      (b.vault.ring s).rid = d)
theorem action_msg {c : Core E L} {x : Command (types L kem.EK) ⊕ Input ⊕ Msg kem.CT} {m} (e : action c x = some (.msg m)) :
    x = .inr (.inr m) := by
  unfold action at e
  split at e <;> first
    | exact congrArg (fun m => Sum.inr (Sum.inr m)) (Action.msg.inj (Option.some.inj e))
    | (dsimp only at e; split_ifs at e <;> cases e) | (split_ifs at e <;> cases e) | cases e
theorem after_calm {c : Core E L} {x : Command (types L kem.EK) ⊕ Input ⊕ Msg kem.CT} {y : (Output ⊕ Reply kem.CT) × Core E L}
    (h : ∀ u caps, y.1 ≠ .inr (.greeting u caps)) (h' : ∀ t, y.1 ≠ .inr (.stored t))
    (h'' : ∀ t, y.1 = .inr (.tags t) → ∀ o d, y.2.runs r ≠ .joined o d) (f : Flags L) : f.after C c r x y = f := by
  unfold Flags.after
  split
  next e _ => exact (h _ _ e).elim
  next e e' => exact (h'' _ e _ _ e').elim
  next => exact (h' _ ‹_›).elim
  next => rfl
theorem Book.form (B : Book F C P core a.trace a.vault table Begun) (hs : s ∉ C) (x : Command (types L kem.EK) ⊕ Input ⊕ Msg kem.CT)
    (once : ∀ h new aux, x = .inl (.reshare h new aux) → ¬ Begun s r) :
    Paths F C s ((core s).step r x) a (Form F C P s (core s) r x a) := by
  have put (z : Stage L) : ((core s).put r z).runs r = z := update_self ..
  have other (z : Stage L) : ∀ r' ≠ r, ((core s).put r z).runs r' = (core s).runs r' := fun _ n => update_of_ne n ..
  have refuse {x b} : Form F C P s (core s) r x a (.inr .refused, core s) b :=
    ⟨fun _ _ => rfl, .inl ⟨after_calm nofun nofun nofun, rfl, .inl rfl⟩⟩
  have calm {x b out z} (h : ∀ u caps, out ≠ .greeting u caps) (h' : ∀ t, out ≠ .stored t) (h'' : ∀ o d, z ≠ .joined o d)
      (k : z = .idle ∨ (P.joined s r).isSome ∧ ∀ o t u, z ≠ .greeted o t u) :
      Form F C P s (core s) r x a (.inr out, (core s).put r z) b :=
    ⟨other z, .inl ⟨after_calm (fun _ _ e => h _ _ (Sum.inr.inj e)) (fun _ e => h' _ (Sum.inr.inj e))
      (fun _ _ _ _ e => h'' _ _ ((put z).symm.trans e)), rfl, .inr (by rw [put]; exact k)⟩⟩
  have stop {x b} : Form F C P s (core s) r x a (.inr .dropped, (core s).put r .idle) b := calm nofun nofun nofun (.inl rfl)
  unfold Core.step
  dsimp only
  split
  · exact refuse
  · cases h : (core s).held with
    | none => exact refuse
    | some st =>
      exact (paths_any _).map fun y b _ => ⟨fun _ _ => rfl, .inl ⟨after_calm nofun nofun nofun, by rw [h]; rfl, .inl rfl⟩⟩
  next q e =>
    obtain ⟨_, _, _, rfl⟩ := Book.start_left e
    refine paths_ite (fun ok => ?_) fun _ => refuse
    cases h : (core s).role q with
    | none => exact refuse
    | some me =>
      refine (B.greet (Begun' := fun _ _ => True) (fun _ _ _ => trivial) hs (once _ _ _ rfl) trivial ok h).map ?_
      rintro _ b ⟨-, fresh, tid, u, caps, rfl, runs⟩
      refine ⟨other _, .inr (.inl ⟨_, tid, u, caps, rfl, ?_, runs⟩)⟩
      cases n : P.nonce s r with
      | none => rfl
      | some x => exact (once _ _ _ rfl (B.begun _ _ _ n).1).elim
  next m e =>
    obtain rfl := action_msg e
    have tie := B.stage s r
    refine Paths.map (P := fun (y : Reply kem.CT × Core E L) b => Form F C P s (core s) r (.inr (.inr m)) a (.inr y.1, y.2) b) ?_
      fun _ _ z => z
    cases h : (core s).runs r <;> cases m <;> simp only [Reshare.advance, h]
    case greeted.greetings o tid u w caps =>
      refine paths_ite (fun ok => ?_) fun _ => stop
      refine (paths_hash _).bind fun d a₁ ⟨hd, e₁⟩ => (paths_more (l := a₁.trace) _ _ (.refl _)).bind fun _ a₂ g =>
        (paths_more _ _ g).map fun t b g => ⟨other _, .inr (.inr (.inl ⟨o, tid, u, w, caps, d, t, h, rfl, rfl, g.2.subset ?_, hd⟩))⟩
      rw [e₁]; exact List.mem_cons_self
    case joined.tags o d t =>
      refine paths_ite (fun _ => stop) fun _ => (paths_any _).bind fun _ _ _ => paths_ite (fun _ => ?_) fun _ => stop
      exact (paths_any _).bind fun _ _ _ => (paths_any _).bind fun _ _ _ => (paths_any _).map fun _ _ _ =>
        calm nofun nofun nofun (.inl rfl)
    case joined.points o d x t =>
      rw [h] at tie
      refine paths_ite (fun _ => (paths_any _).bind fun _ _ _ => paths_ite (fun _ => ?_) fun _ => stop) fun _ => stop
      exact (paths_any _).bind fun _ _ _ => (paths_any _).bind fun _ _ _ => calm nofun nofun nofun (.inr ⟨by rw [tie.1]; rfl, nofun⟩)
    case added.bytes o d p z x =>
      rw [h] at tie
      refine paths_ite (fun _ => ?_) fun _ => stop
      exact (paths_any _).bind fun _ _ _ => (paths_any _).bind fun _ _ _ => (paths_any _).map fun _ _ _ =>
        calm nofun nofun nofun (.inr ⟨by rw [tie.1]; rfl, nofun⟩)
    case weighed.tags o d w p ws t =>
      rw [h] at tie
      exact (paths_any _).bind fun _ _ _ => paths_ite (fun _ => calm nofun nofun nofun (.inr ⟨by rw [tie.1]; rfl, nofun⟩)) fun _ => stop
    case listed.lists o d w x z ls =>
      refine paths_ite (fun ok => ?_) fun _ => stop
      refine (paths_any _).bind fun _ a₁ _ => (paths_keys _).bind fun _ a₂ ⟨_, ⟨_, held, _, ring⟩, _⟩ =>
        (paths_hash _).bind fun _ a₃ ⟨_, e₃⟩ => paths_tags.map fun t b z =>
          ⟨other _, .inr (.inr (.inr ⟨o, d, w, x, _, t, _, h, Option.isNone_iff_eq_none.1 ok.2.2.2, rfl, ?_⟩))⟩
      rw [z.2.1, e₃]; dsimp only; rw [ring, update_self]
    all_goals exact refuse

/-! ## The flags -/
theorem holder_run (B : Book F C P core l v table Begun) (hs : s ∉ C) (held : (core s).held.isSome) (later : s.1 ≠ 0) :
    ∃ r o, P.joined s r = some (o, (v.ring s).rid) ∧ s.1 = o.q.new := by
  obtain ⟨st, e⟩ := Option.isSome_iff_exists.1 held
  obtain ⟨-, -, -, -, -, z | ⟨r, o, _, _, _, j, me, -⟩⟩ := B.held s hs st e
  · exact (later z.1).elim
  · exact ⟨r, o, j, by rw [(B.joined _ _ _ _ j).1.2.2.1, seat_new _ (me ▸ new_ge _)]⟩
/-- A machine with a live share sits in a tolerated committee. -/
theorem Alive.tolerated (A : Alive F C f P core l v) (B : Book F C P core l v table Begun) (fits : Fits C) (h : f.Holds s) :
    Tolerated C s.1 := by
  rcases h with z | m
  · rw [z]; exact (card_filter_le ..).trans_lt fits.1
  · obtain ⟨hs, later, held, live⟩ := (A.holders s).1 m
    obtain ⟨r, o, j, e⟩ := holder_run B hs held later
    obtain ⟨-, ⟨y, ran, -⟩, -⟩ := B.joined _ _ _ _ j
    exact e ▸ ((A.lives _ _ _ _ y j ran).1 live).2.2
/-- Holders in one committee whose keys come from one run have one status. -/
theorem Alive.same (A : Alive F C f P core l v) {s' : Seat L} (hs : s ∉ C) (hs' : s' ∉ C) (a : (core s).held.isSome)
    (b : (core s').held.isSome) (e : s.1 = s'.1) (rid : (v.ring s).rid = (v.ring s').rid) : f.Holds s ↔ f.Holds s' := by
  unfold Flags.Holds
  rw [A.holders, A.holders, e, rid]
  simp [hs, hs', a, b]
theorem alive_start (x : Party → RQ) (g : Seat L → Ring kem) {ek : Seat L → kem.EK} :
    Alive F C ⟨[], [], []⟩ ⟨fun _ _ => none, fun _ _ => none, fun _ _ => none⟩ (cores F ek table x) l (.start C 6 g) :=
  ⟨nofun, nofun, nofun, nofun, nofun, fun _ => by simp⟩
theorem Steady.refl : Steady f P core f := ⟨fun _ _ => .rfl, fun _ _ _ _ _ => .rfl, List.Subset.refl _⟩
namespace Alive
variable (A : Alive F C f P core l v) (B : Book F C P core l v table Begun) (both : Both F l') (grown : Grown l l')
  (after : After P core v P' (update core s c') v') (steady : Steady f P core f')
include A B after steady
omit A in
theorem rid_same {s' : Seat L} (hs : s' ∉ C) (later : s'.1 ≠ 0) (held : (core s').held.isSome) :
    (v'.ring s').rid ∈ f'.lives ↔ (v.ring s').rid ∈ f.lives := by
  obtain ⟨r, o, j, -⟩ := holder_run B hs held later
  rw [(after.kept s' held).2]; exact steady.lives _ _ _ _ j
theorem holder_same (same : s ∈ f'.holders ↔ s ∈ f.holders) (held : c'.held.isSome = (core s).held.isSome) :
    s ∈ f'.holders ↔ s ∉ C ∧ s.1 ≠ 0 ∧ c'.held.isSome ∧ (v'.ring s).rid ∈ f'.lives := by
  rw [same, A.holders, held]
  exact and_congr_right fun hs => and_congr_right fun later => and_congr_right fun h => (rid_same B after steady hs later h).symm
include both grown
/-- A change within the run r of s. -/
theorem turn (near : Near s r P P') (others : ∀ r' ≠ r, c'.runs r' = (core s).runs r')
    (admits : ∀ q d y, Ran F l q d y → (f'.Admits C q y ↔ f.Admits C q y))
    (olds : ∀ x q j, (x, q, j) ∈ f'.olds → (x, q, j) ∈ f.olds ∨ (q.old, j) = s ∧ s ∉ C ∧ f'.Holds s ∧ c'.held.isSome ∧
      P'.nonce s r = some x)
    (greeted : c'.runs r = (core s).runs r ∨ ∀ o tid x, c'.runs r = .greeted o tid x → o.me.val < 128 → f'.Holds s →
      (x, o.q, s.2) ∈ f'.olds)
    (joined : P'.joined s r = P.joined s r ∨ ∀ o d, P'.joined s r = some (o, d) → (o.me.val < 128 → Owns (update core s c') s o ∧
      (f'.Holds s → ∃ x, P'.nonce s r = some x ∧ (x, o.q, s.2) ∈ f'.olds)) ∧ ∀ y, Ran F l' o.q d y → (d ∈ f'.lives ↔ f'.Admits C o.q y))
    (listed : ∀ d ∈ f'.lives, d ∈ f.lives ∨ ∃ o, P'.joined s r = some (o, d))
    (holders : ∀ s' ≠ s, s' ∈ f'.holders ↔ s' ∈ f.holders)
    (mine : s ∈ f'.holders ↔ s ∉ C ∧ s.1 ≠ 0 ∧ c'.held.isSome ∧ (v'.ring s).rid ∈ f'.lives) :
    Alive F C f' P' (update core s c') l' v' := by
  have owns {s' o} (h : Owns core s' o) (m : o.me.val < 128) : (core s').held.isSome :=
    let ⟨_, e, _⟩ := h m; Option.isSome_iff_exists.2 ⟨_, e⟩
  have was {s' r' x} (j : P'.joined s' r' = some x) : P.joined s' r' = some x ∨ s' = s ∧ r' = r ∧ P'.joined s r ≠ P.joined s r := by
    by_cases c : s' = s ∧ r' = r
    · obtain ⟨rfl, rfl⟩ := c
      by_cases e : P'.joined s' r' = P.joined s' r'
      exacts [.inl (e ▸ j), .inr ⟨rfl, rfl, e⟩]
    · exact .inl ((near _ _ c).2.1 ▸ j)
  refine ⟨fun x q j m => ?_, fun s' r' o tid x e me h => ?_, fun s' r' o d j me => ?_, fun s' r' o d y j ran => ?_, fun d m => ?_,
    fun s' => ?_⟩
  · rcases olds x q j m with m | ⟨e, hs, h, held, n⟩
    · obtain ⟨hs, h, held, r', n⟩ := A.olds x q j m
      obtain ⟨st, e⟩ := Option.isSome_iff_exists.1 held
      obtain ⟨st', e', -⟩ := after.stay _ st e
      exact ⟨hs, (steady.holds _ held).2 h, Option.isSome_iff_exists.2 ⟨_, e'⟩, r', after.nonce _ _ _ n⟩
    · rw [e, update_self]; exact ⟨hs, h, held, r, n⟩
  · have back (z : (core s').runs r' = .greeted o tid x) : (x, o.q, s'.2) ∈ f'.olds := by
      have tie := B.stage s' r'
      rw [z] at tie
      exact steady.olds (A.greeted _ _ _ _ _ z me ((steady.holds _ (owns tie.2.1 me)).1 h))
    by_cases i : s' = s
    · subst i
      rw [update_self] at e
      by_cases k : r' = r
      · subst k; exact greeted.elim (fun z => back (z ▸ e)) fun z => z _ _ _ e me h
      · exact back (others _ k ▸ e)
    · rw [update_of_ne i] at e; exact back e
  · rcases was j with i | ⟨rfl, rfl, ne⟩
    · obtain ⟨a, b⟩ := A.dealer _ _ _ _ i me
      exact ⟨a.stay after.stay, fun h => let ⟨x, n, m⟩ := b ((steady.holds _ (owns a me)).1 h)
        ⟨x, after.nonce _ _ _ n, steady.olds m⟩⟩
    · exact ((joined.resolve_left ne) _ _ j).1 me
  · rcases was j with i | ⟨rfl, rfl, ne⟩
    · obtain ⟨-, ⟨y₀, x, -⟩, -⟩ := B.joined _ _ _ _ i
      rw [← ((x.mono grown.2.subset).inj both.1 ran).2, steady.lives _ _ _ _ i, admits _ _ _ x]
      exact A.lives _ _ _ _ _ i x
    · exact ((joined.resolve_left ne) _ _ j).2 y ran
  · rcases listed d m with m | j
    · obtain ⟨s', r', o, j⟩ := A.listed d m
      exact ⟨s', r', o, (after.later.joined _ _ _ j).1⟩
    · exact ⟨s, r, j⟩
  · by_cases i : s' = s
    · subst i; rw [update_self]; exact mine
    · rw [update_of_ne i, holders s' i, A.holders]
      exact and_congr_right fun hs => and_congr_right fun later => and_congr_right fun h => (rid_same B after steady hs later h).symm
end Alive
theorem living : Living := by
  intro E L kem F C f P core a table Begun Begun' s r x B A hs once
  refine ((B.form hs x once).and (paths_more _ a (.refl _))).mono ?_
  rintro y b ⟨⟨others, form⟩, grown⟩ both P' B' after near same
  have seat := (B.seat s).1
  have put (z : Stage L) : ((core s).put r z).runs r = z := update_self ..
  have now := B'.stage s r
  rw [update_self] at now
  rcases form with ⟨calm, held, stage⟩ | ⟨o, tid, u, caps, rfl, none, runs⟩ | ⟨o, tid, u, w, caps, d, t, was, rfl, rfl, listed⟩ |
    ⟨o, d, w, z, z', t, st, was, free, rfl, rid⟩
  · rw [calm]
    refine ⟨A.turn B both grown after .refl near others (fun _ _ _ _ => .rfl) (fun _ _ _ => .inl) ?_ (.inl ?_) (fun _ => .inl)
      (fun _ _ => .rfl) (A.holder_same B after .refl .rfl held), .refl⟩
    · rcases stage with e | e | e
      exacts [.inl e, .inr fun _ _ _ z => absurd (e.symm.trans z) nofun, .inr fun _ _ _ z => (e.2 _ _ _ z).elim]
    · rcases stage with e | e | e
      exacts [by rw [same (.inl e)], by rw [same (.inr e)],
        let ⟨_, j⟩ := Option.isSome_iff_exists.1 e.1; (after.later.joined _ _ _ j).1.trans j.symm]
  · rw [put] at now
    have all := both.2
    rw [Novel, runs] at all
    have e : f.after C (core s) r x (.inr (.greeting u caps), (core s).put r (.greeted o tid u)) =
        if o.me.val < 128 ∧ f.Holds s then { f with olds := (u, o.q, s.2) :: f.olds } else f := by
      unfold Flags.after; dsimp only; rw [put, seat]
    rw [e]
    have j : P'.joined s r = P.joined s r := now.2.2.2.2.1.trans (B.idle _ _ none).2.symm
    split_ifs with ok
    swap
    · exact ⟨A.turn B both grown after .refl near others (fun _ _ _ _ => .rfl) (fun _ _ _ => .inl)
        (.inr fun _ _ _ z me h => by cases (put _).symm.trans z; exact (ok ⟨me, h⟩).elim) (.inl j) (fun _ => .inl) (fun _ _ => .rfl)
        (A.holder_same B after .refl .rfl rfl), .refl⟩
    have steady : Steady f P core { f with olds := (u, o.q, s.2) :: f.olds } :=
      ⟨fun _ _ => .rfl, fun _ _ _ _ _ => .rfl, List.subset_cons_self ..⟩
    refine ⟨A.turn B both grown after steady near others (fun q d y ⟨t, _, ran, _⟩ => and_congr_right fun _ => and_congr_left fun _ =>
      forall₂_congr fun i _ => forall_congr' fun _ => exists_congr fun x => and_congr_right fun m => ?_) (fun x q i m => ?_)
      (.inr fun _ _ _ z _ _ => by cases (put _).symm.trans z; exact List.mem_cons_self) (.inl j) (fun _ => .inl) (fun _ _ => .rfl)
      (A.holder_same B after steady .rfl rfl), steady⟩
    · refine ⟨fun n => (List.mem_cons.1 n).resolve_left fun z => ?_, List.mem_cons_of_mem _⟩
      cases z
      exact (List.rel_of_pairwise_cons all (List.mem_cons_of_mem _ ran.1) _ rfl).2 _ _ _ rfl m
    · refine (List.mem_cons.1 m).symm.imp id fun z => ?_
      cases z
      obtain ⟨st, held, -⟩ := now.2.1 ok.1
      rw [update_self] at held
      refine ⟨?_, hs, ok.2, Option.isSome_iff_exists.2 ⟨_, held⟩, now.2.2.2.1⟩
      have := now.1.2.2.1
      rw [seat_old _ ok.1] at this
      rw [this]
  · rw [put] at now
    have tie := B.stage s r
    rw [was] at tie
    obtain ⟨-, ⟨y₀, ran, -⟩, -⟩ := B'.joined _ _ _ _ now.1
    have list {q y} (h : Ran F b.trace q d y) : q = o.q ∧ y = w := by
      obtain ⟨_, _, i, -⟩ := id h
      exact ⟨(h.inj both.1 ran).1, (RunInput.run.inj (i.inj both.1 listed)).2⟩
    have old {s' r' o'} (j : P.joined s' r' = some (o', d)) : d ∈ f.lives ↔ f.Admits C o.q w := by
      obtain ⟨-, ⟨y, i, -⟩, -⟩ := B.joined _ _ _ _ j
      obtain ⟨p, q⟩ := list (i.mono grown.2.subset)
      rw [A.lives _ _ _ _ _ j i, p, q]
    have e : f.after C (core s) r (.inr (.inr (.greetings w caps))) (.inr (.tags t), (core s).put r (.joined o d)) =
        if f.Admits C o.q w then { f with lives := d :: f.lives } else f := by
      unfold Flags.after; dsimp only; rw [put]
    rw [e]
    have deal {g : Flags L} (h₁ : g.holders = f.holders) (h₂ : g.olds = f.olds) (me : o.me.val < 128) :
        Owns (update core s ((core s).put r (.joined o d))) s o ∧ (g.Holds s → ∃ x, P'.nonce s r = some x ∧ (x, o.q, s.2) ∈ g.olds) :=
      ⟨now.2.2, fun h => ⟨u, after.nonce _ _ _ tie.2.2.2.1, h₂ ▸ A.greeted _ _ _ _ _ was me (by unfold Flags.Holds at *; rwa [h₁] at h)⟩⟩
    split_ifs with ok
    · have steady : Steady f P core { f with lives := d :: f.lives } := ⟨fun _ _ => .rfl, fun _ _ _ d' j =>
        ⟨fun m => (List.mem_cons.1 m).elim (fun z => by subst z; exact (old j).2 ok) id, List.mem_cons_of_mem _⟩, List.Subset.refl _⟩
      refine ⟨A.turn B both grown after steady near others (fun _ _ _ _ => .rfl) (fun _ _ _ => .inl)
        (.inr fun _ _ _ z => absurd ((put _).symm.trans z) nofun) (.inr fun o' d' j => ?_)
        (fun d' m => (List.mem_cons.1 m).elim (fun z => .inr ⟨o, z ▸ now.1⟩) .inl) (fun _ _ => .rfl)
        (A.holder_same B after steady .rfl rfl), steady⟩
      cases now.1.symm.trans j
      exact ⟨deal rfl rfl, fun y i => ⟨fun _ => (list i).2 ▸ ok, fun _ => List.mem_cons_self⟩⟩
    · refine ⟨A.turn B both grown after .refl near others (fun _ _ _ _ => .rfl) (fun _ _ _ => .inl)
        (.inr fun _ _ _ z => absurd ((put _).symm.trans z) nofun) (.inr fun o' d' j => ?_) (fun _ => .inl) (fun _ _ => .rfl)
        (A.holder_same B after .refl .rfl rfl), .refl⟩
      cases now.1.symm.trans j
      refine ⟨deal rfl rfl, fun y i => ⟨fun m => ?_, fun m => (ok ((list i).2 ▸ m)).elim⟩⟩
      obtain ⟨_, _, _, j⟩ := A.listed _ m
      exact (ok ((old j).1 m)).elim
  · obtain rfl := same (.inr (put _))
    have tie := B.stage s r
    rw [was] at tie
    have e : f.after C (core s) r x (.inr (.stored t), { (core s).put r .idle with held := some st }) =
        if d ∈ f.lives then { f with holders := s :: f.holders } else f := by
      unfold Flags.after; dsimp only; rw [was, seat]; split <;> simp_all [Stage.Live]
    rw [e]
    have out : s ∉ f.holders := fun m => by simpa [free] using ((A.holders s).1 m).2.2.1
    have later : s.1 ≠ 0 := by
      obtain ⟨_, _, _, j, me, -⟩ := B.view _ _ _ tie.2.1
      cases j.symm.trans tie.1
      obtain ⟨-, ok, at', -⟩ := (B.joined _ _ _ _ j).1
      rw [at', seat_new _ me]
      exact (lt_of_le_of_lt (Fin.zero_le _) ok.2.2).ne'
    have idle : ∀ o tid x, ({ (core s).put r .idle with held := some st } : Core E L).runs r ≠ .greeted o tid x :=
      fun _ _ _ z => absurd ((put _).symm.trans z) nofun
    split_ifs with ok
    · have off {s' : Seat L} (ne : s' ≠ s) : s' ∈ s :: f.holders ↔ s' ∈ f.holders := by simp [ne]
      have steady : Steady f P' core { f with holders := s :: f.holders } := ⟨fun s' h => or_congr_right (off (by
        rintro rfl; simp [free] at h)), fun _ _ _ _ _ => .rfl, List.Subset.refl _⟩
      exact ⟨A.turn B both grown after steady near others (fun _ _ _ _ => .rfl) (fun _ _ _ => .inl)
        (.inr fun _ _ _ z => (idle _ _ _ z).elim) (.inl rfl) (fun _ => .inl) (fun _ => off)
        ⟨fun _ => ⟨hs, later, rfl, rid ▸ ok⟩, fun _ => List.mem_cons_self⟩, steady⟩
    · exact ⟨A.turn B both grown after .refl near others (fun _ _ _ _ => .rfl) (fun _ _ _ => .inl)
        (.inr fun _ _ _ z => (idle _ _ _ z).elim) (.inl rfl) (fun _ => .inl) (fun _ _ => .rfl)
        ⟨fun m => (out m).elim, fun m => (ok (rid ▸ m.2.2.2)).elim⟩, .refl⟩
end Graupel.Reshare.Runs
