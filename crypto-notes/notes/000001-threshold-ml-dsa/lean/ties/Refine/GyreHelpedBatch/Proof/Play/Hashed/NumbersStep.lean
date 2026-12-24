import Refine.GyreHelpedBatch.Proof.Play.Hashed.NumbersSign
import Refine.GyreHelpedBatch.Proof.Play.Hashed.CodeFrame
/-! # What every request gives -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
variable {c : Scene} {D : Lot c} {ω : Table c.p lock} {τ : Bool} {k k' : Notes c} {t t₀ t₁ t' : Trace c} {B B' : Back c}

/-- What every request gives. -/
structure Shared (D : Lot c) (ω : Table c.p lock) (k : Notes c) (t : Trace c) (B : Back c) (k' : Notes c) (t' : Trace c) (B' : Back c) : Prop where
  numbered : Numbered D k' t'
  solid : Solid ω B'
  noted : ∀ z, Spot.dig z ∈ t'.read → (z, D.u (.dig z)) ∈ k'.seen
  seen : ∀ y ∈ k'.seen, y.2 = D.u (.dig y.1) ∧ Spot.dig y.1 ∈ t'.read
  counts : k'.helpers = B'.s.batches.length ∧ k'.nonces = B'.s.nonces.length
  stable : Stable k k'
  widens : Widens k k'
  later : Later D.u t t'
  back : B.T.Le B'.T ∧ B.C.Le B'.C ∧ Extends B.s B'.s
theorem Widens.stable (h : Widens k k') (o : Owned k) : Stable k k' :=
  ⟨h.strange, fun _ _ _ m m' => h.helperNo o m m', fun _ _ _ m => h.signerNo m, ⟨h.lists.1, h.lists.2.1.subset, h.lists.2.2.1,
    let ⟨_, e, _⟩ := h.made; e ▸ List.prefix_append _ _, let ⟨_, e, _⟩ := h.given; e ▸ List.prefix_append _ _⟩, h.seen.subset⟩
theorem ids_spot {e e' : Entry c} (h : ids e' = ids e) : nonceSpot e' = nonceSpot e ∧ e'.j = e.j ∧ e'.r = e.r ∧ e'.t = e.t ∧ e'.given = e.given := by
  simp only [ids, Prod.mk.injEq] at h
  exact ⟨by rw [nonceSpot, nonceSpot, h.1, h.2.1, h.2.2.2], h⟩
theorem ids_back {o o' : Option (Entry c)} (h : o'.map ids = o.map ids) {e} (he : o = some e) : ∃ e', o' = some e' ∧ ids e' = ids e :=
  Option.map_eq_some_iff.1 (h.trans (by rw [he]; rfl))
/-- What the part of a request between its probes and its end gives. -/
structure Middle (D : Lot c) (k : Notes c) (t : Trace c) (k' : Notes c) (B' : Back c) (t₁ : Trace c) : Prop where
  widens : Widens k k'
  counts : k'.helpers = B'.s.batches.length ∧ k'.nonces = B'.s.nonces.length
  procs : ∀ n, ∀ e ∈ k'.procs n, n < k'.helpers ∧ e.given.1 = n ∧ n ∈ k'.made.map (·.2)
  made : ∀ s n, (s, n) ∈ k'.made → n < 2 ^ 255 ∧ ∃ e ∈ k'.procs n, nonceSpot e ∈ t₁.read ∧ digOf D.u (nonceSpot e) = some s
  given : ∀ s i r m, (s, i, r, m) ∈ k'.given → m < k'.nonces ∧ m < 2 ^ 255 ∧ ∃ n, signerSpot i r m n ∈ t₁.read ∧ digOf D.u (signerSpot i r m n) = some s
  once : (k'.made.map (·.2)).Nodup ∧ (k'.given.map (·.2.2.2)).Nodup
  seen : ∀ y ∈ k'.seen, y ∈ k.seen ∨ (y.2 = D.u (.dig y.1) ∧ Spot.dig y.1 ∈ t₁.read)
  noted : ∀ z, Spot.dig z ∈ t₁.read → Spot.dig z ∈ t.read ∨ z ∈ k'.seen.map (·.1)
  own : ∀ r z, Spot.hid r (.dig z) ∈ t₁.read → ∃ x : ℕ ⊕ ℕ, x.elim (· < k'.helpers) (· < k'.nonces) ∧ x.elim id id < 2 ^ 255 ∧
    z.2.getD 2 [] = ofFn (c.seed x)
theorem Edits.widens (h : Edits k k') : Widens k k' :=
  ⟨fun n e he => let ⟨e', a, b⟩ := ids_back (h.procs n) he; ⟨e', a, (ids_spot b).2⟩, h.strange, ⟨[], by simp [h.same.1]⟩, ⟨[], by simp [h.same.2.1]⟩,
    h.seen, h.lists⟩
/-- From a part that makes no nonce, with `x` more processes. -/
theorem Middle.of (m : Mirror D ω k t B) {k₀ : Notes c} {x : ℕ} (ed : Edits k k₀) (e : k' = { k₀ with helpers := k.helpers + x }) (rd : t.read ⊆ t₁.read)
    (l : B'.s.batches.length = B.s.batches.length + x ∧ B'.s.nonces.length = B.s.nonces.length)
    (sn : ∀ y ∈ k₀.seen, y ∈ k.seen ∨ (y.2 = D.u (.dig y.1) ∧ Spot.dig y.1 ∈ t₁.read))
    (nt : ∀ z, Spot.dig z ∈ t₁.read → Spot.dig z ∈ t.read ∨ z ∈ k₀.seen.map (·.1))
    (hd : ∀ r z, Spot.hid r (.dig z) ∈ t₁.read → Spot.hid r (.dig z) ∈ t.read) : Middle D k t k' B' t₁ := by
  subst e
  have N := m.numbered
  refine ⟨{ ed.widens with }, ⟨by rw [l.1, ← m.counts.1], by rw [l.2, ← m.counts.2]; exact ed.same.2.2.2⟩, fun n e he => ?_, fun s n h => ?_,
    fun s i r n h => ?_, ⟨ed.same.1 ▸ N.once.1, ed.same.2.1 ▸ N.once.2⟩, sn, nt, fun r z h => ?_⟩
  · obtain ⟨e₀, a, b⟩ := ids_back (ed.procs n).symm he
    obtain ⟨h1, h2, h3⟩ := N.procs n e₀ a
    exact ⟨h1.trans_le (Nat.le_add_right _ _), (ids_spot b).2.2.2.2 ▸ h2, ed.same.1 ▸ h3⟩
  · obtain ⟨h1, e₀, a, h2, h3⟩ := N.made s n (ed.same.1 ▸ h)
    obtain ⟨e', a', b⟩ := ids_back (ed.procs n) a
    exact ⟨h1, e', a', (ids_spot b).1 ▸ rd h2, (ids_spot b).1 ▸ h3⟩
  · obtain ⟨h1, h2, y, h3, h4⟩ := N.given s i r n (ed.same.2.1 ▸ h)
    exact ⟨ed.same.2.2.2 ▸ h1, h2, y, rd h3, h4⟩
  · obtain ⟨y, h1, h2⟩ := N.own r z (hd r z h)
    refine ⟨y, ?_, h2⟩
    rcases y with y | y
    exacts [lt_of_lt_of_le h1 (Nat.le_add_right _ _), ed.same.2.2.2 ▸ h1]
theorem Middle.tidy (m : Mirror D ω k t B) {F} (w : Within F t t₀) (T : Tidy D.u k B t₀ k' B' t₁) (hF : ∀ z, F z → z ∈ k'.seen.map (·.1)) :
    Middle D k t k' B' t₁ :=
  .of m (x := 0) T.edits (by rw [Nat.add_zero, ← T.edits.same.2.2.1]) (fun _ h => T.read (w.1 h)) T.lens T.seen
    (fun z h => (T.noted z h).elim (fun h => (w.2.1 z h).imp_right (hF z)) .inr) fun r z h => w.2.2 r z (T.hid r z h)
theorem did_keep {w r z v B₁} (g : Did' D.u τ ω w (keep r z) B t v B₁ t₁) : B₁ = B ∧ v = D.u (.hid r z) ∧ t₁ = t.used D.u (.hid r z) :=
  ⟨(serves_own.1 g).1, go_use.1 (serves_own.1 g).2⟩
theorem zero_own {r} {x : Role c.p} (h : ¬ x.Bad) : ofFn (D.zero r x x) = zeroKey := by
  simp only [Lot.zero, keysOf, h, or_self, if_false]; rfl
/-- A nonce is not among the strings listed before. -/
theorem new_apart (N : Numbered D k t) (l : Later D.u t t₁) (nb : ¬ t₁.bad) {s d} (hs : s ∈ t₁.read) (hd : digOf D.u s = some d)
    (new : s ∉ t.read) : d ∉ k.strange := fun m => l.late nb s hs new d hd (N.strange.1 m)
/-- The spot of a new nonce was not read. -/
theorem unread (N : Numbered D k t) {r z} {x : ℕ ⊕ ℕ} (hx : x.elim id id < 2 ^ 255) (e : z.2.getD 2 [] = ofFn (c.seed x))
    (new : ¬ x.elim (· < k.helpers) (· < k.nonces)) : Spot.hid r (.dig z) ∉ t.read := fun h => by
  obtain ⟨y, h1, h2, h3⟩ := N.own r z h
  exact new (seed_inj h2 hx (h3.symm.trans e) ▸ h1)
/-- A start of the model adds a process or nothing. -/
theorem did_start {w j r tk v} (g : Go D.u τ (back ω w (.start j r tk) B) t (v, B') t₁) : t₁ = t ∧ B'.s.nonces = B.s.nonces ∧
    ((v = none ∧ B'.s.batches = B.s.batches) ∨ (v = some B.s.batches.length ∧ j ∉ c.Ch ∧ B'.s.batches.length = B.s.batches.length + 1)) := by
  obtain ⟨-, g⟩ := (go_back rfl rfl).1 g
  obtain ⟨e, -, rfl⟩ := serves_pure.1 g
  refine ⟨rfl, ?_⟩
  split at e
  · split_ifs at e with h
    · obtain ⟨rfl, e'⟩ := Prod.mk.inj e; rw [← e']; exact ⟨rfl, .inr ⟨rfl, h.1, by simp⟩⟩
    · obtain ⟨rfl, e'⟩ := Prod.mk.inj e; rw [← e']; exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  · obtain ⟨rfl, e'⟩ := Prod.mk.inj e; rw [← e']; exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
theorem middle_start (m : Mirror D ω k t B) {j r tk h v w} (g : Did' D.u τ ω w (shim D.zero (.inl ⟨.start j r tk, h⟩) k) B t (v, k') B' t₁)
    (nb : ¬ t₁.bad) : Middle D k t k' B' t₁ := by
  have N := m.numbered
  rcases did_ite g with ⟨-, g⟩ | ⟨lt, g⟩
  · exact .tidy m (F := fun _ => False) (.refl t) (tidy_end g (.refl _) rfl) nofun
  obtain ⟨x, B₁, t₂, g1, g2⟩ := serves_bind.1 g
  obtain ⟨rfl, e1, ⟨rfl, e2⟩ | ⟨rfl, hj, e2⟩⟩ := did_start (serves_play.1 g1)
  · obtain ⟨q, rfl, rfl⟩ := serves_pure.1 g2; cases q
    exact .of m (x := 0) (.refl _) rfl (fun _ h => h) ⟨by rw [e2]; rfl, by rw [e1]⟩ (fun _ => .inl) (fun _ => .inl) fun _ _ h => h
  obtain ⟨ν, B₂, t₃, g4, g3⟩ := serves_bind.1 g2
  obtain ⟨q, rfl, rfl⟩ := serves_pure.1 g3; cases q
  obtain ⟨rfl, rfl, rfl⟩ := did_keep g4
  clear g1 g2 g4 g3 g
  rw [← m.counts.1] at *
  rw [zero_own (x := .inl j) hj] at *
  have lt' : k.helpers < 2 ^ 255 := not_le.1 lt
  have none : k.procs k.helpers = none := Option.eq_none_iff_forall_not_mem.2 fun e he => lt_irrefl _ (N.procs _ e he).1
  have old {n} (h : n ≠ k.helpers) (e) : update k.procs k.helpers e n = k.procs n := update_of_ne h _ _
  have was {s n} (h : (s, n) ∈ k.made) : n ≠ k.helpers := fun e => by obtain ⟨-, _, he, -⟩ := N.made s n h; rw [e, none] at he; cases he
  refine ⟨{ Widens.refl k with procs := fun n e he => ⟨e, ?_, rfl, rfl, rfl, rfl⟩, made := ⟨[_], rfl, fun x hx => ?_⟩ },
    ⟨e2.symm, by rw [e1]; exact m.counts.2⟩, fun n e he => ?_, fun s n h => ?_, fun s i r n h => ?_, ⟨?_, N.once.2⟩, fun _ => .inl,
    fun z h => .inl ((List.mem_cons.1 h).resolve_left nofun), fun r' z h => ?_⟩
  · exact (old (fun c => by rw [c, none] at he; cases he) _).trans he
  · obtain rfl := List.mem_singleton.1 hx
    exact new_apart N (steady_later.used _ _) nb List.mem_cons_self rfl (unread N (x := .inl k.helpers) lt' rfl (lt_irrefl _))
  · by_cases c : n = k.helpers
    · subst c; dsimp only at he; rw [Option.mem_def, update_self] at he; cases he; exact ⟨Nat.lt_succ_self _, rfl, by simp⟩
    · obtain ⟨h1, h2, h3⟩ := N.procs n e ((old c _).symm.trans he)
      exact ⟨h1.trans (Nat.lt_succ_self _), h2, by rw [List.map_append]; exact List.mem_append_left _ h3⟩
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨h1, e, h2, h3, h4⟩ := N.made s n h
      exact ⟨h1, e, (old (was h) _).trans h2, List.mem_cons_of_mem _ h3, h4⟩
    · cases List.mem_singleton.1 h; exact ⟨lt', _, update_self .., List.mem_cons_self, rfl⟩
  · obtain ⟨h1, h2, y, h3, h4⟩ := N.given s i r n h; exact ⟨h1, h2, y, List.mem_cons_of_mem _ h3, h4⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨N.once.1, List.nodup_singleton _, fun a ha b hb => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    obtain rfl := List.mem_singleton.1 hb
    exact was hx
  · rcases List.mem_cons.1 h with e | h
    · cases e; exact ⟨.inl k.helpers, Nat.lt_succ_self _, lt', rfl⟩
    · obtain ⟨y, h1, h2⟩ := N.own r' z h
      exact ⟨y, by rcases y with y | y; exacts [lt_trans h1 (Nat.lt_succ_self _), h1], h2⟩
theorem middle_nonce (m : Mirror D ω k t B) {i r h v w} (g : Did' D.u τ ω w (shim D.zero (.inl ⟨.nonce i r, h⟩) k) B t (v, k') B' t₁)
    (nb : ¬ t₁.bad) : Middle D k t k' B' t₁ := by
  have N := m.numbered
  have stop {a : Except Abort Bytes} (g : Did' D.u τ ω w (pure (a, k)) B t (v, k') B' t₁) : Middle D k t k' B' t₁ :=
    .tidy m (F := fun _ => False) (.refl t) (tidy_end g (.refl _) rfl) nofun
  simp only [shim, toParty] at g
  rcases hz : k.signers i r with _ | z <;> rw [hz] at g
  · exact stop g
  rcases did_ite g with ⟨-, g⟩ | ⟨-, g⟩
  · exact stop g
  rcases did_ite g with ⟨⟨-, -, lt⟩, g⟩ | ⟨-, g⟩
  swap; · exact stop g
  have hi : i ∉ c.Cs := ((m.good _ (.refl _)).signers.ok i r z hz).1
  obtain ⟨x, B₁, t₂, g1, g2⟩ := serves_bind.1 g
  obtain ⟨-, g1⟩ := (go_back rfl rfl).1 (serves_play.1 g1)
  obtain ⟨e, -, rfl⟩ := serves_pure.1 g1
  rw [if_pos ⟨hi, m.counts.2 ▸ lt.trans_le (Nat.pow_le_pow_right (by decide) (by decide))⟩] at e
  have e := (Prod.mk.inj e).2
  obtain ⟨ν, B₂, t₃, g4, g3⟩ := serves_bind.1 g2
  obtain ⟨q, rfl, rfl⟩ := serves_pure.1 g3; cases q
  obtain ⟨rfl, rfl, rfl⟩ := did_keep g4
  clear g1 g2 g4 g3 g stop
  rw [zero_own (x := .inr i) hi] at *
  refine ⟨{ Widens.refl k with given := ⟨[_], rfl, fun x hx => ?_⟩ }, ⟨by rw [← e]; exact m.counts.1, by rw [← e]; simp [m.counts.2]⟩, N.procs,
    fun s n h => ?_, fun s i r n h => ?_, ⟨N.once.1, ?_⟩, fun _ => .inl, fun z h => .inl ((List.mem_cons.1 h).resolve_left nofun), fun r' z h => ?_⟩
  · obtain rfl := List.mem_singleton.1 hx
    exact new_apart N (steady_later.used _ _) nb List.mem_cons_self rfl (unread N (x := .inr k.nonces) lt rfl (lt_irrefl _))
  · obtain ⟨h1, e, h2, h3, h4⟩ := N.made s n h; exact ⟨h1, e, h2, List.mem_cons_of_mem _ h3, h4⟩
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨h1, h2, y, h3, h4⟩ := N.given s i r n h; exact ⟨h1.trans (Nat.lt_succ_self _), h2, y, List.mem_cons_of_mem _ h3, h4⟩
    · cases List.mem_singleton.1 h; exact ⟨Nat.lt_succ_self _, lt, _, List.mem_cons_self, rfl⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨N.once.2, List.nodup_singleton _, fun a ha b hb => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    obtain rfl := List.mem_singleton.1 hb
    exact (N.given _ _ _ _ hx).1.ne
  · rcases List.mem_cons.1 h with e | h
    · cases e; exact ⟨.inr k.nonces, Nat.lt_succ_self _, lt, rfl⟩
    · obtain ⟨y, h1, h2⟩ := N.own r' z h
      exact ⟨y, by rcases y with y | y; exacts [h1, lt_trans h1 (Nat.lt_succ_self _)], h2⟩
theorem middle_enrol (m : Mirror D ω k t B) {i r h v w} (g : Did' D.u τ ω w (shim D.zero (.inl ⟨.enrol i r, h⟩) k) B t (v, k') B' t₁) :
    Middle D k t k' B' t₁ := by
  have fin {x : ℕ} {k₀} (ed : Edits k k₀) (sn : k₀.seen = k.seen) (e : k' = { k₀ with helpers := k.helpers + x }) (e' : t₁ = t)
      (l : B'.s.batches.length = B.s.batches.length + x ∧ B'.s.nonces.length = B.s.nonces.length) : Middle D k t k' B' t₁ :=
    .of m ed e (e' ▸ fun _ h => h) l (fun _ h => .inl (sn ▸ h)) (e' ▸ fun _ => .inl) (e' ▸ fun _ _ h => h)
  rcases did_ite g with ⟨-, g⟩ | ⟨-, g⟩
  · obtain ⟨q, rfl, rfl⟩ := serves_pure.1 g; cases q; exact fin (x := 0) (.refl _) rfl rfl rfl ⟨rfl, rfl⟩
  obtain ⟨y, g₀, q⟩ := serves_map.1 g
  cases q
  clear g
  have g := g₀
  rw [serve_moves] at g
  simp only [Play.shim] at g
  split_ifs at g with no sh lt
  · obtain ⟨rfl, rfl, rfl⟩ := serves_pure.1 g; exact fin (x := 0) (.refl _) rfl (by simp) rfl ⟨rfl, rfl⟩
  · obtain ⟨has, B₁, t₂, g1, g2⟩ := serves_bind.1 g
    obtain ⟨rfl, rfl, rfl⟩ := serves_pure.1 g2
    obtain ⟨x, g3, rfl⟩ := serves_map.1 g1
    obtain ⟨rfl, e1, ⟨rfl, e2⟩ | ⟨rfl, -, e2⟩⟩ := did_start (serves_call.1 g3)
    · exact fin (x := 0) (.refl _) rfl (by simp) rfl ⟨by rw [e2]; rfl, by rw [e1]⟩
    · exact fin (x := 1) (.put k i r ⟨[], 0, []⟩) rfl (by simp [sh, Notes.put]) rfl ⟨e2, by rw [e1]⟩
  · obtain ⟨rfl, rfl, rfl⟩ := serves_pure.1 g; exact fin (x := 0) (.refl _) rfl (by simp) rfl ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl, rfl⟩ := serves_pure.1 g
    by_cases st : (i, r) ∈ k.stored
    · exact fin (x := 0) (.put k i r ⟨[], 0, []⟩) rfl (by simp [sh, st, Notes.put]) rfl ⟨rfl, rfl⟩
    · exact fin (x := 0) (.refl _) rfl (by simp [st]) rfl ⟨rfl, rfl⟩
theorem tidy_model {mv h v} (g : Did' D.u τ ω .none (shim D.zero (.inl ⟨.model mv, h⟩) k) B t (v, k') B' t₁) : Tidy D.u k B t k' B' t₁ := by
  have q : (Play.shim blank D.zero (.model mv) k.toBook).Calls hum 0 ∧
      Leaves (fun y => ∃ l, y.2.2 = { k.toBook with stored := l }) (Play.shim blank D.zero (.model mv) k.toBook) := by
    obtain ⟨mv, f⟩ := mv
    cases mv <;> first
      | exact f.elim
      | exact ⟨hum_seq rfl fun _ => trivial, fun _ => ⟨_, rfl⟩⟩
      | exact ⟨hum_seq rfl fun _ => trivial, fun v => by cases v <;> exact ⟨_, rfl⟩⟩
  have hu := hush_serve (F := fun _ => False) spots_none (quiet_moves q.1).map g
  obtain ⟨y, g₀, e⟩ := serves_map.1 g
  cases e
  obtain ⟨l, e⟩ := served_leaves (leaves_via q.2 _) g₀
  exact .of hu (by rw [e]; exact { Edits.refl k with }) rfl nofun
theorem did_toParty {α : Type} {w x fits room} {f : α → Steps c (Except Abort Bytes × Notes c)} {v}
    (g : Did' D.u τ ω w (toParty k x fits room f) B t (v, k') B' t₁) :
    Tidy D.u k B t k' B' t₁ ∧ (∀ z, x = some z → ¬ (fits ∧ room z)) ∨ ∃ z, x = some z ∧ Did' D.u τ ω w (f z) B t (v, k') B' t₁ := by
  unfold toParty at g
  split at g
  · rcases did_ite g with ⟨a, g⟩ | ⟨-, g⟩
    · exact .inl ⟨tidy_end g (.refl _) rfl, fun _ _ h => a h.1⟩
    rcases did_ite g with ⟨-, g⟩ | ⟨a, g⟩
    exacts [.inr ⟨_, rfl, g⟩, .inl ⟨tidy_end g (.refl _) rfl, fun _ e h => by cases e; exact a h.2⟩]
  · exact .inl ⟨tidy_end g (.refl _) rfl, nofun⟩
theorem probes_round {n b h} : Digs D.u τ (fun _ => False) (probes D.zero k (.inl ⟨.round n b, h⟩)) := by
  simp only [probes]
  split <;> (try split_ifs) <;> (try split) <;> (try split) <;> first | exact .pure _ | exact .probe _ _ _
theorem middle (m : Mirror D ω k t B) {q : Query c} {v a} (g0 : Go D.u τ (probes D.zero k q) t a t₀)
    (g : Go D.u τ (served ω D.zero k q B) t₀ ((v, k'), B') t₁) (nb : ¬ t₁.bad) : Middle D k t k' B' t₁ := by
  have tidy (e : t = t₀) (T : Tidy D.u k B t₀ k' B' t₁) : Middle D k t k' B' t₁ := .tidy m (F := fun _ => False) (e ▸ .refl t) T nofun
  rcases q with ⟨_ | _ | ⟨n, b⟩ | ⟨n, b⟩ | _ | _ | ⟨i, r, b⟩ | _ | _ | _, h⟩ | z | z | z
  · exact tidy (go_pure.1 g0).2 (tidy_model g)
  · obtain rfl := (go_pure.1 g0).2; exact middle_start m g nb
  · refine .tidy m (probes_round _ _ _ g0) ((did_toParty g).elim (·.1) fun ⟨e, he, g⟩ => tidy_round he (fun hs => ?_) g) nofun
    obtain ⟨_, _, -, -, -, -, h5, -⟩ := (m.good _ (.refl _)).procs.ok n e he
    rw [(h5 (.inr hs)).2]; rfl
  · exact tidy (go_pure.1 g0).2 ((did_toParty g).elim (·.1) fun ⟨e, he, g⟩ => tidy_handOff he g)
  · obtain rfl := (go_pure.1 g0).2; exact middle_enrol m g
  · obtain rfl := (go_pure.1 g0).2; exact middle_nonce m g nb
  · simp only [probes] at g0
    split at g0
    swap; · exact tidy (go_pure.1 g0).2 ((did_toParty g).elim (·.1) fun ⟨e, he, g⟩ => (tidy_take g).1)
    rename_i z q rid shown given f hz hq
    rcases go_ite.1 g0 with ⟨⟨c1, c2, c3, c4, c5, c6⟩, g0⟩ | ⟨-, g0⟩
    swap; · exact tidy (go_pure.1 g0).2 ((did_toParty g).elim (·.1) fun ⟨e, he, g⟩ => (tidy_take g).1)
    rcases did_toParty g with ⟨-, no⟩ | ⟨z', hz', g⟩
    · exact absurd ⟨c1, c2⟩ (no z hz)
    obtain rfl : z = z' := Option.some.inj (hz.symm.trans hz')
    refine .tidy m (F := (· = (label "label", [ofFn (dig r), rid, q.bytes, shown]))) ((?_ : Digs D.u τ _ _) _ _ _ g0) (tidy_take g).1
      fun _ e => e ▸ (tidy_take g).2 _ _ _ _ _ hq c3 c4 c5 c6
    split
    · exact .bind (.use fun _ e => (Spot.dig.inj e).symm) fun _ => .bind (.mapM (fun _ => .macOf _ _) _) fun _ => .probe _ _ _
    · exact .pure _
  · exact tidy (go_pure.1 g0).2 ((did_toParty g).elim (·.1) fun ⟨e, he, g⟩ => tidy_round1 g)
  · exact tidy (go_pure.1 g0).2 ((did_toParty g).elim (·.1) fun ⟨e, he, g⟩ => tidy_round2 he g)
  · exact tidy (go_pure.1 g0).2 ((did_toParty g).elim (·.1) fun ⟨e, he, g⟩ => tidy_round3 he g)
  · exact tidy (go_pure.1 g0).2 (did_hashed g).1
  · refine tidy (go_pure.1 g0).2 ?_
    have hu := hush_serve (F := fun _ => False) (j := false) spots_none (Prog.Calls.call_zero rfl 0).map g
    obtain ⟨_, -, e⟩ := serves_map.1 g
    cases e; exact .of hu (.refl _) rfl nofun
  · exact tidy (go_pure.1 g0).2 (tidy_stream g)
theorem solid_served {q : Query c} {y} (S : Solid ω B) (g : Go D.u τ (served ω D.zero k q B) t₀ (y, B') t₁) :
    Solid ω B' ∧ B.T.Le B'.T ∧ B.C.Le B'.C ∧ Extends B.s B'.s := by
  unfold served at g
  split at g
  swap; · exact solid_serve S g
  unfold streamAt at g
  dsimp only at g
  split at g
  · obtain ⟨⟨a, B₁⟩, _, g1, g2⟩ := go_bind.1 g
    obtain ⟨_, _, -, g3⟩ := go_bind.1 g2
    obtain ⟨q, -⟩ := go_pure.1 g3; cases q
    exact ⟨(S.back g1).1, (back_under g1).1, (back_under g1).2.1, (S.back g1).2⟩
  · obtain ⟨⟨⟨a, k₁⟩, B₁⟩, _, g1, g2⟩ := go_bind.1 g
    obtain ⟨_, _, -, g3⟩ := go_bind.1 g2
    cases a with
    | some a => obtain ⟨q, -⟩ := go_pure.1 g3; cases q; exact solid_serve S g1
    | none => obtain ⟨_, -, q⟩ := go_map.1 g3; cases q; exact solid_serve S g1
theorem num_step {q : Query c} {v} (m : Mirror D ω k t B) (g : Go D.u τ (step ω D.zero q (k, B)) t (v, k', B') t') (nb : ¬ t'.bad) :
    Shared D ω k t B k' t' B' := by
  have later := steady_later.step _ _ _ _ _ _ _ g
  obtain ⟨_, t₀, g0, g⟩ := go_bind.1 g
  obtain ⟨⟨⟨v₁, k₁⟩, B₁⟩, t₁, g1, g⟩ := go_bind.1 g
  obtain ⟨_, t₂, g2, g⟩ := go_bind.1 g
  obtain ⟨_, t₃, g3, g⟩ := go_bind.1 g
  obtain ⟨e, rfl⟩ := go_pure.1 g
  obtain ⟨rfl, rfl, rfl⟩ : v = v₁ ∧ k' = k₁ ∧ B' = B₁ := by cases e; exact ⟨rfl, rfl, rfl⟩
  obtain rfl := go_note.1 g2
  obtain rfl := go_flag.1 g3
  obtain ⟨nb₁, short⟩ := not_or.1 nb
  have M := middle m g0 g1 nb₁
  have S := solid_served m.solid g1
  have sn : ∀ y ∈ k'.seen, y.2 = D.u (.dig y.1) ∧ Spot.dig y.1 ∈ t₁.read := fun y hy =>
    (M.seen y hy).elim (fun h => ⟨(m.seen y h).1, later.read.subset (m.seen y h).2⟩) id
  refine ⟨⟨later.keeps m.numbered.apart nb, ⟨fun s hs => ?_, not_le.1 short⟩, M.procs, M.made, M.given, M.once, M.own⟩, S.1, fun z hz => ?_, sn,
    M.counts, M.widens.stable m.numbered.owned, M.widens, later, S.2⟩
  · obtain ⟨l, e⟩ := M.widens.strange
    rw [← e] at hs
    rcases List.mem_append.1 hs with h | h
    · exact later.named.subset (m.numbered.strange.1 h)
    · exact List.mem_append_right _ (by rw [← e, List.drop_left]; exact h)
  · rcases M.noted z hz with h | h
    · exact M.widens.seen.subset (m.noted z h)
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
      rw [← (sn y hy).1]; exact hy
end Refine.GyreHelpedBatch.Play.Hashed
