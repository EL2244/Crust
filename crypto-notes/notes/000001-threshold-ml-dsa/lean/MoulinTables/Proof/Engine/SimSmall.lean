import MoulinTables.Proof.Engine.SimEngine

/-! # Calls of `Hash`, the key, the known streams and salts -/
noncomputable section
namespace MoulinTables.Run.Over.Quiet
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame
open MoulinCores (coupled_maps)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {N : ℕ} {X : F.Rules C C'} {key : Key} {ε : ℝ}
variable {g : (z : Z F C C') → ZV F C C' z} {s₁ : Pair} {f f' : (F.setting C C').Func} {ρ : F.Dg → Option F.Rounds}

theorem agree_look (z) : Agree N X g key (.hash z) := by
  rintro ⟨s, f, ρ⟩ ⟨c, W, V⟩ R
  have m : serveWire (C := C) (C' := C') N key (relay (.inr (.hash z))) (W, V) = (·, W, V) <$> look (.hash z) := by
    rw [serveWire_move, moveBy, outer, via_map]; exact congrArg _ (via_call ..)
  simp only [lateLeft, left, turnBy, right, Copy.move, serveRuns_map, serveRuns_look, serveWire_map, Functor.map_map]
  erw [m, serveRuns_look]
  rw [Functor.map_map, Functor.map_map, fixed_map, fixed_map]
  exact coupled_maps _ fun _ _ => ⟨rfl, R⟩

/-! ## The known streams -/
def named (f : (F.setting C C').Func) (k : F.Dg → F.Streams) : (F.setting C C').Func := { f with known := some (f.known.getD fun _ => k) }
theorem named_streams (S : Sound X s₁ f ρ) (k) {rid} (h : (ρ rid).isSome) (P) : (named f k).streams P rid = f.streams P rid := by
  obtain ⟨k', hk⟩ := Option.isSome_iff_exists.1 (S.touched rid h)
  simp only [Func.streams, named, hk, Option.getD_some]
theorem named_under (S : Sound X s₁ f ρ) (k) {rid} (h : (ρ rid).isSome) : under (named f k) rid = under f rid := by
  simp only [Frame.under, named_streams S k h]; rfl
theorem sound_named (S : Sound X s₁ f ρ) (k) : Sound X s₁ (named f k) ρ :=
  { S with
    touched := fun _ _ => rfl
    even := fun P rid => by
      rcases hk : f.known with _ | k'
      · rw [Frame.under, dif_pos ⟨P⟩]; simp only [Func.streams, named, hk, Option.getD_none, Option.getD_some]
      · rw [show named f k = f by rw [named, hk, Option.getD_some, ← hk]]; exact S.even P rid
    salt := fun j h => let ⟨a, _, b⟩ := S.salt j h; ⟨a, rfl, b⟩
    passed := fun j m out e => by
      obtain ⟨rid, D, y, got, a, b⟩ := S.passed j m out e
      exact ⟨rid, D, y, got, a, by rw [named_streams S k (S.request rid D a).1]; exact b⟩ }
theorem agree_named (k) : Agree N X g key (.fix k) := by
  rintro ⟨s, f, ρ⟩ ⟨c, W, V⟩ R
  refine Coupled.pure ⟨rfl, ?_⟩
  show Rel X g key ({ s with fixed := True }, named f k.src, ρ) ({ c with func := named c.func k.src }, W, V)
  exact {
    rounds := R.rounds, salts := R.salts, runs := R.runs, sound := sound_named R.sound _, copy := sound_named R.copy _
    twin := { R.twin with
      known := by simp only [named, show f.known = c.func.known from R.twin.known]
      link := fun rid h => by rw [named_under R.sound _ h, named_under R.copy _ h]; exact R.twin.link rid h }
    noted := { R.noted with
      fixed := ⟨fun _ => rfl, fun _ => trivial⟩
      runs := fun j m rid o e => by
        obtain ⟨a, b, B, u, v, z⟩ := R.noted.runs j m rid o e
        exact ⟨a, b, B, u, v, by rw [named_streams R.sound _ (R.sound.request rid B u).1]; exact z⟩ }
    secrets := { R.secrets with values := fun rid a h => by rw [named_under R.sound _ h]; exact R.secrets.values rid a h }
    desks := { R.desks with
      named := fun y n h => by
        obtain ⟨rid, a, B, d, z, u, e, v, w⟩ := R.desks.named y n h
        exact ⟨rid, a, B, d, z, u, e, v, by rw [named_under R.copy _ (R.sound.request rid B e).1]; exact w⟩ } }

/-! ## Salts -/
def salted (f : (F.setting C C').Func) (j : p.Party) (a : F.Dg) : (F.setting C C').Func :=
  { f with count := update f.count j (f.count j + 1), salt := update f.salt j (some a), stood := update f.stood j f.store }
theorem sound_salted (h : Sound X s₁ f ρ) {j} (hj : j ∉ C ∧ f.known.isSome) (hs : ∃ ring, f.store = storeOf s₁ ring) (a : F.Dg) :
    Sound X s₁ (salted f j a) ρ :=
  { h with
    salt := fun l e => by
      by_cases hl : l = j
      · subst hl; exact ⟨hj.1, hj.2, h.later _ _ (by simp [salted]), hs⟩
      · simpa [salted, hl] using h.salt l (by simpa [salted, hl] using e)
    later := fun l m e => h.later l m (by
      by_cases hl : l = j
      · subst hl; simp only [salted, update_self] at e; omega
      · simpa [salted, hl] using e) }
theorem agree_draw (j) : Agree N X g key (.draw j) := by
  rintro ⟨s, f, ρ⟩ ⟨c, W, V⟩ R
  have ck : c.key = s.desk.book.key := R.desks.copy.2
  simp only [lateLeft, left, turnBy, right, Copy.move, ck]
  split_ifs with h
  · exact Coupled.pure ⟨rfl, R⟩
  have k : f.known = c.func.known := R.twin.known
  have u : serveRuns X (port ((F.runPorts C C').draw j)) f = port (user X.profile (.draw j) f) := serveRuns_user f _
  simp only [serveRuns_map, serveWire_map, serveWire_inner, Functor.map_map, u, user]
  by_cases hj : j ∉ C ∧ f.known.isSome
  swap
  · rw [if_neg hj, if_neg (k ▸ hj)]
    refine Coupled.pure ⟨rfl, ?_⟩
    have := R; rw [← ck]; exact this
  rw [if_pos hj, if_pos (k ▸ hj)]
  simp only [port_map, port_sample, Functor.map_map, fixed_map, fixed_sample]
  refine coupled_maps _ fun a _ => ⟨rfl, ?_⟩
  rw [← ck]
  show Rel X g key ({ s with salts := update s.salts j (s.salts j + 1) }, salted f j a, ρ)
    ({ c with func := salted c.func j a, salts := update c.salts j (c.salts j + 1) }, W, V)
  obtain ⟨ring, e₁, e₂⟩ : ∃ ring, f.store = storeOf key.2 ring ∧ c.func.store = storeOf 0 ring :=
    R.twin.store.resolve_left fun e => (R.noted.key.2 h).2 e.1
  have cnt : f.count = c.func.count := R.twin.count
  have slt : s.salts = f.count := R.noted.salts
  exact {
    rounds := R.rounds, runs := R.runs
    salts := by show update c.salts j _ = update s.salts j _; rw [show c.salts = s.salts from R.salts]
    sound := sound_salted R.sound hj ⟨_, e₁⟩ a
    copy := sound_salted R.copy (k ▸ hj) ⟨_, e₂⟩ a
    twin := { R.twin with
      count := by show update f.count j _ = update c.func.count j _; rw [cnt]
      salt := by show update f.salt j _ = update c.func.salt j _; rw [show f.salt = c.func.salt from R.twin.salt]
      stood := fun l k y => by
        show (update f.stood j f.store l k y).isSome = (update c.func.stood j c.func.store l k y).isSome
        by_cases hl : l = j
        · subst hl
          rw [update_self, update_self, e₁, e₂]
          cases k <;> first | exact y.elim | (simp only [storeOf]; split_ifs <;> rfl)
        · rw [update_of_ne hl, update_of_ne hl]; exact R.twin.stood l k y }
    noted := { R.noted with
      key := ⟨fun e => (h e).elim, R.noted.key.2⟩
      salts := by show update s.salts j _ = update f.count j _; rw [slt]
      runs := fun l m rid o e => (R.noted.runs l m rid o e).imp_left fun a => a.trans (by
          show f.count l ≤ update f.count j _ l
          by_cases hl : l = j
          · subst hl; simp
          · simp [hl]) }
    secrets := { R.secrets with }
    desks := { R.desks with } }

/-! ## The key -/
theorem fold_put (v : F.R.Slot × Entry → F.words.R) (hv : ∀ i, v i ∈ F.words.alg.range) (ring : F.R.Slot × Entry → p.Party → F.words.R)
    (l : List (F.R.Slot × Entry)) (hl : l.Nodup) (t : (F.setting C C').Store) (ht : ∀ i ∈ l, t (.ring 16) i = none) :
    l.foldl (fun t i => t.put (.ring 16) i (v i) (F.words.pts.fill (F.words.slot i.1) C'.1 (v i) (ring i))) t = update t (.ring 16)
      fun i => if i ∈ l then some (v i, F.words.pts.fill (F.words.slot i.1) C'.1 (v i) (ring i)) else t (.ring 16) i := by
  induction l generalizing t with
  | nil => simp
  | cons i l ih =>
    have sh := (fills _ _ F.words.pts _ (F.words.isSlot i.1) C'.1 (v i) (ring i)).1
    rw [C'.2] at sh
    rw [List.foldl_cons, Store.put, if_pos ⟨ht i List.mem_cons_self, hv i, sh⟩, ih (List.nodup_cons.1 hl).2]
    · rw [update_idem]
      refine congrArg _ (funext fun k => ?_)
      rw [update_self]
      by_cases a : k ∈ l
      · simp [a]
      · by_cases b : k = i
        · subst b; simp [a]
        · simp [a, b]
    · intro k hk
      have ne : k ≠ i := by rintro rfl; exact (List.nodup_cons.1 hl).1 hk
      simpa [ne] using ht k (List.mem_cons_of_mem _ hk)
theorem fold_store (s : Pair) (ring : F.R.Slot × Entry → p.Party → F.words.R) : univ.toList.foldl (fun t (i : F.R.Slot × Entry) =>
    Store.put (G := F.setting C C') t (.ring 16) i ((Sum.elim s.1 s.2 i.2 : ℤ) : F.words.R)
      (F.words.pts.fill (F.words.slot i.1) C'.1 ((Sum.elim s.1 s.2 i.2 : ℤ) : F.words.R) (ring i))) (fun _ _ => none) = storeOf s ring := by
  rw [fold_put _ (fun i => intCast_mem _ _) ring _ (nodup_toList _) _ fun _ _ => rfl]
  funext k i
  cases k
  case ring n =>
    by_cases h : n = 16
    · subst h; simp [storeOf]
    · rw [update_of_ne (by simpa using h), storeOf, if_neg h]
  all_goals exact i.elim
theorem serve_stores (v : F.R.Slot × Entry → F.words.R) (y : F.R.Slot × Entry → p.Party → F.words.R) (l : List (F.R.Slot × Entry)) :
    serveRuns X (l.forM fun i => port ((F.runPorts C C').store i (v i) (y i))) f =
      pure ((), { f with store := l.foldl (fun t i => t.put (.ring 16) i (v i) (y i)) f.store }) := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    rw [List.forM_eq_forM, List.forM_cons, serveRuns_bind, ← List.forM_eq_forM]
    erw [serveRuns_user]
    exact ih
theorem agree_key (nm ring) : Agree N X g key (.key nm ring) := by
  rintro ⟨s, f, ρ⟩ ⟨c, W, V⟩ R
  have ck : c.key = s.desk.book.key := R.desks.copy.2
  have kd : c.keyed ↔ s.desk.book.keyed := R.desks.copy.1
  simp only [lateLeft, left, turnBy, right, Copy.move]
  by_cases h : s.desk.book.keyed
  · rw [if_pos h, if_pos (kd.2 h), ck]; exact Coupled.pure ⟨rfl, R⟩
  rw [if_neg h, if_neg (mt kd.1 h)]
  have b : W.book = { s.desk.book with made := W.book.made } := R.desks.book
  have none' : s.desk.book.key = none := by_contra fun e => h (R.noted.key.2 e).1
  obtain ⟨st, no⟩ := R.noted.key.1 none'
  have st : f.store = fun _ _ => none := st
  have full (s : Pair) (ring) : storeOf (F := F) (C := C) (C' := C') s ring ≠ fun _ _ => none := fun a => by
    have := congrFun (congrFun a (.ring 16)) (default, .inl 0)
    simp [storeOf] at this
  have st' : c.func.store = fun _ _ => none := (R.twin.store.resolve_right fun ⟨r, a, _⟩ => by
    have := congrFun (congrFun (a.symm.trans st) (.ring 16)) (default, .inl 0)
    simp [storeOf] at this).2
  have no' (j) : c.func.salt j = none := (congrFun R.twin.salt j).symm.trans (no j)
  generalize hk : (if KeyTest key.2 then some key.pub else none) = k
  have m : fixed g (serveWire (C := C) (C' := C') N key (ideal' .key) (W, V)) =
      .pure (k, { W with book := { W.book with key := k, keyed := True } }, V) := by
    have e : Book.step C C'.1 N .key W.book = (fun k => (k, { W.book with key := k, keyed := True })) <$> vault .key := by
      have a : W.book.key = none := by rw [b]; exact none'
      have a' : ¬ W.book.keyed := by rw [b]; exact h
      simp only [Book.step, a, if_neg a']
    rw [ideal', serveWire_map, serveWire_move, moveBy, if_pos (by trivial), booked, e, ← hk]
    simp only [serve_map, vault, serve_call, Stays, if_true, Vault.answer, bind_map_left, outer, via_bind, via_sample, _root_.map_bind]
    rw [fixed_bind, fixed_sample]
    exact PMF.pure_bind ..
  have pub : ∀ x, k = some x → x = key.pub := fun x e => by rw [← hk] at e; split_ifs at e; exact (Option.some.inj e).symm
  have e₂ := fold_store (C := C) (C' := C') 0 (ring k)
  have z (i : Entry) : ((Sum.elim (0 : Pair).1 (0 : Pair).2 i : ℤ) : F.words.R) = 0 := by cases i <;> simp
  simp only [z] at e₂
  have sound {s₁} {u : (F.setting C C').Func} (a : Sound X s₁ u ρ) (no : ∀ j, u.salt j = none) (t) : Sound X s₁ { u with store := t } ρ :=
    { a with salt := fun j e => by rw [show _ = u.salt j from rfl, no] at e; cases e }
  have desks (u : (F.setting C C').Func) (hu : u.records = f.records) (u' : (F.setting C C').Func) (hu' : ∀ rid, under u' rid = under c.func rid) : Desks g key { s with
      desk := { s.desk with book := { s.desk.book with key := k, keyed := True } }
      mine := fun j => { s.mine j with
        s₁ := fun t l => F.R.ptsQ.fill (F.R.lanes.x t) C'.1 (key.2.1 l) ((nm k).s₁ t · l) j
        gram := fun i => F.R.ptsL.fill 0 C'.1 (F.R.up (Row.three.gain * gram key.2 i)) ((nm k).gram i) j } } u
      { c with keyed := True, key := k, named := nm k, func := u' } { W with book := { W.book with key := k, keyed := True } } V :=
    { R.desks with
      book := congrArg (fun B : Book p => { B with key := k, keyed := True }) b
      copy := ⟨Iff.rfl, rfl⟩, pub
      key := fun _ _ => ⟨fun _ _ => rfl, fun _ => rfl⟩
      keyNamed := fun n e => (h (R.desks.keyNamed n e).1).elim
      named := by rw [hu]; simp only [hu']; exact R.desks.named
      held := fun j y e => ((R.desks.held j y e).1 none').elim }
  rw [serveWire_bind, _root_.map_bind, fixed_bind, m, PMF.pure_bind]
  simp only [serveWire_pure, st', e₂]
  rcases k with _ | k
  · refine Coupled.pure ⟨rfl, ?_⟩
    exact {
      rounds := R.rounds, salts := R.salts, runs := R.runs, sound := R.sound, copy := R.copy, twin := R.twin
      noted := { R.noted with key := ⟨fun _ => ⟨st, no⟩, fun e => (e rfl).elim⟩, keyed := fun j m e => (R.noted.keyed j m e none').elim }
      secrets := { R.secrets with }, desks := desks f rfl _ fun _ => rfl }
  · simp only [Option.isSome_some, if_true, serveRuns_bind, serve_stores, pure_bind, serveRuns_pure, st, coefficient, fold_store]
    refine Coupled.pure ⟨rfl, ?_⟩
    exact {
      rounds := R.rounds, salts := R.salts, runs := R.runs, sound := sound R.sound no _, copy := sound R.copy no' _
      twin := { R.twin with store := .inr ⟨_, rfl, rfl⟩ }
      noted := { R.noted with key := ⟨nofun, fun _ => ⟨trivial, full _ _⟩⟩, keyed := fun _ _ _ => nofun }
      secrets := { R.secrets with }, desks := desks _ (by rfl) _ (by intro; rfl) }
end MoulinTables.Run.Over.Quiet

namespace MoulinTables.Run
open Over.Quiet
theorem simSmall [Draws] : SimSmall := fun _ _ _ _ _ _ _ _ _ x _ h => by
  cases x <;> first | exact h.elim | exact agree_look _ | exact agree_key _ _ | exact agree_named _ | exact agree_draw _
end MoulinTables.Run
