import OutsideTables.Proof.Engine.Over.SimEngine

/-! # The key, the known streams and salts -/
noncomputable section
namespace OutsideTables.Run.Over.Quiet
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame
open MoulinTables (Name Item Row Short Dial Fp Nonce Kit prime scaled scaledSum product up widened cross KeyTest gram)
open MoulinCores (coupled_maps)
variable {p : Profile} {F : Frame p} {C : Finset p.Helper} {C' : Sets p.Helper p.h} {Cs : Finset p.Holder} {cap : ℕ} {X : F.Rules C C'} {key : Key} {ε ε' : ℝ}
variable {g : (z : Z F C C') → ZV F C C' z} {s₁ : Pair} {f f' : (F.setting C C').Func} {ρ : F.Dg → Option F.Rounds}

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
theorem agree_named (k) : Agree Cs cap X g key (.fix k) := by
  rintro ⟨s, f, ρ⟩ ⟨c, W, V⟩ R
  refine Coupled.pure (.inr ⟨rfl, ?_⟩)
  show Rel X g key ({ s with fixed := True }, named f k.src, ρ) ({ c with func := named c.func k.src }, W, V)
  exact {
    rounds := R.rounds, salts := R.salts, runs := R.runs, sound := sound_named R.sound _, copy := sound_named R.copy _
    twin := { R.twin with
      known := by simp only [named, show f.known = c.func.known from R.twin.known]
      link := fun rid h => by rw [named_under R.sound _ h, named_under R.copy _ h]; exact R.twin.link rid h }
    noted := { R.noted with
      fixed := ⟨fun _ => rfl, fun _ => trivial⟩
      runs := fun j m rid o e => by
        obtain ⟨a, b, B, u, v, pr, z⟩ := R.noted.runs j m rid o e
        exact ⟨a, b, B, u, v, pr, by rw [named_streams R.sound _ (R.sound.request rid B u).1]; exact z⟩ }
    secrets := { R.secrets with values := fun rid a h => by rw [named_under R.sound _ h]; exact R.secrets.values rid a h }
    desks := { R.desks with } }

/-! ## Salts -/
def salted (f : (F.setting C C').Func) (j : p.Helper) (a : F.Dg) : (F.setting C C').Func :=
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
theorem agree_draw (j) : Agree Cs cap X g key (.draw j) := by
  rintro ⟨s, f, ρ⟩ ⟨c, W, V⟩ R
  have ck : c.key = s.desk.book.key := R.desks.copy
  simp only [lateLeft, left, trimmed, turnBy, turn, right, Copy.move, ck]
  split_ifs with h
  · exact Coupled.pure (.inr ⟨rfl, R⟩)
  have k : f.known = c.func.known := R.twin.known
  have u : serveRuns X (port ((F.runPorts C C').draw j)) f = port (user X.profile (.draw j) f) := serveRuns_user f _
  simp only [serveRuns_map, serveWire_map, serveWire_inner, Functor.map_map, u, user]
  by_cases hj : j ∉ C ∧ f.known.isSome
  swap
  · rw [if_neg hj, if_neg (k ▸ hj)]
    refine Coupled.pure (.inr ⟨rfl, ?_⟩)
    have := R; rw [← ck]; exact this
  rw [if_pos hj, if_pos (k ▸ hj)]
  simp only [port_map, port_sample, Functor.map_map, fixed_map, fixed_sample]
  refine coupled_maps _ fun a _ => .inr ⟨rfl, ?_⟩
  rw [← ck]
  show Rel X g key ({ s with salts := update s.salts j (s.salts j + 1) }, salted f j a, ρ)
    ({ c with func := salted c.func j a, salts := update c.salts j (c.salts j + 1) }, W, V)
  obtain ⟨ring, e₁, e₂⟩ : ∃ ring, f.store = storeOf key.2 ring ∧ c.func.store = storeOf 0 ring :=
    R.twin.store.resolve_left fun e => R.noted.key.2 h e.1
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
theorem fold_put (v : Slot F.R × Entry → F.words.R) (hv : ∀ i, v i ∈ F.words.alg.range) (ring : Slot F.R × Entry → p.Helper → F.words.R)
    (l : List (Slot F.R × Entry)) (hl : l.Nodup) (t : (F.setting C C').Store) (ht : ∀ i ∈ l, t (.ring 16) i = none) :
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
theorem fold_store (s : Pair) (ring : Slot F.R × Entry → p.Helper → F.words.R) : univ.toList.foldl (fun t (i : Slot F.R × Entry) =>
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
theorem serve_stores (v : Slot F.R × Entry → F.words.R) (y : Slot F.R × Entry → p.Helper → F.words.R) (l : List (Slot F.R × Entry)) :
    serveRuns X (l.forM fun i => port ((F.runPorts C C').store i (v i) (y i))) f =
      pure ((), { f with store := l.foldl (fun t i => t.put (.ring 16) i (v i) (y i)) f.store }) := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    rw [List.forM_eq_forM, List.forM_cons, serveRuns_bind, ← List.forM_eq_forM]
    erw [serveRuns_user]
    exact ih
/-- The reply to a call for the key, and the desk after it. -/
def keyOf (key : Key) (B : Book p) : Option Public := B.key.or (if B.keyed ∨ ¬ KeyTest key.2 then none else some key.pub)
def keyDesk (key : Key) (nm : Public → p.Helper → KeyPart F.R) (W : Desk F.R) : Desk F.R := if W.book.key = none then
    { W with book := { W.book with key := keyOf key W.book, keyed := True }, key := (keyOf key W.book).elim W.key nm } else W
theorem key_move (nm) (W : Desk F.R) (V : Vault p) : fixed g (outer (move C C'.1 Cs cap key (.key nm) (W, V)) : O F C C' _) =
    .pure (keyOf key W.book, keyDesk key nm W, V) := by
  obtain ⟨B, k, n, h⟩ := W
  rcases e : B.key with _ | pk
  · by_cases kd : B.keyed
    · have : B = { B with key := none, keyed := True } := by cases B; cases e; cases (eq_true kd : _ = True); rfl
      simp only [move, booked, Book.step, e, kd, if_true, keyOf, keyDesk, Option.none_or, true_or, Option.elim_none, serve_pure, map_pure, pure_bind,
        outer_pure, fixed_pure, ← this]
    · simp only [move, booked, Book.step, e, kd, if_false, if_true, keyOf, keyDesk, Option.none_or, false_or, serve_map, vault, serve_call, Stays,
        Vault.answer, bind_map_left, outer_bind, outer_sample, outer_pure, Functor.map_map, ite_not]
      rw [fixed_bind, fixed_sample]
      exact PMF.pure_bind ..
  · simp only [move, booked, Book.step, e, Book.act, keyOf, keyDesk, Option.some_or, reduceCtorEq, if_false, serve_pure, map_pure, pure_bind,
      outer_pure, fixed_pure]
theorem agree_key (nm ring) : Agree Cs cap X g key (.key nm ring) := by
  rintro ⟨s, f, ρ⟩ ⟨c, W, V⟩ R
  have ck : c.key = s.desk.book.key := R.desks.copy
  have b : W.book = { s.desk.book with made := W.book.made } := R.desks.book
  have kk : W.book.key = s.desk.book.key := by rw [b]
  have ko : keyOf key W.book = keyOf key s.desk.book := by rw [b]; rfl
  simp only [lateLeft, left, trimmed, turnBy, turn, right, Copy.move, wired_eq, serveRuns_bind, serveRuns_map, serveRuns_outer, serveWire_bind,
    _root_.map_bind, bind_map_left, fixed_bind, serveWire_pure, map_pure, fixed_pure, ck]
  have m : fixed g (serveWire (C := C) (C' := C') Cs cap key (Frame.relay (.inr (.key nm))) (W, V)) =
      .pure (keyOf key W.book, keyDesk key nm W, V) := by rw [serveWire_move]; exact key_move nm W V
  erw [key_move, m]
  simp only [PMF.pure_bind, ko]
  rcases none' : s.desk.book.key with _ | pk
  swap
  · have e₁ : keyDesk key nm s.desk = s.desk := if_neg (by simp [none'])
    have e₂ : keyDesk key nm W = W := if_neg (by simp [kk, none'])
    rw [e₁, e₂]
    exact Coupled.pure (.inr ⟨rfl, R⟩)
  obtain ⟨st, no⟩ := R.noted.key.1 none'
  have st : f.store = fun _ _ => none := st
  have full (s : Pair) (ring) : storeOf (F := F) (C := C) (C' := C') s ring ≠ fun _ _ => none := fun a => by
    have := congrFun (congrFun a (.ring 16)) (0, .inl 0)
    simp [storeOf] at this
  have st' : c.func.store = fun _ _ => none := (R.twin.store.resolve_right fun ⟨r, a, _⟩ => full _ _ (a.symm.trans st)).2
  have no' (j) : c.func.salt j = none := (congrFun R.twin.salt j).symm.trans (no j)
  have pub : ∀ x, keyOf key s.desk.book = some x → x = key.pub := fun x e => by
    simp only [keyOf, none', Option.none_or] at e; split_ifs at e; exact (Option.some.inj e).symm
  rw [show keyDesk key nm s.desk = _ from if_pos none', show keyDesk key nm W = _ from if_pos (kk.trans none'), ko]
  generalize keyOf key s.desk.book = k at pub
  have sound {s₁} {u : (F.setting C C').Func} (a : Sound X s₁ u ρ) (no : ∀ j, u.salt j = none) (t) : Sound X s₁ { u with store := t } ρ :=
    { a with salt := fun j e => by rw [show _ = u.salt j from rfl, no] at e; cases e }
  have desks (u : (F.setting C C').Func) (hu : u.records = f.records) (c' : F.Copy C C') (hc : c'.key = k) : Desks key
      { s with desk := { s.desk with book := { s.desk.book with key := k, keyed := True }, key := k.elim s.desk.key nm }, shifts := s.shifts } u c'
      { W with book := { W.book with key := k, keyed := True }, key := k.elim W.key nm } V :=
    { R.desks with
      book := congrArg (fun B : Book p => { B with key := k, keyed := True }) b
      points := congrArg (k.elim · nm) R.desks.points, copy := hc, pub
      named := by rw [hu]; exact R.desks.named }
  rcases k with _ | k
  · refine Coupled.pure (.inr ⟨rfl, ?_⟩)
    exact {
      rounds := R.rounds, salts := R.salts, runs := R.runs, sound := R.sound, copy := R.copy, twin := R.twin
      noted := { R.noted with key := ⟨fun _ => ⟨st, no⟩, fun e => (e rfl).elim⟩, keyed := fun j m e => (R.noted.keyed j m e none').elim }
      secrets := { R.secrets with }, desks := desks f rfl c (ck.trans none') }
  · have e₂ := fold_store (C := C) (C' := C') 0 (ring k)
    have z (i : Entry) : ((Sum.elim (0 : Pair).1 (0 : Pair).2 i : ℤ) : F.words.R) = 0 := by cases i <;> simp
    simp only [z] at e₂
    simp only [serveRuns_bind, serve_stores, pure_bind, serveRuns_pure, st, st', coefficient, fold_store, e₂, map_pure, fixed_pure]
    refine Coupled.pure (.inr ⟨rfl, ?_⟩)
    exact {
      rounds := R.rounds, salts := R.salts, runs := R.runs, sound := sound R.sound no _, copy := sound R.copy no' _
      twin := { R.twin with store := .inr ⟨_, rfl, rfl⟩ }
      noted := { R.noted with key := ⟨nofun, fun _ => full _ _⟩, keyed := fun _ _ _ => nofun }
      secrets := { R.secrets with }, desks := desks _ (by rfl) _ rfl }
end OutsideTables.Run.Over.Quiet

namespace OutsideTables.Run
open Over.Quiet
theorem simSmall [Draws] : SimSmall := fun _ _ _ _ _ _ _ _ _ _ _ x _ h => by
  cases x <;> first | exact h.elim | exact agree_key _ _ | exact agree_named _ | exact agree_draw _
end OutsideTables.Run
