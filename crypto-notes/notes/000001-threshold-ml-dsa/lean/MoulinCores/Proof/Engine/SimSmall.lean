import MoulinCores.Proof.Engine.Basic
import MoulinCores.Proof.Engine.LateLeftForms
import SeedEngine.Lemmas.Main

/-! # The first state, calls of the hashes, the key, salts and failures -/
noncomputable section
namespace MoulinCores.Run
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Circuits Frame Over
namespace Small
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {N : Counts} {X : F.Rules C C'} {key : Key}

theorem sound_first (s₁ t) (T : Tab (ZV F C C')) : Sound X s₁ (first t) T where
  known := nofun
  salt := nofun
  later _ _ _ := rfl
  request := nofun
  joined := nofun
  going := nofun
  once j m m' rid h := by rcases h with h | ⟨_, h⟩ | ⟨_, _, _, h, _⟩ <;> cases h
  given := nofun
  first := nofun
  made := nofun
  holds := nofun
  own := nofun
  passed := nofun
  counted := nofun
  las := nofun

/-! ## Calls of `Hash`, and inputs that hold no request -/
theorem agree_hash (z) : Agree N X key (.hash z) := agree_of fun s f c W V y T R => by
  have e : c.desk = s.desk := congrArg (·.desk) R.front
  have a : W.Answers z ↔ s.desk.Answers z := by
    have : W.book.rounded = s.desk.book.rounded := congrArg (·.rounded) R.desks.book
    cases z <;> simp only [Desk.Answers, this]
  have l : lateLeft N X key (.hash z) (s, f) = _ := LateLeft.left_hash N X key s f z
  rw [l]
  simp only [served, lateMove, starMove, Copy.move, e]
  split_ifs with h
  · have m : serveWire (C := C) (C' := C') N key (relay (.inr (.hash z))) (W, V, y) = (fun v => (some v, W, V, y)) <$> look (.hash z) := by
      rw [serveWire_move, Draws.hash, Wire.move, if_pos (a.2 h), outer, via_map]; exact congrArg _ (via_call ..)
    simp only [serveWire_map, Functor.map_map]
    erw [m, Functor.map_map]
    exact coupled_same_map _ fun r _ g => ⟨rfl, R.grow g⟩
  · exact Coupled.pure ⟨rfl, R⟩
theorem agree_other (j x) : Agree N X key (.start j (.inr x)) := agree_of fun s f c W V y T R => by
  have l : lateLeft N X key (.start j (.inr x)) (s, f) = _ := LateLeft.left_other N X key s f j x
  rw [l]; exact Coupled.pure ⟨rfl, R⟩

/-! ## Salts -/
/-- The state after a salt is drawn. -/
def salted (f : (F.setting C C').Func) (j : p.Party) (a : F.Dg) : (F.setting C C').Func :=
  { f with count := update f.count j (f.count j + 1), salt := update f.salt j (some a), stood := update f.stood j f.store }
theorem sound_salted {s₁ f} {T : Tab (ZV F C C')} (h : Sound X s₁ f T) {j} (hj : j ∉ C ∧ f.known.isSome) (hs : ∃ short, f.store = storeOf s₁ short)
    (a : F.Dg) : Sound X s₁ (salted f j a) T :=
  { h with
    salt := fun l e => by
      by_cases hl : l = j
      · subst hl; exact ⟨hj.1, hj.2, h.later _ _ (by simp [salted]), by simp [salted], hs⟩
      · simpa [salted, hl] using h.salt l (by simpa [salted, hl] using e)
    later := fun l m e => h.later l m (by
      by_cases hl : l = j
      · subst hl; simp only [salted, update_self] at e; omega
      · simpa [salted, hl] using e)
    counted := fun _ _ z => by simpa [salted] using congrFun z j
    las := fun rid B e => let ⟨a, _, b⟩ := h.las rid B e; ⟨a, fun z => by simpa [salted] using congrFun z j, b⟩ }
theorem agree_draw (j) : Agree N X key (.draw j) := agree_of fun s f c W V y T R => by
  obtain ⟨c, f', name⟩ := c
  obtain rfl : c = s.toFront := R.front
  have l : lateLeft N X key (.draw j) (s, f) = _ := LateLeft.left_draw N X key s f j
  rw [l]
  simp only [served, lateMove, starMove, Copy.move]
  split_ifs with h
  · exact Coupled.pure ⟨rfl, R⟩
  have k : f.known = f'.known := R.twin.known
  simp only [serveWire_map, serveWire_inner, Functor.map_map, user]
  by_cases hj : j ∉ C ∧ f.known.isSome
  swap
  · rw [if_neg hj, if_neg (k ▸ hj)]; exact Coupled.pure ⟨rfl, R⟩
  rw [if_pos hj, if_pos (k ▸ hj)]
  simp only [port_map, port_sample, Functor.map_map, law_map, law_sample, PMF.map_comp]
  refine coupled_maps _ fun a _ => ⟨rfl, ?_⟩
  show Rel N X key (({ s with salts := update s.salts j (s.salts j + 1) }, salted f j a), T)
    ((⟨{ s.toFront with salts := update s.salts j (s.salts j + 1) }, salted f' j a, name⟩, W, V, y), T)
  obtain ⟨short, s₁, s₂⟩ : ∃ short, f.store = storeOf key.2.1 short ∧ f'.store = storeOf 0 short.blank := R.twin.store.resolve_left fun e => by
    obtain ⟨-, i, hi⟩ := R.names.key.2.1 h
    rw [show f.store = _ from e.1] at hi; cases hi
  have cnt : f.count = f'.count := R.twin.count
  have slt : s.salts = f.count := R.names.salts
  exact {
    tables := rfl, front := rfl, pub := R.pub
    sound := sound_salted R.sound hj ⟨_, s₁⟩ a
    copy := sound_salted R.copy (k ▸ hj) ⟨_, s₂⟩ a
    twin := { R.twin with
      count := by show update f.count j _ = update f'.count j _; rw [cnt]
      salt := by show update f.salt j _ = update f'.salt j _; rw [show f.salt = f'.salt from R.twin.salt] }
    names := { R.names with
      key := ⟨fun e => (h e).elim, R.names.key.2⟩
      salts := by show update s.salts j _ = update f.count j _; rw [slt]
      runs := ⟨fun l m n e => (R.names.runs.1 l m n e).imp_left fun a => a.trans (by
          show f.count l ≤ update f.count j _ l
          by_cases hl : l = j
          · subst hl; simp
          · simp [hl]), R.names.runs.2⟩ }
    desks := { R.desks with }
    secrets := { R.secrets with } }

/-! ## Failures -/
/-- The book with other states of items and batches. -/
def moved (B : Book p) (held : p.Party → Item p → Option Hold) (status : p.Party → ℕ → Status) : Book p := { B with held, status }
theorem rel_moved {s : F.Home C C'} {f f' name W V y T} (R : Rel N X key ((s, f), T) ((⟨s.toFront, f', name⟩, W, V, y), T)) {held status}
    (idle : ∀ l n, status l n = .idle ↔ s.desk.book.status l n = .idle) (pass : ∀ l n, status l n = .passed ↔ s.desk.book.status l n = .passed)
    (hold : ∀ l y, held l y ≠ none → s.desk.book.held l y ≠ none) :
    Rel N X key (({ s with toFront := s.book (moved s.desk.book held status) }, f), T)
      ((⟨s.book (moved s.desk.book held status), f', name⟩, { W with book := moved W.book held status }, V, y), T) := by
  have n := R.names
  exact {
    tables := rfl, front := rfl, pub := R.pub, sound := R.sound, copy := R.copy, twin := R.twin
    names := { n with
      status := ⟨fun k o rid B a l => (idle l k).not.trans (n.status.1 k o rid B a l), fun l k e => (idle l k).2 (n.status.2 l k e)⟩
      batch := fun g k e => let ⟨o, rid, B', y, a, b, l, c⟩ := n.batch g k e; ⟨o, rid, B', y, a, b, l, (pass l k).2 c⟩
      results := fun l k => ⟨(n.results l k).1.trans (pass l k).symm, (n.results l k).2⟩
      held := fun l y e => (n.held l y (hold l y e)).imp_left (pass _ _).2
      carried := fun l k r y a b c => (n.carried l k r y a ((idle l k).not.1 b) c).imp_left (pass _ _).2
      phase := fun l a s' v e => let ⟨x, y, z⟩ := n.phase l a s' v e; ⟨(pass _ _).2 x, y, fun h => (z h).imp_left (pass _ _).2⟩
      rounded := fun a => (n.rounded a).trans (and_congr_right fun _ => exists_congr fun l => (pass l _).symm) }
    desks := { R.desks with
      book := congrArg (moved · held status) R.desks.book
      passed := fun k => ⟨fun e => (R.desks.passed k).1 fun l z => e l ((pass l k).2 z),
        fun o rid B g y l a b c => (R.desks.passed k).2 o rid B g y l a b ((pass l k).1 c)⟩ }
    secrets := { R.secrets with } }
theorem step_fail (B : Book p) (n j) : Book.step C N (.act n (.fail j)) B = pure
    (if B.key.isSome ∧ B.requests[n]?.isSome ∧ B.status j n = .joined then
      (some (), moved B (B.mark j (B.held j · = some (.locked n)) .dropped).held (B.setStatus j n .failed).status) else (none, B)) := by
  simp only [Book.step]
  rcases B.key with _ | k
  · simp
  rcases B.requests[n]? with _ | r
  · simp
  simp only [Book.act, Option.isSome_some, true_and]
  split_ifs <;> rfl
theorem agree_fail (j m) : Agree N X key (.fail j m) := agree_of fun s f c W V y T R => by
  obtain ⟨c, f', name⟩ := c
  obtain rfl : c = s.toFront := R.front
  have l : lateLeft N X key (.fail j m) (s, f) = _ := LateLeft.left_fail N X key s f j m
  rw [l]
  simp only [served, lateMove, starMove, Copy.move]
  rcases s.runs j m with _ | n
  · exact Coupled.pure ⟨rfl, R⟩
  have b : W.book = graft s.desk.book W.book := R.desks.book
  have e (B : Book p) := step_fail (C := C) (N := N) B n j
  simp only [Option.elim, Front.local', e, serveWire_map]
  by_cases h : s.desk.book.key.isSome ∧ s.desk.book.requests[n]?.isSome ∧ s.desk.book.status j n = .joined
  · have e' := e W.book
    rw [if_pos (by rw [b]; exact h)] at e'
    rw [if_pos h, ideal_pure (by trivial) e' rfl]
    refine Coupled.pure ⟨rfl, ?_⟩
    have hd : W.book.held = s.desk.book.held := congrArg (·.held) b
    have st : W.book.status = s.desk.book.status := congrArg (·.status) b
    rw [show (W.book.mark j (W.book.held j · = some (.locked n)) .dropped).held = (s.desk.book.mark j (s.desk.book.held j · = some (.locked n)) .dropped).held
      from (congrArg (fun B : Book p => (B.mark j (B.held j · = some (.locked n)) .dropped).held) b :), show (W.book.setStatus j n .failed).status = (s.desk.book.setStatus j n .failed).status by simp only [Book.setStatus, st]]
    refine rel_moved R (held := (s.desk.book.mark j (s.desk.book.held j · = some (.locked n)) .dropped).held)
      (status := (s.desk.book.setStatus j n .failed).status) (fun l k => ?_) (fun l k => ?_) fun l x e => ?_
    all_goals simp only [Book.mark, Book.setStatus] at *
    iterate 2
      by_cases hl : l = j
      · subst hl
        by_cases hk : k = n
        · subst hk; simp [h.2.2]
        · simp [hk]
      · simp [hl]
    · by_cases hl : l = j
      · subst hl
        simp only [update_self] at e
        split_ifs at e with a
        · simp [a]
        · exact e
      · simpa [hl] using e
  · have e' := e W.book
    rw [if_neg (by rw [b]; exact h)] at e'
    rw [if_neg h, ideal_pure (by trivial) e' rfl]
    exact Coupled.pure ⟨rfl, R⟩

/-! ## The key -/
theorem fold_put (v : F.Position × Entry → F.short.R) (hv : ∀ i, v i ∈ F.short.alg.range) (short : F.Position × Entry → p.Party → F.short.R)
    (l : List (F.Position × Entry)) (hl : l.Nodup)
    (t : (F.setting C C').Store) (ht : ∀ i ∈ l, t (.short ⟨16, by omega⟩) i = none) :
    l.foldl (fun t i => t.put (.short ⟨16, by omega⟩) i (v i) (F.short.pts.fill (F.short.slot i.1) C'.1 (v i) (short i))) t = update t (.short ⟨16, by omega⟩)
      fun i => if i ∈ l then some (v i, F.short.pts.fill (F.short.slot i.1) C'.1 (v i) (short i)) else t (.short ⟨16, by omega⟩) i := by
  induction l generalizing t with
  | nil => simp
  | cons i l ih =>
    have sh := (fills _ _ F.short.pts _ (F.short.isSlot i.1) C'.1 (v i) (short i)).1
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
theorem fold_store (s₁ : Vec 5 ℤ) (short : F.Position × Entry → p.Party → F.short.R) : univ.toList.foldl (fun t (i : F.Position × Entry) =>
    Store.put (G := F.setting C C') t (.short ⟨16, by omega⟩) i (F.short.alg (s₁ i.2))
      (F.short.pts.fill (F.short.slot i.1) C'.1 (F.short.alg (s₁ i.2)) (short i))) (fun _ _ => none) = storeOf s₁ ⟨short, none⟩ := by
  rw [fold_put _ (fun i => ⟨_, rfl⟩) short _ (nodup_toList _) _ fun _ _ => rfl]
  funext k i
  rcases k with _ | _ | _ | n | _ | _ | _ | _
  case low => rw [update_of_ne (by simp)]; rfl
  case high => rw [update_of_ne (by simp)]; rfl
  case short =>
    by_cases h : n = ⟨16, by omega⟩
    · subst h; simp [storeOf]
    · rw [update_of_ne (by simpa using h), storeOf, if_neg fun e => h (Fin.ext e)]
  all_goals exact i.elim
theorem agree_key (named short) : Agree N X key (.key named short) := agree_of fun s f c W V y T R => by
  obtain ⟨c, f', name⟩ := c
  obtain rfl : c = s.toFront := R.front
  have l : lateLeft N X key (.key named short) (s, f) = _ := LateLeft.left_key N X key s f named short
  rw [l]
  simp only [served, lateMove, starMove, Copy.move]
  by_cases h : s.desk.book.keyed
  · simp only [if_pos h]; exact Coupled.pure ⟨rfl, R⟩
  have b : W.book = graft s.desk.book W.book := R.desks.book
  have none' : s.desk.book.key = none := by_contra fun e => h (R.names.key.2.1 e).1
  obtain ⟨st, cnt⟩ := R.names.key.1 none'
  have ord : s.orders = [] := R.names.key.2.2 none'
  have st' : f'.store = fun _ _ => none := (R.twin.store.resolve_right fun ⟨short, a, _⟩ => by
    have := congrFun (congrFun (a.symm.trans st) (.short ⟨16, by omega⟩)) (default, (0 : Entry))
    simp [storeOf] at this).2
  have noAt {n o rid B} : ¬ At s f name n o rid B := fun a => by have := a.1; rw [ord] at this; cases this
  have e : Book.step C N .key W.book = (fun k => (k, { W.book with key := k, keyed := True })) <$> vault .key :=
    if_neg (by rw [b]; exact h)
  simp only [if_neg h, serveWire_bind, ideal_vault (by trivial) e rfl fun _ => rfl, Vault.answer, bind_map_left, serveWire_pure, _root_.map_bind,
    map_pure, law_sample_bind]
  erw [PMF.pure_bind]
  refine Coupled.pure ⟨rfl, ?_⟩
  have e₁ : LateLeft.stored key f short univ.toList = storeOf key.2.1 ⟨short, none⟩ := by rw [LateLeft.stored, st]; exact fold_store _ _
  have e₂ := fold_store (C := C) (C' := C') 0 short
  simp only [Pi.zero_apply, Int.cast_zero, map_zero] at e₂
  have sound {s₁} {g : (F.setting C C').Func} (a : Sound X s₁ g T) (no : ∀ j, g.salt j = none) (zero : g.count = 0) (t) :
      Sound X s₁ { g with store := t } T :=
    { a with
      salt := fun j e => by rw [show _ = g.salt j from rfl, no] at e; cases e
      las := fun rid B e => ((a.las rid B e).2.1 zero).elim }
  have no' (j) : f'.salt j = none := (congrFun R.twin.salt j).symm.trans (cnt j).2
  simp only [e₁, st', e₂]
  generalize hk : (if KeyTest key.2.1 then some key.pub else none) = k
  have pub : ∀ x, k = some x → x = key.pub := fun x e => by rw [← hk] at e; split_ifs at e; exact (Option.some.inj e).symm
  have desks (g : (F.setting C C').Func) (hg : g.records = f.records) : Desks { s with
      toFront := { s.book { s.desk.book with key := k, keyed := True } with named } } g name { W with book := { W.book with key := k, keyed := True } } := {
    book := congrArg (fun B : Book p => { B with key := k, keyed := True }) b
    marks := R.desks.marks, tested := R.desks.tested, tries := R.desks.tries
    made := by have := R.desks.made; simp only [At, hg] at this ⊢; exact this
    started := by have := R.desks.started; simp only [At, hg] at this ⊢; exact this
    entered := by have := R.desks.entered; simp only [At, hg] at this ⊢; exact this
    key := fun x e => (h (R.desks.key x e).1).elim
    passed := fun n => ⟨(R.desks.passed n).1, fun o rid B _ _ _ a => (noAt ⟨a.1, a.2.1, hg ▸ a.2.2.1, a.2.2.2⟩).elim⟩
    lead := fun n o rid B _ a => (noAt ⟨a.1, a.2.1, hg ▸ a.2.2.1, a.2.2.2⟩).elim }
  rcases k with _ | k
  · exact {
      tables := rfl, front := rfl, pub := pub, sound := R.sound, copy := R.copy, twin := R.twin
      names := { R.names with key := ⟨fun _ => ⟨st, cnt⟩, fun e => (e rfl).elim, fun _ => ord⟩ }
      desks := desks f rfl
      secrets := { R.secrets with } }
  · exact {
      tables := rfl, front := rfl, pub := pub
      sound := sound R.sound (fun j => (cnt j).2) (funext fun j => (cnt j).1) _
      copy := sound R.copy no' (R.twin.count.symm.trans (funext fun j => (cnt j).1)) _
      twin := { R.twin with store := .inr ⟨⟨short, none⟩, rfl, rfl⟩ }
      names := { R.names with key := ⟨nofun, fun _ => ⟨trivial, (default, 0), by simp [storeOf]⟩, nofun⟩ }
      desks := desks _ rfl
      secrets := { R.secrets with } }
end Small
open Small

theorem simFirst : SimFirst := fun p F C C' X N key => by
  have noAt {n o rid B} : ¬ At ({} : F.Home C C') (first fun _ => (default, 0)) (fun _ => none) n o rid B := fun a => by cases a.1
  exact {
    tables := rfl, front := rfl, pub := nofun, sound := sound_first .., copy := sound_first ..
    twin := ⟨rfl, rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩, fun _ _ => rfl, fun _ => .none, fun _ => rfl, nofun⟩
    names := {
      key := ⟨fun _ => ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩, fun e => (e rfl).elim, fun _ => rfl⟩
      plain := ⟨rfl, fun _ => rfl⟩, orders := ⟨List.nodup_nil, rfl⟩, salts := rfl, named := nofun, request := nofun, unlisted := nofun
      status := ⟨fun _ _ _ _ a => (noAt a).elim, fun _ _ _ => rfl⟩
      runs := ⟨nofun, fun _ _ _ _ _ _ a => (noAt a).elim⟩
      batch := nofun, results := fun _ _ => ⟨by simp, nofun⟩, held := fun _ _ e => (e rfl).elim, carried := nofun, phase := nofun
      rounded := fun _ => ⟨nofun, fun ⟨_, _, e⟩ => by cases e⟩
      tries := ⟨by rw [show listed ({} : F.Front) = ∅ from Set.eq_empty_of_forall_notMem fun _ ⟨_, e, _⟩ => by cases e]; simp, Nat.zero_le _⟩ }
    desks := {
      book := rfl, marks := rfl, tested := rfl
      made := fun _ => ⟨nofun, fun ⟨_, _, _, _, a, _⟩ => (noAt a).elim⟩
      started := fun _ => ⟨nofun, fun ⟨_, _, _, a, _⟩ => (noAt a).elim⟩
      entered := fun _ _ => ⟨nofun, fun ⟨_, _, _, a, _⟩ => (noAt a).elim⟩
      tries := (Set.ncard_empty _).symm, key := nofun
      passed := fun _ => ⟨fun _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ _ a => (noAt a).elim⟩
      lead := fun _ _ _ _ _ a => (noAt a).elim }
    secrets := {
      nonces := fun _ _ _ _ _ a => (noAt a).elim, kits := fun _ _ _ _ _ a => (noAt a).elim, cores := fun _ _ _ _ _ _ a => (noAt a).elim
      carried := nofun, tries := fun _ _ _ _ _ _ a => (noAt a).elim, noise := fun _ _ => (if_neg nofun).symm
      rounded := fun _ _ _ _ _ _ _ a => (noAt a).elim } }
theorem simHash : SimHash := fun p F C C' X N key z l r R => by
  obtain ⟨l, T⟩ := l; obtain ⟨r, T'⟩ := r
  obtain rfl : T = T' := R.tables
  exact Coupled.map (coupled_same_map (hashed z) (g := (·, l)) (g' := (·, r))
    (R := fun a b => a.1.1 = b.1.1 ∧ Rel N X key (a.1.2, a.2) (b.1.2, b.2)) fun _ _ g => ⟨rfl, R.grow g⟩)
theorem simSmall : SimSmall := fun p F C C' X N key x _ h => by
  rcases x with z | ⟨a, b⟩ | j | ⟨j, o | o⟩ | ⟨j, n⟩ | ⟨j, n⟩ | ⟨x, m⟩ | z
  exacts [agree_hash z, agree_key a b, agree_draw j, h.elim, agree_other j o, h.elim, agree_fail j n, h.elim, h.elim]

end MoulinCores.Run
