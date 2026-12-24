import Refine.Serac.Statement.Book
import Refine.Serac.Proof.Rules
/-! # Steps on memory that only close attempts and erase entries, and what lock and pass leave -/
noncomputable section
namespace Refine.Serac.Model
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Classical
open Refine.NunatakCores (Ident Stand out out_map mem_out mem_out_of_ne not_mem_out)
open Common (Bytes)
variable {φ : Type} {m m' m'' : Memory φ}

/-- A state once the attempts outside keys are closed. -/
def settle (keys : List Ident) : Stand → Stand
  | .bound x => if x ∈ keys then .bound x else .free
  | s => s
/-- Names are apart, and each bound item has its attempt. -/
def Tied (m : Memory φ) : Prop := m.Apart ∧ ∀ h ∈ m.items, ∀ x, h.state = .bound x → x ∈ m.keys
/-- m' is m with some attempts closed and some entries erased. -/
structure Thins (m m' : Memory φ) : Prop where
  tied : Tied m'
  attempts : m'.attempts ⊆ m.attempts
  kits : m'.kits ⊆ m.kits
  pools : m'.pools ⊆ m.pools
  items : ∀ h' ∈ m'.items, ∃ h ∈ m.items, h' = { h with state := settle m'.keys h.state }

theorem settle_bound {K : List Ident} {s : Stand} {x : Ident} (e : settle K s = .bound x) : x ∈ K ∧ s = .bound x := by
  cases s with
  | bound y =>
    simp only [settle] at e
    split at e
    · cases e; exact ⟨‹_›, rfl⟩
    · cases e
  | _ => cases e
theorem settle_settle {K K' : List Ident} (h : K' ⊆ K) (s : Stand) : settle K' (settle K s) = settle K' s := by
  cases s with
  | bound y =>
    by_cases c : y ∈ K
    · simp [settle, c]
    · simp [settle, c, show y ∉ K' from fun d => c (h d)]
  | _ => rfl
theorem Tied.settle (t : Tied m) {h : Kept} (hh : h ∈ m.items) : settle m.keys h.state = h.state := by
  cases e : h.state with
  | bound y => simp [Model.settle, t.2 h hh y e]
  | _ => rfl
theorem Thins.of (a : m'.Apart) (b : m'.attempts ⊆ m.attempts) (c : m'.kits ⊆ m.kits) (d : m'.pools ⊆ m.pools)
    (e : ∀ h' ∈ m'.items, ∃ h ∈ m.items, h' = { h with state := settle m'.keys h.state }) : Thins m m' :=
  ⟨⟨a, fun h' hh x hx => by obtain ⟨h, -, rfl⟩ := e h' hh; exact (settle_bound hx).1⟩, b, c, d, e⟩
theorem Thins.keys (a : Thins m m') : m'.keys ⊆ m.keys := List.map_subset _ a.attempts
/-- A step that keeps the attempts and only erases entries. -/
theorem thins_of_below (t : Tied m) (b : Memory.Below (fun _ => False) m m') (e : m'.attempts = m.attempts) : Thins m m' := by
  refine .of (b.apart (by simp) t.1) b.subset b.kits.subset b.pools.subset fun h' hh => ?_
  obtain ⟨h, c, e1, e2, e3 | e3⟩ := b.items h' hh
  · refine ⟨h, c, ?_⟩
    rw [show m'.keys = m.keys by simp [Memory.keys, e], t.settle c]
    cases h'; cases h; simp_all
  · exact e3.elim

theorem Thins.refl (t : Tied m) : Thins m m := thins_of_below t (.refl m) rfl
theorem Thins.trans (a : Thins m m') (b : Thins m' m'') : Thins m m'' := by
  refine ⟨b.tied, List.Subset.trans b.attempts a.attempts, List.Subset.trans b.kits a.kits, List.Subset.trans b.pools a.pools, fun h'' hh => ?_⟩
  obtain ⟨h', c, rfl⟩ := b.items h'' hh
  obtain ⟨h, d, rfl⟩ := a.items h' c
  exact ⟨h, d, by simp [settle_settle b.keys]⟩
theorem close_gone (t : Tied m) {i : ℕ} {a : Opened φ} (h : m.attempts[i]? = some a) : a.key ∉ (m.close i).keys := Memory.close_key t.1 h
theorem close_keys (t : Tied m) {i : ℕ} {a : Opened φ} (h : m.attempts[i]? = some a) {x : Ident} :
    x ∈ (m.close i).keys ↔ x ∈ m.keys ∧ x ≠ a.key := by
  refine ⟨fun c => ⟨(Memory.close_below m i).keys.subset c, fun d => close_gone t h (d ▸ c)⟩, fun ⟨c, d⟩ => ?_⟩
  rw [Memory.close_eq h]
  simp only [Memory.keys, ← out_map]
  exact mem_out_of_ne (a := a.key) (by simp [h]) c d
theorem close_items (t : Tied m) (i : ℕ) : (m.close i).items = m.items.map fun h => { h with state := settle (m.close i).keys h.state } := by
  cases c : m.attempts[i]? with
  | none =>
    rw [Memory.close_none c]
    conv_lhs => rw [← List.map_id m.items]
    exact List.map_congr_left fun h hh => by rw [t.settle hh]; rfl
  | some a =>
    have k := fun x => close_keys t c (x := x)
    conv_lhs => rw [Memory.close_eq c]
    refine List.map_congr_left fun h hh => ?_
    obtain ⟨id, item, s⟩ := h
    cases s with
    | bound y =>
      have := t.2 _ hh y rfl
      by_cases d : y = a.key <;> simp [Kept.freed, settle, k, d, this]
    | _ => simp [Kept.freed, settle]
theorem thins_close (t : Tied m) (i : ℕ) : Thins m (m.close i) := by
  have b := Memory.close_below m i
  refine .of (b.apart (by simp) t.1) b.subset b.kits.subset b.pools.subset fun h' hh => ?_
  rw [close_items t] at hh
  obtain ⟨h, c, rfl⟩ := List.mem_map.1 hh
  exact ⟨h, c, rfl⟩
theorem thins_closeHolder (t : Tied m) (s : Stand) : Thins m (m.closeHolder s) := by
  rcases m.closeHolder_cases s with e | ⟨i, e⟩ <;> rw [e]
  exacts [.refl t, thins_close t i]
theorem thins_erase (t : Tied m) (i : ℕ) : Thins m (m.erase i) := thins_of_below t (Memory.erase_below m i) rfl
theorem erase_gone (t : Tied m) {i : ℕ} {h : Kept} (e : m.items[i]? = some h) : h.id ∉ (m.erase i).names := by
  simp only [Memory.names, Memory.erase, ← out_map]
  exact not_mem_out (by simp [e]) t.1.1
theorem thins_kit (t : Tied m) (i : ℕ) : Thins m { m with kits := out m.kits i } := thins_of_below t (Memory.kit_below m i) rfl
theorem kit_gone (t : Tied m) {i : ℕ} {x : Ident × items.Kit} (e : m.kits[i]? = some x) : x.1 ∉ (out m.kits i).map (·.1) := by
  rw [← out_map]
  exact not_mem_out (by simp [e]) t.1.2.1
theorem thins_closeFlights (t : Tied m) : Thins m m.closeFlights :=
  sweep_inv (Thins m) (fun i _ h _ => h.trans (thins_close h.tied i)) _ _ _ (.refl t)
theorem thins_drop (t : Tied m) (i : ℕ) : Thins m (m.drop i) := by
  cases e : m.items[i]? with
  | none => rw [Memory.drop_none e]; exact .refl t
  | some h => rw [Memory.drop_eq e]; exact (thins_erase t i).trans (thins_closeHolder (thins_erase t i).tied _)
theorem thins_dropNamed (t : Tied m) (x : Ident) : Thins m (m.dropNamed x) := by
  have a : Thins m (m.dropItems x) := sweep_inv (Thins m) (fun i _ h _ => h.trans (thins_drop h.tied i)) _ _ _ (.refl t)
  have b := Memory.dropNamed_below m x
  exact .of (b.apart (by simp) t.1) b.subset b.kits.subset b.pools.subset a.items
theorem thins_fail (t : Tied m) : Thins m m.fail ∧ m.fail.attempts = m.attempts ∧ ∀ h ∈ m.fail.items, h.state ≠ .locked :=
  ⟨thins_of_below t (Memory.fail_below m) rfl, rfl, fun h hh => by
    simpa using (List.mem_filter.1 ((without_perm _ _).subset hh)).2⟩
/-- The item that a spend takes. -/
theorem spend_some {i part : ℕ} {h : Kept} (e : m.spend i part = some (h, m')) :
    ∃ a k, m.attempts[i]? = some a ∧ a.names[part]? = some h.id ∧ h.state = .bound a.key ∧ m.items[k]? = some h ∧ m' = m.erase k := by
  obtain ⟨a, k, e1, e2, -, e3, e4, e5⟩ := Memory.spend_some e
  exact ⟨a, k, e1, e2, e4, e3, e5⟩
theorem bound_some {i part k : ℕ} (e : m.bound i part = some k) :
    ∃ a h, m.attempts[i]? = some a ∧ m.items[k]? = some h ∧ a.names[part]? = some h.id ∧ h.state = .bound a.key := by
  obtain ⟨a, h, e1, e2, -, e3, e4⟩ := Memory.bound_some e
  exact ⟨a, h, e1, e3, e2, e4⟩
theorem find_of_mem (t : Tied m) {k : ℕ} {h : Kept} (e : m.items[k]? = some h) : m.find h.id = some k := by
  cases c : m.find h.id with
  | none => exact (Memory.find_none c (List.mem_map_of_mem (List.mem_of_getElem? e))).elim
  | some i =>
    obtain ⟨u, hu, d⟩ := Memory.find_some c
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 (Option.mem_def.1 hu)
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 e
    have := (List.nodup_iff_injective_getElem.1 t.1.1) (a₁ := ⟨i, by simpa [Memory.names] using hi⟩) (a₂ := ⟨k, by simpa [Memory.names] using hk⟩)
      (by simpa [Memory.names] using d)
    simpa using this
theorem same_item (t : m.Apart) {h k : Kept} (hh : h ∈ m.items) (hk : k ∈ m.items) (e : h.id = k.id) : h = k :=
  List.inj_on_of_nodup_map t.1 hh hk e
theorem pool_some {g : Bytes} {k : ℕ} (e : m.pool g = some k) : ∃ x, m.pools[k]? = some x ∧ x.1 = g := Memory.pool_some e
theorem mapM_some {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM f = some r →
    (∀ x ∈ l, ∃ y ∈ r, f x = some y) ∧ ∀ y ∈ r, ∃ x ∈ l, f x = some y
  | [], r, e => by obtain rfl : r = [] := by simpa using e.symm
                   simp
  | a :: l, r, e => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨b, e1, s, e2, rfl⟩ := e
    obtain ⟨u, v⟩ := mapM_some e2
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      exacts [⟨b, List.mem_cons_self, e1⟩, (u x hx).imp fun _ c => ⟨List.mem_cons_of_mem _ c.1, c.2⟩]
    · rcases List.mem_cons.1 hy with rfl | hy
      exacts [⟨a, List.mem_cons_self, e1⟩, (v y hy).imp fun _ c => ⟨List.mem_cons_of_mem _ c.1, c.2⟩]
/-- admits finds each owed item. -/
theorem admits_some {names : List (List (Option Ident))} {S j : ℕ} {places : List ℕ} (e : m.admits names S j = some places) :
    (∀ x ∈ owed names S j, ∃ k ∈ places, ∃ h, m.items[k]? = some h ∧ h.id = x.1 ∧ partOf h.item = x.2 ∧ signersOf h.item = S ∧ h.state ≠ .locked) ∧
    ∀ k ∈ places, ∃ h, m.items[k]? = some h ∧ (h.id, partOf h.item) ∈ owed names S j ∧ signersOf h.item = S := by
  have one : ∀ (x : Ident × ℕ) k, ((m.find x.1).filter fun i =>
      ∃ h ∈ m.items[i]?, partOf h.item = x.2 ∧ signersOf h.item = S ∧ h.state ≠ .locked) = some k →
      ∃ h, m.items[k]? = some h ∧ h.id = x.1 ∧ partOf h.item = x.2 ∧ signersOf h.item = S ∧ h.state ≠ .locked := fun x k c => by
    simp only [Option.filter_eq_some_iff, decide_eq_true_eq] at c
    obtain ⟨c, h, hh, d⟩ := c
    obtain ⟨u, hu, e⟩ := Memory.find_some c
    obtain rfl : u = h := by simpa [Option.mem_def.1 hh] using (Option.mem_def.1 hu).symm
    exact ⟨u, hh, e, d⟩
  obtain ⟨a, b⟩ := mapM_some e
  refine ⟨fun x hx => (a x hx).imp fun k c => ⟨c.1, one x k c.2⟩, fun k hk => ?_⟩
  obtain ⟨x, hx, c⟩ := b k hk
  obtain ⟨h, e1, e2, e3, e4, -⟩ := one x k c
  exact ⟨h, e1, by rw [e2, e3]; exact hx, e4⟩
theorem lockOne_items (t : Tied m) (i : ℕ) : (m.lockOne i).items =
    m.items.mapIdx fun k h => { h with state := if k = i then .locked else settle (m.lockOne i).keys h.state } := by
  refine List.ext_getElem? fun k => ?_
  unfold Memory.lockOne
  cases c : m.items[i]? with
  | none =>
    cases e : m.items[k]? with
    | none => simp [e]
    | some h =>
      have : k ≠ i := fun d => by simp [d, c] at e
      simp [e, this, t.settle (List.mem_of_getElem? e)]
  | some u =>
    have a : (m.closeHolder u.state).items = m.items.map fun h => { h with state := settle (m.closeHolder u.state).keys h.state } := by
      rcases m.closeHolder_cases u.state with e | ⟨j, e⟩ <;> rw [e]
      · conv_lhs => rw [← List.map_id m.items]
        exact List.map_congr_left fun h hh => by rw [t.settle hh]; rfl
      · exact close_items t j
    have b : ((m.closeHolder u.state).put i .locked).keys = (m.closeHolder u.state).keys := rfl
    simp only [Option.elim_some, b]
    simp only [Memory.put, List.getElem?_modify, List.getElem?_mapIdx]
    rw [a, List.getElem?_map]
    cases m.items[k]? with
    | none => rfl
    | some h => by_cases d : i = k <;> simp [d, eq_comm]
theorem lock_items (t : Tied m) (places : List ℕ) : Tied (m.lock places) ∧ (m.lock places).items =
    m.items.mapIdx fun k h => { h with state := if k ∈ places then .locked else settle (m.lock places).keys h.state } := by
  have tied : ∀ {m l : Memory φ} {p : ℕ → Prop}, l.Apart →
      (l.items = m.items.mapIdx fun k h => { h with state := if p k then .locked else settle l.keys h.state }) → Tied l := fun a e =>
    ⟨a, fun h hh x hx => by
      rw [e] at hh
      obtain ⟨k, _, c⟩ := List.mem_mapIdx.1 hh
      rw [← c] at hx
      dsimp only at hx
      split at hx
      · cases hx
      · exact (settle_bound hx).1⟩
  induction places generalizing m with
  | nil =>
    refine ⟨t, List.ext_getElem? fun k => ?_⟩
    change m.items[k]? = _
    cases e : m.items[k]? with
    | none => simp [e]
    | some h => simp [e, show (m.lock []).keys = m.keys from rfl, t.settle (List.mem_of_getElem? e)]
  | cons i l ih =>
    obtain ⟨a, b⟩ := ih (tied (p := (· = i)) ((Memory.lockOne_below m i).apart (by simp) t.1) (by convert lockOne_items t i))
    rw [Memory.lock_cons]
    refine ⟨a, ?_⟩
    rw [b, lockOne_items t i, List.mapIdx_mapIdx]
    refine List.ext_getElem? fun k => ?_
    simp only [List.getElem?_mapIdx]
    cases m.items[k]? with
    | none => rfl
    | some h =>
      have s := settle_settle (Memory.lock_below (m.lockOne i) l).keys.subset h.state
      have z : ∀ K, settle K .locked = .locked := fun _ => rfl
      by_cases c : k ∈ l <;> by_cases d : k = i <;> simp [c, d, s, z]
/-- lock closes the attempts that hold the items at these places, and then locks these items. -/
theorem lock_spec (t : Tied m) (places : List ℕ) : let l := m.lock places
    Thins m { l with items := m.items.map fun h => { h with state := settle l.keys h.state } } ∧ Tied l ∧
    l.items = m.items.mapIdx (fun k h => { h with state := if k ∈ places then .locked else settle l.keys h.state }) ∧
    ∀ k ∈ places, ∀ h ∈ m.items[k]?, ∀ x, h.state = .bound x → x ∉ l.keys := by
  intro l
  obtain ⟨a, b⟩ := lock_items t places
  have c := Memory.lock_below m places
  refine ⟨.of ⟨by simpa [Memory.names, Function.comp_def] using t.1.1, a.1.2.1, a.1.2.2.1, a.1.2.2.2.1, a.1.2.2.2.2.1, fun h hh x hx => ?_⟩
    c.subset c.kits.subset c.pools.subset fun h hh => ?_, a, b, fun k hk h e => (Memory.lock_spec t.1 places e (.inl hk)).2⟩
  · obtain ⟨u, -, rfl⟩ := List.mem_map.1 hh
    exact a.1.2.2.2.2.1 x (settle_bound hx).1
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hh
    exact ⟨u, hu, rfl⟩
/-- No step of a pass leaves an item bound to a closed attempt. -/
theorem ready_held (names : List (List (Option Ident))) (S : ℕ) (g : Bytes) (x : attempts.Attempt × ℕ)
    (t : ∀ h ∈ m.items, ∀ y, h.state = .bound y → y ∈ m.keys) :
    ∀ h ∈ (Memory.ready names S g m x).items, ∀ y, h.state = .bound y → y ∈ (Memory.ready names S g m x).keys := by
  have a := (Memory.binds_spec (N := fun key _ => key = (g, x.2)) (g, x.2) x.1.void (namesOf names g x.2).zipIdx (fun _ _ => rfl)
    (m, ¬ x.1.void)).1.items
  have b : ∀ h ∈ (Memory.binds (g, x.2) x.1.void (namesOf names g x.2).zipIdx (m, ¬ x.1.void)).1.items, ∀ y, h.state = .bound y →
      y ∈ m.keys ∨ y = (g, x.2) := fun h hh y hy => by
    obtain ⟨k, hk, -, -, e | e | ⟨key, rfl, e⟩⟩ := a h hh
    · exact .inl (t k hk y (e ▸ hy))
    · simp [hy] at e
    · exact .inr (by simpa [hy] using e)
  rw [Memory.ready_eq]
  split
  · exact fun h hh y hy => by simpa [Memory.keys, Memory.fresh] using b h hh y hy
  · intro h hh y hy
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hh
    rw [Kept.freed_state] at hy
    split at hy
    · cases hy
    · exact (b k hk y hy).resolve_right fun c => ‹¬ _› (c ▸ hy)
theorem readies_held (names : List (List (Option Ident))) (S : ℕ) (g : Bytes) (l : List (attempts.Attempt × ℕ))
    (t : ∀ h ∈ m.items, ∀ y, h.state = .bound y → y ∈ m.keys) :
    ∀ h ∈ (l.foldl (Memory.ready names S g) m).items, ∀ y, h.state = .bound y → y ∈ (l.foldl (Memory.ready names S g) m).keys := by
  induction l generalizing m with
  | nil => exact t
  | cons x l ih => exact ih (ready_held names S g x t)
/-- What a pass leaves, for a new digest and names that are apart. No named item is bound before it. -/
theorem pass_spec (t : Tied m) (names : List (List (Option Ident))) (S : ℕ) (made : attempts.Made) :
    let g := bytes made.digest.val
    let l := m.pass names S made
    let n := made.attempts.val.length
    let new := made.blocks.val.map fun x => (⟨(g, x.1.val), .Block x.2, .locked⟩ : Kept)
    (∀ x ∈ m.names ++ m.keys, x.1 ≠ g) → (made.blocks.val.map (·.1)).Nodup → ((List.range n).flatMap (namesOf names g)).Nodup →
    (∀ k < n, ∀ h ∈ m.items, h.id ∈ namesOf names g k → h.state = .locked) →
    Tied l ∧ l.kits = m.kits ∧ l.pools = m.pools ∧ m.attempts ⊆ l.attempts ∧
    (∀ a ∈ l.attempts, a ∈ m.attempts ∨ ∃ k < n, a.key = (g, k) ∧ a.signers = S ∧ a.names = namesOf names g k ∧ a.flight = none) ∧
    ∀ h' ∈ l.items, ∃ h ∈ m.items ++ new, h'.id = h.id ∧ h'.item = h.item ∧
      (∀ k < n, h.id ∈ namesOf names g k → h'.state = settle l.keys (.bound (g, k))) ∧
      ((∀ k < n, h.id ∉ namesOf names g k) → h'.state = (h.freed .locked).state) := by
  intro g l n new hg hn hf hl
  have apart : l.Apart := Memory.pass_apart t.1 names S made hg hn
  have start : ∀ h ∈ m.items ++ Memory.brought made, ∀ y, h.state = .bound y → y ∈ m.keys := fun h hh y hy => by
    rcases List.mem_append.1 hh with c | c
    · exact t.2 h c y hy
    · obtain ⟨z, -, rfl⟩ := List.mem_map.1 c
      cases hy
  have held : ∀ h ∈ l.items, ∀ y, h.state = .bound y → y ∈ l.keys := fun h hh y hy => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hh
    rw [Kept.freed_state] at hy
    split at hy
    · cases hy
    · exact readies_held (m := { m with items := m.items ++ Memory.brought made }) names S g _ start k hk y hy
  obtain ⟨a, b, l', s, e, c⟩ := Memory.pass_spec names S m made
  refine ⟨⟨apart, held⟩, a.kits, a.pools, e ▸ List.subset_append_left _ _, fun x hx => ?_, fun h' hh => ?_⟩
  · refine (Memory.pass_attempts names S m made x hx).imp_right fun ⟨z, hz, e⟩ => ?_
    exact ⟨z.2, by simpa using List.snd_lt_of_mem_zipIdx hz, e ▸ rfl, e ▸ rfl, e ▸ rfl, e ▸ rfl⟩
  obtain ⟨h, src, e1, e2, st⟩ := Memory.pass_items names S m made h' hh
  have mem : h ∈ m.items ++ new := List.mem_append.2 (src.imp_right fun ⟨x, hx, e⟩ => List.mem_map.2 ⟨x, hx, e.symm⟩)
  refine ⟨h, mem, e1, e2, fun k hk named => ?_, fun free => ?_⟩
  · have locked : h.state = .locked := src.elim (fun c => hl k hk h c named) fun ⟨_, _, e⟩ => e ▸ rfl
    by_cases open' : (g, k) ∈ l.keys
    · rw [settle, if_pos open']
      obtain ⟨x, hx, ex⟩ := List.mem_map.1 open'
      rw [e] at hx
      rcases List.mem_append.1 hx with d | d
      · exact (hg _ (List.mem_append_right _ (List.mem_map_of_mem d)) (congrArg Prod.fst ex)).elim
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 d
        obtain rfl : z.2 = k := congrArg Prod.snd ex
        obtain ⟨u, hu, f1, f2⟩ := (c hf z hz).2 h.id named
        rw [same_item apart hh hu (e1.trans f1.symm), f2]
    · rw [settle, if_neg open']
      rcases st with d | d | ⟨k', hk', named', d⟩
      · exact (b h' hh (d.trans locked)).elim
      · exact d
      · obtain rfl : k' = k := by
          by_contra ne
          have p := List.pairwise_iff_getElem.1 (List.nodup_flatMap.1 hf).2
          rcases Nat.lt_or_gt_of_ne ne with o | o
          · exact p k' k (by simpa using hk') (by simpa using hk) o (by simpa using named') (by simpa using named)
          · exact p k k' (by simpa using hk) (by simpa using hk') o (by simpa using named) (by simpa using named')
        exact (open' (held h' hh _ d)).elim
  · by_cases locked : h.state = .locked
    · rw [Kept.freed_state, if_pos locked]
      rcases st with d | d | ⟨k', hk', named', -⟩
      exacts [(b h' hh (d.trans locked)).elim, d, (free k' hk' named').elim]
    · have old : h ∈ m.items := src.resolve_right fun ⟨_, _, e⟩ => locked (e ▸ rfl)
      have kept := (Memory.readies_spec names S g (n := n) made.attempts.val.zipIdx.reverse
        (fun x hx => by simpa using List.snd_lt_of_mem_zipIdx (List.mem_reverse.1 hx))
        ({ m with items := m.items ++ Memory.brought made } : Memory φ)).2.1 h (List.mem_append_left _ old) fun x hx =>
          ⟨free x.2 (by simpa using List.snd_lt_of_mem_zipIdx (List.mem_reverse.1 hx)),
            fun d => hg _ (List.mem_append_right _ (t.2 h old _ d)) rfl⟩
      rw [same_item apart hh (List.mem_map.2 ⟨h, kept, rfl⟩) (by simpa using e1)]

end Refine.Serac.Model
