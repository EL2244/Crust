import Refine.Serac.Statement.History
import Refine.Serac.Proof.Once
/-! # What a step adds to memory, and the nonces that signing erases -/
noncomputable section
namespace Refine.Serac.Proof.Past
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Classical Memory Signing
open serac.party (Party Approval)
open Refine.NunatakCores (Ident out mem_out perm_cons_out)
open Common (Bytes)
variable {φ : Type} {m m' m'' : Memory φ} {N : List Bytes}

/-- m' holds only what m holds, but for states and flights. -/
structure Under (m m' : Memory φ) : Prop where
  items : ∀ h' ∈ m'.items, ∃ h ∈ m.items, h'.id = h.id ∧ h'.item = h.item
  kits : m'.kits ⊆ m.kits
  pools : m'.pools ⊆ m.pools
  attempts : ∀ a' ∈ m'.attempts, ∃ a ∈ m.attempts, a'.key = a.key ∧ a'.names = a.names
theorem under_of {ok} (b : Below ok m m') : Under m m' := ⟨fun h hh => (b.items h hh).imp fun _ y => ⟨y.1, y.2.1, y.2.2.1⟩, b.kits.subset,
  b.pools.subset, fun a ha => ⟨a, b.subset ha, rfl, rfl⟩⟩
theorem Under.refl (m : Memory φ) : Under m m := under_of (ok := fun _ => True) (.refl m)
theorem Under.trans (a : Under m m') (b : Under m' m'') : Under m m'' := by
  refine ⟨fun h hh => ?_, fun _ c => a.kits (b.kits c), fun _ c => a.pools (b.pools c), fun x hx => ?_⟩
  · obtain ⟨u, hu, e⟩ := b.items h hh
    obtain ⟨v, hv, f⟩ := a.items u hu
    exact ⟨v, hv, e.1.trans f.1, e.2.trans f.2⟩
  · obtain ⟨u, hu, e⟩ := b.attempts x hx
    obtain ⟨v, hv, f⟩ := a.attempts u hu
    exact ⟨v, hv, e.1.trans f.1, e.2.trans f.2⟩
theorem Under.unmap {ψ : Type} {g : φ → ψ} (a : Under (m.map g) (m'.map g)) : Under m m' := by
  refine ⟨a.items, a.kits, a.pools, fun x hx => ?_⟩
  obtain ⟨_, hy, e⟩ := a.attempts _ (List.mem_map_of_mem hx)
  obtain ⟨y, my, rfl⟩ := List.mem_map.1 (show _ ∈ m.attempts.map (Opened.map g) from hy)
  exact ⟨y, my, e⟩
/-- What is new in m' has a digest of N. -/
structure Grew (N : List Bytes) (m m' : Memory φ) : Prop where
  names : ∀ x ∈ m'.names, x ∈ m.names ∨ x.1 ∈ N
  kits : ∀ x ∈ m'.kits, x ∈ m.kits ∨ x.1.1 ∈ N
  keys : ∀ x ∈ m'.keys, x ∈ m.keys ∨ x.1 ∈ N
  pools : ∀ x ∈ m'.pools, x ∈ m.pools ∨ x.1 ∈ N
  named : ∀ a ∈ m'.attempts, ∀ x ∈ a.names, (∃ b ∈ m.attempts, x ∈ b.names) ∨ x ∈ m.names ∨ x.1 ∈ N
theorem Under.names (a : Under m m') : m'.names ⊆ m.names := fun x hx => by
  obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hx
  obtain ⟨u, hu, e, -⟩ := a.items h hh
  exact e ▸ List.mem_map_of_mem hu
theorem Under.grew (a : Under m m') : Grew N m m' := by
  refine ⟨fun x hx => .inl (a.names hx), fun x hx => .inl (a.kits hx), fun x hx => .inl ?_, fun x hx => .inl (a.pools hx), fun y hy x hx => .inl ?_⟩
  · obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hx
    obtain ⟨u, hu, e, -⟩ := a.attempts h hh
    exact e ▸ List.mem_map_of_mem hu
  · obtain ⟨u, hu, -, e⟩ := a.attempts y hy
    exact ⟨u, hu, e ▸ hx⟩
theorem Grew.held (a : Grew N m m') : ∀ x ∈ m'.held, x ∈ m.held ∨ x.2.1 ∈ N := by
  intro x hx
  simp only [Memory.held, List.mem_append, List.mem_map] at hx ⊢
  rcases hx with ((⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩
  · exact (a.names y hy).imp_left fun c => .inl (.inl (.inl ⟨y, c, rfl⟩))
  · exact (a.kits y hy).imp_left fun c => .inl (.inl (.inr ⟨y, c, rfl⟩))
  · exact (a.keys y hy).imp_left fun c => .inl (.inr ⟨y, c, rfl⟩)
  · exact (a.pools y hy).imp_left fun c => .inr ⟨y, c, rfl⟩
/-- All digests in m lie in G. -/
def Known (G : List Bytes) (m : Memory φ) : Prop := Grew G {} m
theorem Known.grew {G} (k : Known G m) (a : Grew N m m') : Known (N ++ G) m' := by
  have up {α : Type} {x : α} {g : Bytes} (c : x ∈ ([] : List α) ∨ g ∈ G) : g ∈ N ++ G := List.mem_append_right _ (c.resolve_left (by simp))
  refine ⟨fun x hx => .inr ((a.names x hx).elim (fun c => up (k.names x c)) (List.mem_append_left _)),
    fun x hx => .inr ((a.kits x hx).elim (fun c => up (k.kits x c)) (List.mem_append_left _)),
    fun x hx => .inr ((a.keys x hx).elim (fun c => up (k.keys x c)) (List.mem_append_left _)),
    fun x hx => .inr ((a.pools x hx).elim (fun c => up (k.pools x c)) (List.mem_append_left _)), fun y hy x hx => .inr (.inr ?_)⟩
  rcases a.named y hy x hx with ⟨b, hb, c⟩ | c | c
  · exact up ((k.named b hb x c).resolve_left (by simp))
  · exact up (k.names x c)
  · exact List.mem_append_left _ c
theorem Known.held {G} (k : Known G m) : ∀ x ∈ m.held, x.2.1 ∈ G := fun x hx => (Grew.held k x hx).resolve_left (by simp [Memory.held, names, keys])
theorem pass_grew {p j o} {made : attempts.Made} (t : Tidy j m (some o)) (f : FitMade p j o made) :
    Grew [bytes made.digest.val] m (m.pass (named o) o.signers.val made) := by
  obtain ⟨s1, s2, s3, s4, -⟩ := (spentOnce_holds φ m t.apart).2.2.2.2.2.2.2 (named o) o.signers.val made
  refine ⟨fun x hx => (s1 x hx).imp_right (by simp), fun x hx => .inl (s2 ▸ hx), fun x hx => ?_, fun x hx => .inl (s3 ▸ hx), fun a ha x hx => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact (s4 a ha).imp List.mem_map_of_mem fun c => by simp [c.1]
  rcases pass_attempts _ _ m made a ha with c | ⟨y, hy, rfl⟩
  · exact .inl ⟨a, c, hx⟩
  obtain ⟨part, e⟩ := List.getElem?_of_mem hx
  rcases Tidy.namesOf_at e with c | ⟨-, rfl⟩
  · obtain ⟨h, hh, e, -⟩ := t.held o rfl _ (Tidy.mem_owed (f.attempts.2 _ (List.fst_mem_of_mem_zipIdx hy)).2 c)
    exact .inr (.inl (List.mem_map.2 ⟨h, hh, e⟩))
  · exact .inr (.inr (by simp))

/-! ## Nonces -/
theorem nonces_left (a : Under m m') (h : m.Apart) (h' : m'.Apart) :
    (m.nonces.filter (· ∉ m'.names)).length + m'.nonces.length = m.nonces.length := by
  have nd {m : Memory φ} (h : m.Apart) : m.nonces.Nodup := h.1.sublist (List.filter_sublist.map _)
  have : m'.nonces.Perm (m.nonces.filter (· ∈ m'.names)) := (List.perm_ext_iff_of_nodup (nd h') ((nd h).filter _)).2 fun x => by
    simp only [Memory.nonces, List.mem_filter, List.mem_map, decide_eq_true_eq, names]
    constructor
    · rintro ⟨y, ⟨hy, c⟩, rfl⟩
      obtain ⟨u, hu, e1, e2⟩ := a.items y hy
      exact ⟨⟨u, ⟨hu, e2 ▸ c⟩, e1.symm⟩, y, hy, rfl⟩
    · rintro ⟨⟨u, ⟨hu, c⟩, rfl⟩, y, hy, e⟩
      obtain ⟨v, hv, e1, e2⟩ := a.items y hy
      obtain rfl := h.same hv hu (e1.symm.trans e)
      exact ⟨y, ⟨hy, e2 ▸ c⟩, e⟩
  rw [this.length_eq, Nat.add_comm, List.length_eq_length_filter_add (l := m.nonces) (· ∈ m'.names)]
  simp
variable {j i : ℕ} {w : Option order.Order} {P : Party} {A : Approval} {secrets : ℕ → Bytes → ℕ → Secrets} {σ σ' : State} {b : Bytes}
/-- Releases and nonces add up, unless a Check was false. -/
def Counts (σ σ' : State) : Prop := Under σ.mem σ'.mem ∧ σ.releases ≤ σ'.releases ∧
  σ'.releases + σ'.mem.nonces.length ≤ σ.releases + σ.mem.nonces.length ∧
  (σ'.failed = false → σ'.releases + σ'.mem.nonces.length = σ.releases + σ.mem.nonces.length)
theorem freed_nonces (m : Memory φ) (f : Kept → Kept) (hf : ∀ h, (f h).id = h.id ∧ (f h).item = h.item) (e : m'.items = m.items.map f) :
    m'.nonces = m.nonces := by
  simp only [Memory.nonces, e, List.filter_map, List.map_map]
  exact (List.map_congr_left fun h _ => (hf h).1).trans (congrArg _ (List.filter_congr fun h _ => by simp [(hf h).2]))
theorem close_nonces (m : Memory φ) (i : ℕ) : (m.close i).nonces = m.nonces := by
  cases c : m.attempts[i]? with
  | none => rw [close_none c]
  | some a => rw [close_eq c]; exact freed_nonces m _ (fun _ => by simp) rfl
theorem counts_same {s : State} (u : Under σ.mem s.mem) (r : s.releases = σ.releases) (n : s.mem.nonces = σ.mem.nonces) : Counts σ s :=
  ⟨u, r.ge, by rw [r, n], fun _ => by rw [r, n]⟩
theorem Counts.trans {s : State} (x : Counts σ s) (f : s.failed = false) (y : Counts s σ') : Counts σ σ' :=
  ⟨x.1.trans y.1, x.2.1.trans y.2.1, y.2.2.1.trans x.2.2.1, fun c => (y.2.2.2 c).trans (x.2.2.2 f)⟩
theorem counts_close (σ : State) (i : ℕ) : Counts σ (close σ i) := counts_same (under_of (close_below _ i)) rfl (close_nonces _ i)
theorem counts_fly {a x} (ha : σ.mem.attempts[i]? = some a) : Counts σ (fly σ i x) :=
  counts_same ⟨fun h hh => ⟨h, hh, rfl, rfl⟩, fun _ => id, fun _ => id, fun y hy => by
    rcases Once.mem_fly ha hy with rfl | ⟨k, -, c⟩
    exacts [⟨a, List.mem_of_getElem? ha, rfl, rfl⟩, ⟨y, List.mem_of_getElem? c, rfl, rfl⟩]⟩ rfl rfl
theorem counts_flights (σ : State) : Counts σ { σ with mem := σ.mem.closeFlights } :=
  counts_same (under_of (closeFlights_below _)) rfl (freed_nonces _ _ (fun h => by split <;> exact ⟨rfl, rfl⟩) (closeFlights_spec σ.mem).2)
theorem entry_counts {r} (f : σ.failed = false) (t : Tidy j σ.mem w) (e : entry P A secrets σ b = some (r, σ')) : Counts σ σ' := by
  rcases entry_cases e with ⟨-, rfl | ⟨i, rfl⟩ | ⟨-, rfl⟩ | ⟨i, a, x, x', ha, -, rfl, -⟩⟩ | ⟨i, a, ha, -, ⟨-, -, x', rfl, -⟩ | ⟨x, -, -, -, h⟩⟩
  · exact counts_same (.refl _) rfl rfl
  · exact counts_close ..
  · exact ⟨under_of (ok := fun _ => True) (empty_below _), le_rfl, by simp [Memory.nonces], nofun⟩
  · exact counts_fly ha
  · exact counts_fly ha
  obtain ⟨σ1, σ2, κ, h1, h2, h3⟩ := h
  have one : Counts σ σ1 ∧ σ1.failed = false ∧ σ1.mem.attempts = σ.mem.attempts ∧ Tidy j σ1.mem w := by
    rcases h1 with ⟨rfl, -⟩ | ⟨-, k, -, -, -, -, rfl⟩
    · exact ⟨counts_same (.refl _) rfl rfl, f, rfl, t⟩
    · exact ⟨counts_same (under_of (ok := fun _ => True) (kit_below _ k)) rfl rfl, f, rfl, t.kit k⟩
  have two : Counts σ1 σ2 ∧ σ2.failed = false ∧ σ2.mem.attempts = σ.mem.attempts := by
    rcases h2 with ⟨rfl, -⟩ | ⟨c, h, m, e, rfl⟩
    · exact ⟨counts_same (.refl _) rfl rfl, one.2.1, one.2.2.1⟩
    have u := under_of (spend_below (ok := fun _ => True) e)
    obtain ⟨a', k, e1, e2, -, e3, -, rfl⟩ := spend_some e
    have part := (one.2.2.2.serve a' (List.mem_of_getElem? e1) h (List.mem_of_getElem? e3) _ e2).1
    have len : ((σ1.mem.erase k).nonces.length + if x.sent + 1 = stages P.share.group.profile + 1 then 1 else 0) = σ1.mem.nonces.length := by
      have := ((perm_cons_out e3).filter fun y => partOf y.item = 0).length_eq
      simp only [Memory.nonces, List.length_map, erase, this, List.filter_cons, part, decide_eq_true_eq]
      by_cases d : x.sent + 1 = stages P.share.group.profile + 1
      · simp [d]
      · rw [if_neg d, Nat.mod_eq_of_lt (by omega), if_neg (by omega), Nat.add_zero]
    exact ⟨⟨u, Nat.le_add_right .., by dsimp only; omega, fun _ => by dsimp only; omega⟩, one.2.1, one.2.2.1⟩
  refine (one.1.trans one.2.1 two.1).trans two.2.1 ?_
  rcases h3 with rfl | ⟨-, x', rfl, -⟩
  exacts [counts_close .., counts_fly (two.2.2 ▸ ha)]
theorem entries_counts : ∀ n (σ : State) b sent {r σ'}, σ.failed = false → Tidy j σ.mem w → entries P A secrets n σ b sent = some (r, σ') →
    Counts σ σ'
  | n, σ, [], _, _, _, _, _, e => by
    rw [entries] at e
    cases e; exact counts_same (.refl _) rfl rfl
  | 0, σ, _ :: _, _, _, _, _, _, e => by
    rw [entries] at e
    · cases e; exact counts_flights σ
    · nofun
  | n + 1, σ, _ :: _, _, _, _, f, t, e => by
    rw [entries] at e
    · obtain ⟨⟨r, s⟩, e1, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨u, v⟩ := Once.entry_tidy f t e1
      have c := entry_counts f t e1
      cases r with
      | ok y => exact c.trans (v y rfl) (entries_counts n s _ _ (v y rfl) (by simpa [v y rfl] using u) e)
      | error _ =>
        cases e
        have d := counts_flights s
        exact ⟨c.1.trans d.1, c.2.1, d.2.2.1.trans c.2.2.1, fun g => (d.2.2.2 g).trans (c.2.2.2 g)⟩
    · nofun
theorem entries_ok : ∀ n (σ : State) b sent {y σ'}, σ.failed = false → Tidy j σ.mem w → entries P A secrets n σ b sent = some (.ok y, σ') →
    σ'.failed = false
  | n, σ, [], _, _, _, f, _, e => by
    rw [entries] at e
    cases e; exact f
  | 0, σ, _ :: _, _, _, _, _, _, e => by
    rw [entries] at e
    · cases e
    · nofun
  | n + 1, σ, _ :: _, _, _, _, f, t, e => by
    rw [entries] at e
    · obtain ⟨⟨r, s⟩, e1, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨u, v⟩ := Once.entry_tidy f t e1
      cases r with
      | ok y => exact entries_ok n s _ _ (v y rfl) (by simpa [v y rfl] using u) e
      | error _ => cases e
    · nofun
theorem signs_ok {y} (t : Tidy j (memory flying P.pool) w) (e : signs P A secrets b = some (.ok y, σ)) : σ.failed = false := by
  unfold signs at e
  dsimp only at e
  split at e
  · exact entries_ok _ _ _ _ rfl t e
  · cases e
theorem signs_counts {r} (t : Tidy j (memory flying P.pool) w) (e : signs P A secrets b = some (r, σ)) :
    Counts ⟨memory flying P.pool, P.used.2.val, false⟩ σ := by
  unfold signs at e
  dsimp only at e
  split at e
  · exact entries_counts _ _ _ _ rfl t e
  · cases e; exact counts_flights _

end Refine.Serac.Proof.Past
