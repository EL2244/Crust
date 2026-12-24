import Refine.Serac.Proof.Book.Join
/-! # A pass in the book, and the passes of nonces and kits -/
noncomputable section
namespace Refine.Serac.Model
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Classical
open _root_.MoulinCores (Book Call Act Item Hold Request Program Phase Code Counts Name Split)
open Refine.NunatakCores (Ident Stand)
open Common (Bytes)
variable {π : MoulinCores.Profile} {η : Naming π} {sh : key.Share} {j : π.Party} {C : Finset π.Party} {N : Counts} {B B' : Book π}
  {φ : Type} {ρ : φ → Flying} {m m' : Memory φ} {w : Option (ℕ × order.Order)} {o : order.Order} {n : ℕ}

open _root_.MoulinCores (Status)
/-- The book after a pass. -/
def passed (B : Book π) (n : ℕ) (r : Request π) (j : π.Party) (points : ℕ → Split π) : Book π :=
  { B.pass n r j with splits := Function.update B.splits n (some ((B.splits n).getD points)) }
theorem takes_pass {P : Book π → Prop} {r points} {l : List (Call π)} (hk : B.key.isSome) (hr : B.requests[n]? = some r)
    (st : B.status j n = .joined) (d : Due C B n r points) (h : Takes C N l (passed B n r j points) P) :
    Takes C N (.act n (.pass j points) :: l) B P := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hk
  refine takes_act hk hr ?_
  simp only [Book.act]
  rw [if_pos ⟨st, d⟩, always_map, always_pure]
  exact ⟨rfl, h⟩
theorem passed_status {r points} : (passed B n r j points).status j n = .passed := by simp [passed, Book.pass, Book.setStatus]
theorem passed_lasts {r points} : Lasts j B (passed B n r j points) := ⟨rfl, fun k h => by
  by_cases e : k = n
  · rw [e]; exact passed_status
  · simp [passed, Book.pass, Book.setStatus, Function.update_of_ne e, h]⟩
theorem New.batch {r : Request π} {y : Item π} (h : r.New n y) : y.batch = n := by
  obtain ⟨i, -, h⟩ := h
  revert h; cases r.program <;> dsimp only
  · rintro ⟨b, -, rfl⟩; rfl
  all_goals rintro rfl; rfl
theorem passed_plain {r : Request π} {points} (p : r.program ≠ .attempts) : (passed B n r j points).phase j = B.phase j ∧
    ∀ y, (passed B n r j points).held j y = if r.New n y ∨ B.held j y = some (.locked n) then some .free else B.held j y := by
  refine ⟨funext fun a => ?_, fun y => ?_⟩ <;> simp [passed, Book.pass, p]
theorem InBook.key_some (r : InBook η sh j ρ m w B) : B.key.isSome := by
  obtain ⟨-, k, e, -⟩ := r.key; simp [show B.key = some k from e]
theorem hold_ne_locked {s : Stand} (a : s ≠ .locked) (k : ℕ) : hold η sh ρ m w s ≠ .locked k := by
  cases s with
  | locked => exact absurd rfl a
  | free => simp [hold]
  | bound x => simp only [hold]; split_ifs <;> simp
theorem hold_same {s : Stand} (a : s ≠ .locked) (e : ∀ x, s = .bound x → ∀ a, a.key = x → (a ∈ m'.attempts ↔ a ∈ m.attempts)) (w') :
    hold η sh ρ m' w' s = hold η sh ρ m w s := by
  cases s with
  | locked => exact absurd rfl a
  | free => rfl
  | bound x =>
    simp only [hold]
    exact if_congr (exists_congr fun a => ⟨fun h => ⟨(e x rfl a h.2.1).1 h.1, h.2⟩, fun h => ⟨(e x rfl a h.2.1).2 h.1, h.2⟩⟩) rfl rfl

/-- The reading after new free items, kits and pools have come, where nothing is locked. -/
theorem added {D : Book π} (r : InBook η sh j ρ m (some (n, o)) B) (none' : named o = []) (g : Lasts j B D) (key : D.key = B.key ∧ D.keyed = B.keyed)
    (ph : D.phase j = B.phase j ∧ D.releases = B.releases)
    (held : ∀ y s, B.status j y.batch = .passed → B.held j y = some s → (∀ k, s ≠ .locked k) → D.held j y = some s)
    (att : m'.attempts = m.attempts) (ap : m'.Apart)
    (items : ∀ h ∈ m'.items, h ∈ m.items ∨ h.state = .free ∧ Named η sh j D h.id (partOf h.item) (signersOf h.item) ∧
      (∀ y, Stands η sh h y → D.held j y = some .free) ∧ ∀ y pool, h.item = .Nonce y pool → Pooled η sh (η.batch h.id.1) pool)
    (kits : ∀ x ∈ m'.kits, x ∈ m.kits ∨ Born η j D x.1.1 .kits x.2.signers.val ∧ D.held j (.kit (nameOf η x.1)) = some .free)
    (pools : ∀ x ∈ m'.pools, x ∈ m.pools ∨ (x.2.1.testBit j.val → Born η j D x.1 .kits x.2.1)) : InBook η sh j ρ m' none D := by
  have free : ∀ h ∈ m.items, h.state ≠ .locked := fun h hh e => by
    obtain ⟨x, hx, c, -⟩ := r.locked h hh e
    cases hx
    simp [carried, none'] at c
  refine ⟨by rw [key.1, key.2]; exact r.key, ap, fun h hh x e => ?_, fun h hh e => ?_, fun h hh s => ?_, fun x hx => ?_, fun x hx s => ?_,
    fun a ha => (r.attempts a (att ▸ ha)).lasts g (by rw [ph.1]) ph.2, fun x hx => by cases hx⟩
  · rcases items h hh with c | c
    · have := r.bound h c x e
      exact ⟨by simpa only [Memory.keys, att] using this.1, this.2⟩
    · rw [c.1] at e; cases e
  · rcases items h hh with c | c
    · exact absurd e (free h c)
    · rw [c.1] at e; cases e
  · rcases items h hh with c | c
    · obtain ⟨a1, a2, a3⟩ := r.items h c s
      refine ⟨a1.lasts g, fun y hy => ?_, a3⟩
      rw [hold_same (m := m) (w := some (n, o)) (free h c) (fun _ _ _ _ => by rw [att])]
      exact held y _ (by rw [(stands_iff.1 hy).batch]; exact a1.passed) (a2 y hy) (hold_ne_locked (free h c))
    · exact ⟨c.2.1, fun y hy => by rw [c.2.2.1 y hy, c.1]; rfl, c.2.2.2⟩
  · rcases kits x hx with c | c
    · exact ⟨(r.kits x c).1.lasts g, held _ _ (r.kits x c).1.1 (r.kits x c).2 (by simp)⟩
    · exact c
  · rcases pools x hx with c | c
    · exact (r.pools x c s).lasts g
    · exact c s
theorem held_plain {r : Request π} {points} (p : r.program ≠ .attempts) (st : B.status j n = .joined) (y : Item π) (s : Hold)
    (a : B.status j y.batch = .passed) (b : B.held j y = some s) (c : ∀ k, s ≠ .locked k) : (passed B n r j points).held j y = some s := by
  rw [(passed_plain p).2, if_neg, b]
  rintro (e | e)
  · rw [New.batch e, st] at a; cases a
  · rw [b] at e; exact c n (Option.some.inj e)
theorem nodup_new {α : Type} {l : List Ident} {g : Bytes} (a : l.Nodup) (b : ∀ x ∈ l, x.1 ≠ g) (v : List α) :
    (l ++ v.zipIdx.reverse.map fun x => (g, x.2)).Nodup := by
  refine List.nodup_append.2 ⟨a, ?_, fun x hx y hy e => ?_⟩
  · have : (v.zipIdx.reverse.map fun x => ((g, x.2) : Ident)) = ((v.zipIdx.map Prod.snd).reverse.map fun i => (g, i)) := by
      rw [← List.map_reverse, List.map_map]; rfl
    rw [this, List.zipIdx_map_snd]
    exact (List.nodup_reverse.2 (List.nodup_range' ..)).map fun _ _ e => (Prod.ext_iff.1 e).2
  · obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy
    exact b x hx (by rw [e])
theorem mem_new {α β : Type} {v : List α} {f : α × ℕ → β} {y : β} (h : y ∈ v.zipIdx.reverse.map f) :
    ∃ x ∈ v, ∃ i < v.length, y = f (x, i) := by
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h
  have := List.mem_zipIdx_iff_getElem?.1 (List.mem_reverse.1 hz)
  exact ⟨z.1, List.mem_of_getElem? this, z.2, (List.getElem?_eq_some_iff.1 this).1, rfl⟩
/-- A helper's pass that leaves the read part of memory as it is. -/
theorem helped (r : InBook η sh j ρ m (some (n, o)) B) (none' : named o = []) (e : m'.attempts = m.attempts ∧ m'.items = m.items ∧ m'.kits = m.kits)
    (ap : m'.Apart) (pools : ∀ x ∈ m'.pools, x ∈ m.pools ∨ ¬ x.2.1.testBit j.val) : InBook η sh j ρ m' none B :=
  added r none' ⟨rfl, fun _ h => h⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (fun _ _ _ h _ => h) e.1 ap (fun _ hh => .inl (e.2.1 ▸ hh))
    (fun _ hx => .inl (e.2.2 ▸ hx)) fun x hx => (pools x hx).imp_right fun a b => absurd b a

theorem passes_nonces {P : party.Party} {points c pool g l y} (f : Fits η P.share j C)
    (r : InBook η P.share j flying (memory id P.pool) (some (n, o)) B)
    (due : o.signers.val.testBit j.val → Due C B n (request η P.share o) points) (t : o.task = .Nonces c pool)
    (new : New η j (memory id P.pool) g n o) (fit : FitNonces P.share.group.profile j.val o l) (h : holdNonces P o.signers.val pool g l = some y) :
    Takes C N (asSigner j o [.act n (.pass j points)]) B (InBook η P.share j flying y.2 none) := by
  have nil : named o = [] := named_nil (by simp [t])
  unfold holdNonces at h
  rw [← f.holder.1] at h
  unfold asSigner
  split_ifs at h ⊢ with sg
  swap
  · have : y.2 = memory id P.pool := by
      dsimp only at h; split at h
      · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
      · cases h; rfl
    rw [this]; exact helped r nil ⟨rfl, rfl, rfl⟩ r.apart fun _ h => .inl h
  cases h
  obtain ⟨⟨hr, st⟩, -, -, pl⟩ := (r.work _ rfl).2.2 sg
  have pr : (request η P.share o).program = .nonces := by simp [request, t]
  have np : (request η P.share o).program ≠ .attempts := by simp [pr]
  have num := new.2.2.2 sg
  refine takes_pass r.key_some hr st (due sg) (added r nil passed_lasts ⟨rfl, rfl⟩ ⟨(passed_plain np).1, rfl⟩ (held_plain np st) rfl ?_
    (fun h hh => ?_) (fun _ h => .inl h) fun _ h => .inl h)
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := r.apart
    refine ⟨?_, a2, a3, a4, a5, fun h hh x e => ?_⟩
    · simp only [Memory.names, List.map_append, List.map_map]
      exact nodup_new a1 (fun x hx => new.2.1 x (by simp [hx])) l
    · rcases List.mem_append.1 hh with c | c
      · exact a6 h c x e
      · obtain ⟨_, -, _, -, rfl⟩ := mem_new c; cases e
  · refine (List.mem_append.1 hh).imp_right fun c => ?_
    obtain ⟨x, hx, i, hi, rfl⟩ := mem_new c
    refine ⟨rfl, ?_, fun y hy => ?_, fun _ _ e => ?_⟩
    · exact ⟨by rw [num]; exact passed_status, _, by rw [num]; exact hr, pr, by simp only [signersOf, (fit.2 x hx).2]; rfl⟩
    · rw [(passed_plain np).2, if_pos (.inl ⟨i, lt_of_lt_of_eq hi fit.1, by rw [pr]; rw [← num]; exact hy⟩)]
    · cases e; rw [num]; exact pl _ _ t

theorem passes_kits {P : party.Party} {points c g l β y} (f : Fits η P.share j C)
    (r : InBook η P.share j flying (memory id P.pool) (some (n, o)) B)
    (due : o.signers.val.testBit j.val → Due C B n (request η P.share o) points) (t : o.task = .Kits c)
    (new : New η j (memory id P.pool) g n o) (fit : FitKits P.share.group.profile o l β) (h : holdKits P o.signers.val g l β = some y) :
    Takes C N (asSigner j o [.act n (.pass j points)]) B (InBook η P.share j flying y.2 none) := by
  have nil : named o = [] := named_nil (by simp [t])
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := r.apart
  obtain ⟨u, hu, same, nd, pools⟩ : ∃ u : Memory pool.Flight, u = (if P.share.group.profile.kind = .First then
      { memory id P.pool with pools := (memory id P.pool).pools ++ [(g, o.signers.val, β)] } else memory id P.pool) ∧
      (u.attempts = (memory id P.pool).attempts ∧ u.items = (memory id P.pool).items ∧ u.kits = (memory id P.pool).kits) ∧
      (u.pools.map (·.1)).Nodup ∧ ∀ x ∈ u.pools, x ∈ (memory id P.pool).pools ∨ x = (g, o.signers.val, β) := by
    refine ⟨_, rfl, ?_⟩
    split_ifs
    · refine ⟨⟨rfl, rfl, rfl⟩, ?_, fun x hx => by simpa using hx⟩
      rw [List.map_append]
      refine List.nodup_append.2 ⟨a3, by simp, fun x hx z hz e => ?_⟩
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
      exact new.2.2.1 v hv (by simpa [← e, eq_comm] using hz)
    · exact ⟨⟨rfl, rfl, rfl⟩, a3, fun _ h => .inl h⟩
  have ap (k) (hk : (k.map (·.1)).Nodup) : Memory.Apart { u with kits := k } := by
    simp only [Memory.Apart, Memory.names, Memory.keys, same.1, same.2.1]
    exact ⟨a1, hk, nd, a4, a5, a6⟩
  unfold holdKits at h
  dsimp only at h
  rw [← f.holder.1, ← hu] at h
  unfold asSigner
  by_cases sg : o.signers.val.testBit j.val
  swap
  · have : y.2 = u := by
      rw [if_neg sg] at h; split_ifs at h
      · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
      · cases h; rfl
    rw [this, if_neg sg]
    exact helped r nil same (ap u.kits (same.2.2 ▸ a2)) fun x hx => (pools x hx).imp_right fun e => by rw [e]; exact sg
  rw [if_pos sg] at h ⊢
  cases h
  obtain ⟨⟨hr, st⟩, -, -, -⟩ := (r.work _ rfl).2.2 sg
  have pr : (request η P.share o).program = .kits := by simp [request, t]
  have np : (request η P.share o).program ≠ .attempts := by simp [pr]
  have num := new.2.2.2 sg
  have born : Born η j (passed B n (request η P.share o) j points) g .kits o.signers.val :=
    ⟨by rw [num]; exact passed_status, _, by rw [num]; exact hr, pr, rfl⟩
  refine takes_pass r.key_some hr st (due sg) (added r nil passed_lasts ⟨rfl, rfl⟩ ⟨(passed_plain np).1, rfl⟩ (held_plain np st) same.1
    (ap _ ?_) (fun h hh => .inl (same.2.1 ▸ hh)) (fun x hx => ?_) fun x hx => (pools x hx).imp_right fun e _ => by rw [e]; exact born)
  · simp only [List.map_append, List.map_map, same.2.2]
    exact nodup_new a2 (fun x hx => new.2.1 x (List.mem_append_right _ hx)) l
  · refine (List.mem_append.1 hx).imp (fun c => same.2.2 ▸ c) fun c => ?_
    obtain ⟨κ, hκ, i, hi, rfl⟩ := mem_new c
    refine ⟨by rw [(fit.2.2 κ hκ).2]; exact born, ?_⟩
    rw [(passed_plain np).2, if_pos (.inl ⟨i, lt_of_lt_of_eq hi fit.1, by rw [pr]; rw [← num]; rfl⟩)]

end Refine.Serac.Model
