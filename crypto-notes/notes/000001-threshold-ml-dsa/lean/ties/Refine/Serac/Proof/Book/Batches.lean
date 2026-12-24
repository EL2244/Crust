import Refine.Serac.Proof.Book.Made
/-! # The pass of a batch of attempts in the book -/
noncomputable section
namespace Refine.Serac.Model
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Classical
open _root_.MoulinCores (Book Call Act Item Hold Request Program Phase Code Counts Name Split)
open Refine.NunatakCores (Ident Stand)
open Common (Bytes)
variable {π : MoulinCores.Profile} {η : Naming π} {sh : key.Share} {j : π.Party} {C : Finset π.Party} {N : Counts} {B B' : Book π}
  {φ : Type} {ρ : φ → Flying} {m m' : Memory φ} {w : Option (ℕ × order.Order)} {o : order.Order} {n : ℕ}

theorem Named.part_unique {x : Ident} {p p' S S' : ℕ} (a : Named η sh j B x p S) (b : Named η sh j B x p' S') : p = p' := by
  have u := a.placed; have v := b.placed
  unfold Named at a b
  split_ifs at a b with c d d
  · omega
  · obtain ⟨_, e, k, -⟩ := a.2; obtain ⟨_, e', k', -⟩ := b.1.2
    cases (show B.requests[η.batch x.1]? = some _ from e).symm.trans e'; rw [k] at k'; cases k'
  · obtain ⟨_, e, k, -⟩ := a.1.2; obtain ⟨_, e', k', -⟩ := b.2
    cases (show B.requests[η.batch x.1]? = some _ from e).symm.trans e'; rw [k] at k'; cases k'
  · have := u c; have := v d; omega
theorem namesOf_get (od : Ordered sh.group.profile o) {g : Bytes} {k part : ℕ} {x : Ident} : (namesOf (named o) g k)[part]? = some x ↔
    ∃ a, (named o)[k]? = some a ∧ (a[part]? = some (some x) ∨ a[part]? = some none ∧ x = (g, k * stages sh.group.profile + part - 1)) := by
  unfold namesOf
  cases r : (named o)[k]? with
  | none => simp [List.getD_eq_getElem?_getD, r]
  | some a =>
    have := (od.parts a (List.mem_of_getElem? r)).1
    simp only [List.getD_eq_getElem?_getD, r, Option.getD_some, List.getElem?_mapIdx, this, Nat.add_sub_cancel_left, Option.some.injEq,
      exists_eq_left']
    rcases a[part]? with _ | _ | z <;> simp [eq_comm]
theorem new_part (od : Ordered sh.group.profile o) {k part : ℕ} {a} (r : (named o)[k]? = some a) (e : a[part]? = some none) :
    0 < part ∧ part ≤ stages sh.group.profile := by
  have p := od.parts a (List.mem_of_getElem? r)
  have := (List.getElem?_eq_some_iff.1 e).1
  refine ⟨Nat.pos_of_ne_zero fun c => p.2 ?_, by omega⟩
  rw [List.getElem!_eq_getElem?_getD, ← c, e]; rfl
theorem index_split {s k part : ℕ} (a : 0 < part) (b : part ≤ s) : (k * s + part - 1) / s = k ∧ (k * s + part - 1) % s + 1 = part := by
  obtain ⟨q, rfl⟩ : ∃ q, part = q + 1 := ⟨part - 1, by omega⟩
  rw [show k * s + (q + 1) - 1 = q + s * k by rw [mul_comm]; omega, Nat.add_mul_div_left _ _ (by omega), Nat.add_mul_mod_self_left,
    Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  simp
theorem names_at (f : Fits η sh j C) (od : Ordered sh.group.profile o) {τ all} (t : o.task = .Attempts τ all) {g : Bytes} (num : η.batch g = n)
    {i : ℕ} {y : Item π} : (request η sh o).Names n i y ↔ ∃ part x, (namesOf (named o) g i)[part]? = some x ∧ At η sh x part y := by
  rw [names_iff f od t]
  have fresh {a part} (r : (named o)[i]? = some a) (e : a[part]? = some none) :
      At η sh (g, i * stages sh.group.profile + part - 1) part y ↔ ∃ b, π.stage b + 1 = part ∧ y = .block ((n, i), b) := by
    obtain ⟨u, v⟩ := new_part od r e
    simp only [At, if_neg u.ne', birth, num, (index_split u v).1]
  constructor
  · rintro ⟨a, r, part, ⟨x, e, h⟩ | ⟨e, h⟩⟩
    · exact ⟨part, x, (namesOf_get od).2 ⟨a, r, .inl e⟩, h⟩
    · exact ⟨part, _, (namesOf_get od).2 ⟨a, r, .inr ⟨e, rfl⟩⟩, (fresh r e).2 h⟩
  · rintro ⟨part, x, e, h⟩
    obtain ⟨a, r, z | ⟨z, rfl⟩⟩ := (namesOf_get od).1 e
    · exact ⟨a, r, part, .inl ⟨x, z, h⟩⟩
    · exact ⟨a, r, part, .inr ⟨z, (fresh r z).1 h⟩⟩
theorem passed_whole {r : Request π} {points} (p : r.program = .attempts) (locked : ∀ y, r.Carries y → B.held j y = some (.locked n))
    (one : ∀ i i' y, r.Names n i y → r.Names n i' y → i = i') :
    (∀ i y, r.Names n i y → (passed B n r j points).held j y = some (.bound (n, i))) ∧
    (∀ y, (∀ i, ¬ r.Names n i y) → (passed B n r j points).held j y = if B.held j y = some (.locked n) then some .free else B.held j y) ∧
    ∀ a, (passed B n r j points).phase j a = if a.1 = n ∧ a.2 < r.size then some (.ready, { msg := [] }) else B.phase j a := by
  have whole (i) (y) (h : r.Names n i y) : r.New n y ∨ B.held j y = some (.locked n) := by
    simp only [Request.Names, p] at h
    rcases h with ⟨hi, rfl | ⟨b, rfl⟩⟩
    · exact .inr (locked _ ⟨p, i, hi, .inl rfl⟩)
    · cases e : r.carried i b with
      | none => exact .inl ⟨i, hi, by rw [p]; exact ⟨b, e, by simp [Request.blockAt, e]⟩⟩
      | some a => exact .inr (locked _ ⟨p, i, hi, .inr ⟨b, a, e, by simp [Request.blockAt, e]⟩⟩)
  refine ⟨fun i y h => ?_, fun y h => ?_, fun a => ?_⟩ <;> simp only [passed, Book.pass, Function.update_self]
  · rw [dif_pos ⟨i, ⟨p, h.1, whole i⟩, h⟩]
    generalize_proofs c
    rw [one _ _ _ c.choose_spec.2 h]
  · rw [dif_neg fun c => h _ c.choose_spec.2]
    refine if_congr (or_iff_right ?_) rfl rfl
    rintro ⟨i, hi, c⟩
    rw [p] at c
    obtain ⟨b, e, rfl⟩ := c
    exact h i ⟨hi, by rw [p]; exact .inr ⟨b, by simp [Request.blockAt, e]⟩⟩
  · exact if_congr (and_congr_right' ⟨fun c => c.2.1, fun c => ⟨p, c, whole _⟩⟩) rfl rfl
theorem freed_state {h : Kept} : (h.freed .locked).state = if h.state = .locked then .free else h.state := by
  unfold Kept.freed; split_ifs <;> rfl

theorem passes_helper {made : attempts.Made} (r : InBook η sh j ρ m (some (n, o)) B) (sg : ¬ o.signers.val.testBit j.val)
    (new : New η j m (bytes made.digest.val) n o) (fit : FitMade sh.group.profile j.val o made) :
    InBook η sh j ρ (m.pass (named o) o.signers.val made) none B := by
  have nil : made.attempts.val.length = 0 := List.length_eq_zero_iff.2 (List.eq_nil_iff_forall_not_mem.2 fun a ha => sg (fit.attempts.2 a ha).2)
  obtain ⟨ti, ek, ep, sub, att, it⟩ := pass_spec r.tied (named o) o.signers.val made (fun x hx => new.2.1 x (List.mem_append_left _ hx))
    fit.new.1 (by simp [nil]) (by simp [nil])
  simp only [nil, Nat.not_lt_zero, false_and, exists_false, or_false, false_imp_iff, implies_true, true_and, true_imp_iff] at att it
  have old : ∀ h' ∈ (m.pass (named o) o.signers.val made).items, h'.state = .free ∧ ¬ (signersOf h'.item).testBit j.val ∨
      h' ∈ m.items ∧ h'.state ≠ .locked := fun h' hh => by
    obtain ⟨h, hm, e1, e2, e3⟩ := it h' hh
    rw [freed_state] at e3
    split_ifs at e3 with c
    · refine .inl ⟨e3, ?_⟩
      rcases List.mem_append.1 hm with d | d
      · obtain ⟨x, hx, -, s⟩ := r.locked h d c
        cases hx; rw [e2, s]; exact sg
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 d
        rw [e2]; simp only [signersOf, (fit.new.2 x hx).2.1]; exact sg
    · have : h' = h := by cases h'; cases h; simp_all
      subst this
      refine .inr ⟨(List.mem_append.1 hm).resolve_right fun d => ?_, c⟩
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 d
      exact c rfl
  refine ⟨r.key, ti.1, fun h hh x e => ⟨ti.2 h hh x e, ?_⟩, fun h hh e => ?_, fun h hh s => ?_, ek ▸ r.kits, ep ▸ r.pools,
    fun a ha => r.attempts a (att a ha), fun x hx => by cases hx⟩
  · rcases old h hh with c | c
    · rw [c.1] at e; cases e
    · exact (r.bound h c.1 x e).2
  · rcases old h hh with c | c
    · rw [c.1] at e; cases e
    · exact absurd e c.2
  · rcases old h hh with c | c
    · exact absurd s c.2
    · obtain ⟨a1, a2, a3⟩ := r.items h c.1 s
      exact ⟨a1, fun y hy => by rw [a2 y hy, hold_same (m := m) (w := some (n, o)) c.2 fun _ _ a _ => ⟨att a, fun ha => sub ha⟩], a3⟩

theorem passes_signer {made : attempts.Made} {τ all points} (f : Fits η sh j C) (r : InBook η sh j ρ m (some (n, o)) B)
    (sg : o.signers.val.testBit j.val) (t : o.task = .Attempts τ all)
    (new : New η j m (bytes made.digest.val) n o) (fit : FitMade sh.group.profile j.val o made) :
    let l := m.pass (named o) o.signers.val made
    InBook η sh j ρ l none (shut η j (passed B n (request η sh o) j points)
      (((List.range (named o).length).filter fun k => (bytes made.digest.val, k) ∉ l.keys).map fun k => (bytes made.digest.val, k))) := by
  intro l
  generalize hg : bytes made.digest.val = g at *
  obtain ⟨od, -, wk⟩ := r.work _ rfl
  obtain ⟨⟨hr, st⟩, locked, nm, -⟩ := wk sg
  dsimp only at od hr st locked nm
  have num : η.batch g = n := new.2.2.2 sg
  obtain ⟨pr, size⟩ := attempts_of (η := η) (sh := sh) t
  have fresh : ∀ x ∈ m.names ++ m.keys, x.1 ≠ g := fun x hx => new.2.1 x (List.mem_append_left _ hx)
  have own {k : ℕ} {a part x} (e : (named o)[k]? = some a) (z : a[part]? = some (some x)) :=
    nm (x, part) (mem_owed.2 ⟨a, List.mem_of_getElem? e, z, fun _ => sg⟩)
  have apart {x : Ident} {p S} (h : Named η sh j B x p S) : x.1 ≠ g := fun e => by
    have := h.passed; rw [e, num, st] at this; cases this
  have inj {k k' p p' : ℕ} {x} (a : (namesOf (named o) g k)[p]? = some x) (b : (namesOf (named o) g k')[p']? = some x) : k = k' ∧ p = p' := by
    obtain ⟨u, e, z | ⟨z, c⟩⟩ := (namesOf_get od).1 a <;> obtain ⟨u', e', z' | ⟨z', c'⟩⟩ := (namesOf_get od).1 b
    · exact row_unique od.once e e' z z'
    · exact absurd (by rw [c']) (apart (own e z).1)
    · exact absurd (by rw [c]) (apart (own e' z').1)
    · have v := index_split (k := k) (new_part od e z).1 (new_part od e z).2
      have v' := index_split (k := k') (new_part od e' z').1 (new_part od e' z').2
      have q : k * stages sh.group.profile + p - 1 = k' * stages sh.group.profile + p' - 1 := (Prod.ext_iff.1 (c.symm.trans c')).2
      rw [← q] at v'
      exact ⟨v.1.symm.trans v'.1, v.2.symm.trans v'.2⟩
  have lockedOf {k : ℕ} {h : Kept} (hh : h ∈ m.items) (e : h.id ∈ namesOf (named o) g k) : h.state = .locked := by
    obtain ⟨p, e⟩ := List.mem_iff_getElem?.1 e
    obtain ⟨a, e, z | ⟨-, c⟩⟩ := (namesOf_get od).1 e
    · exact (own e z).2 h hh rfl
    · exact absurd (by rw [c]) (fresh h.id (List.mem_append_left _ (List.mem_map_of_mem hh)))
  have nodup : ((List.range made.attempts.val.length).flatMap (namesOf (named o) g)).Nodup := by
    refine List.nodup_flatMap.2 ⟨fun k _ => List.nodup_iff_getElem?_ne_getElem?.2 fun p p' lt hp e => ?_,
      List.pairwise_lt_range.imp fun {k k'} lt x a b => ?_⟩
    · exact lt.ne (inj (e.trans (List.getElem?_eq_getElem hp)) (List.getElem?_eq_getElem hp)).2
    · obtain ⟨_, a⟩ := List.mem_iff_getElem?.1 a
      obtain ⟨_, b⟩ := List.mem_iff_getElem?.1 b
      exact lt.ne (inj a b).1
  have spec := pass_spec r.tied (named o) o.signers.val made
  simp only [hg] at spec
  obtain ⟨ti, ek, ep, sub, att, it⟩ := spec fresh fit.new.1 nodup fun k _ h hh e => lockedOf hh e
  obtain ⟨h1, h2, h3⟩ := passed_whole (points := points) pr locked (once f od sg (fun x ow => (nm x ow).1) (by rw [st]; simp))
  have g1 : Lasts j B (passed B n (request η sh o) j points) := passed_lasts
  have s1 : (passed B n (request η sh o) j points).status j n = .passed := passed_status
  have rest : (passed B n (request η sh o) j points).key = B.key ∧ (passed B n (request η sh o) j points).keyed = B.keyed ∧
    (passed B n (request η sh o) j points).releases = B.releases := ⟨rfl, rfl, rfl⟩
  generalize passed B n (request η sh o) j points = B1 at *
  generalize hL : ((List.range (named o).length).filter fun k => (g, k) ∉ l.keys).map (fun k => (g, k)) = L
  have inL {k : ℕ} : (∃ x ∈ L, (n, k) = nameOf η x) ↔ k < (named o).length ∧ (g, k) ∉ l.keys := by
    subst hL
    simp [nameOf, num, and_assoc]
  have onlyN {x} (hx : x ∈ L) : nameOf η x = (n, x.2) := by
    subst hL
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
    simp [nameOf, num]
  obtain ⟨e1, e2, e3, e4, e5⟩ := shut_rest (η := η) (j := j) (B := B1) L
  have dheld := shut_held (η := η) (j := j) (B := B1) L
  have dphase := shut_phase (η := η) (j := j) (B := B1) L
  generalize shut η j B1 L = D at *
  have gr : Lasts j B D := ⟨e3.trans g1.1, fun k h => by rw [e4]; exact g1.2 k h⟩
  have born : Born η j D g .attempts o.signers.val := ⟨by rw [num, e4]; exact s1, _, by rw [num, gr.1]; exact hr, pr, rfl⟩
  have namedD {k part : ℕ} {x} (e : (namesOf (named o) g k)[part]? = some x) : Named η sh j D x part o.signers.val := by
    obtain ⟨a, row, z | ⟨z, rfl⟩⟩ := (namesOf_get od).1 e
    · exact (own row z).1.lasts gr
    · obtain ⟨u, v⟩ := new_part od row z
      rw [Named, if_neg u.ne']; exact ⟨born, (index_split u v).2⟩
  have dn {i y} (h : (request η sh o).Names n i y) : D.held j y = some (if (g, i) ∈ l.keys then .bound (n, i) else .free) := by
    rw [dheld, h1 i y h]
    simp only [Option.some.injEq, Hold.bound.injEq, inL, ← size, h.1, true_and]
    split_ifs <;> rfl
  have keysG {k : ℕ} (h : (g, k) ∈ l.keys) : k < made.attempts.val.length ∧ ∀ a ∈ l.attempts, a.key = (g, k) → a.flight = none := by
    have (a) (ha : a ∈ l.attempts) (e : a.key = (g, k)) : k < made.attempts.val.length ∧ a.flight = none := by
      rcases att a ha with c | ⟨k', lt, c, -, -, d⟩
      · exact absurd (by rw [e]) (fresh a.key (List.mem_append_right _ (List.mem_map_of_mem c)))
      · rw [e] at c; cases c; exact ⟨lt, d⟩
    obtain ⟨a, ha, e⟩ := List.mem_map.1 h
    exact ⟨(this a ha e).1, fun a ha e => (this a ha e).2⟩
  -- Each item of the new memory: named by an attempt of the batch, or an old item that no attempt names.
  have split : ∀ h' ∈ l.items, (∃ k part : ℕ, (namesOf (named o) g k)[part]? = some h'.id ∧ h'.state = settle l.keys (.bound (g, k)) ∧
      signersOf h'.item = o.signers.val ∧ Named η sh j D h'.id (partOf h'.item) o.signers.val ∧
      ∀ y pool, h'.item = .Nonce y pool → Pooled η sh (η.batch h'.id.1) pool) ∨
      ∃ h ∈ m.items, h'.id = h.id ∧ h'.item = h.item ∧ h'.state = (if h.state = .locked then .free else h.state) ∧
        ∀ k, h.id ∉ namesOf (named o) g k := fun h' hh => by
    obtain ⟨h, hm, c1, c2, c3, c4⟩ := it h' hh
    have gets {k : ℕ} (e : h.id ∈ namesOf (named o) g k) (lk : h.state = .locked) : ∃ k part : ℕ, (namesOf (named o) g k)[part]? = some h'.id ∧
        h'.state = settle l.keys (.bound (g, k)) := by
      by_cases c : ∃ k < made.attempts.val.length, h.id ∈ namesOf (named o) g k
      · obtain ⟨k, lt, e⟩ := c
        obtain ⟨p, z⟩ := List.mem_iff_getElem?.1 e
        exact ⟨k, p, c1 ▸ z, c3 k lt e⟩
      · obtain ⟨p, z⟩ := List.mem_iff_getElem?.1 e
        refine ⟨k, p, c1 ▸ z, ?_⟩
        rw [c4 fun k lt e => c ⟨k, lt, e⟩, freed_state, if_pos lk]
        exact (if_neg fun d => c ⟨k, (keysG d).1, e⟩).symm
    rcases List.mem_append.1 hm with d | d
    · by_cases c : ∃ k, h.id ∈ namesOf (named o) g k
      · obtain ⟨k, e⟩ := c
        have lk := lockedOf d e
        obtain ⟨x, hx, -, s⟩ := r.locked h d lk
        cases hx
        obtain ⟨a1, -, a3⟩ := r.items h d (by rw [s]; exact sg)
        obtain ⟨k, p, u, v⟩ := gets e lk
        exact .inl ⟨k, p, u, v, by rw [c2, s], by rw [c1, c2, ← s]; exact a1.lasts gr, by rw [c1, c2]; exact a3⟩
      · exact .inr ⟨h, d, c1, c2, by rw [c4 fun k _ e => c ⟨k, e⟩, freed_state], fun k e => c ⟨k, e⟩⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 d
      obtain ⟨u1, u2, u3⟩ := fit.new.2 x hx
      have e : (namesOf (named o) g (x.1.val / stages sh.group.profile))[1 + x.1.val % stages sh.group.profile]? = some (g, x.1.val) := by
        rw [List.getD_eq_getElem?_getD] at u3
        cases z : (named o)[x.1.val / stages sh.group.profile]? with
        | none => simp [z] at u3
        | some a =>
          refine (namesOf_get od).2 ⟨a, z, .inr ⟨by simpa [z] using u3, ?_⟩⟩
          have := Nat.div_add_mod' x.1.val (stages sh.group.profile)
          exact Prod.ext rfl (by dsimp only; omega)
      obtain ⟨k, p, u, v⟩ := gets (List.mem_of_getElem? e) rfl
      refine .inl ⟨k, p, u, v, by rw [c2]; simp only [signersOf, u2], ?_, fun _ _ z => by rw [c2] at z; cases z⟩
      rw [c1, c2]; simp only [partOf, u1]; exact namedD e
  refine ⟨by rw [e1, e2, rest.1, rest.2.1]; exact r.key, ti.1, fun h hh x e => ⟨ti.2 h hh x e, ?_⟩, fun h hh e => ?_, fun h hh s => ?_,
    fun x hx => ?_, fun x hx s => (r.pools x (ep ▸ hx) s).lasts gr, fun a ha => ?_, fun x hx => by cases hx⟩
  · rcases split h hh with ⟨_, _, -, -, c, -⟩ | ⟨h', d, -, c2, c3, -⟩
    · rw [c]; exact sg
    · rw [c3] at e; split_ifs at e
      rw [c2]; exact (r.bound h' d x e).2
  · rcases split h hh with ⟨_, _, -, c, -⟩ | ⟨h', d, -, -, c3, -⟩
    · rw [c] at e; cases settle_locked.1 e
    · rw [c3] at e; split_ifs at e with c; exact absurd e c
  · rcases split h hh with ⟨k, p, u, v, c, a1, a3⟩ | ⟨h', d, c1, c2, c3, c4⟩
    · refine ⟨c ▸ a1, fun y hy => ?_, a3⟩
      rw [dn ((names_at f od t num).2 ⟨p, _, u, (a1.part_unique (namedD u)) ▸ stands_iff.1 hy⟩), v]
      by_cases z : (g, k) ∈ l.keys
      · simp only [settle, if_pos z, hold]
        rw [if_neg, nameOf, num]
        rintro ⟨a, ha, e, x, hx, -⟩
        rw [(keysG z).2 a ha e] at hx; cases hx
      · simp only [settle, if_neg z, hold]
    · obtain ⟨a1, a2, a3⟩ := r.items h' d (c2 ▸ s)
      refine ⟨by rw [c1, c2]; exact a1.lasts gr, fun y hy => ?_, by rw [c1, c2]; exact a3⟩
      have hy' : Stands η sh h' y := by rw [stands_iff] at hy ⊢; rwa [c1, c2] at hy
      have un : ∀ i, ¬ (request η sh o).Names n i y := fun i z => by
        obtain ⟨p, x, u, at'⟩ := (names_at f od t num).1 z
        obtain ⟨rfl, -⟩ := (stands_iff.1 hy').unique f.batch at' a1.placed (namedD u).placed
        exact c4 i (List.mem_of_getElem? u)
      rw [dheld, h2 y un, a2 y hy', c3]
      by_cases lk : h'.state = .locked
      · simp [lk, hold]
      · rw [if_neg lk, if_neg (fun z => hold_ne_locked lk n (Option.some.inj z)), if_neg,
          hold_same (m := m) (w := some (n, o)) lk fun x z a k => ⟨fun ha => (att a ha).resolve_right ?_, fun ha => sub ha⟩]
        · rintro ⟨_, -, e, -⟩
          exact fresh x (List.mem_append_right _ (r.bound h' d x z).1) (by rw [← k, e])
        · rintro ⟨x, hx, z⟩
          cases e : h'.state with
          | locked => exact lk e
          | free => simp [e, hold] at z
          | bound v =>
            simp only [e, hold, onlyN hx] at z
            split_ifs at z <;> simp only [Option.some.injEq, Hold.bound.injEq, nameOf, Prod.mk.injEq, reduceCtorEq] at z
            exact fresh v (List.mem_append_right _ (r.bound h' d v e).1) (f.batch (z.1.trans num.symm))
  · obtain ⟨a1, a2⟩ := r.kits x (ek ▸ hx)
    refine ⟨a1.lasts gr, ?_⟩
    rw [dheld, h2 _ fun i z => by obtain ⟨_, _, -, c⟩ := (names_at f od t num).1 z; exact At.not_kit c, a2]
    simp
  · rcases att a ha with c | ⟨k, lt, c1, c2, c3, c4⟩
    · have ne : η.batch a.key.1 ≠ n := fun e =>
        fresh a.key (List.mem_append_right _ (List.mem_map_of_mem c)) (f.batch (e.trans num.symm))
      refine (r.attempts a c).lasts gr ?_ (e5.trans rest.2.2)
      rw [dphase, if_neg, h3, if_neg fun z => ne z.1]
      rintro ⟨x, hx, z⟩
      rw [onlyN hx] at z; exact ne (Prod.ext_iff.1 z).1
    · have lt' : k < (named o).length := lt.trans_le fit.attempts.1
      have row := List.getElem?_eq_getElem lt'
      have len := (od.parts _ (List.getElem_mem lt')).1
      have get {p : ℕ} {x : Ident} (e : (namesOf (named o) g k)[p]? = some x) : a.names[p]! = x := by rw [List.getElem!_eq_getElem?_getD, c3, e]; rfl
      refine ⟨by rw [c1, c2]; exact born, ⟨?_, fun p x e => by rw [c2]; exact namedD (c3 ▸ e)⟩, fun q hq => ?_, ?_⟩
      · simp [c3, namesOf, List.getD_eq_getElem?_getD, row, len]
      · rw [c1] at hq ⊢
        have : q = request η sh o := by
          have hq' : D.requests[η.batch g]? = some q := hq
          rw [num, gr.1, hr] at hq'; exact (Option.some.inj hq').symm
        subst this
        obtain ⟨⟨x, e, nx⟩, bl⟩ := row_reads f od row
        refine ⟨by rw [get ((namesOf_get od).2 ⟨_, row, .inl e⟩)]; exact nx, fun b => ?_⟩
        obtain ⟨z, e, kk⟩ := bl b
        cases z with
        | some x => rw [get ((namesOf_get od).2 ⟨_, row, .inl e⟩)]; simp [Request.blockAt, kk]
        | none =>
          rw [get ((namesOf_get od).2 ⟨_, row, .inr ⟨e, rfl⟩⟩)]
          simp only [Request.blockAt, kk, birth, (index_split (new_part od row e).1 (new_part od row e).2).1]; rfl
      · rw [c4, c1]
        have : (g, k) ∈ l.keys := c1 ▸ List.mem_map_of_mem ha
        show D.phase j (nameOf η (g, k)) = _
        rw [show nameOf η (g, k) = (n, k) by simp [nameOf, num], dphase, if_neg fun z => (inL.1 z).2 this, h3, if_pos ⟨rfl, size ▸ lt'⟩]

theorem passes_holds : Passes := by
  intro π η P j C N B n o points m pass f r due
  refine ⟨fun τ all made t new fit => ?_, fun c pool g l y t new fit h => passes_nonces f r due t new fit h,
    fun c g l β y t new fit h => passes_kits f r due t new fit h⟩
  intro m'
  unfold asSigner
  split_ifs with sg
  swap
  · exact passes_helper r sg new fit
  obtain ⟨⟨hr, st⟩, -⟩ := (r.work _ rfl).2.2 sg
  have num := new.2.2.2 sg
  refine takes_pass r.key_some hr st (due sg) ?_
  have := takes_shut (C := C) (N := N) (B := passed B n (request η P.share o) j points) r.key_some (fun x hx => by
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
    rw [num]; exact Option.isSome_iff_exists.2 ⟨_, hr⟩) (passes_signer (points := points) f r sg t new fit)
  simpa only [List.map_map, Function.comp_def, num] using this

end Refine.Serac.Model
