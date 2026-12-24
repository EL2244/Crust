import Pingo.Game.Wire.Tables.Made

/-! # Pingo: the tables when a hidden value is minted or shown -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold Coin Relation Pingo.Ledger
variable {Γ : Family} {g : Table Γ} {C : Finset (Party Γ)} {key : KeyOnly.Public} {s s' s₁ s₂ : Mir Γ} {L L' : Rec Γ}
  {pick : Dig → Serial → Serial → Option Challenge} {U : Tapes Γ} {pid ct vw lst : Dig} {b k : Serial} {i j : Place Γ} {Y : Layout Γ}

namespace Tabs
variable (T : Tabs g C key s L)
include T
/-- A call after which the inputs that `D` marks are shown and set. -/
theorem shows {V} (S : Sees V s s') (ht : s.truth.Alike s'.truth) (hb : s.book.Alike s'.book) (H : Stored key s' L) (D : Other Γ → Prop)
    (hit : ∀ y, s'.Hit C y → s.Hit C y) (gone : ∀ y, s.Hit C y → s.Kept y → s'.Hit C y ∨ D y)
    (set : ∀ y, D y → ∃ a, s'.book.table (.other y) = some a ∧ L.Has (.other y) a ∧ ¬ s'.Hit C y ∧ s'.Made y)
    (rest : ∀ z, (∀ y, D y → z ≠ .other y) → s'.book.table z = s.book.table z) : Tabs g C key s' L := by
  refine T.move T.agrees H (fun z a e => ?_) (fun z a e => ?_) (fun _ _ => .inl) (fun y h => .inl (hit y h)) (fun y a h k m => ?_)
    (fun _ => S.waits (ht.lock ▸ fun _ _ => id)) (fun _ h => h.imp (hb.calls ▸ id) S.made) fun _ _ _ h => S.kept ht ▸ h
  · by_cases q : ∃ y, D y ∧ z = .other y
    · obtain ⟨y, d, rfl⟩ := q
      obtain ⟨a', e', m, -⟩ := set y d
      rwa [T.once.single (T.table _ _ e) m]
    · exact (rest z fun y d e => q ⟨y, d, e⟩).trans e
  · by_cases q : ∃ y, D y ∧ z = .other y
    · obtain ⟨y, d, rfl⟩ := q
      obtain ⟨a', e', m, n, k⟩ := set y d
      cases e'.symm.trans e
      exact .inr ⟨m, fun _ e => by cases e; exact ⟨n, .inr k⟩⟩
    · exact .inl ((rest z fun y d e => q ⟨y, d, e⟩).symm.trans e)
  · refine (gone y h k).imp_right fun d => .inr ?_
    obtain ⟨a', e', m', -⟩ := set y d
    rwa [T.once.single m m']
theorem on_cover {z} (hp : s.ledger.place ct = some (pid, b, Y)) (hj : Y.S j ∉ C) (hi : Y.S i ∉ C) (idle : ¬ Γ.Active b j)
    (keeper : i ∈ Γ.keepers b) (hc : s.truth.cover ct j i = none)
    (hz : z = s.truth.tapes {Y.S j, Y.S i} (.gate ct (Y.S j) (Y.S i))) :
    Tabs g C key { s with truth := { s.truth with cover := (fun c a b =>
      if (c, a, b) = (ct, j, i) then some (g (.other (.cover ct (Y.S j) (Y.S i) z))) else s.truth.cover c a b) } }
      (⟨.mint (.other (.cover ct (Y.S j) (Y.S i) z)), g _⟩ :: L) := by
  subst hz
  have hid : s.Hit C (.cover ct (Y.S j) (Y.S i) (s.truth.tapes {Y.S j, Y.S i} (.gate ct (Y.S j) (Y.S i)))) :=
    ⟨_, hp, j, i, rfl, rfl, hj, hi, idle, keeper, rfl, fun m => T.gate _ _ _ m hc⟩
  have new := T.unkept hid fun ⟨y, e, p, p', a, a', n⟩ => by
    cases hp.symm.trans e; cases Y.S.injective a; cases Y.S.injective a'; exact n hc
  have G := T.agrees.mint new
  refine T.move G { T.stored.mono G.record with cover := fun c a b u e => ?_, gate := fun c a b m => ?_ } (fun _ _ => id)
    (fun _ _ => .inl) (fun z a m => ?_) (fun y h => .inl ?_) (fun y _ h _ _ => .inl ?_) (fun y h => ?_) (fun y h => h.imp_right ?_)
    fun y h _ => ?_
  · dsimp only at e; split_ifs at e with q
    · cases q; cases e; exact ⟨_, hp, Rec.has_head⟩
    · exact (T.cover c a b u e).imp fun _ q => q.imp_right (·.tail)
  · dsimp only; split_ifs
    exacts [nofun, T.gate c a b m]
  · rcases List.mem_cons.1 m with e | e
    · cases e; exact .inr (.inr ⟨_, rfl, hid, _, hp, j, i, rfl, rfl, by simp⟩)
    · exact .inl e
  · rcases y with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ <;> exact h
  · rcases y with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ <;> exact h
  · cases y <;> exact h
  · rcases y with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ <;> exact id
  · rcases y with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ <;> try exact id
    rintro ⟨y, e, p, p', a, a', n⟩
    refine ⟨y, e, p, p', a, a', ?_⟩
    dsimp only; split_ifs
    exacts [nofun, n]
theorem on_gate {z u} (hp : s.ledger.place ct = some (pid, b, Y)) (hc : s.truth.cover ct j i = some u)
    (hz : z = s.truth.tapes {Y.S j, Y.S i} (.gate ct (Y.S j) (Y.S i))) (hl : s'.ledger = ⟨.gate ct j i, (z, u)⟩ :: s.ledger)
    (ht : s'.truth = s.truth) (hb : s.book.Alike s'.book)
    (tb : s'.book.table = update s.book.table (.other (.cover ct (Y.S j) (Y.S i) z)) (some u)) : Tabs g C key s' L := by
  have ht := Truth.Alike.of_eq ht
  have S : Sees (· = .gate ct j i) s s' := .of_cons (x := .gate ct j i) trivial rfl hl ht.tapes
  refine T.shows S ht hb (S.stored T.stored ht hb (by simp) (by simp) fun _ _ _ e => by cases e; simp [hc])
    (· = .cover ct (Y.S j) (Y.S i) z) (fun y h => ?_) (fun y h k => ?_) ?_ fun z n => by rw [tb, set_ne _ (n _ rfl)]
  · refine hit_cases h (P := fun y => s'.Hit C y → s.Hit C y) (fun _ _ _ _ _ _ => (S.hit_leaf ht.att).1)
      (fun _ _ _ _ => (S.hit_sd ht.sd (by simp) (by simp)).1) (fun _ _ _ _ _ => (S.hit_pad ht.sd (by simp) (by simp)).1)
      (fun _ _ _ _ => (S.hit_turn (by simp)).1) (fun _ _ _ _ => ?_) (fun _ _ _ => (S.hit_lock (by simp)).1) h
    simp only [Mir.Hit, S.place, S.tapes]
    exact fun ⟨y, e, p, p', a, b, c, d, f, k, t, n⟩ => ⟨y, e, p, p', a, b, c, d, f, k, t, fun m => n (S.up _ m)⟩
  · refine hit_cases h (P := fun y => s.Hit C y → s'.Hit C y ∨ y = .cover ct (Y.S j) (Y.S i) z)
      (fun _ _ _ _ _ _ h => .inl ((S.hit_leaf ht.att).2 h)) (fun _ _ _ _ h => .inl ((S.hit_sd ht.sd (by simp) (by simp)).2 h))
      (fun _ _ _ _ _ h => .inl ((S.hit_pad ht.sd (by simp) (by simp)).2 h)) (fun _ _ _ _ h => .inl ((S.hit_turn (by simp)).2 h))
      (fun c _ _ _ => ?_) (fun _ _ _ h => .inl ((S.hit_lock (by simp)).2 h)) h
    simp only [Mir.Hit, S.place, S.tapes]
    rintro ⟨y, e, p, p', rfl, rfl, a, b, f, k, rfl, n⟩
    by_cases q : Inner.gate c p p' = .gate ct j i
    · cases q; cases hp.symm.trans e; exact .inr (hz ▸ rfl)
    · exact .inl ⟨y, e, p, p', rfl, rfl, a, b, f, k, rfl, fun m => n ((S.has _ q).1 m)⟩
  · rintro _ rfl
    obtain ⟨y, e, m⟩ := T.cover _ _ _ u hc
    cases hp.symm.trans e
    refine ⟨u, by rw [tb, set_self], hz ▸ m, fun ⟨y, e, p, p', a, a', _, _, _, _, _, n⟩ => ?_, by simp [Mir.Made, S.place, hp]⟩
    cases hp.symm.trans (S.place ▸ e); cases Y.S.injective a; cases Y.S.injective a'
    exact n (hl ▸ has_cons.2 (.inl rfl))
theorem on_opens {last a} (law : Legal C s.ledger) (ok : s.ledger.Allows C U pick (.opens ct j last))
    (hp : s.ledger.place ct = some (pid, b, Y)) (hl : s'.ledger = ⟨.opens ct j last, a⟩ :: s.ledger) (ht : s.truth.Alike s'.truth)
    (hb : s.book.Alike s'.book)
    (cm : s'.book.table (.other (.digest (.commit pid b (Y.S j) (s.truth.sd pid b j)))) = some (s.book.cm pid b j))
    (pads : ∀ k < Y.size, s'.book.table (.other (.pad pid b (Y.S j) (s.truth.sd pid b j) k)) = some (s.truth.pad pid b j k))
    (rest : ∀ z, z ≠ .other (.digest (.commit pid b (Y.S j) (s.truth.sd pid b j))) →
      (∀ k < Y.size, z ≠ .other (.pad pid b (Y.S j) (s.truth.sd pid b j) k)) → s'.book.table z = s.book.table z) :
    Tabs g C key s' L := by
  have S : Sees (· = .opens ct j last) s s' := .of_cons (x := .opens ct j last) trivial rfl hl ht.tapes
  have lay : s.ledger.layout pid = some Y := place_layout hp
  obtain ⟨_, r⟩ := ok.1
  obtain ⟨-, y, e, -, tw, com⟩ := law.backed r
  cases hp.symm.trans e
  have op {p c l} : s'.ledger.Opened p c l ↔ s.ledger.Opened p c l ∨ (p, c, l) = (pid, b, j) := by
    rw [hl, ok.opened_iff law]
    refine or_congr_right ⟨fun ⟨_, _, _, q, e⟩ => ?_, fun q => by cases q; exact ⟨_, _, _, rfl, hp⟩⟩
    cases q; cases hp.symm.trans e; rfl
  have sd {p c l x} : s'.Hit C (.digest (.commit p c l x)) ↔ s.Hit C (.digest (.commit p c l x)) ∧ (p, c, l) ≠ (pid, b, Y.S j) := by
    simp only [Mir.Hit, S.layout, ht.sd, S.has (.commit ..) (by simp), op, not_or]
    refine ⟨fun ⟨Y', e, l', a, m, q, n, n'⟩ => ⟨⟨Y', e, l', a, m, q, n⟩, fun u => ?_⟩,
      fun ⟨⟨Y', e, l', a, m, q, n⟩, u⟩ => ⟨Y', e, l', a, m, q, n, fun v => ?_⟩⟩
    · cases u; cases lay.symm.trans e; cases Y.S.injective a; exact n' rfl
    · cases v; cases lay.symm.trans e; exact u (a ▸ rfl)
  have mine {x} (h : s.Hit C (.digest (.commit pid b (Y.S j) x))) : x = s.truth.sd pid b j := by
    obtain ⟨Y', e, l, a, -, q, -⟩ := h
    cases lay.symm.trans e; cases Y.S.injective a; exact q.symm
  have made : s'.Made (.digest (.commit pid b (Y.S j) (s.truth.sd pid b j))) := ⟨Y, S.layout ▸ lay, j, rfl, S.up _ com⟩
  refine T.shows S ht hb (S.stored T.stored ht hb (by simp) (by simp) (by simp))
    (fun y => y = .digest (.commit pid b (Y.S j) (s.truth.sd pid b j)) ∨ ∃ k < Y.size, y = .pad pid b (Y.S j) (s.truth.sd pid b j) k)
    (fun y h => ?_) (fun y h k => ?_) ?_ fun z n => rest z (n _ (.inl rfl)) fun k hk => n _ (.inr ⟨k, hk, rfl⟩)
  · exact hit_cases h (P := fun y => s'.Hit C y → s.Hit C y) (fun _ _ _ _ _ _ => (S.hit_leaf ht.att).1)
      (fun _ _ _ _ h => (sd.1 h).1) (fun _ _ _ _ _ h => (sd.1 h).1) (fun _ _ _ _ => (S.hit_turn (by simp)).1)
      (fun _ _ _ _ => (S.hit_cover (by simp)).1) (fun _ _ _ => (S.hit_lock (by simp)).1) h
  · refine hit_cases h (P := fun y => s.Hit C y → s.Kept y → s'.Hit C y ∨ y = .digest (.commit pid b (Y.S j) (s.truth.sd pid b j)) ∨
        ∃ k < Y.size, y = .pad pid b (Y.S j) (s.truth.sd pid b j) k)
      (fun _ _ _ _ _ _ h _ => .inl ((S.hit_leaf ht.att).2 h)) (fun p c l x h _ => ?_) (fun p c l x k h u => ?_) (fun _ _ _ _ _ k => k.elim)
      (fun _ _ _ _ h _ => .inl ((S.hit_cover (by simp)).2 h)) (fun _ _ _ h _ => .inl ((S.hit_lock (by simp)).2 h)) h k
    all_goals by_cases q : (p, c, l) = (pid, b, Y.S j)
    · cases q; exact .inr (.inl (by rw [mine h]))
    · exact .inl (sd.2 ⟨h, q⟩)
    · cases q
      obtain ⟨Y', e, l, -, u⟩ := u
      obtain ⟨w, u⟩ := Option.ne_none_iff_exists'.1 u
      obtain ⟨-, -, Y'', e', -, -, -, lt⟩ := law.backed (twist_mem u)
      cases lay.symm.trans e'
      exact .inr (.inr ⟨k, lt, by rw [mine h]⟩)
    · exact .inl (sd.2 ⟨h, q⟩)
  · rintro _ (rfl | ⟨k, hk, rfl⟩)
    · exact ⟨_, cm, T.cm _ _ _ _ lay com, fun h => (sd.1 h).2 rfl, made⟩
    · exact ⟨_, pads k hk, (T.pad _ _ _ _ _ lay (tw k hk)).1, fun h => (sd.1 h).2 rfl, made⟩
theorem on_prove {a u v} (law : Legal C s.ledger) (ok : s.ledger.Allows C U pick (.prove ct k j))
    (hp : s.ledger.place ct = some (pid, b, Y)) (ha : s.truth.att pid b k j = some a) (hu : u = maskedLeaf s.truth.tapes Y pid b j a)
    (hl : s'.ledger = ⟨.prove ct k j, some (a.salt, u, v)⟩ :: s.ledger) (ht : s.truth.Alike s'.truth) (hb : s.book.Alike s'.book)
    (tb : s'.book.table = update s.book.table (.other (.digest (.leaf pid b k (Y.S j) a.salt u))) (some (s.book.leaf pid b k j))) :
    Tabs g C key s' L := by
  have hY := place_layout hp
  have m := T.leaf pid b k j Y hY a ha
  rw [← hu] at m
  have lay : s'.ledger.layout = s.ledger.layout := by rw [hl]; rfl
  have pl : s'.ledger.place = s.ledger.place := by rw [hl]; rfl
  have hit y (n : ∀ p b k i x v, y ≠ .digest (.leaf p b k i x v)) : s'.Hit C y ↔ s.Hit C y := by
    rcases y with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _
    case digest.leaf => exact (n _ _ _ _ _ _ rfl).elim
    all_goals simp [Mir.Hit, Opened, Tossed, Mir.Released, hl, ht.tapes, ht.sd]
  refine T.move T.agrees (stored_up ok hl ht hb T.stored (by simp)) (fun z w e => ?_) (fun z w e => ?_) (fun _ _ => .inl) (fun y h => .inl ?_)
    (fun y d h k' m' => ?_) (fun _ => waits_up ok hl ht) (fun y h => h.imp (hb.calls ▸ id) (made_up ok hl)) fun _ _ _ => kept_up ok hl ht
  · rw [tb]
    by_cases c : z = .other (.digest (.leaf pid b k (Y.S j) a.salt u))
    · subst c; rw [T.once.single (T.table _ _ e) m]; exact set_self ..
    · exact (set_ne _ c _).trans e
  · rw [tb] at e
    by_cases c : z = .other (.digest (.leaf pid b k (Y.S j) a.salt u))
    · subst c; cases (set_self s.book.table _ _).symm.trans e
      refine .inr ⟨m, fun y e => ?_⟩
      cases e
      refine ⟨fun ⟨_, e, _, e', _, n⟩ => ?_, .inr ⟨Y, lay ▸ hY, j, rfl, hl ▸ Has.cons ((T.att ..).1 (by simp [ha]))⟩⟩
      cases (lay ▸ hY :).symm.trans e; cases Y.S.injective e'
      exact n ⟨ct, _, pl ▸ hp, by rw [hl, proved_hit, if_pos rfl]⟩
    · exact .inl ((set_ne _ c _).symm.trans e)
  · by_cases c : ∀ p b k i x v, y ≠ .digest (.leaf p b k i x v)
    · exact (hit y c).1 h
    simp only [not_forall, not_not] at c
    obtain ⟨p, b', k', i, x, v, rfl⟩ := c
    obtain ⟨Y', e, j', e', u, n⟩ := h
    exact ⟨Y', lay ▸ e, j', e', ht.att ▸ u, fun ⟨c, y, q, q'⟩ => n ⟨c, y, pl ▸ q, hl ▸ ok.proved q'⟩⟩
  · by_cases c : ∀ p b k i x v, y ≠ .digest (.leaf p b k i x v)
    · exact .inl ((hit y c).2 h)
    simp only [not_forall, not_not] at c
    obtain ⟨p, b', k'', i, x, v, rfl⟩ := c
    obtain ⟨Y', e, j', rfl, ⟨a', e', rfl⟩, n⟩ := h
    refine (Classical.em _).symm.imp (fun n => ⟨Y', lay ▸ e, j', rfl, ⟨a', ht.att ▸ e', rfl⟩, n⟩) fun ⟨c, y, q, q'⟩ => .inr ?_
    rw [hl, proved_hit] at q'; rw [pl] at q
    split_ifs at q' with r
    · cases r; cases q'; cases hp.symm.trans q; cases ha.symm.trans e'
      obtain ⟨_, f, _, f', _, f'', rfl⟩ := k'
      cases hY.symm.trans f; cases Y.S.injective f'; cases ha.symm.trans f''; subst hu
      rw [tb, T.once.single m' m]; exact set_self ..
    · exact (n ⟨c, y, q, q'⟩).elim
theorem responded {x a u} (hx : s.ledger.scene vw = some x) (hp : s.ledger.place x.ct = some (pid, b, Y))
    (hl : s'.ledger = ⟨.respond vw j, a⟩ :: s.ledger)
    (ht : s'.truth = { s.truth with lock := fun v j' => if (v, j') = (vw, j) then some u else s.truth.lock v j' }) (hb : s'.book = s.book)
    (G : Agrees g L L') (lk : j ∈ Γ.keepers b → L'.Has (.other (.lock vw (Y.S j) (keyAt s.truth.tapes Y vw j))) u)
    (minted : ∀ z a, L'.Has z a → L.Has z a ∨ ∃ x, z = .other (.lock vw (Y.S j) x) ∧ s.Hit C (.lock vw (Y.S j) x)) : Tabs g C key s' L' := by
  have S : Sees (· = .respond vw j) s s' := .of_cons (x := .respond vw j) trivial rfl hl (by rw [ht])
  let s₀ : Mir Γ := { s' with truth := s.truth }
  have S₀ : Sees (· = .respond vw j) s s₀ := .of_cons (x := .respond vw j) trivial rfl hl rfl
  have hit : s'.Hit C = s.Hit C := by
    rw [← S₀.hit (C := C) (.refl _) (by simp) (by simp) (by simp) (by simp) (by simp)]
    obtain ⟨B, l, f, t⟩ := s'; cases ht; rfl
  have lock v j' (n : s.truth.lock v j' ≠ none) : s'.truth.lock v j' ≠ none := by rw [ht]; dsimp only; split_ifs <;> simp [n]
  have kept y (h : s.Kept y) : s'.Kept y := by
    rcases y with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ <;> simp only [Mir.Kept, S.layout, S.place, S.scene, S.twist, S.tapes] at h ⊢
    case lock => exact let ⟨x, e, y, e', p, q, n⟩ := h; ⟨x, e, y, e', p, q, lock _ _ n⟩
    all_goals first | exact h | (rw [ht]; exact h)
  have H := (S₀.stored T.stored (.refl _) (.of_eq hb) (by simp) (by simp) (by simp)).mono G.record
  refine T.move G ?_ (fun _ _ e => hb ▸ e) (fun _ _ e => .inl (hb ▸ e)) (fun z a m => (minted z a m).imp_right fun ⟨y, e, h⟩ =>
    .inr ⟨_, e, hit ▸ h, x, S.scene ▸ hx, _, S.place ▸ hp, j, rfl, by simp [ht]⟩) (fun _ h => .inl (hit ▸ h))
    (fun _ _ h _ _ => .inl (hit ▸ h)) (fun _ => S.waits lock) (fun _ h => h.imp (hb ▸ id) S.made) fun y _ _ => kept y
  have fin : s'.ledger.Has (.respond vw j) ∧ s'.ledger.scene vw = some x ∧ s'.ledger.place x.ct = some (pid, b, Y) :=
    ⟨hl ▸ has_cons.2 (.inl rfl), S.scene ▸ hx, S.place ▸ hp⟩
  obtain ⟨B, l, f, t⟩ := s'
  cases ht
  refine { H with lock := fun v j' w e => ?_ }
  dsimp only at e
  split_ifs at e with c
  · cases c; cases e; exact ⟨fin.1, x, fin.2.1, _, fin.2.2, lk⟩
  · exact H.lock v j' w e
/-- The response of a keeper, whose lock is minted. -/
theorem on_lock {x a} (law : Legal C s.ledger) (ok : s.ledger.Allows C U pick (.respond vw j)) (hx : s.ledger.scene vw = some x)
    (hp : s.ledger.place x.ct = some (pid, b, Y)) (keeper : j ∈ Γ.keepers b) (hl : s'.ledger = ⟨.respond vw j, a⟩ :: s.ledger)
    (ht : s'.truth = { s.truth with lock := (fun v j' => if (v, j') = (vw, j) then
      some (g (.other (.lock vw (Y.S j) (keyAt s.truth.tapes Y vw j)))) else s.truth.lock v j') }) (hb : s'.book = s.book) :
    Tabs g C key s' (⟨.mint (.other (.lock vw (Y.S j) (keyAt s.truth.tapes Y vw j))), g _⟩ :: L) := by
  have fresh := ok.fresh law trivial
  have honest : Y.S j ∉ C := by
    obtain ⟨_, e, -, _, e', p, -, o⟩ := ok
    cases hx.symm.trans e; exact law.bind_honest hp (law.backed (law.own_prove o)).1
  have hit : s.Hit C (.lock vw (Y.S j) (keyAt s.truth.tapes Y vw j)) := by
    refine ⟨x, hx, _, hp, j, rfl, honest, keeper, rfl, fun ⟨_, e, _, e', _, a, _, u⟩ => ?_⟩
    cases hx.symm.trans e; cases hp.symm.trans e'
    obtain ⟨-, _, e, -, _, e', v⟩ := law.backed (u j honest)
    cases hx.symm.trans e; cases hp.symm.trans e'
    obtain ⟨a, -, q⟩ := (mem_filter.1 keeper).2
    exact fresh (v ⟨a, q⟩)
  have new := T.unkept hit fun ⟨_, e, _, e', p, q, n⟩ => by
    cases hx.symm.trans e; cases hp.symm.trans e'; cases Y.S.injective q
    obtain ⟨u, e⟩ := Option.ne_none_iff_exists'.1 n
    exact fresh (T.lock _ _ u e).1
  refine T.responded hx hp hl ht hb (T.agrees.mint new) (fun _ => Rec.has_head) fun z a m => (List.mem_cons.1 m).symm.imp_right fun e => ?_
  cases e; exact ⟨_, rfl, hit⟩
/-- The response of a signer that is no keeper. -/
theorem on_respond {x a u} (hx : s.ledger.scene vw = some x) (hp : s.ledger.place x.ct = some (pid, b, Y)) (other : j ∉ Γ.keepers b)
    (hl : s'.ledger = ⟨.respond vw j, a⟩ :: s.ledger)
    (ht : s'.truth = { s.truth with lock := fun v j' => if (v, j') = (vw, j) then some u else s.truth.lock v j' })
    (hb : s'.book = s.book) : Tabs g C key s' L := by
  exact T.responded hx hp hl ht hb T.agrees (fun k => (other k).elim) fun _ _ => .inl
end Tabs
end Pingo.Game
