import Pingo.Game.Wire.Frame.Names

/-! # Pingo: what each call changes in the true game, and the usual changes of the book -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold Coin Relation Pingo.Ledger
variable {Γ : Family} {l : Ledger Γ} {t t' : Truth Γ} {x : Inner Γ} {pid ct vw : Dig} {b k : Serial} {i j : Place Γ}

namespace Alters
/-- A call that changes no secret. The flag, the claim and the vectors of a folding may change. -/
theorem same (n : ∀ pid b k j, x ≠ .leaf pid b k j := by simp) (tapes : t'.tapes = t.tapes := by rfl) (fair : t'.fair = t.fair := by rfl)
    (att : t'.att = t.att := by rfl) (sd : t'.sd = t.sd := by rfl) (pad : t'.pad = t.pad := by rfl)
    (cover : t'.cover = t.cover := by rfl) (lock : t'.lock = t.lock := by rfl) (pick : t'.pick = t.pick := by rfl)
    (msgs : t'.msgs = t.msgs := by rfl) : Alters l x t t' :=
  ⟨tapes, fair, fun _ _ _ _ => .inl (by rw [att]), fun _ _ _ _ e => (n _ _ _ _ e).elim, fun _ _ _ => .inl (by rw [sd]),
    fun _ _ _ _ => .inl (by rw [pad]), fun _ _ _ => .inl (by rw [cover]), fun _ _ => .inl (by rw [lock]),
    fun _ _ => .inl (by rw [pick]), fun _ m => .inl (msgs ▸ m)⟩
theorem on_leaf {a} (e : t.att pid b k j = none) : Alters l (.leaf pid b k j) t (t.put pid b k j a) :=
  { same (l := l) (x := .coins pid) (t := t) (t' := t) with
    att := fun p b' k' j' => by
      by_cases q : (p, b', k', j') = (pid, b, k, j)
      · cases q; exact .inr (.inl rfl)
      · exact .inl (if_neg q)
    made := fun _ _ _ _ q => by cases q; exact ⟨e, by simp [Truth.put]⟩
    sd := fun _ _ _ => .inl rfl, pad := fun _ _ _ _ => .inl rfl, cover := fun _ _ _ => .inl rfl, lock := fun _ _ => .inl rfl
    pick := fun _ _ => .inl rfl, msgs := fun _ => .inl }
theorem on_commit {sd} : Alters l (.commit pid b j) t
    { t with sd := fun p b' j' => if (p, b', j') = (pid, b, j) then sd else t.sd p b' j' } :=
  { same (l := l) (x := .commit pid b j) (t := t) (t' := t) with
    sd := fun p b' j' => by
      by_cases q : (p, b', j') = (pid, b, j)
      · cases q; exact .inr rfl
      · exact .inl (if_neg q) }
theorem on_cells {w a y h u} (e : t.att pid b k j = some a) : Alters l (.cells pid b k j w) t
    { t.put pid b k j { a with nonce := y, held := h } with
      pad := fun p b' j' k' => if (p, b', j', k') = (pid, b, j, k) then u else t.pad p b' j' k' } :=
  { same (l := l) (x := .cells pid b k j w) (t := t) (t' := t) with
    att := fun p b' k' j' => by
      by_cases q : (p, b', k', j') = (pid, b, k, j)
      · cases q; exact .inr (.inr ⟨a, _, e, if_pos rfl, rfl, rfl, .inl ⟨w, rfl⟩⟩)
      · exact .inl (if_neg q)
    made := nofun
    pad := fun p b' j' k' => by
      by_cases q : (p, b', j', k') = (pid, b, j, k)
      · cases q; exact .inr ⟨w, rfl⟩
      · exact .inl (if_neg q) }
theorem on_score {c a h n} (e : t.att pid b k j = some a) :
    Alters l (.score pid b k j c) t (t.put pid b k j { a with held := h, score := n }) :=
  { same (l := l) (x := .score pid b k j c) (t := t) (t' := t) with
    att := fun p b' k' j' => by
      by_cases q : (p, b', k', j') = (pid, b, k, j)
      · cases q; exact .inr (.inr ⟨a, _, e, if_pos rfl, rfl, rfl, .inr ⟨⟨c, rfl⟩, rfl⟩⟩)
      · exact .inl (if_neg q)
    made := nofun }
theorem on_respond {u} : Alters l (.respond vw j) t
    { t with lock := fun v j' => if (v, j') = (vw, j) then some u else t.lock v j' } :=
  { same (l := l) (x := .respond vw j) (t := t) (t' := t) with
    lock := fun v j' => by
      by_cases q : (v, j') = (vw, j)
      · cases q; exact .inr rfl
      · exact .inl (if_neg q) }
theorem on_opens {y r Y} (e : l.place ct = some (pid, b, Y)) : Alters l (.opens ct j (some y)) t
    { t with pick := update t.pick pid (update (t.pick pid) b r), msgs := y.1 :: t.msgs } :=
  { same (l := l) (x := .opens ct j (some y)) (t := t) (t' := t) with
    pick := fun p b' => by
      by_cases q : p = pid
      · subst q; by_cases q : b' = b
        · subst q; exact .inr ⟨ct, j, y, Y, rfl, e⟩
        · simp [q]
      · simp [q]
    msgs := fun m q => (List.mem_cons.1 q).symm.imp_right fun q => ⟨ct, j, y.2, by rw [q]⟩ }
/-- Covers that were not yet drawn, for a gate or a reply. -/
theorem on_cover {f} (n : ∀ pid b k j, x ≠ .leaf pid b k j)
    (e : ∀ ct j i, f ct j i = t.cover ct j i ∨ t.cover ct j i = none ∧ (x = .gate ct j i ∨ ∃ y, x = .reply ct i y)) :
    Alters l x t { t with cover := f } := { same (l := l) (t := t) (t' := t) n with cover := e }
end Alters

namespace Change
variable {C : Finset (Party Γ)} {V : Touch Γ → Prop} {s : Mir Γ} {L L' : Rec Γ} {h : Ghost Γ} (w : Lawful C s.truth.tapes s.ledger)
include w
/-- A cover is drawn. -/
theorem covered {u} (e : s.truth.cover ct j i = none) (v : V (.call (.gate ct j i)) ∨ ∃ x, V (.call (.reply ct i x))) (r : L <:+ L') :
    Change C V s L h { s with truth := { s.truth with
      cover := fun c a b => if (c, a, b) = (ct, j, i) then some u else s.truth.cover c a b } } L' h :=
  { grow (V := V) (h := h) w r with
    cover := fun c a b => by
      by_cases q : (c, a, b) = (ct, j, i)
      · cases q; exact .inr ⟨e, v⟩
      · exact .inl (if_neg q) }
/-- A value is set in the table, where no other value stands. -/
theorem set {z a} (e : ∀ a', s.book.table z = some a' → a' = a) :
    Change C V s L h { s with book := { s.book with table := update s.book.table z (some a) } } L h :=
  book w (table := fun z' a' q => by
    by_cases p : z' = z
    · subst p; simp [e a' q]
    · simpa [p] using q)
theorem set_late (v : V (.late pid)) :
    Change C V s L h { s with book := { s.book with late := fun p => s.book.late p ∨ p = pid } } L h :=
  book w (late := fun _ => ⟨.inl, Or.imp_right (· ▸ v)⟩)
theorem set_live {tr} (e : s.book.live pid = none) (v : V (.live pid)) :
    Change C V s L h { s with book := { s.book with live := update s.book.live pid (some tr) } } L h :=
  book w (live := fun p => by
    by_cases q : p = pid
    · subst q; exact .inr ⟨e, v⟩
    · exact .inl (update_of_ne q ..))
theorem set_started {Y p} (v : V (.start pid Y p)) : Change C V s L h
    { s with book := { s.book with started := fun q M i => s.book.started q M i ∨ (q, M, i) = (pid, Y, p) } } L h :=
  book w (started := fun _ _ _ => ⟨.inl, Or.imp_right fun e => by cases e; exact v⟩)
theorem set_listed {lst} (v : s.book.listed lst ∨ V (.call (.list lst pid))) :
    Change C V s L h { s with book := { s.book with listed := fun c => s.book.listed c ∨ c = lst } } L h :=
  book w (listed := fun _ => ⟨.inl, fun e => e.elim .inl fun e => e ▸ v.imp_right (⟨_, ·⟩)⟩)
theorem set_viewed {x} (v : s.book.viewed vw ∨ V (.call (.view vw x))) :
    Change C V s L h { s with book := { s.book with viewed := fun c => s.book.viewed c ∨ c = vw } } L h :=
  book w (viewed := fun _ => ⟨.inl, fun e => e.elim .inl fun e => e ▸ v.imp_right (⟨_, ·⟩)⟩)
theorem set_entered (v : s.book.entered ct ∨ V (.call (.content ct pid b))) (v' : s.book.bound ct j ∨ V (.call (.bind ct j))) :
    Change C V s L h { s with book := { s.book with
      entered := fun c => s.book.entered c ∨ c = ct, bound := fun c p => s.book.bound c p ∨ (c, p) = (ct, j) } } L h :=
  book w (entered := fun _ => ⟨.inl, fun e => e.elim .inl fun e => e ▸ v.imp_right (⟨_, _, ·⟩)⟩)
    (bound := fun _ _ => ⟨.inl, fun e => e.elim .inl fun e => by cases e; exact v'⟩)
theorem set_replied {x} (v : V (.call (.reply ct j x))) :
    Change C V s L h { s with book := { s.book with replied := fun c l => s.book.replied c l ∨ (c, l) = (ct, j) } } L h :=
  book w (replied := fun _ _ => ⟨.inl, Or.imp_right fun e => by cases e; exact ⟨x, v⟩⟩)
theorem set_opened {x} (v : V (.call (.opens ct j x))) :
    Change C V s L h { s with book := { s.book with opened := fun c l => s.book.opened c l ∨ (c, l) = (ct, j) } } L h :=
  book w (opened := fun _ _ => ⟨.inl, Or.imp_right fun e => by cases e; exact ⟨x, v⟩⟩)
theorem set_gated (v : V (.call (.gate ct j i))) : Change C V s L h
    { s with book := { s.book with gated := fun c l l' => s.book.gated c l l' ∨ (c, l, l') = (ct, j, i) } } L h :=
  book w (gated := fun _ _ _ => ⟨.inl, Or.imp_right fun e => by cases e; exact v⟩)
theorem set_leaf {d} (v : V (.call (.leaf pid b k j))) : Change C V s L h { s with book := { s.book with
    leaf := fun p b' k' l => if (p, b', k', l) = (pid, b, k, j) then d else s.book.leaf p b' k' l } } L h :=
  book w (leaf := fun p b' k' l => by
    by_cases q : (p, b', k', l) = (pid, b, k, j)
    · cases q; exact .inr v
    · exact .inl (if_neg q))
theorem set_cm {d} (v : V (.call (.commit pid b j))) : Change C V s L h { s with book := { s.book with
    cm := fun p b' l => if (p, b', l) = (pid, b, j) then d else s.book.cm p b' l } } L h :=
  book w (cm := fun p b' l => by
    by_cases q : (p, b', l) = (pid, b, j)
    · cases q; exact .inr v
    · exact .inl (if_neg q))
theorem set_padded {d u} (v : V (.call (.cells pid b k j u))) : Change C V s L h { s with book := { s.book with
    padded := fun p b' l k' => if (p, b', l, k') = (pid, b, j, k) then d else s.book.padded p b' l k' } } L h :=
  book w (padded := fun p b' l k' => by
    by_cases q : (p, b', l, k') = (pid, b, j, k)
    · cases q; exact .inr ⟨u, v⟩
    · exact .inl (if_neg q))
theorem set_owner {n} (e : h.owner pid j = none) (v : V (.owner pid j)) :
    Change C V s L h s L { h with owner := fun p l => if (p, l) = (pid, j) then some n else h.owner p l } :=
  ghost w (owner := fun p l => by
    by_cases q : (p, l) = (pid, j)
    · cases q; exact .inr ⟨e, v⟩
    · exact .inl (if_neg q))
theorem set_held {y} (e : h.held pid j = none) (v : V (.held pid j)) :
    Change C V s L h s L { h with held := fun p l => if (p, l) = (pid, j) then some y else h.held p l } :=
  ghost w (held := fun p l => by
    by_cases q : (p, l) = (pid, j)
    · cases q; exact .inr ⟨e, v⟩
    · exact .inl (if_neg q))
theorem set_ready {y} (e : h.ready pid j = none) (v : V (.ready pid j)) :
    Change C V s L h s L { h with ready := fun p l => if (p, l) = (pid, j) then some y else h.ready p l } :=
  ghost w (ready := fun p l => by
    by_cases q : (p, l) = (pid, j)
    · cases q; exact .inr ⟨e, v⟩
    · exact .inl (if_neg q))
end Change
end Pingo.Game
