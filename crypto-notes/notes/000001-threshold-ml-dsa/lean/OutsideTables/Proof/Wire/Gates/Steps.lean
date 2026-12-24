import OutsideTables.Proof.Wire.Gates.Inv

/-! # The last boards: each post keeps the invariant, and a test that passes off its gate is a rare event -/
noncomputable section
namespace OutsideTables.Wire.Gates
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item Fp)
variable {p : Profile} {R : Rings p} (C : Finset p.Helper) (Cs : Finset p.Holder) {cap : ℕ}

/-! ## The rare events -/
@[reducible] def partner : Cell R → Cell R
  | .inr (.oracle (.commit n ..)) => .inr (.seals n) | .inr (.oracle (.show n ..)) => .inr (.gifts n) | _ => .inr (.ahead 0)
def Hit : (z : Cell R) → z.Val R → (partner z).Val R → Prop
  | .inr (.oracle (.commit _ a _)), v, w => v = w a
  | .inr (.oracle (.show _ a b _)), v, w => v = (w a).2.2 b
  | _, _, _ => False
/-- A value of `G` meets the commitment of an honest keeper. -/
def Met (T : Cells R) : Prop := ∃ z v w, mark z ∧ T z = some v ∧ T (partner z) = some w ∧ Hit z v w
def IsCommit : Cell R → Prop | .inr (.oracle (.commit ..)) => True | _ => False
def long : (z : Cell R) → z.Val R → Long | .inr (.oracle (.commit ..)), v => v | _, _ => 0
/-- Two calls on commitments of coins meet. -/
def Twice (T : Cells R) : Prop := ∃ z z' v v', IsCommit z ∧ IsCommit z' ∧ z ≠ z' ∧ T z = some v ∧ T z' = some v' ∧ long z v = long z' v'
def Void (B : Board R) (l : Listing p) : Prop := Done Cs B l ∧ B.settled l = none
def Full (l : Listing p) (T : Cells R) : Prop :=
  ∀ t, p.keeper (.coin l.coin) t ∈ C → ∃ x, T (cell (.commit l.coin (p.keeper (.coin l.coin) t) x)) = some (l.sealed t)
/-- A list that was complete with no seeds for the corrupt keepers has them now. -/
def After (B : Board R) (T : Cells R) : Prop := ∃ l, Void Cs B l ∧ Full C l T
def Bad (s : Board R × Cells R) : Prop := Met s.2 ∨ Twice s.2 ∨ After C Cs s.1 s.2
variable {C Cs} {B : Board R} {T : Cells R} {g : Prop}

/-! ## One post -/
/-- A post is a message, or keeps who has sent and the settled seeds. -/
theorem board_ends (ok : p.Ok) {x : Post R} {r} (h : r ∈ ends (board C Cs cap (lockForm C Cs g) x B) T) :
    (r.1.2.who = B.who ∧ r.1.2.settled = B.settled ∧ (Inv C Cs B T → Inv C Cs r.1.2 r.2)) ∨
    ∃ j l e, B.Allows C Cs cap (.send j l) ∧ Sent C Cs B r.1.2 j l e ∧ ∀ z, mark z → r.2 z = T z := by
  have gr := grows h
  have off (e : price x = 0) z (hz : mark z) : r.2 z = T z := uncounted (e ▸ costs_board g x B) h hz
  unfold board at h
  split_ifs at h with al
  swap
  · cases mem_lawWith_pure.1 h; exact .inl ⟨rfl, rfl, id⟩
  cases x with
  | oracle z =>
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 h
    have same (n a x) (k : Oracle.commit n a x ≠ z) : y.2 (cell (.commit n a x)) = T (cell (.commit n a x)) :=
      read_off hy fun c => k (by cases c; rfl)
    cases z with
    | commit n a x =>
      exact .inl ⟨rfl, rfl, fun i => i.still gr (i.log.notes gr (n := n) (a := fun _ : Unit => a) (x := fun _ => x) (c := fun _ => y.1) (L := [()])
        (fun _ => List.mem_singleton.2 rfl) (fun _ ha => (read_ends hy).resolve_left fun k => (i.commits _ _ _ k).1 ha) fun _ k => read_off hy (k ()))⟩
    | _ => exact .inl ⟨rfl, rfl, fun i => i.still gr fun n' a' x' c ha => by rw [same _ _ _ nofun]; exact i.log _ _ _ _ ha⟩
  | mac => obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 h; exact .inl ⟨rfl, rfl, fun i => i.still gr (i.log.off (off rfl))⟩
  | enrol => obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 h; exact .inl ⟨rfl, rfl, fun i => i.still gr (i.log.off (off rfl))⟩
  | key K =>
    cases mem_lawWith_pure.1 h
    exact .inl ⟨rfl, rfl, fun i => i.frame gr rfl rfl rfl rfl (fun _ _ => id) subset_rfl i.given i.log⟩
  | hand a b J =>
    obtain ⟨_, hz, rfl⟩ := mem_lawWith_map.1 h
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hz
    obtain ⟨who, set, log, given, sealing⟩ := handing_ends al.2.2.1 hy
    have w : (B.withJob b J).who = B.who ∧ (B.withJob b J).set = B.set ∧ (B.withJob b J).log = B.log ∧ (B.withJob b J).given = B.given ∧
        (B.withJob b J).settled = B.settled ∧ (B.withJob b J).released = B.released ∧ (B.withJob b J).handed = B.handed ∧
        (B.withJob b J).jobs b = some J ∧ ∀ b' J', B.jobs b' = some J' → (B.withJob b J).jobs b' = some J' := by
      unfold Board.withJob
      split_ifs with c
      · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, update_self .., fun b' J' k => (update_of_ne (fun e => ?_) _ _).trans k⟩
        rw [e, c] at k; cases k
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, al.2.2.2.2.2.resolve_right fun k => c k.1, fun _ _ => id⟩
    obtain ⟨w₁, w₂, w₃, w₄, w₅, w₆, w₇, w₈, w₉⟩ := w
    refine .inl ⟨who.trans w₁, w₅, fun i => i.frame gr (who.trans w₁) (set.trans w₂) w₅ w₆ w₉ (w₇ ▸ Set.subset_insert _ _) (fun b' a' k => ?_)
      fun n a x c ha => ?_⟩
    · by_cases e : (a', b') = (a, b)
      · cases e; exact ⟨J, w₈, by simpa only [Board.sealed, update_self, Option.getD_some] using sealing⟩
      · obtain ⟨J', hJ, s⟩ := i.given b' a' (w₇ ▸ (Set.mem_insert_iff.1 k).resolve_left e)
        refine ⟨J', w₉ _ _ hJ, ?_⟩
        have : update y.1.2.given b (update (y.1.2.given b) a (some y.1.1.sealed)) b' a' = B.given b' a' := by
          rw [← w₄, ← given b' a' e]
          by_cases c : b' = b
          · subst c; rw [update_self, update_of_ne fun c => e (by rw [c])]
          · rw [update_of_ne c]
        simpa only [Board.sealed, this] using s.mono gr
    · exact (log.trans w₃) ▸ (i.log.off (off rfl) n a x c ha)
  | send j l =>
    obtain ⟨e, s⟩ := lawWith_leaves (send_sent g j l B) T r h
    exact .inr ⟨j, l, e, al, s, off rfl⟩
  | seeds j l e =>
    obtain ⟨_, hz, rfl⟩ := mem_lawWith_map.1 h
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hz
    obtain ⟨got, same⟩ := reads_ends (f := fun _ v => v) (z := fun t => .commit l.coin (p.keeper (.coin l.coin) t) (e t)) (fun _ => (id_map _).symm) hy
    simp only [fold_hears]
    refine .inl ⟨trivial, trivial, fun i => i.still gr (i.log.notes gr List.mem_finRange (fun t ht => ?_) same)⟩
    obtain ⟨v, a, b⟩ := (got t).resolve_left fun k => (i.commits _ _ _ k).1 ht
    exact b ▸ a
  | «show» j l n b κ c =>
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 h
    obtain ⟨-, same⟩ := reads_ends (f := fun _ v => v) (z := fun t => .show (l.at n).attempt (p.keeper (.attempt (l.at n).attempt) t) b (κ t))
      (fun _ => (id_map _).symm) hy
    exact .inl ⟨rfl, rfl, fun i => i.still gr fun n a x c ha => by rw [same _ fun _ k => by cases k]; exact i.log _ _ _ _ ha⟩
variable {x : Post R} {r}
theorem inv_board (ok : p.Ok) (i : Inv C Cs B T) (h : r ∈ ends (board C Cs cap (lockForm C Cs g) x B) T) : Inv C Cs r.1.2 r.2 :=
  (board_ends ok h).elim (·.2.2 i) fun ⟨_, _, _, al, s, off⟩ => i.sent ok (grows h) off s al
theorem bad_board (ok : p.Ok) (b : Bad C Cs (B, T)) (h : r ∈ ends (board C Cs cap (lockForm C Cs g) x B) T) : Bad C Cs (r.1.2, r.2) := by
  have gr := grows h
  rcases b with ⟨z, v, w, a, b, c, d⟩ | ⟨z, z', v, v', a, b, c, d, e, f⟩ | ⟨l, v, f⟩
  · exact .inl ⟨z, v, w, a, gr _ _ b, gr _ _ c, d⟩
  · exact .inr (.inl ⟨z, z', v, v', a, b, c, gr _ _ d, gr _ _ e, f⟩)
  refine .inr (.inr ⟨l, ?_, fun t ht => (f t ht).imp fun _ => gr _ _⟩)
  rcases board_ends ok h with ⟨who, settled, -⟩ | ⟨j, l', e, al, s, -⟩
  · simpa only [Void, Done, who, settled] using v
  · exact ⟨s.done v.1, (s.stays al v.1).trans v.2⟩
/-- A list that becomes complete with no seeds lacks them in the cells. -/
theorem after_board (ok : p.Ok) (i : Inv C Cs B T) (h : r ∈ ends (board C Cs cap (lockForm C Cs g) x B) T) (a : After C Cs r.1.2 r.2) :
    After C Cs B r.2 := by
  obtain ⟨l, v, f⟩ := a
  rcases board_ends ok h with ⟨who, settled, -⟩ | ⟨j, l', e, al, s, off⟩
  · exact ⟨l, by simpa only [Void, Done, who, settled] using v, f⟩
  by_cases d : Done Cs B l
  · exact ⟨l, ⟨d, (s.stays al d).symm.trans v.2⟩, f⟩
  obtain rfl : l' = .list l := by
    by_contra ne
    have k {j'} (h : j' ∈ r.1.2.who (.list l)) : j' ∈ B.who (.list l) := (s.mem.1 h).resolve_right fun c => ne c.1.symm
    exact d ⟨fun _ c => k (v.1.1 c), v.1.2.imp fun _ => k⟩
  have last : (l.signers \ Cs).erase j ⊆ B.who (.list l) := fun y hy =>
    (s.mem.1 (v.1.1 (mem_of_mem_erase hy))).resolve_right fun c => ne_of_mem_erase hy c.2
  have none : B.found C l = none := by
    by_contra ne
    have := v.2
    rw [s.settled, if_pos ⟨rfl, last, Option.isSome_iff_ne_none.2 ne⟩] at this
    simp [Label.listing] at this
  obtain ⟨t, ht, no⟩ := found_none none
  obtain ⟨y, hy⟩ := f t ht
  exact ((i.log _ _ _ _ ht).2 (by rwa [off _ rfl] at hy) no).elim

/-! ## A test that passes off its gate -/
theorem honest_place (ok : p.Ok) (few : #C ≤ p.h) (y : Item) : ∃ t, p.keeper y t ∉ C := by
  by_contra all
  push Not at all
  have := card_le_card_of_injOn (s := univ) (t := C) (p.keeper y) (fun t _ => all t) (ok.keepers.1 y).injOn
  simp only [card_univ, Fintype.card_fin] at this; omega
theorem Inv.one (i : Inv C Cs B T) {j l l'} (h : j ∈ B.who (.list l)) (d : Done Cs B l') (e : l'.coin = l.coin) : l' = l := by
  obtain ⟨k, hk⟩ := d.2
  have s : l'.signers = l.signers := holds_one (i.lists k l' hk).1 (e ▸ (i.lists j l h).1)
  exact (i.lists j l h).2.2.2 l' e (d.1 (s ▸ (i.steps j _ h).1))
theorem seeds_bad (ok : p.Ok) (few : #C ≤ p.h) (i : Inv C Cs B T) {j l} {e : Seeds p} (h : j ∈ B.who (.list l)) {T'} (gr : Grows T T')
    (got : ∀ t, let z := Oracle.commit l.coin (p.keeper (.coin l.coin) t) (e t); B.set z ≠ none ∨ T' (cell z) = some (l.sealed t))
    (ne : B.settled l ≠ some e) : Met T' ∨ Twice T' ∨ After C Cs B T' := by
  by_cases met : Met T'
  · exact .inl met
  have set (t) (ht : p.keeper (.coin l.coin) t ∉ C) : Done Cs B l ∧ ∀ e' ∈ B.settled l, e' t = e t := by
    obtain ⟨c, c₁, c₂⟩ := (i.lists j l h).2.2.1 t ht
    obtain ⟨-, l', a, b, d⟩ := i.commits _ _ _ ((got t).resolve_right fun k => met ⟨_, _, _, rfl, k, gr _ _ c₁, c₂⟩)
    cases i.one h b a
    exact ⟨b, fun e' he => d e' he t rfl⟩
  have val (t) (ht : p.keeper (.coin l.coin) t ∈ C) := (got t).resolve_left fun k => (i.commits _ _ _ k).1 ht
  obtain ⟨t₀, h₀⟩ := honest_place ok few (.coin l.coin)
  rcases s : B.settled l with _ | e'
  · exact .inr (.inr ⟨l, ⟨(set t₀ h₀).1, s⟩, fun t ht => ⟨_, val t ht⟩⟩)
  obtain ⟨t, ht⟩ := Function.ne_iff.1 fun k : e' = e => ne (k ▸ s)
  have c : p.keeper (.coin l.coin) t ∈ C := by_contra fun c => ht ((set t c).2 e' s)
  exact .inr (.inl ⟨cell (.commit _ _ (e' t)), cell (.commit _ _ (e t)), _, _, trivial, trivial,
    fun k => ht (by injection k with k; injection k with k; injection k), gr _ _ ((i.settled l e' s).2 t c), val t c, rfl⟩)
theorem show_bad (ok : p.Ok) (few : #C ≤ p.h) (i : Inv C Cs B T) {j l n b κ c} (al : B.Allows C Cs cap (.show j l n b κ c)) {T'} (gr : Grows T T')
    (got : ∀ t, let z := Oracle.show (l.at n).attempt (p.keeper (.attempt (l.at n).attempt) t) b (κ t); B.set z ≠ none ∨ T' (cell z) = some (c t))
    (ne : (l, n, b) ∉ B.released) : Met T' := by
  obtain ⟨⟨π, v, e, h⟩, al⟩ := al
  obtain ⟨t, ht⟩ := honest_place ok few (.attempt (l.at n).attempt)
  obtain ⟨mem, held⟩ := i.steps j _ h
  have held := held nofun
  obtain ⟨y, y₁, y₂⟩ := i.gift held ht
  rcases got t with k | k
  · obtain ⟨l', n', π', v', e', a, rel, all, held'⟩ := i.shows _ _ _ _ k
    obtain ⟨rfl, rfl⟩ := i.answers _ _ _ _ _ _ _ _ _ _ _ h (all (holds_one held held' ▸ mem)) a
    exact (ne rel).elim
  · exact ⟨_, _, _, rfl, k, gr _ _ y₁, (al t ht).trans (congrFun y₂ b)⟩

end OutsideTables.Wire.Gates
