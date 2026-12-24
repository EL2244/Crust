import LargeTables.Proof.Wire.Moves.StreamsKeys

/-! # Wraps and locks are set late -/
noncomputable section
namespace LargeTables.Wire.Moves.Streams
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal coupled_seq coupled_maps)
open LargeTables.Wire.Rare (toCells cell_run coversC Held held_of_run covers_via mem_who)
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {T T' : Cells R} {B : Rec R} {U : Set (KeyAt p)} {M M' : Mem R} {j : p.Party} {J : Job R}
  {chals : List Chal} {v : View p}
attribute [local irreducible] Common.each

/-- Equal messages, and the relation after them. -/
def Out (C C' : Finset p.Party) (B : Rec R) (U : Set (KeyAt p)) {α : Type} (r r' : (α × Mem R) × Cells R) : Prop := r.1.1 = r'.1.1 ∧ Rel C C' B U r.1.2 r'.1.2 r.2 r'.2
theorem Held.plain {z} (h : Held T' v z) (e : ∀ c, Plain c → T c = T' c) : Held T v z := fun i => by rw [e (.cover _) trivial]; exact h i
theorem Macs.plain {l y t} (h : Macs C T' v l y t) (e : ∀ c, Plain c → T c = T' c) : Macs C T v l y t := fun i => by rw [e (.table _) trivial]; exact h i
theorem unwrapping {α : Type} (x : α) (h : Rel C C' B U M M' T T') (all : v.list.signers \ C ⊆ B.who (.number v)) (hj : j ∈ B.who (.number v))
    (job : B.jobs (.number v) = some (J, chals)) (keys : ∀ l ∈ v.list.signers \ C, T (.table (.key .wrap v 0 l)) ≠ none) {U' : Set (KeyAt p)}
    (hU : ∀ c, c ∈ U' ↔ ∃ l ∈ v.list.signers \ C, c = ⟨.wrap, v, 0, l⟩) :
    Coupled (Out C C' B (U ∪ U')) 1 0 (.pure ((x, M), T))
      (law ((byCovers J chals v >>= fun y => unwrapO C C' J chals v y M' >>= fun N => pure (x, N)).via toCells) T') := by
  have get (l) (m : l ∈ B.who (.number v)) : ∃ z t, Held T v z ∧ Macs C T v l (J.numbersOf C' chals v (J.masked chals z) l) t ∧
      T (.spot (.wrap v l)) = some (M.shut (.number v) l - (J.numbersOf C' chals v (J.masked chals z) l, t)) := by
    have := h.wrap v l
    rw [if_pos m, job] at this
    obtain ⟨_, _, z, t, e, y⟩ := this
    cases e; exact ⟨z, t, y⟩
  obtain ⟨z, -, hz, -⟩ := get j hj
  have ex (l : p.Party) : ∃ t, l ∈ v.list.signers \ C → Macs C T v l (J.numbersOf C' chals v (J.masked chals z) l) t ∧
      T (.spot (.wrap v l)) = some (M.shut (.number v) l - (J.numbersOf C' chals v (J.masked chals z) l, t)) := by
    by_cases m : l ∈ v.list.signers \ C
    · obtain ⟨z', t, a, b⟩ := get l (all m)
      exact ⟨t, fun _ => hz.unique a ▸ b⟩
    · exact ⟨0, fun x => (m x).elim⟩
  choose t ht using ex
  have off (c) (x : Plain c) : T' c = T c := (h.off c x).symm
  obtain ⟨N, run, s⟩ := wrap_fold (C := C) (T := T') (v := v) (J.numbersOf C' chals v (J.masked chals z)) t (v.list.signers \ C).toList (M.shut (.number v))
    { M' with opened := update M'.opened v (some (J.numbersOf C' chals v (J.masked chals z))) } (by rw [h.mem.2.1])
    fun l m => ⟨off (.table _) trivial ▸ keys l (mem_toList.1 m), (ht l (mem_toList.1 m)).1.plain off⟩
  have cv : law ((byCovers J chals v).via toCells) T' = .pure (J.masked chals z, T') := by
    rw [byCovers, via_map, covers_via, law, lawWith_map, (Held.plain hz off).run, PMF.pure_map]
  rw [via_bind, law_pure cv, via_bind, unwrapO, law_pure run]
  refine Coupled.pure ⟨rfl, h.opens s.mem (fun w l u => ?_) (fun w i l u => ?_) (fun w l k => ?_) (fun w i l k => ?_) fun w i l k => s.off _ nofun⟩
  · obtain ⟨l', m, e⟩ := (hU _).1 u; cases e; exact keys _ m
  · obtain ⟨l', m, e⟩ := (hU _).1 u; cases e
  · split_ifs with c
    · obtain ⟨l', m, e⟩ := (hU _).1 c.1; cases e
      exact (s.yes l k (mem_toList.2 m) ((off (.table _) trivial).trans c.2)).trans (ht l m).2.symm
    · by_cases e : w = v
      · subst e; exact s.no l k fun y => c ⟨(hU _).2 ⟨l, mem_toList.1 y.1, rfl⟩, (off (.table _) trivial).symm.trans y.2⟩
      · exact s.off _ fun _ _ y => e (by cases y; rfl)
  · rw [if_neg fun c => by obtain ⟨l', m, e⟩ := (hU _).1 c.1; cases e]; exact s.off _ nofun
theorem unlocking {α : Type} (x : α) (h : Rel C C' B U M M' T T') (P : Fin 16 → Prop)
    (all : ∀ i, P i → Released v i ∧ v.list.signers \ C ⊆ B.who (.release v)) (job : B.jobs (.release v) = some (J, chals))
    (keys : ∀ i, P i → ∀ l ∈ v.list.signers \ C, T (.table (.key .lock v i l)) ≠ none) {U' : Set (KeyAt p)} (hW : ∀ w l, (⟨.wrap, w, 0, l⟩ : KeyAt p) ∉ U')
    (hU : ∀ w (i : Fin 16) l, (⟨.lock, w, i, l⟩ : KeyAt p) ∈ U' ↔ w = v ∧ P i ∧ l ∈ v.list.signers \ C) :
    Coupled (Out C C' B (U ∪ U')) 1 0 (.pure ((x, M), T)) (law (((List.finRange 16).foldlM
      (fun M (i : Fin 16) => if P i then unlockO C C' J chals v i M else pure M) M' >>= fun N => pure (x, N)).via toCells) T') := by
  have off (c) (x : Plain c) : T' c = T c := (h.off c x).symm
  obtain ⟨N, run, s⟩ := locks_fold (C := C) (C' := C') (T := T') (J := J) (chals := chals) (v := v) P (List.finRange 16) (M.shut (.release v)) M' (by rw [h.mem.2.1])
    fun i n l m => off (.table _) trivial ▸ keys i n l m
  rw [via_bind, law_pure run]
  refine Coupled.pure ⟨rfl, h.opens s.mem (fun w l u => (hW _ _ u).elim) (fun w i l u => ?_) (fun w l k => ?_) (fun w i l k => ?_) fun w i l k => s.off _ nofun⟩
  · obtain ⟨rfl, n, m⟩ := (hU _ _ _).1 u; exact keys i n l m
  · rw [if_neg fun c => hW _ _ c.1]; exact s.off _ nofun
  · split_ifs with c
    · obtain ⟨rfl, n, m⟩ := (hU _ _ _).1 c.1
      have := h.lock w i l
      rw [if_pos ⟨(all i n).2 m, (all i n).1⟩, job] at this
      obtain ⟨_, _, e, y⟩ := this
      cases e
      exact (s.yes (i, l) k ⟨List.mem_finRange i, n, m⟩ ((off (.table _) trivial).trans c.2)).trans y.symm
    · by_cases e : w = v
      · subst e; exact s.no (i, l) k fun y => c ⟨(hU _ _ _).2 ⟨rfl, y.1.2⟩, (off (.table _) trivial).symm.trans y.2⟩
      · exact s.off _ fun _ _ y => e (by cases y; rfl)
theorem all_sent {l : Label p} {S : Finset p.Party} (n : B.Last C l S j) : S \ C ⊆ (B.sent C j l J chals).who l := fun g m => mem_who.2 <| by
  by_cases c : g = j
  exacts [.inr ⟨rfl, c⟩, .inl (n (mem_erase.2 ⟨c, m⟩))]

end LargeTables.Wire.Moves.Streams
