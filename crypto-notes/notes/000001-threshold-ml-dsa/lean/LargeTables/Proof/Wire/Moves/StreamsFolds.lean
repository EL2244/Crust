import LargeTables.Proof.Wire.Moves.StreamsRec

/-! # Setting the streams reads drawn cells only -/
noncomputable section
namespace LargeTables.Wire.Moves.Streams
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal)
open LargeTables.Wire.Rare (toCells)
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {T : Cells R} {J : Job R} {chals : List Chal} {v : View p}

theorem law_pure {α β : Type} {q : OnCells R α} {a : α} (e : law q T = .pure (a, T)) (f : α → OnCells R β) : law (q >>= f) T = law (f a) T := by
  rw [law, lawWith_seq, show lawWith _ q T = _ from e, PMF.pure_bind]
/-- N sets val at the points pt l k, for l in L and the key k of l, and keeps all else of M. -/
structure Sets {γ W : Type} (pt : γ → R.K → Hash R) (get : Mem R → γ → R.K → Option W) (key : γ → Option R.K) (val : γ → W) (L : γ → Prop) (M N : Mem R) : Prop where
  mem : N.sent = M.sent ∧ N.shut = M.shut
  yes : ∀ l k, L l → key l = some k → get N l k = some (val l)
  no : ∀ l k, ¬ (L l ∧ key l = some k) → get N l k = get M l k
  off : ∀ z, (∀ l k, z ≠ pt l k) → N.set z = M.set z
theorem wrap_fold (y : p.Party → Numbers R) (t : p.Party → Terms R) (L : List p.Party) (sh) (M : Mem R) (e : M.shut (.number v) = sh)
    (h : ∀ l ∈ L, T (.table (.key .wrap v 0 l)) ≠ none ∧ Macs C T v l (y l) (t l)) :
    ∃ N, law ((L.foldlM (fun (M : Mem R) l => do
        let z := Hash.wrap v l (← op (.cell (.table (.key .wrap v 0 l))))
        pure { M with set := update M.set z (some (M.shut (.number v) l - (y l, ← ops (macs C v l (y l))))) }) M).via toCells) T = .pure (N, T) ∧
      Sets (Hash.wrap v) (fun M l k => M.set (.wrap v l k)) (fun l => T (.table (.key .wrap v 0 l))) (fun l => sh l - (y l, t l)) (· ∈ L) M N := by
  induction L generalizing M with
  | nil => exact ⟨M, rfl, ⟨rfl, rfl⟩, fun _ _ x => (List.not_mem_nil x).elim, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | cons a L ih =>
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (h a List.mem_cons_self).1
    obtain ⟨N, run, s⟩ := ih { M with set := update M.set (.wrap v a x) (some (M.shut (.number v) a - (y a, t a))) } e fun l m => h l (List.mem_cons_of_mem _ m)
    refine ⟨N, ?_, s.mem, fun l k m z => ?_, fun l k n => ?_, fun z hz => (s.off z hz).trans (update_of_ne (hz a x) ..)⟩
    · rw [List.foldlM_cons, via_bind]
      refine (law_pure ?_ _).trans run
      simp only [via_bind, op, via_call, toCells, macs_via, via_pure]
      exact (law_cell (c := .table (.key .wrap v 0 a)) hx _).trans ((law_pure (h a List.mem_cons_self).2.run _).trans rfl)
    · by_cases c : l ∈ L
      · exact s.yes l k c z
      · obtain rfl := (List.mem_cons.1 m).resolve_right c
        obtain rfl := Option.some.inj (z.symm.trans hx)
        refine (s.no l k fun w => c w.1).trans ?_
        simp only [update_self, e]
    · refine (s.no l k fun w => n ⟨List.mem_cons_of_mem _ w.1, w.2⟩).trans (update_of_ne (fun z : Hash.wrap v l k = Hash.wrap v a x => n ?_) ..)
      cases z; exact ⟨List.mem_cons_self, hx⟩
theorem lock_fold (i : Fin 16) (L : List p.Party) (sh : p.Party → Fin 16 → Vec 5 Fq) (M : Mem R) (e : M.shut (.release v) = sh)
    (h : ∀ l ∈ L, T (.table (.key .lock v i l)) ≠ none) :
    ∃ N, law ((L.foldlM (fun (M : Mem R) l => do
        let h := Hash.lock v i l (← op (.cell (.table (.key .lock v i l))))
        pure { M with set := update M.set h (some ((M.shut (.release v) l : Fin 16 → Vec 5 Fq) i - J.responseAt C' chals v i l)) }) M).via toCells) T = .pure (N, T) ∧
      Sets (Hash.lock v i) (fun M l k => M.set (.lock v i l k)) (fun l => T (.table (.key .lock v i l))) (fun l => sh l i - J.responseAt C' chals v i l) (· ∈ L) M N := by
  induction L generalizing M with
  | nil => exact ⟨M, rfl, ⟨rfl, rfl⟩, fun _ _ x => (List.not_mem_nil x).elim, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | cons a L ih =>
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (h a List.mem_cons_self)
    obtain ⟨N, run, s⟩ := ih { M with set := update M.set (.lock v i a x) (some ((M.shut (.release v) a : Fin 16 → Vec 5 Fq) i - J.responseAt C' chals v i a)) } e
      fun l m => h l (List.mem_cons_of_mem _ m)
    refine ⟨N, ?_, s.mem, fun l k m z => ?_, fun l k n => ?_, fun z hz => (s.off z hz).trans (update_of_ne (hz a x) ..)⟩
    · rw [List.foldlM_cons, ← run]
      simp only [via_bind, bind_assoc, op, via_call, toCells, via_pure, pure_bind]
      exact law_cell (c := .table (.key .lock v i a)) hx _
    · by_cases c : l ∈ L
      · exact s.yes l k c z
      · obtain rfl := (List.mem_cons.1 m).resolve_right c
        obtain rfl := Option.some.inj (z.symm.trans hx)
        refine (s.no l k fun w => c w.1).trans ?_
        simp only [update_self, e]
    · refine (s.no l k fun w => n ⟨List.mem_cons_of_mem _ w.1, w.2⟩).trans (update_of_ne (fun z : Hash.lock v i l k = Hash.lock v i a x => n ?_) ..)
      cases z; exact ⟨List.mem_cons_self, hx⟩
theorem locks_fold (P : Fin 16 → Prop) (L : List (Fin 16)) (sh : p.Party → Fin 16 → Vec 5 Fq) (M : Mem R) (e : M.shut (.release v) = sh)
    (h : ∀ i, P i → ∀ l ∈ v.list.signers \ C, T (.table (.key .lock v i l)) ≠ none) :
    ∃ N, law ((L.foldlM (fun M (i : Fin 16) => if P i then unlockO C C' J chals v i M else pure M) M).via toCells) T = .pure (N, T) ∧
      Sets (fun x : Fin 16 × p.Party => Hash.lock v x.1 x.2) (fun M x k => M.set (.lock v x.1 x.2 k)) (fun x => T (.table (.key .lock v x.1 x.2)))
        (fun x => sh x.2 x.1 - J.responseAt C' chals v x.1 x.2) (fun x => x.1 ∈ L ∧ P x.1 ∧ x.2 ∈ v.list.signers \ C) M N := by
  induction L generalizing M with
  | nil => exact ⟨M, rfl, ⟨rfl, rfl⟩, fun _ _ x => (List.not_mem_nil x.1).elim, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | cons a L ih =>
    by_cases c : P a
    · obtain ⟨N₁, run₁, s₁⟩ := lock_fold (C' := C') (J := J) (chals := chals) a (v.list.signers \ C).toList sh M e fun l m => h a c l (mem_toList.1 m)
      obtain ⟨N, run, s⟩ := ih N₁ (by rw [s₁.mem.2, e])
      refine ⟨N, ?_, ⟨s.mem.1.trans s₁.mem.1, s.mem.2.trans s₁.mem.2⟩, fun x k m z => ?_, fun x k n => ?_,
        fun z hz => (s.off z hz).trans (s₁.off z fun l k => hz (a, l) k)⟩
      · rw [List.foldlM_cons, if_pos c, via_bind, ← run]; exact law_pure run₁ _
      · by_cases w : x.1 ∈ L
        · exact s.yes x k ⟨w, m.2⟩ z
        · obtain ⟨i, l⟩ := x
          obtain rfl : i = a := (List.mem_cons.1 m.1).resolve_right w
          exact (s.no (i, l) k fun u => w u.1.1).trans (s₁.yes l k (mem_toList.2 m.2.2) z)
      · refine (s.no x k fun u => n ⟨⟨List.mem_cons_of_mem _ u.1.1, u.1.2⟩, u.2⟩).trans ?_
        by_cases w : x.1 = a
        · obtain ⟨i, l⟩ := x
          obtain rfl : i = a := w
          exact s₁.no l k fun u => n ⟨⟨List.mem_cons_self, c, mem_toList.1 u.1⟩, u.2⟩
        · exact s₁.off _ fun l k z => w (by cases z; rfl)
    · obtain ⟨N, run, s⟩ := ih M e
      exact ⟨N, by rw [List.foldlM_cons, if_neg c, pure_bind, run], s.mem,
        fun x k m => s.yes x k ⟨(List.mem_cons.1 m.1).resolve_left fun w => c (w ▸ m.2.1), m.2⟩,
        fun x k n => s.no x k fun u => n ⟨⟨List.mem_cons_of_mem _ u.1.1, u.1.2⟩, u.2⟩, s.off⟩

end LargeTables.Wire.Moves.Streams
