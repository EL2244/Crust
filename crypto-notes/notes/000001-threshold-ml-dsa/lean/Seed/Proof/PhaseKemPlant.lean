import Seed.Proof.PhaseKemLink
/-! # The reduction's world, and the bound for one link -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Real
open Classical Finset Common
open scoped ENNReal
variable {F : Type} [Field F] {K G Col I V Dg Tl Root Bs Sd Cn EK DK Ct α : Type} {k f : ℕ}
  [Fintype Bs] [Fintype EK] [Fintype Ct] {w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f}
  [Fintype F] [Fintype V] [Fintype Col] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype I]
  [Fintype Tl] [Nonempty Bs] [Fintype Sd] [Nonempty Sd] [Fintype Cn] [Nonempty Cn]
  (kem : Kem Sd Cn EK DK Ct K) (c : Link F f)
abbrev Both (w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f) (Sd Cn : Type) := (Sd × Cn × K) × Drawn w Sd Cn
def challenge (b : Bool) (d : Sd × Cn × K) : Ct × K :=
  ((kem.encaps (kem.keygen d.1).1 d.2.1).1, if b then (kem.encaps (kem.keygen d.1).1 d.2.1).2 else d.2.2)
def oracle (d : Sd × Cn × K) (t : Ct) : K :=
  if t = (kem.encaps (kem.keygen d.1).1 d.2.1).1 then choice ‹Nonempty K› else kem.decaps (kem.keygen d.1).2 t
def kept (O : Ct → K) (y : Ct × K) (u : KCall w.toCore) (t : Ct) : K :=
  ((((u.ciphertexts.filter (· ≠ y.1)).map fun t => (t, O t)).find? (·.1 = t)).map (·.2)).getD y.2
/-- The reduction's world. -/
def QW (b : Bool) (ω : Both w Sd Cn) : World w Sd Cn :=
  let p (dec : Ct → K) := planted kem ω.2.1 c (kem.keygen ω.1.1).1 (challenge kem b ω.1) dec
  ⟨ω.2.1, fun a => ((p fun _ => ω.1.2.2).keygen a).1, (p fun _ => ω.1.2.2).encaps,
    fun u => (p (kept (oracle kem ω.1) (challenge kem b ω.1) u)).decaps, ω.2.2⟩
def Flag (W : World w Sd Cn) (κ : K) (xs : List (KCall w.toCore)) : Prop :=
  ∃ u ys, u :: ys <:+ xs ∧ ¬ c.Open (W.after ys) ∧ u.key = some κ

variable {kem c} {W W' : World w Sd Cn} {σ σ' : Scene F w.τ} {u : KCall w.toCore} {xs ys : List (KCall w.toCore)} {N : ℕ}
theorem kept_mem {O : Ct → K} {y t} (h : t ∈ u.ciphertexts) (h0 : t ≠ y.1) : kept O y u t = O t := by
  unfold kept
  cases e : ((u.ciphertexts.filter (· ≠ y.1)).map fun t => (t, O t)).find? (·.1 = t) with
  | none =>
    exact absurd (List.find?_eq_none.1 e _ (List.mem_map.2 ⟨t, List.mem_filter.2 ⟨h, by simpa using h0⟩, rfl⟩))
        (by simp)
  | some a =>
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some e)
    exact congrArg O (by simpa using List.find?_some e)
theorem cca_eq (b : Bool) (𝒜 : KAdversary w.toCore Sd Cn α) : kem.cca (toCca kem c 𝒜) b =
    (Tree.prob (fun ω : Both w Sd Cn => (QW kem c b ω).ans) 𝒜 fun _ ω xs =>
      Flag c (QW kem c b ω) (challenge kem b ω.1).2 xs).toReal := by
  let h' (ω : Both w Sd Cn) (u : KCall w.toCore) (st : Scene F w.τ × Bool) : u.Reply Sd Cn × Scene F w.τ × Bool :=
    (((QW kem c b ω).serve st.1 u).1, ((QW kem c b ω).serve st.1 u).2,
      st.2 || Decidable.decide (¬ c.Open st.1 ∧ u.key = some (challenge kem b ω.1).2))
  have st : ∀ ω xs, xs.foldr (fun x s => (h' ω x s).2) ({ mem := fun _ => { out := w.first } }, false) =
      ((QW kem c b ω).after xs, Decidable.decide (Flag c (QW kem c b ω) (challenge kem b ω.1).2 xs)) := fun ω xs => by
    induction xs with
    | nil => exact Prod.ext rfl (decide_eq_false fun ⟨_, _, a, _⟩ => by simp at a).symm
    | cons x xs ih =>
      rw [List.foldr_cons, ih]
      refine Prod.ext rfl (Bool.eq_iff_iff.2 ?_)
      simp only [h', Bool.or_eq_true, decide_eq_true_eq]
      simp only [Flag, List.suffix_cons_iff]
      constructor
      · rintro (⟨y, ys, h1, h2⟩ | h)
        · exact ⟨y, ys, .inr h1, h2⟩
        · exact ⟨x, xs, .inl rfl, h⟩
      · rintro ⟨y, ys, h1 | h1, h2⟩
        · cases h1; exact .inr h2
        · exact .inl ⟨y, ys, h1, h2⟩
  unfold Kem.cca toCca
  dsimp only
  refine (Tree.odds_served (oracle kem) _ h' (fun d r y s => ?_) _ (fun s => s.2) 𝒜).trans ?_
  · exact Tree.Gives.map _ (Tree.Gives.mapM _ (fun t => (t, oracle kem d t)) (fun t => (Tree.Gives.call t).map _) _)
  · simp only [st, decide_eq_true_eq]
    congr 2

theorem Link.Open.later (h : Later σ σ') (a : c.Open σ) : c.Open σ' :=
  let ⟨i, h1, h2⟩ := a; ⟨i, h1, h2.imp (h.exposed ·) fun ⟨X, s, b⟩ => ⟨X, s, h.log b⟩⟩
theorem open_of {n : Name F f} {i s} (e : n.1 = c.1) (hi : i = c.2.1 ∨ i = c.2.2)
    (a : i ∈ σ.exposed ∨ (i, .name n, .reveal s) ∈ σ.log) : c.Open σ :=
  ⟨i, by simpa using hi, a.imp_right fun a => ⟨n.2, s, e ▸ a⟩⟩
theorem Reads.listed {ek r i l} (ht : Sane W σ) (h : Reads W σ u (.enc ek r i none l)) :
    l ∈ σ.exposed ∨ (l, .name r.1, .join ek) ∈ σ.log := by
  generalize e : Op.enc (w := w) ek r i none l = o at h
  cases h <;> cases e
  rename_i x _ hm _ hk
  rcases hm with hm | hm
  · rw [rn_join hm.1] at hk; exact (joins_sig hk).2
  · obtain ⟨-, d, a⟩ := (ht.mem i).dealt hm
    rw [rn_deal hm] at hk ⊢
    obtain ⟨r, e, b⟩ := ht.deal _ _ _ a
    cases e
    exact (b _ _ hk).2
theorem Reads.handed {n j t} (h : Reads W σ u (.dec n j none t)) : t ∈ u.ciphertexts := by
  generalize e : Op.dec (w := w) n j none t = o at h
  cases h <;> cases e
  rename_i x i b p a _ _ _ hx
  exact List.mem_filterMap.2 ⟨i, mem_toList.2 ‹_›, by rw [(fil_sig hx).2.2.choose_spec]; rfl⟩

/-! ## From the world with spare draws to the reduction's first world -/
abbrev spare (ω : Both w Sd Cn) : Spared w Sd Cn := (ω.2, ω.1.1, ω.1.2.1)
theorem alike_plant {ω : Both w Sd Cn} (hf : ¬ Fails kem ω.1.1 ω.1.2.1)
    (h1 : ¬ Guess (RW kem (mw c (spare ω))) ((RW kem (mw c (spare ω))).after ys) u)
    (h2 : ¬ c.Open ((RW kem (mw c (spare ω))).after ys)) :
    Akin (RW kem (mw c (spare ω))) (QW kem c true ω) ((RW kem (mw c (spare ω))).after ys) u := by
  have ht := tidy_after (W := RW kem (mw c (spare ω))) (xs := ys)
  have pk : ∀ a, (QW kem c true ω).pk a = (RW kem (mw c (spare ω))).pk a := fun a => by
    change (if _ then _ else _) = (kem.keygen (if To c ω.2.1.1 a then _ else _)).1
    by_cases e : To c ω.2.1.1 a
    · rw [if_pos e]; exact if_pos e
    · rw [if_neg e]; exact if_neg e
  refine ⟨fun o ho => ?_, ?_⟩
  · cases o with
    | pk n i t => exact pk _
    | enc ek r i t j =>
      refine agree_enc rfl ?_
      change (if _ then _ else _) = kem.encaps ek (if Lk c ω.2.1.1 (r, i, t.getD (ω.2.1.1 r.1 i), j) then _ else _)
      by_cases e : Lk c ω.2.1.1 (r, i, t.getD (ω.2.1.1 r.1 i), j)
      swap
      · rw [if_neg e]; exact if_neg fun a => e ⟨a.1, a.2.1⟩
      obtain ⟨rfl, e2, rfl⟩ : i = c.2.1 ∧ _ ∧ j = c.2.2 := by simpa only [Prod.mk.injEq] using e.2
      have : ek = (kem.keygen ω.1.1).1 := by
        rcases t with _ | s
        · obtain ⟨n, a, rfl, -⟩ := ht.join _ _ _ ((ho.listed ht).resolve_left fun a => h2 ⟨_, by simp, .inl a⟩)
          cases a
          exact congrArg (fun s => (kem.keygen s).1) (if_pos ⟨e.1, rfl⟩)
        · exact absurd (open_of e.1 (.inl rfl) (ho.shown ht rfl)) h2
      rw [if_pos e, this]
      exact if_pos ⟨e.1, e.2, rfl⟩
    | dec n j t d =>
      refine agree_dec rfl ?_
      change (if _ then _ else _) = kem.decaps (kem.keygen (if To c ω.2.1.1 (n, j, t.getD (ω.2.1.1 n j)) then _ else
          _)).2 d
      by_cases e : To c ω.2.1.1 (n, j, t.getD (ω.2.1.1 n j))
      swap
      · rw [if_neg e]; exact if_neg e
      rw [if_pos e]
      refine (if_pos e).trans ?_
      split_ifs with a
      · subst a; exact (not_not.1 hf).symm
      rcases t with _ | s
      · exact (kept_mem ho.handed a).trans (if_neg a)
      · exact absurd (open_of e.1 (.inr (congrArg (·.1) e.2)) (ho.shown ht rfl)) h2
    | vals => exact ⟨rfl, rfl⟩
    | val => exact fun _ _ _ _ => rfl
  · rcases u with (_ | _ | ⟨j, x⟩ | _) | (⟨r, i, s⟩ | b | b | ⟨n, i⟩ | _) | _ | _ <;> try trivial
    · exact fun _ => rfl
    · refine (if_neg fun e : To c ω.2.1.1 b => h1 ⟨(b.1, b.2.1), ?_, fun a => h2 (open_of e.1 (.inr ?_) a)⟩).symm <;>
        obtain ⟨n, rfl⟩ := e.eq <;> rfl
    · refine (if_neg fun e : Lk c ω.2.1.1 b => h1 ⟨(b.1.1, b.2.1), ?_, fun a => h2 (open_of e.1 (.inl ?_) a)⟩).symm <;>
        obtain ⟨n, rfl⟩ := e.eq <;> rfl
    · exact .inl rfl
theorem tail_suffix {β : Type} {a b : β} {l l' : List β} (h : a :: l <:+ b :: l') : l <:+ l' :=
  (List.suffix_cons_iff.1 h).elim (fun e => by cases e; exact List.suffix_rfl) (List.suffix_cons _ _).trans
theorem plant_le (𝒜 : KAdversary w.toCore Sd Cn α) :
    Tree.prob (fun ω : Both w Sd Cn => krep kem (mw c (spare ω))) 𝒜 (fun _ ω xs => ¬ Fails kem ω.1.1 ω.1.2.1 ∧
      ∃ ys, ys <:+ xs ∧ Live c (RW kem (mw c (spare ω))) ys ∧ Struck kem c (RW kem (mw c (spare ω))) ω.1.1 ω.1.2.1 ys) ≤
    Tree.prob (fun ω : Both w Sd Cn => (QW kem c true ω).ans) 𝒜 fun _ ω xs =>
      Flag c (QW kem c true ω) (challenge kem true ω.1).2 xs := by
  let live (ω : Both w Sd Cn) (xs : List (KCall w.toCore)) : Prop := xs = [] ∨ (¬ Fails kem ω.1.1 ω.1.2.1 ∧
    ∀ u ys, u :: ys <:+ xs → ¬ Guess (RW kem (mw c (spare ω))) ((RW kem (mw c (spare ω))).after ys) u ∧
      ¬ c.Open ((RW kem (mw c (spare ω))).after ys))
  have al : ∀ ω xs, live ω xs → ∀ u ys, u :: ys <:+ xs → Akin (RW kem (mw c (spare ω))) (QW kem c true ω)
      ((RW kem (mw c (spare ω))).after ys) u := fun ω xs h u ys a =>
    h.elim (fun e => by simp [e] at a) fun h => alike_plant h.1 (h.2 u ys a).1 (h.2 u ys a).2
  have key := Tree.prob_frozen (fun ω : Both w Sd Cn => krep kem (mw c (spare ω)))
    (fun ω : Both w Sd Cn => (QW kem c true ω).ans) live
    (fun ω ys => Flag c (RW kem (mw c (spare ω))) (challenge kem true ω.1).2 ys)
    (fun ω ys => Flag c (QW kem c true ω) (challenge kem true ω.1).2 ys) (fun ω xs ys a b => b.elim
      (fun e => .inl (List.suffix_nil.1 (e ▸ a))) fun b => .inr ⟨b.1, fun u zs d => b.2 u zs (d.trans a)⟩)
    (fun _ => .inl rfl)
    (fun ω xs u h => (ans_congr (W := RW kem (mw c (spare ω))) (W' := QW kem c true ω) rfl (al ω _ h)).symm)
    (fun ω ys h ⟨u, zs, a, b, d⟩ => ⟨u, zs, a, by
      rwa [after_congr (W := RW kem (mw c (spare ω))) (W' := QW kem c true ω) rfl fun v ts e =>
        al ω ys h v ts (e.trans ((List.suffix_cons _ _).trans a))], d⟩) 𝒜
  refine le_trans (Tree.prob_mono _ _ fun _ ω xs h => ?_) (key.trans (Tree.prob_mono _ _ fun _ ω xs h => ?_))
  · obtain ⟨h1, ys, h2, h3, h4⟩ := h
    obtain ⟨u, zs, rfl, a, b⟩ := h4.resolve_left h1
    exact ⟨_, h2, .inr ⟨h1, fun v ts d => ⟨(h3 v ts d).1, fun e => a (e.later (later_after (tail_suffix d)))⟩⟩,
      u, zs, List.suffix_rfl, a, b⟩
  · obtain ⟨ys, a, _, u, zs, b, d⟩ := h
    exact ⟨u, zs, b.trans a, d⟩
end Seed.Phase.Real
