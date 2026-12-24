import Model.PB.Inv
namespace E2E.PB.Ra
open Lean.Grind MM Fields Classical Skel

def noKey (J : Join) : Join := { J with key := .nil }
def stripX : RunIn → RunIn | .join i J => .join i (noKey J) | x => x

theorem strip_iff {t t' : RunSt} : strip t = strip t' ↔
    t.tr = t'.tr ∧ t.dead = t'.dead ∧ t.tags = t'.tags ∧ ∀ i, (t.join i).map noKey = (t'.join i).map noKey := by
  obtain ⟨a, b, c, d⟩ := t; obtain ⟨a', b', c', d'⟩ := t'
  simp only [strip, Par.rekey, RunSt.mk.injEq]
  constructor
  · rintro ⟨h, h1, h2, h3⟩; exact ⟨h1, h2, h3, fun i => congrFun h i⟩
  · rintro ⟨h1, h2, h3, h⟩; exact ⟨funext h, h1, h2, h3⟩
theorem strip_rekey (t : RunSt) (z : Id → Vec) : strip (Par.rekey t z) = strip t := by
  refine strip_iff.2 ⟨rfl, rfl, rfl, fun i => ?_⟩
  simp only [Par.rekey]; cases t.join i <;> rfl
theorem strip_some {t t' : RunSt} (h : strip t = strip t') (i : Id) : (t.join i).isSome = (t'.join i).isSome := by
  have := (strip_iff.1 h).2.2.2 i
  cases a : t.join i <;> cases b : t'.join i <;> simp_all
theorem EngOk.of_strip {R : Par} {t t' : RunSt} (h : strip t = strip t') (e : EngOk R t') : EngOk R t := by
  obtain ⟨h1, _, h3, _⟩ := strip_iff.1 h
  have s := strip_some h
  refine ⟨fun i hi => ?_, fun i hi => e.joined i (s i ▸ hi), fun g hg => ?_, fun i => h1 ▸ e.len i, fun i p hi j hj => ?_,
    fun i hi J hJ kb hl j hj ne => ?_, h1 ▸ e.held⟩
  · rw [h1]; apply e.fresh
    have := s i; rw [hi] at this
    cases b : t'.join i with | none => rfl | some _ => rw [b] at this; cases this
  · rw [s, h1]; exact e.tags g (h3 ▸ hg)
  · rw [s, h1]; exact e.all i p (h1 ▸ hi) j hj
  · have c := (strip_iff.1 h).2.2.2 i
    rw [hJ] at c
    cases b : t'.join i with
    | none => rw [b] at c; cases c
    | some J' =>
      rw [b] at c
      have c' : noKey J = noKey J' := Option.some.inj c
      have : J.link = J'.link := show (noKey J).link = (noKey J').link by rw [c']
      rw [this]; exact e.link i hi J' b kb (h1 ▸ hl) j hj ne

variable (R : Par) (ω : Om)

theorem viewAt_strip {t t' : RunSt} (h : strip t = strip t') : R.viewAt ω t = R.viewAt ω t' := by
  funext j
  have := (strip_iff.1 h).2.2.2 j
  unfold Par.viewAt
  cases a : t.join j <;> cases b : t'.join j <;> simp only [a, b, Option.map, Option.some.injEq, reduceCtorEq] at this
  · rfl
  · rename_i J J'
    show view R.C ω j (noKey J) = view R.C ω j (noKey J')
    rw [this]
theorem outAt_strip {t t' : RunSt} (h : strip t = strip t') : R.outAt ω t = R.outAt ω t' := by
  funext cs j; unfold Par.outAt; rw [viewAt_strip R ω h, (strip_iff.1 h).1]
theorem xkn_strip {t t' : RunSt} (h : strip t = strip t') : R.xkn ω t = R.xkn ω t' := by
  funext cs a n; unfold Par.xkn Par.xsh; rw [viewAt_strip R ω h, (strip_iff.1 h).1]
theorem ykn_strip {t t' : RunSt} (h : strip t = strip t') : R.ykn ω t = R.ykn ω t' := by
  funext cs a n; unfold Par.ykn Par.xsh; rw [viewAt_strip R ω h, (strip_iff.1 h).1]
theorem fresh_strip {t t' : RunSt} (h : strip t = strip t') : R.fresh ω t = R.fresh ω t' := by
  funext cs a; unfold Par.fresh; rw [viewAt_strip R ω h, xkn_strip R ω h, ykn_strip R ω h]

theorem send_key (v : View) {key key' : Vec} {i : Id} {tr : List Reply}
    (h : R.kind = .reshare → i ∈ R.S → tr.length = 2 ∨ tr.length = 4 → key = key') :
    R.send v key i tr = R.send v key' i tr := by
  unfold Par.send
  by_cases hk : R.kind = .reshare
  · rw [if_pos hk, if_pos hk]
    by_cases hi : i ∈ R.S
    · by_cases hl : tr.length = 2 ∨ tr.length = 4
      · rw [h hk hi hl]
      · have a : ¬ tr.length = 2 := fun e => hl (Or.inl e)
        have b : ¬ tr.length = 4 := fun e => hl (Or.inr e)
        simp only [Par.sendR, a, b, if_false]
    · simp only [Par.sendR, hi, if_false, not_false_eq_true, if_true]
  · rw [if_neg hk, if_neg hk]

theorem emit_keys {s s' : RunSt} (hs : strip s = strip s') {J J' : Join} (hJ : noKey J = noKey J') {i : Id} {tr : List Reply}
    (h : R.kind = .reshare → i ∈ R.S → tr.length = 2 ∨ tr.length = 4 → J.key = J'.key) :
    (R.emit ω s J i tr).1 = (R.emit ω s' J' i tr).1 ∧ strip (R.emit ω s J i tr).2 = strip (R.emit ω s' J' i tr).2 := by
  obtain ⟨l, kn, key⟩ := J; obtain ⟨l', kn', key'⟩ := J'
  simp only [noKey, Join.mk.injEq, and_true] at hJ
  obtain ⟨rfl, rfl⟩ := hJ
  obtain ⟨h1, h2, h3, h4⟩ := strip_iff.1 hs
  have e : R.send (view R.C ω i ⟨l, kn, key⟩) key i tr = R.send (view R.C ω i ⟨l, kn, key'⟩) key' i tr := send_key R _ h
  unfold Par.emit
  by_cases c : tr.length = R.stop i ∧ R.keeps i
  · simp only [c, and_self, if_true]
    exact ⟨rfl, strip_iff.2 ⟨by simp only [h1], h2, h3, h4⟩⟩
  · simp only [c, if_false]
    refine ⟨by rw [e], strip_iff.2 ⟨by simp only [h1], h2, ?_, h4⟩⟩
    show _ ++ s.tags = _ ++ s'.tags
    rw [e, h3]; rfl

theorem npk (h : R.kind = .reshare) : ¬ R.pk := fun c => by rw [c.1] at h; cases h
theorem all_of_dealt (k : R.kind = .reshare) {t : RunSt} (e : EngOk R t) {J : Join} {i : Id} (hi : t.join i = some J) {x : Reply}
    (hl : (t.tr i).length = 1) (hf : R.falseTags t.tags J i (t.tr i) x = []) :
    ∀ j ∈ R.hon R.places, (t.join j).isSome := by
  intro j hj
  obtain ⟨hp, hc⟩ := List.mem_filter.1 hj
  by_cases a : j = i
  · rw [a, hi]; rfl
  have hi' := (e.joined i (by rw [hi]; rfl)).1
  simp only [Par.falseTags, Par.lst, npk R k, if_false, hl, if_true, hi'] at hf
  have := List.filter_eq_nil_iff.1 hf j hp
  simp only [ne_eq, a, not_false_eq_true, true_and, decide_eq_true_eq, Classical.not_not] at this
  rcases this.2 with c | c
  · rw [c] at hc; cases hc
  · exact (e.tags _ c.2).1

theorem step_keys {t t' : RunSt} (e : EngOk R t) (hs : strip t = strip t') {x x' : RunIn} (hx : stripX x = stripX x')
    (hk : R.kind = .reshare → (∀ j ∈ R.hon R.places, (t.join j).isSome) → ∀ i ∈ R.S, ∀ J J', t.join i = some J →
      t'.join i = some J' → J.key = J'.key) :
    (R.step ω t x).1 = (R.step ω t' x').1 ∧ strip (R.step ω t x).2 = strip (R.step ω t' x').2 := by
  obtain ⟨h1, h2, h3, h4⟩ := strip_iff.1 hs
  have drop : ∀ i, strip { t with dead := upd t.dead i true } = strip { t' with dead := upd t'.dead i true } :=
    fun i => strip_iff.2 ⟨h1, by simp only [h2], h3, h4⟩
  cases x with
  | join i J =>
    cases x' with
    | join i' J' =>
      simp only [stripX, RunIn.join.injEq] at hx
      obtain ⟨rfl, hJ⟩ := hx
      have n : (t.join i).isNone = (t'.join i).isNone := by
        have := strip_some hs i
        cases a : t.join i <;> cases b : t'.join i <;> simp_all
      simp only [Par.step, n]
      split
      · refine emit_keys R ω (s := { t with join := upd t.join i (some J) }) (s' := { t' with join := upd t'.join i (some J') })
          (tr := []) (strip_iff.2 ⟨h1, h2, h3, fun j => ?_⟩) hJ (fun _ _ h => by rcases h with h | h <;> cases h)
        show (upd t.join i (some J) j).map noKey = (upd t'.join i (some J') j).map noKey
        unfold upd; split
        · simp only [Option.map, hJ]
        · exact h4 j
      · exact ⟨rfl, hs⟩
    | reply _ _ => cases hx
    | fin _ => cases hx
    | peek _ _ => cases hx
  | peek i J =>
    cases x' with
    | join _ _ => cases hx
    | reply _ _ => cases hx
    | fin _ => cases hx
    | peek i' J' =>
      simp only [stripX, RunIn.peek.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      simp only [Par.step]
      split <;> exact ⟨rfl, hs⟩
  | reply i y =>
    cases x' with
    | join _ _ => cases hx
    | fin _ => cases hx
    | peek _ _ => cases hx
    | reply i' y' =>
      simp only [stripX, RunIn.reply.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      have h5 := h4 i
      simp only [Par.step]
      cases a : t.join i <;> cases b : t'.join i <;> simp only [a, b, Option.map, Option.some.injEq, reduceCtorEq] at h5
      · exact ⟨rfl, hs⟩
      rename_i J J'
      simp only [← h1, ← h2, ← h3]
      by_cases c : t.dead i = true ∨ R.stop i ≤ (t.tr i).length
      · simp only [c, if_true]; exact ⟨trivial, hs⟩
      simp only [c, if_false]
      have hv : view R.C ω i J = view R.C ω i J' := by
        show view R.C ω i (noKey J) = view R.C ω i (noKey J'); rw [h5]
      have hl : J.link = J'.link := (congrArg Join.link h5 : (noKey J).link = (noKey J').link)
      have ho : R.Own ω J i (t.tr i) y ↔ R.Own ω J' i (t.tr i) y := by
        unfold Par.Own
        by_cases d : R.kind = .reshare ∧ i ∈ R.S ∧ (t.tr i).length = 2
        · simp only [Par.lst, npk R d.1, d.1, d.2.2]; simp
        · rw [hv, send_key R _ (key := J.key) (key' := J'.key) fun k1 k2 k3 => ?_]
          rcases k3 with k3 | k3
          · exact absurd ⟨k1, k2, k3⟩ d
          · exact absurd (Or.inr (by simp only [Par.stop, k1, k2, if_true]; omega)) c
      have hf : R.falseTags t.tags J i (t.tr i) y = R.falseTags t.tags J' i (t.tr i) y := by
        unfold Par.falseTags Par.Valid; rw [hl]
      rw [← hf]
      simp only [← ho]
      have d' : strip { t with dead := upd t.dead i true } = strip { t' with dead := upd t.dead i true } := h2 ▸ drop i
      split
      · exact ⟨rfl, by simpa only [h1, h3] using d'⟩
      split
      · exact ⟨rfl, by simpa only [h1, h3] using d'⟩
      rename_i hn
      split
      · refine emit_keys R ω hs h5 fun k1 k2 k3 => hk k1 ?_ i k2 J J' a b
        rw [List.length_append, List.length_singleton] at k3
        rcases k3 with k3 | k3
        · exact all_of_dealt R k1 e a (by omega) hn
        · exact fun j hj => (e.all i (fun c => npk R k1 c.1) (by omega) j hj).1
      · exact ⟨rfl, by simpa only [h1, h3] using d'⟩
  | fin i =>
    cases x' with
    | join _ _ => cases hx
    | reply _ _ => cases hx
    | peek _ _ => cases hx
    | fin i' =>
      simp only [stripX, RunIn.fin.injEq] at hx
      subst hx
      have h5 := h4 i
      simp only [Par.step]
      cases a : t.join i <;> cases b : t'.join i <;> simp only [a, b, Option.map, Option.some.injEq, reduceCtorEq] at h5
      · exact ⟨rfl, hs⟩
      rename_i J J'
      have hv : view R.C ω i J = view R.C ω i J' := by
        show view R.C ω i (noKey J) = view R.C ω i (noKey J'); rw [h5]
      simp only [h1, h2, hv]
      split
      · exact ⟨rfl, by simpa only [h1, h2] using drop i⟩
      · exact ⟨rfl, hs⟩

theorem emit_join (s : RunSt) (J : Join) (i : Id) (tr : List Reply) : (R.emit ω s J i tr).2.join = s.join := by
  unfold Par.emit; simp only []; split <;> rfl
theorem step_join (t : RunSt) (x : RunIn) (i : Id) : (R.step ω t x).2.join i = t.join i ∨
    (t.join i = none ∧ ∃ J, x = .join i J ∧ (R.step ω t x).2.join i = some J) := by
  cases x with
  | join i' J =>
    simp only [Par.step]
    split
    · rename_i c
      rw [emit_join]
      by_cases a : i = i'
      · subst a; exact Or.inr ⟨Option.isNone_iff_eq_none.1 c.2.2, J, rfl, by simp [upd]⟩
      · exact Or.inl (by simp [upd, a])
    · exact Or.inl rfl
  | reply i' y =>
    left; simp only [Par.step]
    repeat' split
    all_goals first | rfl | rw [emit_join]
  | fin i' =>
    left; simp only [Par.step]
    repeat' split
    all_goals rfl
  | peek i' J =>
    left; simp only [Par.step]
    split <;> rfl

theorem stop_ge (i : Id) : 4 ≤ R.stop i := by
  unfold Par.stop; split <;> split <;> omega
theorem step_pass {t : RunSt} {x : RunIn} {o cs first} (h : (R.step ω t x).1 = .pass o cs first) :
    ∃ i y, x = .reply i y ∧ R.keeps i ∧ 3 ≤ (t.tr i).length := by
  cases x with
  | join i J =>
    have := stop_ge R i
    simp only [Par.step] at h
    split at h
    · unfold Par.emit at h
      rw [if_neg (by simp; omega)] at h; cases h
    · cases h
  | reply i y =>
    have := stop_ge R i
    refine ⟨i, y, rfl, ?_⟩
    simp only [Par.step] at h
    split at h; · cases h
    split at h; · cases h
    split at h; · cases h
    split at h
    · split at h <;> cases h
    split at h
    · unfold Par.emit at h
      simp only [] at h
      split at h
      · rename_i c; refine ⟨c.2, ?_⟩
        have := c.1; rw [List.length_append, List.length_singleton] at this; omega
      · cases h
    · cases h
  | fin i =>
    simp only [Par.step] at h
    split at h; · cases h
    split at h <;> cases h
  | peek i J =>
    simp only [Par.step] at h
    split at h <;> cases h

end E2E.PB.Ra
