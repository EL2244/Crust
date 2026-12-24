import Sylvanite.Proof.Math.Final.FocusShape
import Sylvanite.Proof.Math.Final.SlimDirect
import Sylvanite.Proof.Math.Final.Early
/-! One call at the servers, directly and through `focusSrv`. -/
open ENNReal
namespace Sylvanite.Final.Scheme
open Model
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} {M : Model Q R} (S : Scheme Q R Leak)

/-- A call at the servers `h`, entered in the book if `nb`. -/
def bookIf (h : ∀ q : Srv, S.Servers → Comp Q R (q.Ans Leak × S.Servers)) (nb : Bool) (q : Srv)
    (s : Book × S.Servers) : Comp Q R (q.Ans Leak × (Book × S.Servers)) :=
  (fun o => (o.1, if nb then S.note s.1 q o.1 else s.1, o.2)) <$> h q s.2

def onC {β σ} (st : Focus) (i : ℕ) (a : Comp Q R (β × σ)) (d : β) (s : σ) :
    Comp Q R (β × (Focus × σ)) :=
  if st.live.getD i false then (fun o => (o.1, st, o.2)) <$> a else pure (d, st, s)

/-- `focusSrv` against the servers. -/
noncomputable def focusC (u : ℕ) (made : List (Given Leak)) (secs : List (ℕ × Option Bytes))
    (nb : Bool) : ∀ q : Srv, Focus × Book × S.Servers →
      Comp Q R (q.Ans Leak × (Focus × Book × S.Servers))
  | .key src, s =>
    let r := if src.any (· ∈ s.1.labels) then ([], none) else made.getD s.1.live.length ([], none)
    pure (r, ⟨s.1.live ++ [r.2.isSome], src.toList ++ s.1.labels⟩, s.2)
  | .corrupt i, s => pure (if s.1.live.getD i false then (secs.lookup i).join else none, s)
  | .upkeep i, s => onC s.1 i (S.bookIf S.servers nb (.upkeep i) s.2) ([], none) s.2
  | .eval i t r, s => onC s.1 i (S.bookIf S.servers nb (.eval i t r) s.2) ([], none) s.2
  | .value i t x, s => onC s.1 i (S.bookIf S.servers nb (.value i t x) s.2) ([], none) s.2
  | .check i t x y, s => onC s.1 i (S.bookIf S.servers nb (.check i t x y) s.2) ([], false) s.2
  | .session i t xs b, s =>
      onC s.1 i (S.bookIf S.servers nb (.session i t xs b) s.2) ([], none, none, none) s.2
  | .start i t xs, s =>
      (fun o => (o.1, s.1, o.2)) <$> S.bookIf S.servers nb (.start (s.1.at u i) t xs) s.2
  | .finish j r, s => (fun o => (o.1, s.1, o.2)) <$> S.bookIf S.servers nb (.finish j r) s.2

variable (u n : ℕ) (ks : List S.Minted)

structure FRel (s : Book × S.Servers) (s' : Focus × Book × S.Servers) : Prop where
  len : s.2.keys.length = s'.1.live.length
  num : s.1.keys = s'.1.live.length
  key : ∀ i, s.2.keys.getD i none =
    if s'.1.live.getD i false then (ks.map Prod.snd).getD i none else none
  some : ∀ i, s'.1.live.getD i false → ((ks.map Prod.snd).getD i none).isSome
  labels : ∀ x, x ∈ s'.1.labels ↔ x ∈ s.2.labels
  all : s'.2.2.keys = ks.map Prod.snd
  sessions : s.2.sessions = s'.2.2.sessions
  seen : s.1.seen = s'.2.1.seen
  cnt : s.1.cnt = s'.2.1.cnt
  given : s'.2.1.given.Sublist s.1.given
  tested : s'.2.1.tested.Sublist s.1.tested
  corrupt : s'.2.1.corrupt = (butOne u n).reverse

def FBad (b : Book) : Prop := n ∈ b.corrupt ∨ u < b.keys

variable {S u n ks}

theorem FBad.note {b : Book} (h : FBad u n b) (q r) : FBad u n (S.note b q r) := by
  cases q <;> simp only [Scheme.note, Book.answer] <;> (try split_ifs) <;> try exact h
  · exact h.imp_right Nat.lt_succ_of_lt
  · exact h.imp_left (List.mem_cons_of_mem _)

theorem FRel.lt {s s'} (h : S.FRel u n ks s s') {i} (hi : s'.1.live.getD i false) : i < s.1.keys := by
  rw [h.num]; by_contra c; simp [List.getD_eq_getElem?_getD, not_lt.1 c] at hi

theorem focus_step (hu : ks.length = u) {secs : List (ℕ × Option Bytes)}
    (hsec : ∀ i < u, i ≠ n →
      (secs.lookup i).join = ((ks.map Prod.snd).getD i none).map fun k => S.secret k.1)
    (H : ∀ q, R q) (nb : Bool) (q : Srv) (hq : nb = true ∨ ∃ i t x, q = .value i t x) {s s'}
    (h : S.FRel u n ks s s') (hb : ¬ FBad u n s.1) :
    Lift (fun o o' => FBad u n o.2.1 ∨ (o.1 = o'.1 ∧ S.FRel u n ks o.2 o'.2)) 0
      ((S.bookIf (S.preset (ks[·]?)) nb q s).eval H)
      ((S.focusC u (ks.map S.given) secs nb q s').eval H) := by
  obtain ⟨b, s⟩ := s
  obtain ⟨st, b', s'⟩ := s'
  have hk := h.key
  have ha := h.all
  dsimp only at hk ha
  have on : ∀ {β} (i) {d : β} {c : S.SK → Bytes → Comp Q R β} {nt : Book → β → Book},
      (∀ a, S.FRel u n ks (nt b a, s) (st, nt b' a, s')) → S.FRel u n ks (nt b d, s) (st, b', s') →
      Lift (fun o o' => FBad u n o.2.1 ∨ (o.1 = o'.1 ∧ S.FRel u n ks o.2 o'.2)) 0
        (((fun o => (o.1, if nb then nt b o.1 else b, o.2)) <$> S.onKey s i d c).eval H)
        ((onC st i ((fun o => (o.1, if nb then nt b' o.1 else b', o.2)) <$> S.onKey s' i d c) d
          (b', s')).eval H) := fun i d c nt h₁ h₂ => by
    simp only [onKey_elim, onC, hk, ha]
    by_cases e : st.live.getD i false
    · obtain ⟨k, ek⟩ := Option.isSome_iff_exists.1 (h.some i e)
      simp only [e, if_true, ek, Option.elim, eval_map, PMF.map_comp]
      exact Lift.of_map _ _ _ fun a _ => .inr ⟨rfl, by cases nb; exacts [h, h₁ a]⟩
    · simp only [e, Bool.false_eq_true, if_false, Option.elim, eval_map, pure_def, eval_pure,
        PMF.pure_map]
      exact Lift.pure (.inr ⟨rfl, by cases nb; exacts [h, h₂]⟩)
  cases q with
  | key src =>
    obtain rfl : nb = true := hq.resolve_right (by simp)
    refine Lift.of_forall fun o ho o' ho' => ?_
    simp only [bookIf, eval_map, PMF.mem_support_map_iff, if_true] at ho
    obtain ⟨o, ho, rfl⟩ := ho
    by_cases c : b.keys < u
    swap; · exact .inl (.inr (by simp only [note]; omega))
    obtain rfl : o' = _ := by simpa [focusC] using ho'
    have l := h.len; have m := h.num
    dsimp only at l m
    obtain ⟨k, ek⟩ : ∃ k, ks[st.live.length]? = Option.some k :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have fin : ∀ (x : Option (S.SK × Bytes)) (y : Bool) (s₁ : S.Servers), s₁.keys = s.keys ++ [x] →
        s₁.sessions = s.sessions → (∀ a, a ∈ src.toList ++ st.labels ↔ a ∈ s₁.labels) →
        x = (if y then k.2 else none) → (y → k.2.isSome) → S.FRel u n ks ({ b with keys := b.keys + 1 }, s₁)
          (⟨st.live ++ [y], src.toList ++ st.labels⟩, b', s') := fun x y s₁ e₁ e₂ e₃ e₄ e₅ => by
      have g : ∀ i, (i ≠ st.live.length → (st.live ++ [y]).getD i false = st.live.getD i false ∧
          (s.keys ++ [x]).getD i none = s.keys.getD i none) := fun i hi => by
        rcases lt_or_gt_of_ne hi with c | c
        · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, c, l]
        · simp only [List.getD_eq_getElem?_getD]
          rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega),
            List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
          exact ⟨rfl, rfl⟩
      refine ⟨by simp [e₁, l], by simp [m], fun i => ?_, fun i => ?_, e₃, ha, e₂.trans h.sessions,
        h.seen, h.cnt, h.given, h.tested, h.corrupt⟩ <;> by_cases hi : i = st.live.length
      · subst hi; simp [e₁, ← l, e₄]; simp [l, ek]
      · simp only [e₁, (g i hi).1, (g i hi).2, hk]
      · subst hi; simpa [ek] using e₅
      · simp only [(g i hi).1]; exact h.some i
    simp only [preset, eval_bind, PMF.mem_support_bind_iff] at ho
    obtain ⟨⟨sd, s₁⟩, h1, h2⟩ := ho
    have nk := newSeed_keys h1
    have : (sd = none ∧ s₁ = s ∧ ∃ a, src = Option.some a ∧ a ∈ s.labels) ∨
        (sd ≠ none ∧ (∀ a, src = Option.some a → a ∉ s.labels) ∧ s₁.labels = src.toList ++ s.labels) := by
      rcases src with _ | ⟨j, lb⟩
      · simp [newSeed] at h1; obtain ⟨a, -, rfl, rfl⟩ := h1; simp
      · simp only [newSeed] at h1
        split_ifs at h1 with c
        · simp at h1; obtain ⟨rfl, rfl⟩ := h1; simp [c]
        · simp only [eval_bind, PMF.mem_support_bind_iff] at h1
          obtain ⟨a, -, b, -, h1⟩ := h1
          simp only [pure_def, eval_pure, PMF.mem_support_pure_iff] at h1
          cases h1; simp [c]
    rcases this with ⟨rfl, rfl, a, rfl, c'⟩ | ⟨c₁, c₂, c₃⟩
    · obtain rfl : o = _ := by simpa using h2
      have c'' := (h.labels a).2 c'
      refine .inr ⟨by simp [c''], ?_⟩
      have e : (Option.some a).any (· ∈ st.labels) = true := by simpa using c''
      simp only [e, if_true]
      refine fin none false { s₁ with keys := s₁.keys ++ [none] } rfl rfl (fun x => ?_) rfl (by simp)
      simp only [Option.toList, List.cons_append, List.nil_append, List.mem_cons, h.labels x]
      exact ⟨fun e => e.elim (· ▸ c') id, .inr⟩
    · obtain ⟨sd, rfl⟩ := Option.ne_none_iff_exists'.1 c₁
      simp only [l, ek, Option.elim] at h2
      obtain rfl : o = _ := by simpa using h2
      have c'' : ¬ ∃ a, src = Option.some a ∧ a ∈ st.labels := fun ⟨a, e, m⟩ =>
        c₂ a e ((h.labels a).1 m)
      have e : (if src.any (· ∈ st.labels) then (([], none) : Given Leak) else
          (ks[st.live.length]?.map S.given).getD ([], none)) = S.given k := by
        rw [if_neg (by cases src <;> simpa using c'')]; simp [ek]
      simp only [e]
      exact .inr ⟨rfl, fin k.2 _ { s₁ with keys := s₁.keys ++ [k.2] } (congrArg (· ++ _) nk.1) nk.2
        (fun x => by simp [c₃, h.labels x]) (by rcases k with ⟨_, _ | _⟩ <;> rfl) (by simp [given])⟩
  | corrupt i =>
    obtain rfl : nb = true := hq.resolve_right (by simp)
    simp only [bookIf, preset, servers, onKey_elim, focusC, hk, if_true]
    by_cases c : st.live.getD i false
    · have lt := h.lt c
      obtain ⟨k, ek⟩ := Option.isSome_iff_exists.1 (h.some i c)
      have iu : i < u := by
        by_contra x; simp [List.getD_eq_getElem?_getD, hu, not_lt.1 x] at ek
      by_cases e : i = n
      · refine Lift.of_forall fun o ho _ _ => .inl (.inl ?_)
        simp only [eval_map, PMF.mem_support_map_iff] at ho
        obtain ⟨o, -, rfl⟩ := ho
        dsimp only at lt
        simp [note, e ▸ lt, e]
      · simp only [c, if_true, hsec i iu e, ek, Option.elim, Option.map]
        refine Lift.of_forall fun o ho o' ho' => .inr ?_
        obtain rfl : o = _ := by simpa using ho
        obtain rfl : o' = _ := by simpa using ho'
        exact ⟨rfl, by simp only [note]; split_ifs <;> exact { h with }⟩
    · simp only [c, Option.elim]
      refine Lift.of_forall fun o ho o' ho' => .inr ?_
      obtain rfl : o = _ := by simpa using ho
      obtain rfl : o' = _ := by simpa using ho'
      exact ⟨rfl, by simp only [note]; split_ifs <;> exact { h with }⟩
  | start i t xs =>
    obtain rfl : nb = true := hq.resolve_right (by simp)
    simp only [bookIf, preset, servers, onKey_elim, focusC, hk, ha, if_true, Focus.at]
    by_cases c : st.live.getD i false
    · obtain ⟨k, ek⟩ := Option.isSome_iff_exists.1 (h.some i c)
      simp only [c, if_true, ek, Option.elim, eval_map, eval_bind, PMF.bind_map, PMF.map_bind]
      refine Lift.bind_same _ fun a _ => ?_
      simp only [Function.comp_def, pure_def, eval_pure, PMF.pure_map]
      exact Lift.pure (.inr ⟨rfl, { h with
        sessions := congrArg (· ++ _) h.sessions, seen := by simp only [note, c, if_true]; exact congrArg _ h.seen }⟩)
    · have : (ks.map Prod.snd).getD u none = none := by simp [hu]
      simp only [c, this, Option.elim, Bool.false_eq_true, if_false]
      refine Lift.of_forall fun o ho o' ho' => .inr ?_
      obtain rfl : o = _ := by simpa using ho
      obtain rfl : o' = _ := by simpa using ho'
      exact ⟨rfl, { h with sessions := congrArg (· ++ _) h.sessions }⟩
  | finish j r =>
    obtain rfl : nb = true := hq.resolve_right (by simp)
    have e : s.sessions = s'.sessions := h.sessions
    simp only [bookIf, preset, servers, focusC, if_true, ← e]
    rcases s.sessions[j]? with _ | _ | x <;> simp only [eval_map, PMF.map_comp]
    iterate 2
      simp only [pure_def, eval_pure, PMF.pure_map]; exact Lift.pure (.inr ⟨rfl, { h with }⟩)
    · exact Lift.of_map _ _ _ fun o _ => .inr ⟨rfl, { h with sessions := by simp [e] }⟩
  | upkeep i =>
    simp only [bookIf, preset, servers, focusC]
    exact on i (nt := fun b => S.note b (.upkeep i)) (fun _ => { h with }) { h with }
  | eval i t r =>
    simp only [bookIf, preset, servers, focusC]
    refine on i (nt := fun b => S.note b (.eval i t r)) (fun a => ?_) { h with }
    have e₁ : b.seen = b'.seen := h.seen
    have e₂ : b.cnt = b'.cnt := h.cnt
    simp only [note, Book.answer, e₁]
    split_ifs
    exacts [h, { h with seen := rfl, cnt := by simp only [e₂] }, h]
  | value i t x =>
    simp only [bookIf, preset, servers, focusC]
    exact on i (nt := fun b => S.note b (.value i t x)) (fun _ => { h with given := h.given.cons_cons _ })
      { h with given := h.given.cons _ }
  | check i t x y =>
    simp only [bookIf, preset, servers, focusC]
    exact on i (nt := fun b => S.note b (.check i t x y)) (fun _ => { h with tested := h.tested.cons_cons _ })
      { h with tested := h.tested.cons _ }
  | session i t xs sh =>
    simp only [bookIf, preset, servers, focusC]
    exact on i (nt := fun b => S.note b (.session i t xs sh)) (fun _ => { h with
        seen := congrArg (_ ++ ·) h.seen, given := (List.Sublist.refl _).append h.given })
      { h with given := h.given.trans (List.sublist_append_right ..) }

end Sylvanite.Final.Scheme
