import MoulinHelped.Witness.ResharingOnBytes.BReply
import MoulinHelped.Witness.ResharingOnBytes.Steps
noncomputable section
namespace MoulinHelped.ByteMove.Hand
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Approvals (pubs hashOf)
open MoulinHelped.Linking (passAt)
open MoulinHelped.ByteMove.Hand.OnBytes

theorem all_rounds {X : ℕ → Finset Sit → Prop} {N : ℕ} (step : ∀ n < N, ∀ D, ∀ j ∉ D, X n D → X n (insert j D))
    (next : ∀ n < N, X n univ → X (n + 1) ∅) (first : X 0 ∅) : ∀ n ≤ N, X n ∅ := by
  intro n
  induction n with
  | zero => exact fun _ => first
  | succ n ih =>
    refine fun u => next n u ?_
    have (D : Finset Sit) : X n D := D.induction_on (ih (by omega)) fun j D m => step n u D j m
    exact this _
def lvl (n : ℕ) (D : Finset Sit) (j : Sit) : ℕ := if j ∈ D then n + 1 else n
theorem lvl_self {n D} (j : Sit) : lvl n (insert j D) j = n + 1 := if_pos (mem_insert_self ..)
theorem lvl_out {n D} {j : Sit} (u : j ∉ D) : lvl n D j = n := if_neg u
theorem lvl_other {n D} {i j : Sit} (u : i ≠ j) : lvl n (insert j D) i = lvl n D i := by simp [lvl, u]
theorem lvl_next (n) (j : Sit) : lvl (n + 1) ∅ j = lvl n univ j := by simp [lvl]
theorem find_set {α : Type} {p : α → Bool} {l l' : α} (e : p l' = p l) : ∀ {L : List α} {c x}, L[c]? = some l → L.find? p = some x →
    ∃ x', (L.set c l').find? p = some x' ∧ (x' = x ∨ x = l ∧ x' = l')
  | [], _, _, h, _ => by simp at h
  | a :: L, 0, x, h, hx => by
    obtain rfl : a = l := by simpa using h
    rw [List.set_cons_zero, List.find?_cons, e]; rw [List.find?_cons] at hx
    cases c : p a <;> rw [c] at hx
    exacts [⟨x, hx, .inl rfl⟩, ⟨l', rfl, .inr ⟨(Option.some.inj hx).symm, rfl⟩⟩]
  | a :: L, c + 1, x, h, hx => by
    rw [List.set_cons_succ, List.find?_cons]; rw [List.find?_cons] at hx
    cases c : p a <;> rw [c] at hx
    exacts [find_set e h hx, ⟨x, hx, .inl rfl⟩]
variable {σ : Type} {h : Bytes → Dig} {S : Sc} (ν : Sit → Bytes) (ct : Sit → Sit → Bytes) (parts : List Bytes) (f c : Sit → ℕ)
def Sc.lv (S : Sc) (n : ℕ) (D : Finset Sit) (j : Sit) : ℕ := min (lvl n D j) (passAt S.t + S.N j)
def Mates (S : Sc) (w : Wires Tri) : Prop := (∀ i ∈ act S.t, ∃ l' ∈ w.links.find? fun x => x.party = i ∧ ν i = x.nonce, l'.first = f i ∧
  ∀ j, Sends S.t i j → (ct i j).length = 1568) ∧ ∀ x ∈ w.links, x.party ∈ act S.t
variable (L : Low2 σ S.g h)
def Mid (n : ℕ) (D : Finset Sit) (w : Wires Tri) (s : σ) : Prop := (n = 0 → Mates ν ct f S w) ∧ S.Base (L.core s) ∧ ∃ A : Sit → ℕ ⊕ ℕ,
  Set.InjOn A (act S.t) ∧ ∀ j ∈ act S.t, S.RunAt (L.core s) j (S.lv n D j) (A j) ∧ ∃ l ∈ w.links[c j]?, Waits S.t ν S.B h parts j (S.lv n D j) l ∧
    l.runBelow = A j ∧ l.last = S.B (S.lv n D j) j ∧ (S.lv n D j < passAt S.t + S.N j → l.isOpen) ∧ l.seeds = []
structure Fit : Prop where
  (ok : S.Ok) (task : Kind S.t) (nonce : ∀ i, (ν i).length = 64) (apart : Set.InjOn c (act S.t))
  hears : ∀ j ∈ act S.t, ∀ n < passAt S.t + S.N j, Hears S.t n j
  got : ∀ n, S.r n = heard S.t (at' S.t n) (S.B n) ν (ridOf S.t ν h parts) (if n = 0 then some f else none)
  early : ∀ (l : Link Tri) r p m e y z, l.runBelow = .inl e → l.task = S.t → l.party ∈ act S.t → l.seeds = [] → l.sid = ridOf S.t ν h parts →
    (l.n = 1 → Marked L m l) → Sup S.g ((StepCall.reply e r { p with named := if l.n = 1 then namedOf S.t S.T l.party else fun _ => none } 0
      (if l.n = passAt S.t then S.wd l.party else 0)).answer (L.core m)) (y, z) → ∃ m', L.act (.step l r p) m y m' ∧ L.core m' = z ∧ L.Keeps 0 m m'
  next : ∀ (l : Link Tri) r p m e y z, l.runBelow = .inr e → l.fast = false → Sup S.g ((StepCall.next e r p).answer (L.core m)) (y, z) →
    ∃ m', L.act (.step l r p) m y m' ∧ L.core m' = z ∧ L.Keeps 0 m m'
def move (S : Sc) (n : ℕ) (j : Sit) : ByteMove Tri :=
  .reply (c j) (commonOf S.t (at' S.t n) (S.B n) ν) (privateOf S.t (at' S.t n) (S.B n) ct j)
variable {ν ct parts f c L}
theorem lv_next (n j) : S.lv (n + 1) ∅ j = S.lv n univ j := by simp only [Sc.lv, lvl_next]
theorem lv_other {n D} {i j : Sit} (u : i ≠ j) : S.lv n (insert j D) i = S.lv n D i := by simp only [Sc.lv, lvl_other u]
theorem lv_rest {n D} {j : Sit} (u : passAt S.t + S.N j ≤ n) (i) : S.lv n (insert j D) i = S.lv n D i := by
  by_cases e : i = j
  · subst e; simp only [Sc.lv, lvl]; split_ifs <;> omega
  · exact lv_other e
theorem Mid.next {n w s} (m : Mid ν ct parts f c L n univ w s) : Mid ν ct parts f c L (n + 1) ∅ w s :=
  let ⟨_, b, A, i, q⟩ := m; ⟨nofun, b, A, i, fun j a => lv_next n j ▸ q j a⟩
theorem Mid.skip {n D j w s} (u : j ∉ act S.t ∨ passAt S.t + S.N j ≤ n) (m : Mid ν ct parts f c L n D w s) : Mid ν ct parts f c L n (insert j D) w s :=
  let ⟨a, b, A, i, q⟩ := m; ⟨a, b, A, i, fun x hx => by
    have : S.lv n (insert j D) x = S.lv n D x := u.elim (fun v => lv_other fun e : x = j => v (e ▸ hx)) (lv_rest · x)
    rw [this]; exact q x hx⟩
theorem Mid.step (F : Fit ν parts f c L) {n D j w s} (hj' : j ∈ act S.t) (u : n < passAt S.t + S.N j) (hj : j ∉ D) (m : Mid ν ct parts f c L n D w s) :
    ∃ y w' s' l', L.Makes (move ν ct c S n j) (w, s) (some y) (w', s') ∧ Mid ν ct parts f c L n (insert j D) w' s' ∧ L.Keeps 0 s s' ∧ w'.pk = w.pk ∧
      w'.committees = w.committees ∧ w'.links = w.links.set (c j) l' ∧
      w'.stored = (if n + 1 = passAt S.t + S.sto then [(j, dgOf S.t ν S.B h parts (n + 1), S.key, l'.keys)] else []) ++ w.stored ∧
      Waits S.t ν S.B h parts j (n + 1) l' ∧ Reads l' (S.B (n + 1) j) y := by
  obtain ⟨mt, b, A, inj, q⟩ := m
  obtain ⟨ru, l, hl, w₁, a₁, o₁, o₂, s₁⟩ := q j hj'
  have l0 : S.lv n D j = n := by rw [Sc.lv, lvl_out hj]; omega
  have l1 : S.lv n (insert j D) j = n + 1 := by rw [Sc.lv, lvl_self]; omega
  rw [l0] at w₁ o₁ o₂ ru
  have lt := (List.getElem?_eq_some_iff.1 hl).1
  let z := L.core s
  let Q (y : Response Tri) (z' : GameState Tri) : Prop := y = .sent (S.B (n + 1) j) ∧ S.Base z' ∧
    Frame S (A j) z z' ∧ S.RunAt z' j (n + 1) (if z.2.runs.length < z'.2.runs.length then .inr z.2.runs.length else A j) ∧
    z'.2.stored = (if n + 1 = passAt S.t + S.sto then [(j, S.key, S.v j)] else []) ++ z.2.stored
  obtain ⟨y, w', s', said, l', mk, kp, ⟨e₁, b', st, ru', rc⟩, e₂, e₃, e₄, w₂, f₂, s₂, d₂, a₂, p₂, -, e₅⟩ :=
    replies2 σ S.g h L w s S.t S.B ν ct parts f (c j) j n l Q F.task hj' F.nonce hl w₁ (o₂ u) o₁
      (fun n0 => ⟨fun i a => ((mt n0).1 i a).imp fun x v => ⟨v.1, v.2.1, v.2.2 j⟩, (mt n0).2⟩) fun l' s₂ w' a' d' mk c' => by
      rw [← F.got]
      have n1 : l'.n = n + 1 := w'.2.2.2.1
      rcases e : A j with x | x <;> rw [e] at ru a₁
      · obtain ⟨z', sp, b', st, rc, r⟩ := early_step F.ok hj' b ru
        have lo : n < passAt S.t := ru.1
        obtain ⟨m', a, cm, kp⟩ := F.early l' (S.r n) (S.mine n j) s₂ x _ z' (a'.trans a₁) w'.2.1 (w'.1 ▸ hj') (d'.trans s₁) (w'.2.2.2.2.2.2.2.1 (by omega)).1
          (fun h1 => mk (by omega)) (by rw [c', n1, w'.1, if_congr (Q := n = 0) (by omega) rfl rfl]; exact sp)
        exact ⟨_, m', a, kp, rfl, cm ▸ b', cm ▸ e ▸ st, cm ▸ e ▸ r, by rw [cm, rc, if_neg (by have := F.ok.zero; omega)]; rfl⟩
      · obtain ⟨z', sp, b', st, ln, rc, r⟩ := late_step F.ok hj' u b ru
        obtain ⟨m', a, cm, kp⟩ := F.next l' (S.r n) (S.mine n j) s₂ x _ z' (a'.trans a₁) w'.2.2.2.2.2.2.2.2 (c' ▸ sp)
        exact ⟨_, m', a, kp, rfl, cm ▸ b', cm ▸ e ▸ st, by rw [cm, ln, if_neg (lt_irrefl _), e]; exact r, by rw [cm, rc]⟩
  set a := if z.2.runs.length < (L.core s').2.runs.length then Sum.inr z.2.runs.length else A j with ha
  refine ⟨y, w', s', l', mk, ⟨fun n0 => ⟨fun i hi => ?_, fun x m => ?_⟩, b', update A j a, ?_, fun i hi => ?_⟩, kp, e₂, e₃, e₄, ?_, w₂, (p₂ _ e₁).2⟩
  · obtain ⟨x, hx, v⟩ := (mt n0).1 i hi
    have fs := fun e => find_set (l' := l') e hl (Option.mem_def.1 hx)
    obtain ⟨x', hx', cx⟩ := fs (by simp only [w₂.1, w₁.1, w₂.2.2.2.2.2.2.1, w₁.2.2.2.2.2.2.1])
    refine ⟨x', e₄ ▸ hx', ?_⟩
    rcases cx with rfl | ⟨rfl, rfl⟩
    exacts [v, ⟨f₂.trans v.1, v.2⟩]
  · rcases List.mem_or_eq_of_mem_set (e₄ ▸ m) with m | rfl
    exacts [(mt n0).2 x m, w₂.1 ▸ hj']
  · have new (i) (hi : i ∈ act S.t) (e : A i = .inr z.2.runs.length) : False := by
      have := (q i hi).1; rw [e] at this
      obtain ⟨-, -, -, x, hx, -⟩ := this
      exact lt_irrefl _ (List.getElem?_eq_some_iff.1 hx).1
    rw [ha]; split_ifs
    · intro a ma b mb e
      by_cases ea : a = j <;> by_cases eb : b = j <;> simp only [ea, eb, update_self, update_of_ne, ne_eq, not_false_eq_true] at e ⊢
      exacts [(new _ mb e.symm).elim, (new _ ma e).elim, inj ma mb e]
    · rwa [update_eq_self]
  · by_cases e : i = j
    · subst e
      rw [l1, update_self]
      exact ⟨ru', l', by rw [e₄]; exact List.getElem?_set_self lt, w₂, by rw [a₂, a₁], (p₂ _ e₁).1.1, fun v => (p₂ _ e₁).1.2 (F.hears i hi _ v),
        d₂.trans s₁⟩
    · obtain ⟨r, x, hx, v⟩ := q i hi
      rw [lv_other e, update_of_ne e]
      exact ⟨r.frame st fun c => e (inj hj' hi c).symm, x, by rw [e₄, List.getElem?_set_ne fun c => e (F.apart hj' hi c).symm]; exact hx, v⟩
  · rw [e₅]; congr 1
    by_cases c₁ : n + 1 = passAt S.t + S.sto
    · rw [if_pos c₁] at rc ⊢; rw [if_pos (by simp [rc, z])]; simp [pubs, rc, (w₂.2.2.2.2.2.2.2.1 (by omega)).2.1]
    · rw [if_neg c₁] at rc ⊢; rw [if_neg (by simp [rc, z])]
end MoulinHelped.ByteMove.Hand
