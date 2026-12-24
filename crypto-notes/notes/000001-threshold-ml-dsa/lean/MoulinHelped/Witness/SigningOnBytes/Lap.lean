import MoulinHelped.Witness.OnBytes.RunRound
import MoulinHelped.Witness.SigningOnBytes.Plan
import MoulinHelped.Witness.SigningOnBytes.Reply
import MoulinHelped.Witness.SigningOnBytes.Steps
noncomputable section
namespace MoulinHelped.ByteMove.Run.Sign
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Approvals (pubs hashOf)
open MoulinHelped.Linking (passAt)
open MoulinHelped.ByteMove.Run.OnBytes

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
def Mates (S : Sc) (w : Wires Tri) : Prop := ∀ i, ∃ l' ∈ w.links.find? fun x => x.party = i ∧ ν i = x.nonce, l'.first = f i ∧
  (S.t.attempts = 0 → l'.parts = parts ∧ ∀ j, i ≠ j → (l'.sent j).1 = ct i j ∧ (ct i j).length = 1568)
variable (L : Low2 σ S.g h)
def Mid (n : ℕ) (D : Finset Sit) (w : Wires Tri) (s : σ) : Prop := Mates ν ct parts f S w ∧ S.Base (L.core s) ∧ ∃ A : Sit → ℕ ⊕ ℕ, Injective A ∧
  ∀ j, S.RunAt (L.core s) j (lvl n D j) (A j) ∧ ∃ l ∈ w.links[c j]?, Waits S.t ν S.B h parts j (lvl n D j) l ∧ l.runBelow = A j ∧
    (lvl n D j ≠ passAt S.t + S.N → l.isOpen ∧ l.last = S.B (lvl n D j) j) ∧ (S.t.attempts = 0 → l.seeds = []) ∧
    (S.t.attempts ≠ 0 → lvl n D j = 19 → l.owed = 0 ∧ l.masked = decoded S.t (listOf S.t (at' S.t 18) (S.B 18)))
structure Fit : Prop where
  (ok : S.Ok) (task : S.t = .keygen 0 ∨ Batch S.t) (nonce : ∀ i, (ν i).length = 64) (apart : Injective c)
  (closes : S.t.attempts = 0 ∨ passAt S.t + S.N = 19)
  got : ∀ n, S.r n = heard S.t (at' S.t n) (S.B n) ν (ridOf ν h parts) (if n = 0 then some f else none)
  early : ∀ (l : Link Tri) r p m e y z, l.runBelow = .inl e → l.task = S.t → (S.t.attempts = 0 → l.seeds = []) → l.sid = ridOf ν h parts →
    (l.n = 1 → Marked L m l) → Sup S.g ((StepCall.reply e r { p with named := if l.n = 1 then namedOf S.T l.party else fun _ => none } 0
      (if l.n = passAt S.t then S.wd l.party else 0)).answer (L.core m)) (y, z) → ∃ m', L.act (.step l r p) m y m' ∧ L.core m' = z ∧ L.Keeps 0 m m'
  next : ∀ (l : Link Tri) r p m e y z, l.runBelow = .inr e → l.fast = false → Sup S.g ((StepCall.next e r p).answer (L.core m)) (y, z) →
    ∃ m', L.act (.step l r p) m y m' ∧ L.core m' = z ∧ L.Keeps 0 m m'
  owed : ∀ (l₀ : Link Tri) s₀ x, l₀.task = S.t → S.t.attempts ≠ 0 → l₀.sid = ridOf ν h parts → l₀.ctx = hashOf h "mask" x →
    ∃ s₁, L.act (.owed l₀) s₀ 0 s₁ ∧ L.core s₁ = L.core s₀ ∧ L.Keeps 0 s₀ s₁
def move (S : Sc) (n : ℕ) (j : Sit) : ByteMove Tri :=
  .reply (c j) (commonOf S.t (at' S.t n) (S.B n) ν) (privateOf S.t (at' S.t n) (S.B n) ct j)
variable {ν ct parts f c L}
theorem Mid.next {n w s} (m : Mid ν ct parts f c L n univ w s) : Mid ν ct parts f c L (n + 1) ∅ w s :=
  let ⟨a, b, A, i, q⟩ := m; ⟨a, b, A, i, fun j => lvl_next n j ▸ q j⟩
theorem Mid.step (F : Fit ν parts f c L) {n D j w s} (u : n < passAt S.t + S.N) (hj : j ∉ D) (m : Mid ν ct parts f c L n D w s) :
    ∃ y w' s' l', L.Makes (move ν ct c S n j) (w, s) (some y) (w', s') ∧ Mid ν ct parts f c L n (insert j D) w' s' ∧ L.Keeps 0 s s' ∧ w'.pk = w.pk ∧
      w'.committees = w.committees ∧ w'.links = w.links.set (c j) l' ∧ (L.core s).2.reports ⊆ (L.core s').2.reports ∧
      w'.stored = (if passAt S.t ≤ n ∧ S.sto = some (n + 1 - passAt S.t) then [(j, dgOf S.t ν S.B h parts (n + 1), S.key, l'.keys)] else []) ++ w.stored ∧
      Waits S.t ν S.B h parts j (n + 1) l' ∧ (n + 1 ≠ passAt S.t + S.N → Reads l' (S.B (n + 1) j) y) := by
  obtain ⟨mt, b, A, inj, q⟩ := m
  obtain ⟨ru, l, hl, w₁, a₁, o₁, s₁, -⟩ := q j
  rw [lvl_out hj] at w₁ o₁ ru
  have lt := (List.getElem?_eq_some_iff.1 hl).1
  let z := L.core s
  let Q (y : Response Tri) (z' : GameState Tri) : Prop := y = (if n + 1 = passAt S.t + S.N then .quiet else .sent (S.B (n + 1) j)) ∧ S.Base z' ∧
    Still' S (A j) z z' ∧ S.RunAt z' j (n + 1) (if z.2.runs.length < z'.2.runs.length then .inr z.2.runs.length else A j) ∧
    z'.2.stored = (if passAt S.t ≤ n ∧ S.sto = some (n + 1 - passAt S.t) then [(j, S.key, S.v j)] else []) ++ z.2.stored
  obtain ⟨y, w', s', said, l', mk, kp, ⟨e₁, b', st, ru', rc⟩, e₂, e₃, e₄, w₂, f₂, s₂, d₂, a₂, ⟨o₂, ow₂⟩, -, e₅⟩ :=
    replies2 σ S.g h L w s S.t S.B ν ct parts f (c j) j n l Q F.task F.nonce hl w₁ (o₁ u.ne).1 (o₁ u.ne).2 F.owed
      (fun _ i => (mt i).imp fun x v => ⟨v.1, v.2.1, fun t0 => ⟨(v.2.2 t0).1, (v.2.2 t0).2 j⟩⟩) fun l' s₂ w' a' d' mk c' => by
      rw [← F.got]
      have n1 : l'.n = n + 1 := w'.2.2.2.1
      rcases e : A j with x | x <;> rw [e] at ru a₁
      · obtain ⟨z', sp, b', st, rc, r⟩ := early_step F.ok b ru
        have lo : n < passAt S.t := ru.1
        obtain ⟨m', a, cm, kp⟩ := F.early l' (S.r n) (S.mine n j) s₂ x _ z' (a'.trans a₁) w'.2.1 (fun t => d'.trans (s₁ t)) (w'.2.2.2.2.2.2.2.1 (by omega)).1
          (fun h1 => mk (by omega)) (by rw [c', n1, w'.1, if_congr (Q := n = 0) (by omega) rfl rfl]; exact sp)
        exact ⟨_, m', a, kp, (if_neg (by have := F.ok.pos; omega)).symm, cm ▸ b', cm ▸ e ▸ st, cm ▸ e ▸ r, by rw [cm, rc, if_neg (by omega)]; rfl⟩
      · obtain ⟨z', sp, b', st, ln, rc, r⟩ := late_step F.ok u b ru
        obtain ⟨m', a, cm, kp⟩ := F.next l' (S.r n) (S.mine n j) s₂ x _ z' (a'.trans a₁) w'.2.2.2.2.2.2.2.2 (c' ▸ sp)
        exact ⟨_, m', a, kp, rfl, cm ▸ b', cm ▸ e ▸ st, by rw [cm, ln, if_neg (lt_irrefl _), e]; exact r, by rw [cm, rc]; simp only [ru.1, true_and]; rfl⟩
  set a := if z.2.runs.length < (L.core s').2.runs.length then Sum.inr z.2.runs.length else A j with ha
  refine ⟨y, w', s', l', mk, ⟨fun i => ?_, b', update A j a, ?_, fun i => ?_⟩, kp, e₂, e₃, e₄, st.reports, ?_, w₂,
    fun nq => (o₂ _ (e₁.trans (if_neg nq)) (F.closes.imp_right fun e => by rwa [e] at nq)).2⟩
  · obtain ⟨x, hx, v⟩ := mt i
    have fs := fun e => find_set (l' := l') e hl (Option.mem_def.1 hx)
    obtain ⟨x', hx', cx⟩ := fs (by simp only [w₂.1, w₁.1, w₂.2.2.2.2.2.2.1, w₁.2.2.2.2.2.2.1])
    refine ⟨x', e₄ ▸ hx', ?_⟩
    rcases cx with rfl | ⟨rfl, rfl⟩
    exacts [v, ⟨f₂.trans v.1, fun t0 => ⟨w₂.2.2.1, s₂ ▸ (v.2 t0).2⟩⟩]
  · have new (i) (e : A i = .inr z.2.runs.length) : False := by
      have := (q i).1; rw [e] at this
      obtain ⟨-, -, -, -, x, hx, -⟩ := this
      exact lt_irrefl _ (List.getElem?_eq_some_iff.1 hx).1
    rw [ha]; split_ifs
    · intro a b e
      by_cases ea : a = j <;> by_cases eb : b = j <;> simp only [ea, eb, update_self, update_of_ne, ne_eq, not_false_eq_true] at e ⊢
      exacts [(new _ e.symm).elim, (new _ e).elim, inj e]
    · rwa [update_eq_self]
  · by_cases e : i = j
    · subst e
      rw [lvl_self, update_self]
      exact ⟨ru', l', by rw [e₄]; exact List.getElem?_set_self lt, w₂, by rw [a₂, a₁], fun nq => (o₂ _ (e₁.trans (if_neg nq)) (F.closes.imp_right fun e => by rwa [e] at nq)).1.symm,
        fun t0 => d₂.trans (s₁ t0), fun a b => (show n = 18 by omega) ▸ ow₂ a b⟩
    · obtain ⟨r, x, hx, v⟩ := q i
      rw [lvl_other e, update_of_ne e]
      exact ⟨r.frame st (inj.ne (Ne.symm e)), x, by rw [e₄, List.getElem?_set_ne (F.apart.ne (Ne.symm e))]; exact hx, v⟩
  · rw [e₅]; congr 1
    by_cases c₁ : passAt S.t ≤ n ∧ S.sto = some (n + 1 - passAt S.t)
    · rw [if_pos c₁] at rc ⊢; rw [if_pos (by simp [rc, z])]; simp [pubs, rc, (w₂.2.2.2.2.2.2.2.1 (by omega)).2.1]
    · rw [if_neg c₁] at rc ⊢; rw [if_neg (by simp [rc, z])]
end MoulinHelped.ByteMove.Run.Sign
