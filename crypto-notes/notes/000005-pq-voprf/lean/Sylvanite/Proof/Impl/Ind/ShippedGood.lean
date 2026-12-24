import Sylvanite.Proof.Impl.Ind.ShippedModel
import Sylvanite.Proof.Math.Ind.HolderTie
/-! The invariant of the tie between the model of the library's client and the ideal world. -/
open Aeneas Aeneas.Std sylvanite_bridge
namespace Sylvanite.Ind.Shipped
open Final hiding Bytes
open Final.Model Final.Scheme Final.Cl Privacy Function Impl Impl.Tok Tok Tok.Engine Holder holder
variable {Q : Type} {R : Q → Type} {Leak : Type} {S : Scheme Q R Leak} {X : S.ClientSim} {H : ∀ q, R q}
  {shows : Bool} {g : Config}

def Ideal.given (d : Ideal g) (c : ℕ) : List Bytes := (d.inputs c).getD []

/-- An open object and its seat, with the game's number `i` of its key. -/
structure TieSeat (c : Back X) (d : Ideal g) (v : ℕ) (k : Link) (x : Seat) (i : ℕ) : Prop where
  sent : ∀ a j r t, x.phase a = .sent j r t → d.job a = .sent v r t ∧ (d.inputs a).isSome ∧
    c.1.2[j]? = some (r, t, d.given a) ∧ r ∈ c.2.keys.map Prod.fst
  back : ∀ a r t, d.job a = .sent v r t → (x.phase a).isSent
  due : k.era < d.period ∨ k.due ≤ x.spent
  key : x.loaded → c.1.1[i]? = some (some k.ref) ∧ k.ref ∈ c.2.keys.map Prod.fst

variable (H shows) in
structure TieSound (c : Back X) (s : Mid g) : Prop where
  inj : ∀ n v k n' v' k', (s.w.1 n).link v = some (some k) → (s.w.1 n').link v' = some (some k') → k.no = k'.no →
    n = n' ∧ v = v'
  lt : ∀ n v k, (s.w.1 n).link v = some (some k) → k.no < s.w.2.1.2
  blank : ∀ j, s.w.2.1.2 ≤ j → s.w.2.2.seat j = {}
  owned : ∀ n a v r t, (s.w.1 n).job a = .sent v r t → ∃ k, (s.w.1 n).link v = some (some k)
  seat : ∀ n v k, (s.w.1 n).link v = some (some k) → TieSeat c (s.w.1 n) v k (s.w.2.2.seat k.no) (s.key k.no)
  got : ∀ n a r t, (s.w.1 n).job a = .got r t () → ((s.w.1 n).inputs a).isSome ∧ r ∈ c.2.keys.map Prod.fst ∧
    (shows → s.out n a = ((s.w.1 n).given a).map (valueAt X H c.2.keys r t X.one))

def Grown (c c' : Back X) : Prop := ∃ a b k, c'.1.1 = c.1.1 ++ a ∧ c'.1.2 = c.1.2 ++ b ∧ c'.2.keys = c.2.keys ++ k

theorem Grown.mem {c c' : Back X} (h : Grown c c') {r} (m : r ∈ c.2.keys.map Prod.fst) : r ∈ c'.2.keys.map Prod.fst := by
  obtain ⟨_, _, _, -, -, z⟩ := h
  rw [z, List.map_append]; exact List.mem_append_left _ m

theorem TieSeat.mono {c c' : Back X} {d : Ideal g} {v k x i} (p : TieSeat c d v k x i) (h : Grown c c') :
    TieSeat c' d v k x i := by
  have l : ∀ {β} {u v : List β} {i : ℕ} {w}, u[i]? = some w → (u ++ v)[i]? = some w := fun h => by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]
  have m := @h.mem
  obtain ⟨_, _, _, x, y, -⟩ := h
  refine ⟨fun a j r t e => ?_, p.back, p.due, fun e => ⟨x ▸ l (p.key e).1, m (p.key e).2⟩⟩
  obtain ⟨a, b, c, d⟩ := p.sent a j r t e
  exact ⟨a, b, y ▸ l c, m d⟩

theorem TieSound.mono {c c' : Back X} {s : Mid g} (p : TieSound H shows c s) (h : Grown c c') : TieSound H shows c' s := by
  refine { p with seat := fun n v k e => (p.seat n v k e).mono h, got := fun n a r t e => ?_ }
  obtain ⟨x, y, z⟩ := p.got n a r t e
  refine ⟨x, h.mem y, ?_⟩
  obtain ⟨_, _, _, -, -, w⟩ := h
  rwa [w, valueAt_append y]

/-- A change of one client that opens nothing and makes no job sent or accepted. -/
theorem TieSound.less {c : Back X} {s s' : Mid g} (p : TieSound H shows c s) {n} {d : Ideal g}
    (e₁ : s'.w.1 = update s.w.1 n d) (e₂ : s'.w.2.1.2 = s.w.2.1.2) (e₃ : s'.w.2.2.seat = s.w.2.2.seat)
    (e₄ : s'.out = s.out) (e₅ : ∀ j, j < s.w.2.1.2 → s'.key j = s.key j)
    (link : ∀ v k, d.link v = some (some k) → (s.w.1 n).link v = some (some k))
    (per : (s.w.1 n).period ≤ d.period)
    (sent : ∀ a v r t, d.job a = .sent v r t → (s.w.1 n).job a = .sent v r t ∧ d.link v = (s.w.1 n).link v)
    (keep : ∀ a v k r t, d.link v = some (some k) → (s.w.1 n).job a = .sent v r t → d.job a = .sent v r t)
    (got : ∀ a r t, d.job a = .got r t () → (s.w.1 n).job a = .got r t ())
    (inp : ∀ a, d.job a ≠ .fresh → ((s.w.1 n).inputs a).isSome → d.inputs a = (s.w.1 n).inputs a) :
    TieSound H shows c s' := by
  have lk : ∀ {m v k}, (s'.w.1 m).link v = some (some k) → (s.w.1 m).link v = some (some k) := fun {m v k} h => by
    rw [e₁, update_apply] at h; split at h
    · subst m; exact link _ _ h
    · exact h
  refine ⟨fun n v k n' v' k' a b => p.inj _ _ _ _ _ _ (lk a) (lk b), fun n v k a => e₂ ▸ p.lt _ _ _ (lk a),
    fun j a => e₃ ▸ p.blank j (e₂ ▸ a), fun m a v r t h => ?_, fun m v k h => ?_, fun m a r t h => ?_⟩
  · rw [e₁, update_apply] at h ⊢; split at h
    · subst m; rw [if_pos rfl, (sent _ _ _ _ h).2]; exact p.owned _ _ _ _ _ (sent _ _ _ _ h).1
    · rw [if_neg ‹_›]; exact p.owned _ _ _ _ _ h
  · have q := p.seat m v k (lk h)
    rw [e₃, e₅ _ (p.lt _ _ _ (lk h))]
    rw [e₁, update_apply] at h ⊢; split at h
    · subst m; rw [if_pos rfl]
      refine ⟨fun a j r t e => ?_, fun a r t e => q.back a r t (sent _ _ _ _ e).1, q.due.imp_left (·.trans_le per), q.key⟩
      obtain ⟨x, y, z, w⟩ := q.sent a j r t e
      have x' := keep _ _ _ _ _ h x
      have i := inp a (by rw [x']; nofun) y
      exact ⟨x', i ▸ y, by rwa [Ideal.given, i], w⟩
    · rwa [if_neg ‹_›]
  · rw [e₄]
    rw [e₁, update_apply] at h ⊢; split at h
    · subst m; rw [if_pos rfl]
      obtain ⟨x, y, z⟩ := p.got _ _ _ _ (got _ _ _ h)
      have i := inp a (by rw [h]; nofun) x
      exact ⟨i ▸ x, y, by rwa [Ideal.given, i]⟩
    · rw [if_neg ‹_›]; exact p.got _ _ _ _ h

theorem TieSound.same {c : Back X} {s s' : Mid g} (p : TieSound H shows c s) (e₁ : s'.w.1 = s.w.1) (e₂ : s'.w.2.1.2 = s.w.2.1.2)
    (e₃ : s'.w.2.2.seat = s.w.2.2.seat) (e₄ : s'.out = s.out) (e₅ : ∀ j, j < s.w.2.1.2 → s'.key j = s.key j) :
    TieSound H shows c s' :=
  p.less (n := 0) (e₁.trans (update_eq_self ..).symm) e₂ e₃ e₄ e₅ (fun _ _ => id) le_rfl (fun _ _ _ _ h => ⟨h, rfl⟩)
    (fun _ _ _ _ _ _ => id) (fun _ _ _ => id) fun _ _ _ => rfl

theorem TieSound.opened {c : Back X} {s s' : Mid g} (p : TieSound H shows c s) {n v r} (f : (s.w.1 n).link v = none)
    (e₁ : s'.w.1 = update s.w.1 n { s.w.1 n with
      link := update (s.w.1 n).link v (some (some ⟨s.w.2.1.2, r, (s.w.1 n).period, 0⟩)) })
    (e₂ : s'.w.2.1.2 = s.w.2.1.2 + 1) (e₃ : s'.w.2.2.seat = s.w.2.2.seat) (e₄ : s'.out = s.out) (e₅ : s'.key = s.key) :
    TieSound H shows c s' := by
  have lk : ∀ {m w k}, (s'.w.1 m).link w = some (some k) → (s.w.1 m).link w = some (some k) ∨
      m = n ∧ w = v ∧ k = ⟨s.w.2.1.2, r, (s.w.1 n).period, 0⟩ := fun {m w k} h => by
    rw [e₁, update_apply] at h; split at h
    · subst m; simp only [update_apply] at h; split at h
      · exact .inr ⟨rfl, ‹_›, by simpa using h.symm⟩
      · exact .inl h
    · exact .inl h
  have rest : ∀ m, (s'.w.1 m).job = (s.w.1 m).job ∧ (s'.w.1 m).inputs = (s.w.1 m).inputs ∧
      (s'.w.1 m).period = (s.w.1 m).period := fun m => by
    rw [e₁, update_apply]; split
    · subst m; exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  refine ⟨fun n v k n' v' k' a b e => ?_, fun n v k a => ?_, fun j a => e₃ ▸ p.blank j (by omega),
    fun m a w r t h => ?_, fun m w k h => ?_, fun m a r t h => ?_⟩
  · rcases lk a with a | ⟨rfl, rfl, rfl⟩ <;> rcases lk b with b | ⟨rfl, rfl, rfl⟩
    · exact p.inj _ _ _ _ _ _ a b e
    · exact absurd e (p.lt _ _ _ a).ne
    · exact absurd e (p.lt _ _ _ b).ne'
    · exact ⟨rfl, rfl⟩
  · rcases lk a with a | ⟨rfl, rfl, rfl⟩
    · have := p.lt _ _ _ a; omega
    · simp [e₂]
  · obtain ⟨k, q⟩ := p.owned m a w r t ((rest m).1 ▸ h)
    rw [e₁, update_apply]; split
    · subst m; simp only [update_apply]; split
      exacts [⟨_, rfl⟩, ⟨k, q⟩]
    · exact ⟨k, q⟩
  · obtain ⟨x, y, z⟩ := rest m
    rw [e₃, e₅]
    rcases lk h with h | ⟨rfl, rfl, rfl⟩
    · have q := p.seat _ _ _ h
      exact ⟨by simpa only [x, y, Ideal.given] using q.sent, x ▸ q.back, z ▸ q.due, q.key⟩
    · rw [p.blank _ le_rfl]
      refine ⟨nofun, fun a r t e => ?_, .inr le_rfl, nofun⟩
      obtain ⟨_, q⟩ := p.owned _ _ _ _ _ (x ▸ e)
      rw [f] at q; cases q
  · obtain ⟨x, y, z⟩ := rest m
    simpa only [e₄, y, Ideal.given] using p.got m a r t (x ▸ h)

/-- A call on object `v` about job `a`. -/
theorem TieSound.called {c : Back X} {s s' : Mid g} (p : TieSound H shows c s) {n v k k' a x y i} {d : Ideal g}
    (o : (s.w.1 n).link v = some (some k))
    (e₁ : s'.w.1 = update s.w.1 n d) (e₂ : s'.w.2.1.2 = s.w.2.1.2) (e₃ : s'.w.2.2.seat = update s.w.2.2.seat k.no x)
    (e₄ : s'.out = update s.out n (update (s.out n) a y)) (e₅ : ∀ j, s'.key j = if j = k.no then i else s.key j)
    (link : ∀ w, d.link w = if w = v then some (some k') else (s.w.1 n).link w) (no : k'.no = k.no)
    (inp : d.inputs = (s.w.1 n).inputs) (per : d.period = (s.w.1 n).period)
    (job : ∀ b, b ≠ a → d.job b = (s.w.1 n).job b)
    (other : ∀ w r t, w ≠ v → (d.job a = .sent w r t ↔ (s.w.1 n).job a = .sent w r t))
    (seat : TieSeat c d v k' x i)
    (got : ∀ r t, d.job a = .got r t () → (d.inputs a).isSome ∧ r ∈ c.2.keys.map Prod.fst ∧
      (shows → y = (d.given a).map (valueAt X H c.2.keys r t X.one))) : TieSound H shows c s' := by
  have lk : ∀ {m w j}, (s'.w.1 m).link w = some (some j) → ¬ (m = n ∧ w = v) ∧ (s.w.1 m).link w = some (some j) ∨
      m = n ∧ w = v ∧ j = k' := fun {m w j} h => by
    rw [e₁, update_apply] at h; split at h
    · subst m; rw [link] at h; split at h
      · exact .inr ⟨rfl, ‹_›, by simpa using h.symm⟩
      · exact .inl ⟨fun z => ‹¬ _› z.2, h⟩
    · exact .inl ⟨fun z => ‹¬ _› z.1, h⟩
  have oth : ∀ b w r t, w ≠ v → (d.job b = .sent w r t ↔ (s.w.1 n).job b = .sent w r t) := fun b w r t h => by
    by_cases z : b = a
    · exact z ▸ other w r t h
    · rw [job b z]
  refine ⟨fun n v k n' v' k' a b e => ?_, fun n v k a => ?_, fun j a => ?_,
    fun m b w r t h => ?_, fun m w j h => ?_, fun m b r t h => ?_⟩
  · rcases lk a with ⟨-, a⟩ | ⟨rfl, rfl, rfl⟩ <;> rcases lk b with ⟨-, b⟩ | ⟨rfl, rfl, rfl⟩
    exacts [p.inj _ _ _ _ _ _ a b e, p.inj _ _ _ _ _ _ a o (e.trans no), p.inj _ _ _ _ _ _ o b (no.symm.trans e), ⟨rfl, rfl⟩]
  · rw [e₂]; rcases lk a with ⟨-, a⟩ | ⟨rfl, rfl, rfl⟩
    exacts [p.lt _ _ _ a, no ▸ p.lt _ _ _ o]
  · have := p.lt _ _ _ o
    rw [e₃, update_of_ne (by omega)]; exact p.blank j (e₂ ▸ a)
  · rw [e₁, update_apply] at h ⊢; split at h
    · subst m; rw [if_pos rfl, link]; split
      exacts [⟨_, rfl⟩, p.owned _ _ _ _ _ ((oth _ _ _ _ ‹_›).1 h)]
    · rw [if_neg ‹_›]; exact p.owned _ _ _ _ _ h
  · rcases lk h with ⟨ne, h'⟩ | ⟨rfl, rfl, rfl⟩
    · have z : j.no ≠ k.no := fun z => ne (p.inj _ _ _ _ _ _ h' o z)
      have q := p.seat _ _ _ h'
      rw [e₃, update_of_ne z, e₅, if_neg z, e₁, update_apply]; split
      · subst m
        have w' : w ≠ v := fun z => ne ⟨rfl, z⟩
        exact ⟨fun b i r t e => by simpa only [oth _ _ _ _ w', inp, Ideal.given] using q.sent b i r t e,
          fun b r t e => q.back b r t ((oth _ _ _ _ w').1 e), per ▸ q.due, q.key⟩
      · exact q
    · rwa [e₃, e₅, no, update_self, if_pos rfl, e₁, update_self]
  · rw [e₄]
    rw [e₁, update_apply] at h ⊢; split at h
    · subst m; rw [if_pos rfl, update_self]
      by_cases z : b = a
      · subst z; rw [update_self]; exact got r t h
      · rw [update_of_ne z]; simpa only [inp, Ideal.given] using p.got _ _ _ _ (job b z ▸ h)
    · rw [if_neg ‹_›, update_of_ne ‹_›]; exact p.got _ _ _ _ h

end Sylvanite.Ind.Shipped
