import Gyre.Adaptive.Proof.Change
/-! # How each event of a transcript was taken, and how a move changes the processes -/
noncomputable section
namespace Gyre.Adaptive
open Common Gyre.Circuit Gyre.Engine Classical Finset
variable {p : Setup} (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (ω : Coins p)

/-- The rule under which member `j` took the event `e` after the transcript `V`. -/
def Took (F : Finset (Party p)) (s : State p) (sid : Sid p) (j : Party p) (V : View p) : Event p → Prop
  | .dealt D h => V = [] ∧ j ∈ D ∧ p.T ≤ #D ∧
      ∀ i, if i ∈ D then (sid.2 i).isSome ∧ ∃ k ∈ h i, Fine F ω s sid h j i k else h i = none
  | .sums o => ∃ v k, (node Γ H E ω s sid j V).1 = .sum v k ∧ o.length = v.length
  | .coin _ => ∃ k, (node Γ H E ω s sid j V).1 = .coin k
  | .echoed => (∃ k, (node Γ H E ω s sid j V).1 = .echo k) ∧ (j, sid, .vouch V) ∈ s.said ∧ p.T ≤ s.count sid (.vouch V)
  | .message _ => ∃ k, (node Γ H E ω s sid j V).1 = .ask k
  | .told => ∃ v k, (node Γ H E ω s sid j V).1 = .tell v k
  | .shown o => ∃ v note k P, (node Γ H E ω s sid j V).1 = .show v note k ∧ Takes s sid j V v P ∧ o = P.map (· 0)
/-- Where process `n` of the next state comes from. -/
inductive Moved (F : Finset (Party p)) (s : State p) (n : ℕ) : Proc p → Prop
  | old {y} : s.procs[n]? = some y → Moved F s n y
  | fresh {i task} : n = s.procs.length → n < p.procs →
      (∀ name w B, task = .sign name w B → (s.stored i name).isSome) → Moved F s n ⟨i, task, none, [], false, none⟩
  | dealt {x : Proc p} {M γ} : s.procs[n]? = some x → x.members = none → M x.party = some n →
      p.T ≤ #{i | (M i).isSome} → #{i | (M i).isSome} ≤ p.T + p.f →
      (∀ i ∉ F, ∀ m ∈ M i, ∃ y ∈ s.procs[m]?, y.party = i ∧ y.task = x.task) →
      Moved F s n { x with members := some M, own := some (header (rowsOf (x.task, M)) (ω.of n) γ) }
  | halted {x : Proc p} : s.procs[n]? = some x → Moved F s n { x with halted := true }
  | stepped {x : Proc p} {M e} : Acts s n x M → x.halted = false → Took Γ H E ω F s (x.task, M) x.party x.view e →
      Moved F s n { x with view := x.view ++ [e] }
variable {Γ H E ω} {F : Finset (Party p)} {s s' : State p}
theorem Change.extends (h : Change Γ H E ω F s s') : Extends s s' := by
  cases h with
  | same => exact .refl _
  | say => exact extends_say ..
  | start i task =>
    exact { Extends.refl s with procs := fun n x hx => ⟨x, by
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hx).1]; exact hx, Proc.Grows.refl x⟩ }
  | deal n x M γ hx hm =>
    exact { Extends.refl s with procs := grows_set hx ⟨rfl, rfl, fun _ h => by simp [hm] at h, List.prefix_rfl, fun h => ⟨h, rfl⟩⟩ }
  | vote n x M hA => exact (extends_halt hA.proc).trans (extends_say ..)
  | disclose => exact { Extends.refl s with disclosed := List.suffix_cons _ _ }
  | refuse n x M hA => exact extends_halt hA.proc
  | test n x M D h hA h1 => exact extends_next hA.proc h1 _
  | sums n x M o v k hA h1 => exact extends_next hA.proc h1 _
  | coin n x M r k hA h1 => exact extends_next hA.proc h1 _
  | vouch => exact extends_say ..
  | pass n x M k hA h1 => exact extends_next hA.proc h1 _
  | message n x M m k hA h1 => exact extends_next hA.proc h1 _
  | showOpen => exact extends_say ..
  | showLocked => exact (extends_mark ..).trans (extends_say ..)
  | tellOpen n x M v k hA h1 => exact (extends_next hA.proc h1 _).trans (extends_say ..)
  | tellLocked n x M v k hA h1 => exact ((extends_next hA.proc h1 _).trans (extends_mark ..)).trans (extends_say ..)
  | take n x M P v note k hA h1 => exact extends_next hA.proc h1 _
  | store n x M P v note k rho t s1 hA h1 => exact (extends_next hA.proc h1 _).trans (extends_keep ..)

theorem moved_set {n m : ℕ} {x' y : Proc p} (h : (s.procs.set n x')[m]? = some y) (hx : Moved Γ H E ω F s n x') :
    Moved Γ H E ω F s m y := by
  by_cases hn : n = m
  · subst hn
    rw [List.getElem?_set_self'] at h
    rcases hs : s.procs[n]? with _ | z
    · rw [hs] at h; cases h
    · rw [hs] at h; cases h; exact hx
  · rw [List.getElem?_set_ne hn] at h; exact .old h
theorem Change.moved (h : Change Γ H E ω F s s') {m y} (hy : s'.procs[m]? = some y) : Moved Γ H E ω F s m y := by
  cases h with
  | start i task h2 h3 =>
    by_cases hm : m < s.procs.length
    · exact .old (by rwa [List.getElem?_append_left hm] at hy)
    · have hl := (List.getElem?_eq_some_iff.1 hy).1
      simp only [List.length_append, List.length_singleton] at hl
      obtain rfl : m = s.procs.length := by omega
      simp only [List.getElem?_concat_length, Option.some.injEq] at hy
      subst hy
      exact .fresh rfl h2 h3
  | deal n x M γ h1 h2 h3 h4 h5 h6 => exact moved_set hy (.dealt h1 h2 h3 h4 h5 h6)
  | vote n x M hA => exact moved_set hy (.halted hA.proc)
  | refuse n x M hA => exact moved_set hy (.halted hA.proc)
  | test n x M D h hA h1 h2 h3 h4 h5 => exact moved_set hy (.stepped hA h1 ⟨h2, h3, h4, h5⟩)
  | sums n x M o v k hA h1 h2 h3 => exact moved_set hy (.stepped hA h1 ⟨v, k, h2, h3⟩)
  | coin n x M r k hA h1 h2 => exact moved_set hy (.stepped hA h1 ⟨k, h2⟩)
  | pass n x M k hA h1 h2 h3 h4 => exact moved_set hy (.stepped hA h1 ⟨⟨k, h2⟩, h3, h4⟩)
  | message n x M m k hA h1 h2 => exact moved_set hy (.stepped hA h1 ⟨k, h2⟩)
  | tellOpen n x M v k hA h1 h2 => exact moved_set hy (.stepped hA h1 ⟨v, k, by rw [h2]⟩)
  | tellLocked n x M v k hA h1 h2 => exact moved_set hy (.stepped hA h1 ⟨v, k, by rw [h2]⟩)
  | take n x M P v note k hA h1 h2 h3 => exact moved_set hy (.stepped hA h1 ⟨v, note, k, P, h2, h3, rfl⟩)
  | store n x M P v note k rho t s1 hA h1 h2 h3 => exact moved_set hy (.stepped hA h1 ⟨v, note, k, P, h2, h3, rfl⟩)
  | _ => exact .old hy
theorem fine_mono (h : Extends s s') {sid hd j i k} (hf : Fine F ω s sid hd j i k) : Fine F ω s' sid hd j i k := by
  refine ⟨hf.1.imp id ?_, hf.2⟩
  rintro ⟨y, hy, a⟩
  obtain ⟨y', hy', g⟩ := h.member hy
  obtain ⟨n, -, -, -, -, b⟩ := member_iff.1 hy
  exact ⟨y', hy', (g.2.2.1 _ b).2.trans a⟩
theorem took_mono (h : Extends s s') {sid : Sid p} {j V e} (hs : ∀ name w B, sid.1 = .sign name w B → (s.stored j name).isSome)
    (ht : Took Γ H E ω F s sid j V e) : Took Γ H E ω F s' sid j V e := by
  cases e <;> simp only [Took, h.node hs] at ht ⊢
  case dealt D hd =>
    refine ⟨ht.1, ht.2.1, ht.2.2.1, fun i => ?_⟩
    have := ht.2.2.2 i
    split
    · rename_i hi
      rw [if_pos hi] at this
      obtain ⟨a, k, b, c⟩ := this
      exact ⟨a, k, b, fine_mono h c⟩
    · rename_i hi; rwa [if_neg hi] at this
  case echoed => exact ⟨ht.1, h.said.subset ht.2.1, ht.2.2.trans (h.count _ _)⟩
  case shown o =>
    obtain ⟨v, note, k, P, a, b, c⟩ := ht
    exact ⟨v, note, k, P, a, h.takes b, c⟩
  all_goals exact ht
/-- No event follows a store. -/
theorem Took.not_store {sid j V e rho t v} (ht : Took Γ H E ω F s sid j V e) (hn : (node Γ H E ω s sid j V).1 = .store rho t v) :
    False := by
  cases e <;> simp only [Took, hn] at ht
  case dealt => obtain ⟨rfl, -⟩ := ht; cases hn
  all_goals simp at ht

/-- What holds of the processes. -/
structure Procs (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (ω : Coins p) (F : Finset (Party p)) (s : State p) : Prop where
  honest : ∀ (n : ℕ) (x : Proc p), s.procs[n]? = some x → True ∧ n < p.procs ∧ (x.members = none → x.view = []) ∧
    (∀ M ∈ x.members, ∀ k ∈ x.own, k = header (rowsOf (x.task, M)) (ω.of n) k.gamma) ∧ (∀ name w B, x.task = .sign name w B → (s.stored x.party name).isSome) ∧
    ∀ M, x.members = some M → M x.party = some n ∧ p.T ≤ #{i | (M i).isSome} ∧ #{i | (M i).isSome} ≤ p.T + p.f ∧
      ∀ i ∉ F, ∀ m ∈ M i, ∃ y ∈ s.procs[m]?, y.party = i ∧ y.task = x.task
  took : ∀ n x M, Acts s n x M → ∀ V e, V ++ [e] <+: x.view → Took Γ H E ω F s (x.task, M) x.party V e
theorem listed_mono (h : Extends s s') {M : Members p} {task} (hl : ∀ i ∉ F, ∀ m ∈ M i, ∃ y ∈ s.procs[m]?, y.party = i ∧ y.task = task) :
    ∀ i ∉ F, ∀ m ∈ M i, ∃ y ∈ s'.procs[m]?, y.party = i ∧ y.task = task := fun i hi m hm => by
  obtain ⟨y, hy, a, b⟩ := hl i hi m hm
  obtain ⟨y', hy', g⟩ := h.procs m y hy
  exact ⟨y', hy', g.1.trans a, g.2.1.trans b⟩
theorem Procs.change (P : Procs Γ H E ω F s) (h : Change Γ H E ω F s s') : Procs Γ H E ω F s' := by
  have e := h.extends
  constructor
  · intro n y hy
    have old : ∀ x : Proc p, s.procs[n]? = some x → True ∧ n < p.procs ∧ (x.members = none → x.view = []) ∧
        (∀ M ∈ x.members, ∀ k ∈ x.own, k = header (rowsOf (x.task, M)) (ω.of n) k.gamma) ∧ (∀ name w B, x.task = .sign name w B → (s'.stored x.party name).isSome) ∧
        ∀ M, x.members = some M → M x.party = some n ∧ p.T ≤ #{i | (M i).isSome} ∧ #{i | (M i).isSome} ≤ p.T + p.f ∧
          ∀ i ∉ F, ∀ m ∈ M i, ∃ y ∈ s'.procs[m]?, y.party = i ∧ y.task = x.task := fun x hx => by
      obtain ⟨a, b, c, d, f, g⟩ := P.honest n x hx
      exact ⟨a, b, c, d, fun name w B ht => e.isSome (f name w B ht), fun M hM =>
        ⟨(g M hM).1, (g M hM).2.1, (g M hM).2.2.1, listed_mono e (g M hM).2.2.2⟩⟩
    cases h.moved hy with
    | old hx => exact old _ hx
    | fresh _ b c => exact ⟨trivial, b, fun _ => rfl, by simp, fun name w B ht => e.isSome (c name w B ht), by simp⟩
    | dealt hx h1 h2 h3 h4 h5 =>
      obtain ⟨a, b, c, d, f, g⟩ := old _ hx
      refine ⟨a, b, by simp, ?_, f, ?_⟩
      · rintro _ ⟨⟩ k ⟨⟩; rfl
      · rintro M ⟨⟩; exact ⟨h2, h3, h4, listed_mono e h5⟩
    | @halted x hx => exact old x hx
    | stepped hA =>
      obtain ⟨a, b, c, d, f, g⟩ := old _ hA.proc
      exact ⟨a, b, fun hm => by simp [hA.joined] at hm, d, f, g⟩
  · intro n y M hA V ev hV
    have old : ∀ x : Proc p, Acts s n x M → V ++ [ev] <+: x.view → Took Γ H E ω F s' (x.task, M) x.party V ev := fun x hx hV =>
      took_mono e (P.honest n x hx.proc).2.2.2.2.1 (P.took n x M hx V ev hV)
    have hj := hA.joined
    cases h.moved hA.proc with
    | old hx => exact old _ ⟨hx, hj⟩ hV
    | fresh => cases hj
    | dealt hx h1 =>
      have := (P.honest n _ hx).2.2.1 h1
      simp [this] at hV
    | @halted x hx => exact old x ⟨hx, hj⟩ hV
    | @stepped x M' e' hA' h1 ht =>
      obtain rfl : M' = M := Option.some.inj (hA'.joined.symm.trans hj)
      rcases List.prefix_concat_iff.1 hV with hV | hV
      · obtain ⟨rfl, h2⟩ := List.append_inj' hV rfl
        cases h2
        exact took_mono e (P.honest n x hA'.proc).2.2.2.2.1 ht
      · exact old x hA' hV
end Gyre.Adaptive
