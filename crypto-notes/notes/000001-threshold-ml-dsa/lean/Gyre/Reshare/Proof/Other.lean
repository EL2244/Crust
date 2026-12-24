import Gyre.Reshare.Proof.OtherBase
/-! # The moves that read no hidden value get twin answers -/
noncomputable section
namespace Gyre.Reshare
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header Twin
  ite_rel ite_map_eq)
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

/-- A program that calls the hash alone. -/
inductive HashOnly {α : Type} : Act p Empty (fun _ => Unit) α → Prop
  | ret (a : α) : HashOnly (.ret a)
  | ask (x : HashIn p) {k : Ext Fq → Act p Empty (fun _ => Unit) α} : (∀ r, HashOnly (k r)) → HashOnly (.ask (.inr (.inl x)) k)
theorem HashOnly.bind {α β : Type} {c : Act p Empty (fun _ => Unit) α} (h : HashOnly c) {f : α → Act p Empty (fun _ => Unit) β}
    (hf : ∀ a, HashOnly (f a)) : HashOnly (c >>= f) := by
  induction h with
  | ret a => exact hf a
  | ask x _ ih => exact .ask x ih
theorem hashOnly_each (n : ℕ) {f : Fin n → Act p Empty (fun _ => Unit) (Ext Fq)} (h : ∀ i, HashOnly (f i)) :
    HashOnly (each n f) := by
  induction n with
  | zero => exact .ret _
  | succ n ih => exact (h 0).bind fun a => (ih fun i => h i.succ).bind fun v => .ret _
theorem hashOnly_hash (x : HashIn p) : HashOnly (hashG x : Act p Empty (fun _ => Unit) (Ext Fq)) := .ask x fun r => .ret r
section Twins
variable {α β γ : Type} {P : α → β → Prop}
  {θ : (x : Empty ⊕ Ask p) → Act p Empty (fun _ => Unit) (Two (fun _ : Empty => Unit) Ask.Reply x)}
theorem twin_only (hθ : ∀ x, θ (.inr (.inl x)) = hashG x) {c : Act p Empty (fun _ => Unit) γ} (hc : HashOnly c)
    {f : γ → Act p Empty (fun _ => Unit) α} {g : γ → Act p Empty (fun _ => Unit) β} (h : ∀ r, Twin P ((f r).via θ) (g r)) :
    Twin P ((c >>= f).via θ) (c >>= g) := by
  induction hc with
  | ret a => exact h a
  | ask x _ ih =>
    change Twin P ((θ (.inr (.inl x))).bind fun r => ((_ : Act p Empty (fun _ => Unit) γ) >>= f).via θ) _
    rw [hθ]
    exact .ask ih
end Twins

/-- The state of the middle game beside the real state. -/
def mirror (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (g : ℕ) (ω : Coins p) (s : State p) : State p :=
  { s with disk := s.disk.map fun x => (x.1, x.2.1, if Descends g s x.2.1 then
    fun i => (keyPoly Γ H E ω x.2.1 i).eval (x.2.1.com.point x.1) else x.2.2) }
theorem mirror_isSome (g : ℕ) (ω : Coins p) (s : State p) (j) (n : Name p) :
    ((mirror Γ H E g ω s).stored j n).isSome = (s.stored j n).isSome := by
  have := stored_map s (fun j n v => if Descends g s n then fun i => (keyPoly Γ H E ω n i).eval (n.com.point j) else v) j n
  unfold mirror; rw [this, Option.isSome_map]
/-- The facts on the two coins that the moves of this file read. -/
structure OtherFacts (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (g N : ℕ) (π : Record p) (ω₁ ω₂ : Coins p) : Prop where
  own : ∀ s, Hopeful Γ H E g N π ω₁ s → ∀ n x M, Acts s n x M → ∀ o, x.own = some o →
    header (rowsOf (x.task, M)) (dealt ω₁ x.task.com n) o.gamma = header (rowsOf (x.task, M)) (dealt ω₂ x.task.com n) o.gamma
  shown : ∀ s, Hopeful Γ H E g N π ω₁ s → ∀ n x M, Acts s n x M → ∀ j, (j, (x.task, M)) ∈ s.disclosed → ω₁.of n = ω₂.of n
  padded : ∀ s, Hopeful Γ H E g N π ω₁ s → ∀ n x M, Acts s n x M → ∀ t, ∀ i ∈ p.C ∩ x.task.com.members,
    x.task.com.at (trim (rowsOf (x.task, M)) (dealt ω₁ x.task.com n) t) i =
      x.task.com.at (trim (rowsOf (x.task, M)) (dealt ω₂ x.task.com n) t) i
  /-- A share that key generation stores is the same on both sides, or else it is the point of the key's second sharing. -/
  store : ∀ s, Reached Γ H E ω₁ s → ¬ Lucky Γ H E ω₁ s → ∀ sid j x, s.member sid j = some x → ∀ o v note k rho t s1 v' note' k' s1',
    (node Γ H E ω₁ s sid j x.view).1 = .show v note k → k o = .store rho t s1 →
    (node Γ H E ω₂ (mirror Γ H E g ω₂ s) sid j x.view).1 = .show v' note' k' → k' o = .store rho t s1' →
    ∀ s'', Hopeful Γ H E g N π ω₁ s'' → Extends s s'' → (∃ c, sid.1.kind = .keygen c) →
    (j, .born sid.1.com sid.1.rows sid.2 (x.view ++ [.shown o]) rho t, s1) ∈ s''.disk →
    s1' = if Descends g s'' (.born sid.1.com sid.1.rows sid.2 (x.view ++ [.shown o]) rho t) then
      fun i => (keyPoly Γ H E ω₂ (.born sid.1.com sid.1.rows sid.2 (x.view ++ [.shown o]) rho t) i).eval (sid.1.com.point j) else s1

/-- An honest dealer's header passes the test at each point. -/
theorem header_passes' (c : Committee p) (r : ℕ) (d : Rows p (Poly p)) (γ : Ext Fq) (j : Party p) :
    ∑ e, c.point j ^ e.val • (header r d γ).sigma e = total γ fun t => c.at (trim r d t) j := by
  have hn : ∀ u, nth (fun t => c.at (trim r d t) j) u = ∑ e : Fin (p.f + 1), c.point j ^ e.val * nth (fun t => trim r d t e) u := by
    intro u
    unfold nth
    split
    · simp [Committee.at, mul_comm]
    · simp
  funext a
  simp only [header, total, Ext.read, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hn, mul_add, sum_add_distrib,
    mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

variable {g N : ℕ} {π : Record p} {ω₁ ω₂ : Coins p} {s s' : State p}
theorem Hopeful.fair' (h : Hopeful Γ H E g N π ω₁ s) : ¬ Lucky Γ H E ω₁ s := by
  obtain ⟨-, s', a, -, hc⟩ := h
  exact fun l => hc.1 (a.extends.lucky l)

/-- The relation on replies and states that a move keeps. -/
def Even {σ : Type} (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (g N : ℕ) (π : Record p) (ω₁ ω₂ : Coins p) (s : State p) (z : σ)
    (y : List Fq × State p × Unit) (y' : List Fq × State p × σ) : Prop :=
  Hopeful Γ H E g N π ω₁ y.2.1 → y.1 = y'.1 ∧ y'.2.1 = mirror Γ H E g ω₂ y.2.1 ∧ y'.2.2 = z ∧ y.2.1.first = s.first
theorem first_ite {c : Prop} [Decidable c] {a b : State p} {l} (ha : a.first = l) (hb : b.first = l) :
    (if c then a else b).first = l := by split <;> assumption
variable {σ : Type} {z : σ} {θ : (x : Empty ⊕ Ask p) → Act p Empty (fun _ => Unit) (Two (fun _ : Empty => Unit) Ask.Reply x)}
theorem even_pure {a a' : State p} (h : Hopeful Γ H E g N π ω₁ a → a' = mirror Γ H E g ω₂ a) (hf : a.first = s.first) :
    Twin (Even Γ H E g N π ω₁ ω₂ s z) ((pure ([], a, ()) : Act p Empty (fun _ => Unit) _).via θ) (pure ([], a', z)) :=
  .ret fun o => ⟨rfl, h o, rfl, hf⟩
/-- The mirror commutes with the change of one process. -/
theorem mirror_next (g : ℕ) (ω : Coins p) (s : State p) (n : ℕ) (x : Proc p) :
    mirror Γ H E g ω { s with procs := s.procs.set n x } = { mirror Γ H E g ω s with procs := s.procs.set n x } := rfl
theorem mirror_say (g : ℕ) (ω : Coins p) (s : State p) (j sid y) :
    mirror Γ H E g ω { s with said := (j, sid, y) :: s.said } = { mirror Γ H E g ω s with said := (j, sid, y) :: s.said } := rfl
theorem mirror_disclose (g : ℕ) (ω : Coins p) (s : State p) (j sid) :
    mirror Γ H E g ω { s with disclosed := (j, sid) :: s.disclosed } =
      { mirror Γ H E g ω s with disclosed := (j, sid) :: s.disclosed } := rfl
theorem mirror_start (g : ℕ) (ω : Coins p) (s : State p) (x : Proc p) :
    mirror Γ H E g ω { s with procs := s.procs ++ [x] } = { mirror Γ H E g ω s with procs := s.procs ++ [x] } := rfl

theorem test_same' (K : Skel p Γ H E) (F : OtherFacts Γ H E g N π ω₁ ω₂) (h : Hopeful Γ H E g N π ω₁ s) {n : ℕ} {x : Proc p}
    {M : Members p} (hA : Acts s n x M) {hd : Party p → Option (Header p)} {i j : Party p} {o : Header p} {γ : Ext Fq}
    (ho : hd i = some o)
    (ha : if i ∈ p.C then o.points.isSome = true ∧ o.gamma = γ ∧ x.task.com.cut o.sigma = o.sigma else
      ∃ m ∈ M i, ∃ y ∈ s.procs[m]?, y.members = some M ∧ y.own = some o) :
    ∑ e, x.task.com.point j ^ e.val • o.sigma e = total o.gamma (pointsOf ω₁ (x.task, M) hd i j) ↔
      ∑ e, x.task.com.point j ^ e.val • o.sigma e = total o.gamma (pointsOf ω₂ (x.task, M) hd i j) := by
  by_cases hC : i ∈ p.C
  · rw [if_pos hC] at ha
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ha.1
    simp only [pointsOf, ho, Option.bind_some, hv]
  · rw [if_neg hC] at ha
    obtain ⟨m, hm, y, hy, y1, y2⟩ := ha
    have hm' : M i = some m := hm
    have P := (h.1.both K).1
    obtain ⟨-, -, -, -, -, hx⟩ := P.honest n x hA.proc
    obtain ⟨y', hy', yp, yt⟩ := (hx M hA.joined).2.2.2.2 i hC m hm
    have yt' : y.task = x.task := by rw [← Option.some.inj (hy'.symm.trans hy)]; exact yt
    have e1 := (P.honest m y hy).2.2.2.1 M y1 o y2
    have e2 := e1.trans (F.own s h m y M ⟨hy, y1⟩ o y2)
    rw [yt'] at e1 e2
    have one : ∀ ω : Coins p, o = header (rowsOf (x.task, M)) (dealt ω x.task.com m) o.gamma →
        ∑ e, x.task.com.point j ^ e.val • o.sigma e = total o.gamma (pointsOf ω (x.task, M) hd i j) := by
      intro ω e
      have a : o.points = none := by rw [e]; rfl
      have c := header_passes' x.task.com (rowsOf (x.task, M)) (dealt ω x.task.com m) o.gamma j
      rw [← e] at c
      simp only [pointsOf, ho, Option.bind_some, a, hm', Option.getD_some]
      exact c
    exact iff_of_true (one _ e1) (one _ e2)

theorem step_even (K : Skel p Γ H E) (F : OtherFacts Γ H E g N π ω₁ ω₂) (h : Hopeful Γ H E g N π ω₁ s)
    (hθ : ∀ x, θ (.inr (.inl x)) = hashG x) (hook : Hook p Empty (fun _ => Unit) σ) {n x M} (hA : Acts s n x M) (mv : Move p)
    (h1 : ∀ a b, mv ≠ .parts a b) (h2 : ∀ a, mv ≠ .release a) :
    Twin (Even Γ H E g N π ω₁ ω₂ s z)
      ((step (Q := Empty) (R := fun _ => Unit) Γ H E (fun _ _ _ _ _ v z => pure (v, z)) ω₁ n x (x.task, M) mv s ()).via θ)
      (step Γ H E hook ω₂ n x (x.task, M) mv (mirror Γ H E g ω₂ s) z) := by
  have k1 := K ω₁ s (x.task, M) x.party x.view
  have k2 := K ω₂ (mirror Γ H E g ω₂ s) (x.task, M) x.party x.view
  have same : Twin (Even Γ H E g N π ω₁ ω₂ s z) ((pure ([], s, ()) : Act p Empty (fun _ => Unit) _).via θ)
      (pure ([], mirror Γ H E g ω₂ s, z)) := even_pure (fun _ => rfl) rfl
  unfold step
  rcases hn1 : node Γ H E ω₁ s (x.task, M) x.party x.view with ⟨c, l⟩
  rcases hn2 : node Γ H E ω₂ (mirror Γ H E g ω₂ s) (x.task, M) x.party x.view with ⟨c', l'⟩
  rw [hn1] at k1; rw [hn2, k1] at k2
  obtain ⟨hm, rfl⟩ : c.map (fun _ => ()) = c'.map (fun _ => ()) ∧ l = l' := by simpa using k2
  simp only [hn1, hn2]
  have gate : ∀ {a b}, Twin (Even Γ H E g N π ω₁ ω₂ s z) (Prog.via θ a) b →
      Twin (Even Γ H E g N π ω₁ ω₂ s z) (Prog.via θ (if x.halted = true then pure ([], s, ()) else a))
        (if x.halted = true then pure ([], mirror Γ H E g ω₂ s, z) else b) := fun o =>
    ite_rel (R := fun a b => Twin (Even Γ H E g N π ω₁ ω₂ s z) (Prog.via θ a) b) Iff.rfl (fun _ => same) fun _ => o
  cases mv
  case parts => exact absurd rfl (h1 _ _)
  case release => exact absurd rfl (h2 _)
  case vote => exact even_pure (fun _ => ite_map_eq Iff.rfl (fun _ => rfl) rfl) (first_ite rfl rfl)
  case disclose =>
    dsimp only
    by_cases hc : (x.party, (x.task, M), Statement.vote) ∈ s.said ∧ (x.task, M).1.com.T ≤ s.count (x.task, M) .vote
    · rw [if_pos hc, if_pos (show (x.party, (x.task, M), Statement.vote) ∈ (mirror Γ H E g ω₂ s).said ∧
        (x.task, M).1.com.T ≤ (mirror Γ H E g ω₂ s).count (x.task, M) .vote from hc)]
      refine .ret fun o => ⟨?_, rfl, rfl, rfl⟩
      rw [F.shown _ o n x M ⟨hA.proc, hA.joined⟩ x.party List.mem_cons_self]
    · rw [if_neg hc, if_neg (show ¬ ((x.party, (x.task, M), Statement.vote) ∈ (mirror Γ H E g ω₂ s).said ∧
        (x.task, M).1.com.T ≤ (mirror Γ H E g ω₂ s).count (x.task, M) .vote) from hc)]
      exact same
  case test m D hd =>
    refine ite_rel (R := fun a b => Twin (Even Γ H E g N π ω₁ ω₂ s z) (Prog.via θ a) b) Iff.rfl (fun _ => same) fun _ => ?_
    refine twin_only hθ (hashOnly_each _ fun i => by split; exacts [hashOnly_hash _, .ret _]) fun γ =>
      even_pure (fun _ => ite_map_eq ?_ (fun _ => rfl) rfl) (first_ite rfl rfl)
    refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun i => ?_
    by_cases hi : i ∈ D
    · rw [if_pos hi, if_pos hi]
      exact and_congr_right fun _ => exists_congr fun o => and_congr_right fun ho => and_congr_right fun ha =>
        test_same' K F h hA ho ha
    · rw [if_neg hi, if_neg hi]
  case sums m o =>
    refine gate ?_
    cases c <;> cases c' <;> simp only [Plan.map, reduceCtorEq] at hm <;> try exact same
    have := congrArg List.length (Plan.sum.inj hm).1
    simp only [List.length_map] at this
    exact even_pure (fun _ => ite_map_eq (by rw [this]) (fun _ => rfl) rfl) (first_ite rfl rfl)
  case coin m =>
    refine gate ?_
    cases c <;> cases c' <;> simp only [Plan.map, reduceCtorEq] at hm <;> try exact same
    exact twin_only hθ (hashOnly_hash _) fun r => even_pure (fun _ => rfl) rfl
  case vouch m =>
    refine gate ?_
    cases c <;> cases c' <;> simp only [Plan.map, reduceCtorEq] at hm <;> try exact same
    exact even_pure (fun _ => rfl) rfl
  case pass m =>
    refine gate ?_
    cases c <;> cases c' <;> simp only [Plan.map, reduceCtorEq] at hm <;> try exact same
    exact even_pure (fun _ => ite_map_eq Iff.rfl (fun _ => rfl) rfl) (first_ite rfl rfl)
  case message m ms =>
    refine gate ?_
    cases c <;> cases c' <;> simp only [Plan.map, reduceCtorEq] at hm <;> try exact same
    exact even_pure (fun _ => rfl) rfl
  case take m P =>
    by_cases hh : x.halted = true
    · simp only [hh, if_true]; exact same
    simp only [if_neg hh]
    cases c <;> cases c' <;> simp only [Plan.map, reduceCtorEq] at hm <;> try exact same
    rename_i v note c v' note' c'
    obtain ⟨e1, -, e3⟩ := Plan.show.inj hm
    have e4 := congrArg List.length e1
    simp only [List.length_map] at e4
    have e5 := congrFun e3 (P.map (· 0))
    refine even_pure (fun ho => ite_map_eq (by rw [e4]; rfl) (fun hcond => ?_) rfl) (first_ite (by split <;> rfl) rfl)
    rw [if_pos hcond] at ho
    rcases hc : c (P.map (· 0)) with _ | _ | _ | _ | _ | _ | _ | _ | ⟨rho, t, s1⟩ | _ <;>
      rcases hc' : c' (P.map (· 0)) with _ | _ | _ | _ | _ | _ | _ | _ | ⟨rho', t', s1'⟩ | _ <;>
      simp only [hc, hc', Plan.map, reduceCtorEq] at e5 <;> simp only [hc, hc'] <;> try rfl
    obtain ⟨rfl, rfl, -⟩ := Plan.store.inj e5
    rename_i rho t s1 s1'
    simp only [hc] at ho
    have ht := (store_locked Γ H E ω₁ s _ _ _ (by rw [hn1]) hc).1
    have hx := (h.1.both K).1.member hA
    have hh' : x.halted = false := by simpa using hh
    have hext := (extends_next hA.proc hh' (Event.shown (P.map fun y : Engine.Poly p => y 0))).trans
      (extends_keep (s.next n x (Event.shown (P.map fun y : Engine.Poly p => y 0))) x.party
        (.born x.task.com x.task.rows M (x.view ++ [Event.shown (P.map fun y : Engine.Poly p => y 0)]) rho t) s1)
    have hs := F.store s h.1 h.fair' _ _ _ hx _ _ _ _ _ _ _ _ _ _ _ (by rw [hn1]) hc (by rw [hn2]) hc' _ ho hext ht (List.mem_append_right _ (List.mem_singleton_self _))
    rw [hs]
    simp only [mirror, List.map_append, List.map_cons, List.map_nil]
    rfl
  all_goals exact gate same

theorem born_eq {s s' : State p} (hf : s'.first = s.first) : s'.born = s.born := by unfold State.born; rw [hf]
theorem descends_eq {s s' : State p} (hf : s'.first = s.first) (g : ℕ) : Descends g s' = Descends g s := by
  funext n; unfold Descends; rw [born_eq hf]
theorem onLine_eq {s s' : State p} (hf : s'.first = s.first) (g : ℕ) : OnLine g s' = OnLine g s := by
  funext sid; unfold OnLine; rw [descends_eq hf]
theorem calls_eq {s s' : State p} (hf : s'.first = s.first) (g : ℕ) : calls g s' = calls g s := by
  unfold calls; rw [hf, onLine_eq hf]
theorem Excused.mono {s s' : State p} (e : Extends s s') {root : Name p} {m} (h : s.Excused root m) : s'.Excused root m := by
  obtain ⟨name, w, B, r, M, V, a, b, c, d⟩ := h
  refine ⟨name, w, B, r, M, V, a, b, c, d.trans (Nat.add_le_add_left (card_le_card fun k => ?_) _)⟩
  simp only [mem_filter, mem_univ, true_and]
  exact fun o => e.said.subset o
theorem Beside.stays {z} (B : Beside (Γ := Γ) H E g ω₁ ω₂ s (mirror Γ H E g ω₂ s) z) (e : Extends s s') (hf : s'.first = s.first) :
    Beside (Γ := Γ) H E g ω₁ ω₂ s' (mirror Γ H E g ω₂ s') z := by
  refine ⟨rfl, by rw [calls_eq hf]; exact B.count, fun y => by rw [onLine_eq hf, hf]; exact B.cache y, fun m hm => ?_⟩
  obtain ⟨name, a, ⟨i, b⟩, c⟩ := B.log m hm
  exact ⟨name, by rw [descends_eq hf]; exact a, ⟨i, e.isSome b⟩, Excused.mono e c⟩

theorem stepOther_of (hO : ∀ (p : Setup) (Γ : Suite) (G : Γ.Good) H E (g N : ℕ) (π : Record p) (ω₁ ω₂ : Coins p) (k : KeyDraw)
    (δ : Fin N → G.Draw), Linked G H E π ω₁ ω₂ k δ → OtherFacts Γ H E g N π ω₁ ω₂) : StepOther := by
  intro p Γ G H E g N π ω₁ ω₂ k δ L mv hk s s' z h B
  have F := hO p Γ G H E g N π ω₁ ω₂ k δ L
  have K : Skel p Γ H E := skel G
  obtain rfl : s' = mirror Γ H E g ω₂ s := B.state
  refine Engine.Twin.with_leaves (P := Even Γ H E g N π ω₁ ω₂ s z) ?_ (hostReal_next π ω₁ ω₂ mv s) ?_
  swap
  · rintro a ⟨r, s', z'⟩ hn he ho
    obtain ⟨e1, e2, e3, e4⟩ := he ho
    dsimp only at e2 e3 ⊢
    subst e2 e3
    exact ⟨e1, B.stays (change_of_next _ _ _ _ hn).extends e4⟩
  unfold hostReal hostMiddle hostPlain
  generalize hθ' : (fun x : Empty ⊕ Ask p => _) = θ
  have hθ : ∀ x, θ (.inr (.inl x)) = hashG x := fun x => by rw [← hθ']; rfl
  clear hθ'
  generalize eager _ _ _ _ _ _ _ _ _ = hook
  have same : Twin (Even Γ H E g N π ω₁ ω₂ s z) ((pure ([], s, ()) : Act p Empty (fun _ => Unit) _).via θ)
      (pure ([], mirror Γ H E g ω₂ s, z)) := even_pure (fun _ => rfl) rfl
  have rest : ∀ mv : Move p, (∀ a b, mv ≠ .parts a b) → (∀ a, mv ≠ .release a) → ∀ (n : ℕ) (x : Proc p), s.procs[n]? = some x →
      Twin (Even Γ H E g N π ω₁ ω₂ s z) (Prog.via θ (x.members.elim (pure ([], s, ())) fun M =>
        step (Q := Empty) (R := fun _ => Unit) Γ H E (fun _ _ _ _ _ v z => pure (v, z)) ω₁ n x (x.task, M) mv s ()))
        (x.members.elim (pure ([], mirror Γ H E g ω₂ s, z)) fun M => step Γ H E hook ω₂ n x (x.task, M) mv (mirror Γ H E g ω₂ s) z) := by
    intro mv h1 h2 n x hx
    rcases hm : x.members with _ | M
    · exact same
    · exact step_even K F h hθ hook ⟨hx, hm⟩ mv h1 h2
  cases mv
  case parts => exact absurd (.inl rfl) hk
  case pad => exact absurd (.inr (.inl rfl)) hk
  case release => exact absurd (.inr (.inr (.inl rfl))) hk
  case receive => exact absurd (.inr (.inr (.inr rfl))) hk
  case hash x => exact twin_only hθ (hashOnly_hash _) (f := fun r => pure (List.ofFn r, s, ())) fun r => .ret fun _ => ⟨rfl, rfl, rfl, rfl⟩
  case start i task =>
    refine even_pure (fun _ => ite_map_eq (and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => ?_) (fun _ => rfl) rfl) (first_ite rfl rfl)
    exact forall_congr' fun n => forall_congr' fun _ => by rw [mirror_isSome]
  case deal n M =>
    unfold answer
    change Twin _ (Prog.via θ (match s.procs[n]?, Move.deal n M with | none, _ => _ | some x, .deal n M => _ | some x, mv => _))
      (match s.procs[n]?, Move.deal n M with | none, _ => _ | some x, .deal n M => _ | some x, mv => _)
    rcases hx : s.procs[n]? with _ | x
    · exact same
    refine ite_rel (R := fun a b => Twin (Even Γ H E g N π ω₁ ω₂ s z) (Prog.via θ a) b) Iff.rfl (fun _ => ?_) fun _ => same
    refine twin_only hθ (hashOnly_hash _) fun γ => .ret fun o => ?_
    let y : Proc p := { x with members := some M, own := some (header (rowsOf (x.task, M)) (dealt ω₁ x.task.com n) γ) }
    have hA : Acts ({ s with procs := s.procs.set n y } : State p) n y M :=
      ⟨List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1, rfl⟩
    have e := F.own _ o n _ M hA _ rfl
    change header _ _ γ = header _ _ γ at e
    try dsimp only at e
    refine ⟨?_, by rw [← e]; rfl, rfl, rfl⟩
    rw [← e]
    try dsimp only
    congr 1
    refine List.flatMap_congr fun i hi => congrArg List.ofFn (funext fun t => ?_)
    exact F.padded _ o n _ M hA t i (mem_toList.1 hi)
  all_goals
    unfold answer
    simp only [Move.proc, show (mirror Γ H E g ω₂ s).procs = s.procs from rfl]
    try dsimp only
    split
    · exact same
    · rename_i hh; cases hh
    · exact rest _ (by simp) (by simp) _ _ ‹_›
end Gyre.Reshare
