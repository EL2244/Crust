import MoulinTables.Statement.Two.Claims
import MoulinCores.Proof.Many

/-! # Counts of calls in two rounds -/
noncomputable section
namespace MoulinTables
open Common Common.KeyOnly Function Classical
open MoulinCores (Costs costs_iff costs_read costs_record costs_host)

namespace Counted
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {c : Q → ℕ} {c' : Q' → ℕ}
theorem after {P : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β} (h : ∀ a, Leaves P (f a)) : Leaves P (p >>= f) := by
  induction p with
  | ret a => exact h a
  | draw q k ih => exact ih
  | ask x k ih => exact ih
theorem mapped {P : β → Prop} (p : Prog Q R α) {f : α → β} (h : ∀ a, P (f a)) : Leaves P (f <$> p) := after p (f := fun a => pure (f a)) h
theorem bind {P : α → Prop} {p : Prog Q R α} {f : α → Prog Q R β} {a b n : ℕ} (hp : Costs c p a) (hl : Leaves P p)
    (hf : ∀ x, P x → Costs c (f x) b) (l : a + b ≤ n) : Costs c (p >>= f) n := by
  induction p generalizing a n with
  | ret x => exact (hf x hl).le (by omega)
  | draw q k ih => exact fun x hx => ih x (hp x hx) (hl x) l
  | ask x k ih =>
    have := hp.1
    exact ⟨by omega, fun r => ih r (hp.2 r) (hl r) (by omega)⟩
/-- A host whose costs hold on states that it keeps. -/
theorem serve {I : σ → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, I s → Costs c' (h x s) (c x) ∧ Leaves (I ·.2) (h x s))
    {p : Prog Q R α} {n : ℕ} (hp : Costs c p n) (s : σ) (hs : I s) : Costs c' (p.serve h s) n := by
  induction p generalizing n s with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (hp b hb) s hs
  | ask x k ih => exact bind (hh x s hs).1 (hh x s hs).2 (fun r hr => ih r.1 (hp.2 r.1) r.2 hr) (by have := hp.1; omega)
theorem mapM {f : α → Prog Q R β} {a : ℕ} (hf : ∀ x, Costs c (f x) a) (l : List α) : Costs c (l.mapM f) (l.length * a) := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    rw [List.mapM_cons]
    exact (hf x).bind (fun _ => ih.bind (fun _ => Costs.pure _ 0) le_rfl) (by rw [List.length_cons, Nat.succ_mul]; omega)
theorem each {n : ℕ} {f : Fin n → Prog Q R α} {a : ℕ} (hf : ∀ i, Costs c (f i) a) : Costs c (Common.each n f) (n * a) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (hf 0).bind (fun _ => (ih fun i => hf i.succ).bind (fun _ => Costs.pure _ 0) le_rfl) (by rw [Nat.succ_mul]; omega)
/-- Five steps, and then a value with no writes. -/
theorem quiet {γ δ ε ζ : Type} (a : Prog Q R α) (b : α → Prog Q R β) (d : PMF γ) (e : PMF δ) (f : PMF ε) (g : α → β → γ → δ → ε → ζ × σ) :
    Leaves (·.1.2.length ≤ 0) (do
      let o ← a; let c ← b o; let x ← sample d; let y ← sample e; let z ← sample f
      pure (((g o c x y z).1, ([] : Writes)), (g o c x y z).2)) :=
  after _ fun _ => after _ fun _ _ _ _ => le_rfl
end Counted

namespace Two
variable {p : Profile} {α : Type} (C C' : Finset p.Party) (Q : ℕ) {c : Bytes ⊕ Ask p → ℕ} {n j u : ℕ}
/-- Lists at parties have at most 16 positions. -/
def Book.Short (B : Book p) : Prop := ∀ j n o, B.lists j n = some o → o.view.list.positions.length ≤ 16
theorem Book.Short.leave {B : Book p} (h : B.Short) (j n keep) : (B.leave j n keep).Short := fun l m o e => by
  simp only [Book.leave, Book.setMarks, update_apply] at e
  split_ifs at e with a
  · subst a; rw [update_apply] at e; split_ifs at e; exact h _ _ _ e
  · exact h _ _ _ e
theorem Book.Short.send {B : Book p} (h : B.Short) (j n) {o : Open p} (ho : o.view.list.positions.length ≤ 16) : (B.send j n o).Short :=
  fun l m o' e => by
    simp only [Book.send, update_apply] at e
    split_ifs at e with a
    · subst a; rw [update_apply] at e; split_ifs at e
      · exact Option.some.inj e ▸ ho
      · exact h _ _ _ e
    · exact h _ _ _ e

theorem costs_pick (hash : ∀ x, c (.inl x) ≤ j) (plus : ∀ κ l i, c (.inr (.plus κ l i)) ≤ u) (k : Public) (l : Listing p) (toss i) :
    Costs c (pick k l toss i) (34 * j + u) := by
  have H (x) : Costs c (Two.hash (p := p) x) j := Costs.call (hash x)
  unfold pick
  split
  · trivial
  · refine Costs.bind (a := u) (b := 34 * j) (Costs.call (plus ..)) (fun y => ?_) (by omega)
    refine Costs.bind (a := j + j) (b := 16 * (j + j)) ((H _).bind (fun _ => (H _).bind (fun _ => Costs.pure _ 0) le_rfl) le_rfl)
      (fun mu => Costs.map (Counted.each fun i => Costs.map ?_)) (by omega)
    exact (H _).bind (fun _ => (H _).bind (fun _ => Costs.pure _ 0) le_rfl) le_rfl

/-- A call makes up to 16 picks, or one call of the vault. -/
theorem costs_act (hash : ∀ x, c (.inl x) ≤ j) (plus : ∀ κ l i, c (.inr (.plus κ l i)) ≤ u) (hn : 16 * (34 * j + u) ≤ n)
    (one : ∀ x, (∀ l, x = .complete l → l.positions.length ≤ 16) → c (.inr x) ≤ n) {B : Book p} (h : B.Short) (k : Public) (x : Call p) :
    Costs c (B.act C C' Q k x) n ∧ Leaves (·.2.Short) (B.act C C' Q k x) := by
  have v (y : Ask p) (hy) : Costs c (vault y) n := Costs.call (one y hy)
  cases x with
  | key => exact ⟨trivial, h⟩
  | attempt | coin =>
    simp only [Book.act]
    split
    · exact ⟨trivial, h⟩
    · exact ⟨(v _ fun _ e => by cases e).map, Counted.mapped _ fun _ => h⟩
  | commit =>
    simp only [Book.act]
    split
    · exact ⟨(v _ fun _ e => by cases e).map, Counted.mapped _ fun _ => h⟩
    · exact ⟨trivial, h⟩
  | plus => exact ⟨(v _ fun _ e => by cases e).map, Counted.mapped _ fun _ => h⟩
  | hold | take =>
    refine ⟨trivial, ?_⟩
    show Book.Short _
    split <;> exact h
  | list i l =>
    simp only [Book.act]
    split
    · rename_i g
      have s : l.positions.length ≤ 16 := by simpa using g.2.2.2.2.1
      have h' (f) : ((B.setMarks i f).send i l.coin { view := { list := l } }).Short := Book.Short.send (B := B.setMarks i f) h _ _ s
      split
      · exact ⟨(v _ fun _ e => by cases e; exact s).map, Counted.mapped _ fun _ => h' _⟩
      · exact ⟨trivial, h' _⟩
    · exact ⟨trivial, h⟩
  | step i m toss more =>
    simp only [Book.act]
    cases e : B.lists i m with
    | none => exact ⟨trivial, h⟩
    | some o =>
      have s := h _ _ _ e
      simp only [Option.elim]
      split
      · rename_i g
        refine ⟨Costs.bind (b := 0) (Counted.mapM (fun _ => costs_pick hash plus ..) _) (fun _ => Costs.ite trivial trivial) ?_,
          Counted.after _ fun picks => ?_⟩
        · rw [List.length_range', add_zero]; exact (Nat.mul_le_mul_right _ (by omega)).trans hn
        · split
          · exact h.leave _ _ _
          · generalize (if o.view.steps = [] then toss else o.view.toss) = κ
            have h' : (B.send i m ⟨⟨o.view.list, κ, o.view.steps ++ [more]⟩, o.sent + more⟩).Short := h.send _ _ s
            show Book.Short _
            dsimp only
            split
            · dsimp only; split <;> exact h'
            · exact h'
      · exact ⟨trivial, h⟩
  | ask m =>
    simp only [Book.act]
    cases B.records m with
    | none => exact ⟨trivial, h⟩
    | some r =>
      simp only [Option.elim]
      split
      · split
        · exact ⟨trivial, h⟩
        · exact ⟨(v _ fun _ e => by cases e).map, Counted.mapped _ fun _ => h⟩
      · exact ⟨trivial, h⟩
  | reclaim =>
    refine ⟨trivial, ?_⟩
    show Book.Short _
    split
    · split
      · exact h.leave _ _ _
      · exact h
    · exact h
  | close => exact ⟨trivial, h.leave _ _ _⟩
  | spend =>
    refine ⟨trivial, ?_⟩
    show Book.Short _
    split
    · exact h.leave _ _ _
    · exact h
    · exact h
  | restart i =>
    refine ⟨trivial, fun l m o e => ?_⟩
    simp only [update_apply] at e
    split_ifs at e
    exact h _ _ _ e

theorem costs_around (hash : ∀ x, c (.inl x) ≤ j) (plus : ∀ κ l i, c (.inr (.plus κ l i)) ≤ u) (hn : 16 * (34 * j + u) ≤ n)
    (one : ∀ x, (∀ l, x = .complete l → l.positions.length ≤ 16) → c (.inr x) ≤ n) {A : Adversary p α} {h m : ℕ} (hA : A.Calls h m) :
    Costs c (around C C' Q A) (j * h + n * m) := by
  refine Counted.serve (I := Book.Short) ?_ (Costs.two hA.1 hA.2 j n) _ nofun
  rintro (x | x) B hB
  · exact ⟨(Costs.call (hash x)).map, Counted.mapped _ fun _ => hB⟩
  · simp only [Book.step]
    split
    · exact costs_act C C' Q hash plus hn one hB ..
    · split
      · split
        · exact ⟨trivial, hB⟩
        · exact ⟨(Costs.call (one _ fun _ e => by cases e)).map, Counted.mapped _ fun _ => hB⟩
      · exact ⟨trivial, hB⟩
variable {A : Adversary p α} {h m : ℕ}
/-- The adversary with the preparers around it makes at most `h + 544 m` calls of the hash. -/
theorem around_hashes (hA : A.Calls h m) : Law.Calls Sum.isLeft (around C C' Q A) (h + 544 * m) :=
  costs_iff.1 ((costs_around C C' Q (j := 1) (u := 0) (n := 544) (fun _ => le_rfl) (fun _ _ _ => le_rfl) le_rfl
    (fun _ _ => Nat.zero_le _) hA).le (by omega))
/-- It makes at most `16 m` calls of the vault. -/
theorem around_asks (hA : A.Calls h m) : Law.Calls (!Sum.isLeft ·) (around C C' Q A) (16 * m) :=
  costs_iff.1 ((costs_around C C' Q (j := 0) (u := 1) (n := 16) (fun _ => le_rfl) (fun _ _ _ => le_rfl) le_rfl
    (fun _ _ => by simp) hA).le (by omega))

/-! ## The forger -/
theorem walk_length (A : Mat) (l : Listing p) (κ : Toss) (xs : List Position) : ∀ i live (s : Sim p),
    ∀ w ∈ (walk A l κ xs i live s).support, w.1.length = xs.length := by
  induction xs with
  | nil => intro i live s w hw; rw [walk] at hw; rw [(PMF.mem_support_pure_iff _ _).1 hw]; rfl
  | cons x xs ih =>
    intro i live s w hw
    have key {β : Type} {μ : PMF β} {f : β → PMF (Writes × Sim p)} (h : ∀ b, ∀ w ∈ (f b).support, w.1.length = (x :: xs).length) :
        ∀ w ∈ (μ >>= f).support, w.1.length = (x :: xs).length := fun w hw =>
      let ⟨b, _, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hw; h b w hb
    rw [walk] at hw
    refine key (fun r => ?_) w hw
    dsimp only
    split <;> refine key fun o => key fun v => key fun b w hw => ?_ <;>
      obtain ⟨w', a, e⟩ := (PMF.mem_support_bind_iff _ _ _).1 hw <;>
      rw [(PMF.mem_support_pure_iff _ _).1 e, List.length_cons, List.length_cons, ih _ _ _ _ a]
/-- The calls of the hash that the simulator's host makes for one call. -/
def price : Bytes ⊕ Ask p → ℕ | .inl _ => 1 | .inr (.commit ..) => 16 | .inr (.complete _) => 2 * 16 | .inr _ => 0
theorem costs_simHost (k : Public) (x : Bytes ⊕ Ask p) (s) : Costs (fun _ => 1) (simHost (bare p) k x s) (price x) := by
  rcases x with x | x
  · exact (costs_read _ _).map
  · cases x with
    | commit a C split =>
      refine costs_host (x := simulate k (.commit a C split) s.1) (a := 16) (b := 0) k.pk ?_ ?_ s.2
      · rw [simulate]
        refine Costs.bind (b := 16) (Costs.sample _ 0) (fun o => ?_) le_rfl
        refine Costs.bind (a := 16 * 1) (b := 0) (Counted.each fun _ => (Costs.call le_rfl).map) (fun _ => ?_) le_rfl
        iterate 3 refine Costs.bind (b := 0) (Costs.sample _ 0) (fun _ => ?_) le_rfl
        exact Costs.pure _ _
      · rw [simulate]
        exact Counted.quiet _ _ _ _ _ fun o c e z Ω => ((e, (firstAdmitted c).elim Ω (fun c => image k.1.2 z - scale c k.2) - k.1.2.app e),
          { s.1 with ahead := update s.1.ahead a ⟨o, firstAdmitted c, modq z.1 - e⟩ })
    | complete l =>
      refine costs_host (x := simulate k (.complete l) s.1) (a := 0) (b := 16) k.pk ?_ ?_ s.2 <;> rw [simulate]
      · exact (Costs.sample _ 0).bind (fun _ => (Costs.sample _ 0).bind (fun _ => Costs.pure _ 0) le_rfl) le_rfl
      · exact Counted.after _ fun _ => Counted.after _ fun _ => List.length_take_le ..
    | key | coin => trivial
    | attempt | plus | answer => exact fun _ _ => trivial

theorem forgerCalls : ForgerCalls := by
  intro p C C' Q A h m k hA
  have one : Costs price (around C C' Q A) (1 * h + 544 * m) :=
    costs_around C C' Q (j := 1) (u := 0) (n := 544) (fun _ => le_rfl) (fun _ _ _ => le_rfl) le_rfl
      (fun x _ => by cases x <;> simp only [price] <;> omega) hA
  exact costs_iff.1 ((Costs.serve (costs_simHost k) one.map _).map.le (by omega))
end Two

end MoulinTables
