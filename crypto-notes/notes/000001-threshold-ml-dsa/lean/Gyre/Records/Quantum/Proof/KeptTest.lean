import Gyre.Records.Quantum.Proof.KeptPlan
import Gyre.Records.Quantum.Proof.Grow
/-! # The invariant along the steps of a process -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid leaves_mono leaves_bind_all)
open scoped BigOperators
variable {p : Setup} {π : Primitives} {T : Table p π} {z : Seeds p.N π} {ν : ℕ → Digest} {inlaid : Prop} {enc : Use × Digest → Bytes}
  {m : Mem p π} {l l' : Log p π} {α β : Type}

theorem W.after (c : Code p π α) (b l) : W T z ν inlaid m c b l fun _ _ l' => After T l l' ∅ := by
  refine Late.leaves_serve (I := fun s : Book p.N π × Log p π => After T l s.2 ∅) (fun x s hs => ?_) c (.refl l)
  rcases x with x | x
  · exact leaves_bind_all _ fun _ => hs
  · cases x <;> first | exact hs | exact ⟨hs.1.trans (List.suffix_cons _ _), by simp, by simpa using hs.2.2⟩
theorem W.or_clash {c : Code p π α} {b} {P : α → Book p.N π → Log p π → Prop} (h : ¬ Clash l → W T z ν inlaid m c b l fun a b l => Clash l ∨ P a b l) :
    W T z ν inlaid m c b l fun a b l => Clash l ∨ P a b l := by
  by_cases hc : Clash l
  · exact (W.after c b l).mono fun _ _ _ a => .inl (hc.mono a.1.subset)
  · exact h hc
/-- Objections, signed one after the other. -/
theorem W.signs {n : ℕ} (c : Fin n → Prop) [DecidablePred c] {j : Party p} (hj : j ∉ p.C) (u) (X : Fin n → Node p π) (b l) :
    W T z ν inlaid m (each n fun i => if c i then Typed.signOn enc j u (X i) else Pure.pure none) b l fun _ b' l' => After T l l' ∅ ∧
      (b'.shown = b.shown ∧ b'.wraps = b.wraps) ∧
      ∀ a ∈ b'.signed, a ∈ b.signed ∨ ∃ i, c i ∧ a = (j, enc (u, T.hash (X i))) ∧ (X i, T.hash (X i)) ∈ l' := by
  induction n generalizing b l with
  | zero => exact .pure ⟨.refl l, ⟨rfl, rfl⟩, fun _ => .inl⟩
  | succ n ih =>
    have first : W T z ν inlaid m (if c 0 then Typed.signOn enc j u (X 0) else Pure.pure none) b l fun _ b' l' => After T l l' ∅ ∧
        (b'.shown = b.shown ∧ b'.wraps = b.wraps) ∧
        ∀ a ∈ b'.signed, a ∈ b.signed ∨ c 0 ∧ a = (j, enc (u, T.hash (X 0))) ∧ (X 0, T.hash (X 0)) ∈ l' := by
      split
      · refine .signOn enc hj u _ fun σ l' af => ⟨af.mono (by simp), ⟨rfl, rfl⟩, fun a ha => ?_⟩
        exact (List.mem_cons.1 ha).elim (fun e => .inr ⟨‹_›, e, af.2.1 _ rfl⟩) .inl
      · exact .pure ⟨.refl l, ⟨rfl, rfl⟩, fun _ => .inl⟩
    refine first.bind fun _ b₁ l₁ ⟨a₁, e₁, s₁⟩ => (ih (fun i => c i.succ) (fun i => X i.succ) b₁ l₁).bind fun _ b₂ l₂ ⟨a₂, e₂, s₂⟩ =>
      .pure ⟨(a₁.trans a₂).mono (by simp), ⟨e₂.1.trans e₁.1, e₂.2.trans e₁.2⟩, fun a ha => ?_⟩
    rcases s₂ a ha with h | ⟨i, h⟩
    · exact (s₁ a h).imp id fun h => ⟨0, h.1, h.2.1, a₂.1.subset h.2.2⟩
    · exact .inr ⟨i.succ, h⟩
/-- The view stays, or gains an event. -/
def Onward (x y : Proc p π) : Prop := y.seen = x.seen ∨ ∃ V e d, x.seen = some V ∧ y.seen = some ⟨V.D, V.rest ++ [e], d⟩
theorem Onward.told {x y : Proc p π} (h : Onward x y) : Told x → Told y := by
  rintro ⟨W, hW, t⟩
  rcases h with h | ⟨V, e, d, h, h'⟩
  · exact ⟨W, h.trans hW, t⟩
  · cases h.symm.trans hW; exact ⟨_, h', List.mem_append_left _ t⟩
theorem Onward.dealers {x y : Proc p π} (h : Onward x y) : ∀ V ∈ y.seen, ∃ W ∈ x.seen, W.D = V.D := fun U hU => by
  rcases h with h | ⟨V, e, d, h, h'⟩
  · exact ⟨U, h.symm.trans hU, rfl⟩
  · cases h'.symm.trans hU; exact ⟨V, h, rfl⟩
variable [Inhabited π.kem.EK] (S : Sound T z ν inlaid enc m l) (he : Function.Injective enc) (hz : Apart z)
  (mat : Rho → Vec 6 Fq → List Fq) {n : ℕ} {x : Proc p π} (hx : m.state.procs[n]? = some x) {b : Batch p π} (hb : x.batch = some b)
include S hx hb
/-- A process moves on, halts, or makes a statement. It may also sign, encapsulate and store. -/
theorem Post.goes {A} (af : After T l l' A) {s : State p π} {k : Book p.N π} {y : Proc p π}
    (e : s.seeds = m.state.seeds ∧ s.procs = m.state.procs.set n y ∧ m.state.disk <+: s.disk ∧ s.approved = m.state.approved)
    (hold : Holding z m.state.seeds m.book k)
    (signed : ¬ Clash l' → ∀ a ∈ k.signed, a ∈ m.book.signed ∨ a.1 ∉ p.C ∧ ∃ u d, a.2 = enc (u, d) ∧
      Signed T z ν inlaid { m with state := s, book := k } l' a.1 d u)
    (disk : ¬ Clash l' → Grow z m { m with state := s, book := k } → Shelved z s l')
    (fix : y = { x with seen := y.seen, halted := y.halted, said := y.said, approved := y.approved })
    (said : y.said = x.said ∨ ∃ u V a, y.said = T.hash (.statement u b.sid V a) :: x.said ∧ .statement u b.sid V a ∈ A ∧
      (u = 7 → a = 0 → y.halted = true ∨ Clash l'))
    (app : y.approved = x.approved ∨ y.approved = none) (mono : x.halted = true → y.halted = true) (seen : Onward x y) :
    Post T z ν inlaid enc m s k l' := by
  have F := S.procs n x hx
  by_cases hc' : Clash l'
  · exact .inl hc'
  refine Post.touch S af hx ⟨e.1, e.2.1, e.2.2.1, e.2.2.2 ▸ fun _ => id, hold⟩ (signed hc') (disk hc')
    (by rw [fix]; exact .refl x) (fun h => by simp [h] at hb)
    (by rw [fix]; exact F.objected) (by rw [fix]; exact F.keys) (by rw [fix]; exact F.keyed) ?_ mono seen.told
    (fun V hV => let ⟨W, hW, e⟩ := seen.dealers V hV; by rw [fix, ← e]; exact ⟨F.seen W hW, F.dealers W hW⟩) ?_
  · rcases said with h | ⟨u, V, a, h, hA, hh⟩ <;> rw [h]
    · exact ⟨fun _ => id, fun _ _ _ => .inl⟩
    · refine ⟨List.subset_cons_self _ _, fun c hc d hd => (List.mem_cons.1 hd).elim (fun e => .inr ?_) .inl⟩
      cases hb.symm.trans hc; exact ⟨u, V, a, e ▸ af.2.1 _ hA, fun a b => (hh a b).resolve_right hc'⟩
  · rcases app with h | h <;> rw [h]
    · exact fun _ => .inl
    · simp
/-- A process moves on, halts, or makes a statement. -/
theorem Post.moved {A} (af : After T l l' A) {s : State p π} {y : Proc p π}
    (e : s.seeds = m.state.seeds ∧ s.procs = m.state.procs.set n y ∧ s.disk = m.state.disk ∧ s.approved = m.state.approved)
    (fix : y = { x with seen := y.seen, halted := y.halted, said := y.said, approved := y.approved })
    (said : y.said = x.said ∨ ∃ u V a, y.said = T.hash (.statement u b.sid V a) :: x.said ∧ .statement u b.sid V a ∈ A ∧
      (u = 7 → a = 0 → y.halted = true ∨ Clash l'))
    (app : y.approved = x.approved ∨ y.approved = none) (mono : x.halted = true → y.halted = true) (seen : Onward x y) :
    Post T z ν inlaid enc m s m.book l' :=
  Post.goes S hx hb af ⟨e.1, e.2.1, e.2.2.1 ▸ List.prefix_refl _, e.2.2.2⟩ (.refl _ _) (fun _ _ => .inl)
    (fun _ G => S.shelved G af.1.subset e.2.2.1) fix said app mono seen
include he hz in
theorem w_test (hs : x.seen = none) (D h w s a) : W T z ν inlaid m (test enc mat x b D h w s a) m.book l fun y b' l' =>
    Post T z ν inlaid enc m { m.state with procs := m.state.procs.set n y.2 } b' l' := by
  have F := S.procs n x hx
  have hm := List.mem_of_getElem? hx
  have nt {y : Proc p π} : Told x → Told y := fun ⟨_, h, _⟩ => by rw [hs] at h; cases h
  unfold test
  refine .gives (gives_signed enc _ b.sid h s) fun l₁ a₁ => ?_
  split
  · refine .pure ?_
    rw [show m.state.procs.set n x = m.state.procs from by
      obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.1 hx; exact List.set_getElem_self h]
    exact Post.same S a₁
  rename_i h₁
  refine .gives (gives_opened _ _ _ b D h w) fun l₂ a₂ => ?_
  have a₂ := a₁.trans a₂
  dsimp only
  split
  · exact .pure (Post.moved S hx hb a₂ ⟨rfl, rfl, rfl, rfl⟩ rfl (.inl rfl) (.inl rfl) (fun _ => rfl) (.inl rfl))
  rename_i h₂
  obtain ⟨op, own⟩ := not_not.1 h₂
  refine .gives (Gives.each fun i => .elim (w i) (.pure none) fun e _ => gives_unmask x b i e (a i)) fun l₃ a₃ => ?_
  have a₃ := a₂.trans a₃
  generalize hk : (fun i => (w i).elim none fun e => unmaskV T z ν inlaid m x b i e (a i)) = keys
  refine W.or_clash fun hc => ?_
  have sent (i) (hw : (w i).isSome) : i ≠ x.party ∧ (b.M i).isSome ∧ ∃ k, h i = some k ∧ ∀ e, x.duty.who.com.f < e.val → k.sums e = 0 := by
    refine ⟨(by rintro rfl; rw [op.2.2.1] at hw; cases hw), ?_⟩
    have := op.2.2.2 i
    cases hh : h i <;> rw [hh] at this
    · rw [this.2] at hw; cases hw
    · exact ⟨by simpa [listed] using this.2.1, _, rfl, this.2.2.1⟩
  have good (i) (hi : i ∉ p.C) (hw : (w i).isSome) : ∃ y, Dealer m.state b.sid i y ∧ keys i = some (y.out x.party) := by
    obtain ⟨ne, -, k, hh, cut⟩ := sent i hw
    have := not_not.1 h₁ i; rw [hh] at this
    obtain ⟨y, hy, ho⟩ := S.head he a₃ hc hm hb hi cut (.inl (.inl ⟨i, k, hh, rfl⟩)) this
    obtain ⟨yb, -, e, -⟩ := S.parcel a₃ hc hm hb hy (ho.trans hh.symm) ne (.inl (.inr (.inl ⟨i, rfl⟩))) op
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hw
    refine ⟨y, hy, ?_⟩
    rw [← hk]; dsimp only
    rw [hv, Option.elim_some, S.unmask hz (fun q => hc (q.mono a₃.1.subset)) hm hb hy (e.symm.trans hv)]
  have some' (i) (hi : (keys i).isSome) : (w i).isSome := by
    rw [← hk] at hi; cases hw : w i with
    | none => simp [hw] at hi
    | some _ => rfl
  have keysOk : ∀ b' ∈ x.batch, ∀ i ∉ p.C, ∀ k ∈ keys i, ∃ y, Dealer m.state b'.sid i y ∧ y.out x.party = k := fun b' hb' i hi k hk' => by
    cases hb.symm.trans hb'
    obtain ⟨y, hy, e⟩ := good i hi (some' i (by rw [hk']; rfl))
    exact ⟨y, hy, Option.some.inj (e.symm.trans hk')⟩
  have keyed : ∀ b' ∈ x.batch, ∀ i, (keys i).isSome → (b'.M i).isSome ∧ i ≠ x.party := fun b' hb' i hi => by
    cases hb.symm.trans hb'
    exact ⟨(sent i (some' i hi)).2.1, (sent i (some' i hi)).1⟩
  have fin {l' A} (af : After T l l' A) (y : Proc p π) (fix : y = { x with keys, points := y.points, seen := y.seen, halted := y.halted })
      (mono : x.halted = true → y.halted = true) (seen : ∀ V ∈ y.seen, V.D = D ∧ ∀ i ∈ D, i = x.party ∨ (keys i).isSome) :
      Post T z ν inlaid enc m { m.state with procs := m.state.procs.set n y } m.book l' :=
    Post.touch S af hx ⟨rfl, rfl, List.prefix_refl _, fun _ => id, .refl _ _⟩ (fun _ => .inl) (fun G => S.shelved G af.1.subset rfl)
      (by rw [fix]; exact .refl x) (fun h => by simp [h] at hb) (by rw [fix]; exact F.objected) (by rw [fix]; exact keysOk)
      (by rw [fix]; exact keyed) (by rw [fix]; exact ⟨fun _ => id, fun _ _ _ => .inl⟩) mono nt
      (fun V hV => by rw [fix, (seen V hV).1]; exact ⟨(seen V hV).2, op.1, op.2.1⟩) (by rw [fix]; exact fun _ => .inl)
  split
  · refine (W.signs _ F.honest.1 _ _ _ _).bind fun σ b₄ l₄ ⟨a₄, e₄, s₄⟩ => .pure ?_
    have late (i) (hi : keys i = none ∧ (w i).isSome) : i ∈ p.C := by
      by_contra hi'; obtain ⟨y, -, e⟩ := good i hi' hi.2; rw [hi.1] at e; cases e
    refine Post.touch S (a₃.trans a₄) hx ⟨rfl, rfl, List.prefix_refl _, fun _ => id, .of_eq e₄⟩ (fun a ha => (s₄ a ha).imp id ?_)
      (fun G => S.shelved G (a₃.trans a₄).1.subset rfl) (.refl x) (fun h => by simp [h] at hb) (union_subset F.objected fun i hi => ?_)
      F.keys F.keyed ⟨fun _ => id, fun _ _ _ => .inl⟩ id id (fun V h => ⟨F.seen V h, F.dealers V h⟩) fun _ => .inl
    · rintro ⟨i, hi, rfl, hl⟩
      have := (mem_filter.1 hi).2
      exact ⟨F.honest.1, _, _, rfl, _, _, hl, fun j hj =>
        F.task.who.vk_corrupt (F.within b hb i (sent i this.2.1).2.1) (late i ⟨this.1, this.2.1⟩) hj⟩
    · have := (mem_filter.1 hi).2
      exact late i ⟨this.1, this.2.1⟩
  refine .gives (Gives.each (a := fun i => match keys i, w i with
    | some k, some a => spread (x.duty.rows b.M) (rd T z ν inlaid m (.stream k b.sid (x.num i) (x.num x.party))) + embed (x.duty.rows b.M) a.item
    | _, _ => if i = x.party then x.mine else 0) (A := fun _ => ∅) fun i => ?_) fun l₄ a₄ => ?_
  · cases keys i <;> cases w i <;> first | exact .pure _ | exact (Gives.ask _).map _
  split
  · rename_i pass
    split
    · exact .gives (.pure _) fun l₅ a₅ => .last ((Gives.hash _).map _) fun l₆ a₆ => fin (((a₃.trans a₄).trans a₅).trans a₆) _ rfl id fun V h => by
        cases h; exact ⟨rfl, fun i hi => (pass i hi).1.symm⟩
    · exact .gives ((Gives.hash _).map _) fun l₅ a₅ => .last ((Gives.hash _).map _) fun l₆ a₆ =>
        fin (((a₃.trans a₄).trans a₅).trans a₆) _ rfl id fun V h => by cases h; exact ⟨rfl, fun i hi => (pass i hi).1.symm⟩
  · exact .pure (fin (a₃.trans a₄) _ rfl (fun _ => rfl) fun V h => by rw [hs] at h; cases h)
end Gyre.Records.Typed.Lifted
