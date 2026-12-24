import GyreHelped.Engine.Proof.Basic
import GyreHelped.Engine.Proof.PlanMap
/-! # After an echo's node comes the echo

In every reached state, the input that follows a place of a helper's view at which its plan stands at an echo is the passed
echo, and a process holds the counts of each dealing in its view. -/
noncomputable section
namespace GyreHelped.Engine.Luck
open Classical Finset Function Common Polynomial

variable {p : Setup} {L : Layer.LockField} {κ : ℕ} {Q : Type} {R : Q → Type}

/-- In the view `W`, an echo's node is followed by the passed echo. -/
def EchoNext {α : Type} (at' : List (Input κ) → Plan κ Fq α) (W : List (Input κ)) : Prop :=
  ∀ V e k, V ++ [e] <+: W → at' V = .echo k → e = .echoed
/-- A process's view stays, or gains one input: the passed echo if the node `c` is an echo, and a dealing only at a dealing's node,
whose counts it records. -/
def OneMore {α : Type} (c : Plan κ Fq α) (x x' : Proc p κ) : Prop :=
  x'.view = x.view ∨ x'.nonces = x.nonces ∧ ∃ e, x'.view = x.view ++ [e] ∧ (∀ k, c = .echo k → e = .echoed) ∧
    (e = .dealt → ∃ r n k, c = .deal r n k ∧ x'.counts = x.counts ++ [⟨r, n⟩])

theorem stepped_oneMore {α : Type} {mk : Marks p κ} {j : Fin p.M} {c : Plan κ Fq α} {x x' : Proc p κ} {said said' : Log p}
    (h : Stepped mk j c x said x' said') : OneMore c x x' := by
  cases h <;> first
    | exact Or.inl rfl
    | (subst_vars; exact Or.inr ⟨rfl, _, rfl, fun _ h => (by first | rfl | cases h),
        fun h => (by first | exact ⟨_, _, _, rfl, rfl⟩ | cases h)⟩)

variable (E : Rho → Mat) (sl : Key.Slots L) (ω : Table p L)
/-- How the views of the processes change in one move. -/
structure Views (s s' : State p L) : Prop where
  batch : ∀ (n : ℕ) x', s'.batches[n]? = some x' → x'.view = [] ∨
    ∃ x, s.batches[n]? = some x ∧ OneMore (x.signAt E ω x.view) x x' := by
      exact fun _ x' h => Or.inr ⟨x', h, Or.inl rfl⟩
  key : ∀ (n : ℕ) x', s'.keys[n]? = some x' → x'.view = [] ∨
    ∃ x, s.keys[n]? = some x ∧ OneMore (x.keyAt E sl ω x.view) x x' := by
      exact fun _ x' h => Or.inr ⟨x', h, Or.inl rfl⟩

theorem set_oneMore {α : Type} {l : List (Proc p κ)} {n : ℕ} {x x₁ : Proc p κ} (hx : l[n]? = some x)
    {c : Proc p κ → Plan κ Fq α} (h : OneMore (c x) x x₁) (m : ℕ) (x' : Proc p κ) (hx' : (l.set n x₁)[m]? = some x') :
    ∃ y, l[m]? = some y ∧ OneMore (c y) y x' := by
  by_cases e : n = m
  · subst e
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1] at hx'
    obtain rfl := Option.some.inj hx'
    exact ⟨x, hx, h⟩
  · rw [List.getElem?_set_ne e] at hx'
    exact ⟨x', hx', Or.inl rfl⟩
theorem set_oneMore' {l : List (Proc p p.κ)} {n : ℕ} {x x₁ : Proc p p.κ} (hx : l[n]? = some x)
    (h : OneMore (x.signAt E ω x.view) x x₁) (m : ℕ) (x' : Proc p p.κ) (hx' : (l.set n x₁)[m]? = some x') :
    ∃ y, l[m]? = some y ∧ OneMore (y.signAt E ω y.view) y x' := by
  by_cases e : n = m
  · subst e
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1] at hx'
    obtain rfl := Option.some.inj hx'
    exact ⟨x, hx, h⟩
  · rw [List.getElem?_set_ne e] at hx'
    exact ⟨x', hx', Or.inl rfl⟩

theorem keyStep_views {s : State p L} {n : ℕ} {x : Proc p 1} (hx : s.keys[n]? = some x) (mv : Move p L) (mk : Marks p 1)
    (j : Fin p.M) (cv : ℕ → ℕ → Fq) (sent : ℕ → (Role p → ℕ → Fq) → Deal.Count → List (List Fq))
    (f : List (List Fq) × Proc p 1 × Log p → List (List Fq)) (s₀ : State p L) (hb : s₀.batches = s.batches)
    (hk : s₀.keys = s.keys) :
    Leaves (fun y => Views E sl ω s y.2) ((fun y => (f y, { s₀ with keys := s₀.keys.set n y.2.1, said := y.2.2 })) <$>
      stepPlan (Q := Q) (R := R) mk j cv sent (x.keyAt E sl ω x.view) mv x s₀.said) :=
  leaves_map _ (leaves_mono (stepPlan_stepped _ _ _ _ _ _ _ _) fun y hy =>
    { batch := fun m x' hx' => Or.inr ⟨x', hb ▸ hx', Or.inl rfl⟩
      key := fun m x' hx' => Or.inr (set_oneMore (c := fun z => z.keyAt E sl ω z.view) hx (stepped_oneMore hy) m x'
        (hk ▸ hx')) })

theorem procStep_views (s : State p L) (mv : Move p L) (n : PId) :
    Leaves (fun y => Views E sl ω s y.2) (procStep (Q := Q) (R := R) E sl (fun _ _ _ _ v => v) ω mv n s) := by
  unfold procStep
  split
  · split
    · rename_i n x hx
      split
      · exact leaves_map _ (leaves_mono (stepPlan_stepped _ _ _ _ _ _ _ _) fun y hy =>
          { batch := fun m x' hx' => Or.inr (set_oneMore' E ω hx (stepped_oneMore hy) m x' hx') })
      · exact {}
    · exact {}
  · split
    · rename_i n x hx
      split
      · refine keyStep_views E sl ω hx mv _ _ _ _ _ _ ?_ ?_ <;> split <;> (try split_ifs) <;> rfl
      · split
        · split_ifs
          · rename_i named _
            exact { key := fun m x' hx' => Or.inr (set_oneMore (x₁ := { x with dealNamed := [named] })
              (c := fun z => z.keyAt E sl ω z.view) hx (Or.inl rfl) m x' hx') }
          · exact {}
        · exact {}
    · exact {}

theorem answer_views (H : Bytes → Out) (s : State p L) (mv : Move p L) :
    Leaves (fun y => Views E sl ω s y.2) (answer (Q := Q) (R := R) H E sl ω mv s) := by
  cases mv with
  | coin x => exact leaves_map _ (leaves_all _ fun _ => {})
  | oracle x => exact leaves_map _ (leaves_all _ fun _ => {})
  | start j r t =>
    simp only [answerWith]; split
    · split_ifs
      · refine { batch := fun m y hy => ?_ }
        rcases getElem?_snoc hy with h | ⟨-, rfl⟩
        exacts [Or.inr ⟨y, h, Or.inl rfl⟩, Or.inl rfl]
      · exact {}
    · exact {}
  | keygen x r =>
    simp only [answerWith]; split_ifs
    · refine { key := fun m y hy => ?_ }
      rcases getElem?_snoc hy with h | ⟨-, rfl⟩
      exacts [Or.inr ⟨y, h, Or.inl rfl⟩, Or.inl rfl]
    · exact {}
  | join n ns =>
    simp only [answerWith]; split
    · rename_i x hx
      split_ifs
      · exact { batch := fun m x' hx' => Or.inr (set_oneMore' E ω (x₁ := { x with nonces := some ns }) hx (Or.inl rfl) m x'
          hx') }
      · exact {}
    · exact {}
  | deal n nm => exact procStep_views E sl ω s _ _
  | take n nm got => exact procStep_views E sl ω s _ _
  | send n => exact procStep_views E sl ω s _ _
  | shown n o => exact procStep_views E sl ω s _ _
  | echo n => exact procStep_views E sl ω s _ _
  | pass n => exact procStep_views E sl ω s _ _
  | lists n Ls => exact procStep_views E sl ω s _ _
  | sealed n Ls => exact procStep_views E sl ω s _ _
  | toss n => exact procStep_views E sl ω s _ _
  | handoff n rq named =>
    simp only [answerWith]
    split
    · split
      · split
        · split_ifs
          · exact leaves_bind_all _ fun _ => {}
          · exact {}
        · exact {}
      · exact {}
    · exact {}
  | nonce i => simp only [answerWith]; split_ifs <;> exact {}
  | accept i lab named =>
    simp only [answerWith]
    split
    · split_ifs <;> exact {}
    · exact {}
  | receive i r rc => simp only [answerWith]; split_ifs <;> exact {}
  | round1 a j msg =>
    simp only [answerWith]
    split
    · split_ifs
      · exact leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => {}
      · exact {}
    · exact {}
  | round2 a j e =>
    simp only [answerWith]
    split
    · split_ifs
      · exact leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => {}
      · exact {}
    · exact {}
  | round3 a j psi psi' =>
    simp only [answerWith]
    split
    · split_ifs
      · refine leaves_bind_all _ fun _ => ?_
        split_ifs
        · exact leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => leaves_bind_all _ fun _ =>
            leaves_bind_all _ fun _ => {}
        · exact {}
      · exact {}
    · exact {}

variable {E sl ω}
/-- What a process holds at a view with no more takes than it has made stays, so its signing plan there stays too. -/
theorem signAt_grows {x x' : Proc p p.κ} (g : Proc.Grows x x') (hn : x'.nonces = x.nonces) (hc : Counted x)
    {V : List (Input p.κ)} (hV : takesIn V ≤ takesIn x.view) :
    (x'.signAt E ω V).map id (fun _ => ()) = (x.signAt E ω V).map id fun _ => () := by
  obtain ⟨dn, cn, tn, gt, vw, hl, rfl⟩ := g.upd hn
  rw [signAt_stable E ω g hc hV]

theorem OneMore.map {α : Type} {c : Plan κ Fq α} {x x' : Proc p κ} (h : OneMore c x x') :
    OneMore (c.map id fun _ => ()) x x' :=
  h.imp id fun ⟨h1, e, h2, h3, h4⟩ => ⟨h1, e, h2, fun k hk => let ⟨k₀, hk₀, _⟩ := Plan.map_eq_echo hk; h3 k₀ hk₀,
    fun he => let ⟨r, n, k, hc, hx⟩ := h4 he; ⟨r, n, _, by rw [hc]; rfl, hx⟩⟩
theorem echoNext_step {α : Type} {f f' : List (Input κ) → Plan κ Fq α} {x x' : Proc p κ} (h : EchoNext f x.view)
    (hm : OneMore (f x.view) x x') (hf : ∀ V, V <+: x.view → f' V = f V) : EchoNext f' x'.view := by
  intro V e k hV hk
  rcases hm with hm | ⟨-, e', hm, he, -⟩ <;> rw [hm] at hV
  · exact h V e k hV (by rw [← hf V ((List.prefix_append _ _).trans hV), hk])
  · rcases prefix_snoc hV with hV | ⟨rfl, rfl⟩
    · exact h V e k hV (by rw [← hf V ((List.prefix_append _ _).trans hV), hk])
    · exact he k (by rw [← hf _ List.prefix_rfl, hk])

/-- **After an echo's node comes the echo**, in every process of a reached state. -/
theorem reached_echoNext {H : Bytes → Out} {s : State p L} (h : Reached H E sl ω s) :
    (∀ (n : ℕ) x, s.batches[n]? = some x → EchoNext (fun V => (x.signAt E ω V).map id fun _ => ()) x.view) ∧
    ∀ (n : ℕ) x, s.keys[n]? = some x → EchoNext (x.keyAt E sl ω) x.view := by
  induction h with
  | refl => exact ⟨fun n x hx => by simp [State.empty] at hx, fun n x hx => by simp [State.empty] at hx⟩
  | @tail s s' hr hn ih =>
    have e := hn.extends
    have hc := Engine.Reached.core hr
    obtain ⟨mv, r, hp⟩ := hn
    have v := Leaves.of_possible (P := fun y : mv.Reply × State p L => Views E sl ω s y.2)
      (answer_views (Q := Empty) (R := fun _ => Unit) E sl ω H s mv) hp
    refine ⟨fun n x' hx' => ?_, fun n x' hx' => ?_⟩
    · rcases v.batch n x' hx' with h0 | ⟨x, hx, hm⟩
      · intro V e k hV; simp [h0] at hV
      · obtain ⟨y, hy, g⟩ := e.batches n x hx
        obtain rfl : y = x' := Option.some.inj (hy.symm.trans hx')
        by_cases hn : y.nonces = x.nonces
        · refine echoNext_step (ih.1 n x hx) ?_ fun V hV => signAt_grows g hn (hc.batch n x hx).counted (takesIn_mono hV)
          exact hm.map
        · have h0 : x.nonces = none := by
            cases hx0 : x.nonces with
            | none => rfl
            | some ns => exact absurd ((g.nonces ns hx0).trans hx0.symm) hn
          obtain ⟨j, -, -, -, -, h5, -⟩ := (hc.batch n x hx).own
          rcases hm with hm | ⟨hm, -⟩
          · intro V e k hV; simp [hm, (h5 h0).1] at hV
          · exact absurd hm hn
    · rcases v.key n x' hx' with h0 | ⟨x, hx, hm⟩
      · intro V e k hV; simp [h0] at hV
      · obtain ⟨y, hy, g⟩ := e.keys n x hx
        obtain rfl : y = x' := Option.some.inj (hy.symm.trans hx')
        exact echoNext_step (ih.2 n x hx) hm fun V hV =>
          keyAt_stable E sl ω g (hc.key x (List.mem_of_getElem? hx)).counted (takesIn_mono hV)

/-- Each dealing in a process's view was made at a dealing's node, and the process holds its counts. -/
def Dealt {α : Type} (at' : List (Input κ) → Plan κ Fq α) (x : Proc p κ) : Prop :=
  ∀ V, V ++ [.dealt] <+: x.view → ∃ r n k, at' V = .deal r n k ∧ x.counts[dealsIn V]? = some ⟨r, n⟩
theorem dealt_step {α : Type} {f f' : List (Input κ) → Plan κ Fq α} {x x' : Proc p κ} (h : Dealt f x)
    (hm : OneMore (f x.view) x x') (hf : ∀ V, V <+: x.view → f' V = f V) (hc : x.counts <+: x'.counts)
    (hl : ∀ r n k, f x.view = .deal r n k → x.counts.length = dealsIn x.view) : Dealt f' x' := by
  have old (V) (hV : V ++ [.dealt] <+: x.view) : ∃ r n k, f' V = .deal r n k ∧ x'.counts[dealsIn V]? = some ⟨r, n⟩ := by
    obtain ⟨r, n, k, h1, h2⟩ := h V hV
    obtain ⟨u, hu⟩ := hc
    exact ⟨r, n, k, by rw [hf V ((List.prefix_append _ _).trans hV), h1],
      by rw [← hu, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h2).1, h2]⟩
  intro V hV
  rcases hm with hm | ⟨-, e', hm, -, he⟩ <;> rw [hm] at hV
  · exact old V hV
  · rcases prefix_snoc hV with hV | ⟨rfl, rfl⟩
    · exact old V hV
    · obtain ⟨r, n, k, h1, h2⟩ := he rfl
      exact ⟨r, n, k, by rw [hf _ List.prefix_rfl, h1], by rw [h2, ← hl r n k h1]; simp⟩

/-- **A process holds the counts of its dealings**, in a reached state. -/
theorem reached_dealt {H : Bytes → Out} {s : State p L} (h : Reached H E sl ω s) :
    (∀ (n : ℕ) x, s.batches[n]? = some x → Dealt (fun V => (x.signAt E ω V).map id fun _ => ()) x) ∧
    ∀ (n : ℕ) x, s.keys[n]? = some x → Dealt (x.keyAt E sl ω) x := by
  induction h with
  | refl => exact ⟨fun n x hx => by simp [State.empty] at hx, fun n x hx => by simp [State.empty] at hx⟩
  | @tail s s' hr hn ih =>
    have e := hn.extends
    have hc := Engine.Reached.core hr
    obtain ⟨mv, r, hp⟩ := hn
    have v := Leaves.of_possible (P := fun y : mv.Reply × State p L => Views E sl ω s y.2)
      (answer_views (Q := Empty) (R := fun _ => Unit) E sl ω H s mv) hp
    refine ⟨fun n x' hx' => ?_, fun n x' hx' => ?_⟩
    · rcases v.batch n x' hx' with h0 | ⟨x, hx, hm⟩
      · intro V hV; simp [h0] at hV
      · obtain ⟨y, hy, g⟩ := e.batches n x hx
        obtain rfl : y = x' := Option.some.inj (hy.symm.trans hx')
        obtain ⟨j, hj, -, -, -, h5, -⟩ := (hc.batch n x hx).own
        by_cases hn : y.nonces = x.nonces
        · exact dealt_step (ih.1 n x hx) hm.map (fun V hV => signAt_grows g hn (hc.batch n x hx).counted (takesIn_mono hV))
            g.counts fun _ _ _ _ => ((hc.batch n x hx).counted.deals (by rw [hj]; rfl)).2
        · have h0 : x.nonces = none := by
            cases hx0 : x.nonces with
            | none => rfl
            | some ns => exact absurd ((g.nonces ns hx0).trans hx0.symm) hn
          rcases hm with hm | ⟨hm, -⟩
          · intro V hV; simp [hm, (h5 h0).1] at hV
          · exact absurd hm hn
    · rcases v.key n x' hx' with h0 | ⟨x, hx, hm⟩
      · intro V hV; simp [h0] at hV
      · obtain ⟨y, hy, g⟩ := e.keys n x hx
        obtain rfl : y = x' := Option.some.inj (hy.symm.trans hx')
        have hk := hc.key x (List.mem_of_getElem? hx)
        refine dealt_step (ih.2 n x hx) hm (fun V hV => keyAt_stable E sl ω g hk.counted (takesIn_mono hV)) g.counts
          fun r m k hd => (hk.counted.deals ?_).2
        cases hp : x.party with
        | inl j => rfl
        | inr i => simp [Proc.keyAt, Proc.keyPlan, hp, Engine.run_stop] at hd
end GyreHelped.Engine.Luck
