import SeedEngine.Statement.Secrecy
import SeedEngine.Proof.Game.SwapJudge
import SeedEngine.Proof.Game.SwapAdv
import SeedEngine.Proof.Game.SumsSameTied
/-! Runs on values that differ in matched pieces, in lasting values and in private values. -/
noncomputable section
namespace SeedEngine.Proof.Game.Hide
open Common Finset Function Classical Setting Swap
variable {G : Setting} [G.Chosen] {X : G.Profile} {P : G.Program} {N : G.Matching} {h h' : G.Hand} {pv : Prop}

/-- The private values agree, or differ at parties outside `C⁺` of a sealed program that is blind to them. -/
def Unlike (pv : Prop) (P : G.Program) (x x' : G.H → G.Priv) : Prop :=
  ∀ j, x j = x' j ∨ pv ∧ P.Sealed ∧ j ∉ G.plus.1 ∧ P.Blind j (x j) (x' j)

theorem Unlike.eq {x x' : G.H → G.Priv} (h : Unlike pv P x x') (ns : ¬ P.Sealed) : x = x' :=
  funext fun j => (h j).resolve_right fun k => ns k.2.1

theorem Unlike.plus {x x' : G.H → G.Priv} (h : Unlike pv P x x') {j} (m : j ∈ G.plus.1) : x j = x' j :=
  (h j).resolve_right fun k => k.2.2.1 m

theorem blind_symm {j a a'} (h : P.Blind j a a') : P.Blind j a' a :=
  ⟨h.2.1, h.1, fun t x p => ⟨fun v k => ((h.2.2 t x p).1 v k).symm, fun e y => ((h.2.2 t x p).2 e y).symm⟩⟩

/-- In a program that is not sealed, only loose places read lasting wires. -/
theorem run_las (hP : P.Shape X) (ns : ¬ P.Sealed) (h : G.Hand) (las : G.Lass) (x : G.H → G.Priv) (named : G.Replies) (r : ℕ) :
    P.run { h with las := las } x named r = P.run h x named r :=
  (TiedHand.las hP ns none h las).run (fun p j a e hr _ => truth_las hP ns h x e (fun ⟨_, _, _, k⟩ => by simp [hr] at k) las) named r

theorem unsealed {p : G.Place} (hp : P.Opens p .bare) : ¬ P.Sealed := fun z => by
  obtain ⟨S, φ, e⟩ := hp
  have := z p
  rw [e] at this
  exact this

theorem bare_eq (hP : P.Good N X) (hh : P.Values h) (al : N.Alike h h') (x : G.H → G.Priv) (named : G.Replies) (r : ℕ)
    {p : G.Place} (hp : P.round p ≤ r + 1) (b : P.Opens p .bare) :
    P.truth h x (P.run h x named r) p = P.truth h' x (P.run h' x named r) p := by
  have := (open_runs hP (unsealed b) (h' := { h' with las := h.las }) hh al rfl x named r hp).1 b
  have nl : ¬ P.Loose p := fun ⟨_, _, _, k⟩ => by obtain ⟨S, φ, e⟩ := b; simp [e] at k
  rwa [run_las hP.shape (unsealed b) h' h.las, truth_las hP.shape (unsealed b) h' x _ nl h.las] at this

theorem summed_eq (hP : P.Good N X) (hh : P.Values h) (al : N.Alike h h') {x x' : G.H → G.Priv} (hx : ¬ P.Sealed → x = x')
    (named : G.Replies) (r : ℕ) {p : G.Place} (hp : P.round p ≤ r + 1) :
    P.summed h (P.run h x named r) p = P.summed h' (P.run h' x' named r) p := by
  by_cases ns : P.Sealed
  · cases e : P.role p with
    | sum S term ws cut b =>
      cases b with
      | true => exact (hP.unread.1 h h' hh al).2.1 _ _ p S term ws cut e
      | false => have := ns p; rw [e] at this; exact this.elim
    | _ => simp only [Program.summed, e]
  · obtain rfl := hx ns
    have := (open_runs hP ns (h' := { h' with las := h.las }) hh al rfl x named r hp).2
    rwa [run_las hP.shape ns h' h.las, (TiedHand.las hP.shape ns none h' h.las).summed] at this

/-- Some hidden stream gives the same true replies at all matched places under the other lasting and private values. -/
theorem twin (hP : P.Good N X) (hh : P.Values h) (hh' : P.Values h') (al : N.Alike h h') {x x' : G.H → G.Priv}
    (hx : ¬ P.Sealed → x = x') (named : G.Replies) (r : ℕ) :
    ∃ a, N.rest (pick a h'.t) = N.rest h'.t ∧ P.run h x named r = P.run (handWith h' a) x' named r ∧
      ∀ p, P.Matched p → P.truth h x (P.run h x named r) p = P.truth (handWith h' a) x' (P.run (handWith h' a) x' named r) p := by
  obtain ⟨a, ha, e⟩ := (run_oneOne hP hh' x' named r).surj (P.truth h x (P.run h x named r))
  have al' : N.Alike h (handWith h' a) := ⟨al.1.trans (known_pick a h'.t).symm, al.2.1.trans ha.symm, al.2.2.1, al.2.2.2⟩
  refine ⟨a, ha, ?_, fun p hp => (e p hp).symm⟩
  have key : ∀ m ≤ r, P.run h x named m = P.run (handWith h' a) x' named m := fun m hm => by
    induction m with
    | zero => rfl
    | succ m ih =>
      have ih := ih (by omega)
      funext p
      simp only [Program.run]
      split_ifs with k b
      · rcases formed_cases b with c | c | c
        · rw [← Swap.truth_before (run_before (show m ≤ r by omega) (fun _ _ => rfl) k.le h x),
            ← Swap.truth_before (run_before (show m ≤ r by omega) (fun _ _ => rfl) k.le (handWith h' a) x')]
          exact (e p c).symm
        · exact (hP.unread.1 h _ hh al').1 x x' _ _ p c
        · obtain rfl := hx (unsealed c)
          exact bare_eq hP hh al' x named m k.le c
      · rfl
      · exact congrFun ih p
  exact key r le_rfl

theorem run_checked (hP : P.Shape X) {p : G.Place} (hp : P.Checked p) {r : ℕ} (hr : P.depth ≤ r) (h : G.Hand) (x : G.H → G.Priv)
    (named : G.Replies) : P.run h x named r p = P.truth h x (P.run h x named r) p := by
  have f := (hP.places p).1
  have nl : ¬ P.Loose p := fun ⟨_, _, _, l⟩ => by rcases hp with ⟨A, φ, e⟩ | ⟨how, A, φ, e⟩ <;> simp [e] at l
  refine run_formed ?_ ?_ ((hP.round_depth nl).trans hr) h x named <;>
    rcases hp with ⟨A, φ, e⟩ | ⟨how, A, φ, e⟩ <;> simp only [Program.Formed, Program.Fitted, e] at f ⊢ <;> exact f.1

/-- What two whole runs share if they agree at loose and covered places. Claims and gaps agree if honest inputs stand. -/
theorem ends_eq (within : G.corrupt ⊆ G.plus.1) (hP : P.Good N X) (hh : P.Values h) (hh' : P.Values h') (al : N.Alike h h')
    {x x' : G.H → G.Priv} (un : Unlike pv P x x') {named : G.Replies} {r : ℕ} (hr : P.depth ≤ r)
    (e : ∀ p, P.Veiled p → P.truth h x (P.run h x named r) p = P.truth h' x' (P.run h' x' named r) p) :
    P.pub (P.run h x named r) = P.pub (P.run h' x' named r) ∧
    (Nonempty G.Entry → (∀ j ∈ P.targets, j ∉ G.corrupt → P.allowed j (x j) ∧ P.Stands h x (P.run h x named r) j) →
      (∀ c, P.Holds h (P.run h x named r) c → P.Holds h' (P.run h' x' named r) c) ∧
      (P.Linked → P.gap h (P.run h x named r) = P.gap h' (P.run h' x' named r))) := by
  obtain ⟨a, ha, run, tr⟩ := twin hP hh hh' al un.eq named r
  have al₁ : N.Alike h (handWith h' a) := ⟨al.1.trans (known_pick a h'.t).symm, al.2.1.trans ha.symm, al.2.2.1, al.2.2.2⟩
  have al₂ : N.Alike (handWith h' a) h' := ⟨known_pick a h'.t, ha, rfl, rfl⟩
  obtain ⟨a1, a2, a3, -⟩ := runs_agree hP (values_with hh' a) al₂ rfl hr fun p hp => (tr p (matched_of_ask hp)).symm.trans (e p hp)
  refine ⟨by rw [← a1, run], fun ⟨y⟩ hx => ?_⟩
  have hx' : ∀ j ∈ P.targets, j ∉ G.corrupt → P.allowed j (x' j) ∧ P.Stands (handWith h' a) x' (P.run h x named r) j :=
    fun j hj hc => ⟨(un j).elim (· ▸ (hx j hj hc).1) (·.2.2.2.2.1), fun p v k => ((hx j hj hc).2 p v k).trans (by
      by_cases m : j ∈ G.plus.1
      · exact (truth_plus al₁.1 al₁.2.2.2 k m x _).trans
          (truth_priv (fun i w k' => by cases k.symm.trans k'; exact un.plus m) _)
      · rw [tr p (by simpa only [Program.Matched, k] using m), ← run])⟩
  refine ⟨fun c hc => (a2 c).1 (run ▸ ?_), fun l => ?_⟩
  · cases k : P.claim c with
    | none => intro j φ k'; simp [k] at k'
    | some u =>
      obtain ⟨j, φ⟩ := u
      by_cases m : j ∈ G.plus.1
      · have kn : Knows P j ⟨h, Classical.arbitrary _⟩ ⟨handWith h' a, Classical.arbitrary _⟩ :=
          ⟨⟨fun U hU => ⟨eq_of_known al₁.1 fun c => hU (c ▸ m), rfl⟩, fun s c _ => congrFun (congrFun al₁.2.2.2 s) c⟩,
            fun s c _ => congrFun (congrFun al₁.2.2.1 s) c⟩
        exact (kn.holds hP.shape k _).1 hc
      · have t := hx' j (hP.shape.preparers.1 (hP.shape.claims c j φ k).1) fun c => m (within c)
        exact hP.meets _ x' _ c j φ (values_with hh' a) k t.1 t.2
  · have ch (p : G.Place) (hp : P.Checked p) : P.run h x named r p = P.truth (handWith h' a) x' (P.run h x named r) p := by
      rw [run]; exact run_checked hP.shape hp hr ..
    rw [← a3, ← run, hP.gaps l h x (fun _ _ => y) _ hh hx fun _ p hp => run_checked hP.shape hp hr ..,
      hP.gaps l (handWith h' a) x' (fun _ _ => y) _ (values_with hh' a) hx' fun _ => ch, al₁.1, al₁.2.2.2]
    congr 1
    funext p
    unfold Program.showsOn
    split
    · next S φ k => rw [← ch p (.inl ⟨S, φ, k⟩), ← run_checked hP.shape (.inl ⟨S, φ, k⟩) hr]
    · next S φ how k => rw [← ch p (.inr ⟨how, S, φ, k⟩), ← run_checked hP.shape (.inr ⟨how, S, φ, k⟩) hr]
    · rename_i k
      have s := summed_eq hP hh al₁ un.eq named r (p := p)
        (((hP.shape.round_depth fun ⟨_, _, _, l⟩ => by simp [k] at l).trans hr).trans (Nat.le_succ r))
      have b (j e) : P.privately j (P.own j (handWith h' a) (x j)) e y p = P.privately j (P.own j (handWith h' a) (x' j)) e y p :=
        (un j).elim (fun k => by rw [k]) fun k => (k.2.2.2.2.2 _ _ p).2 e y
      rw [← run] at s
      simp only [s, (hP.unread.1 h _ hh al₁).2.2.1, b]
    · rfl

/-- Whole runs that agree at loose and covered places agree in late reads and in outputs with an address. The runs differ in
private values if `pv` holds, and else in lasting values. -/
def Ends (pv : Prop) (P : G.Program) (N : G.Matching) : Prop := ∀ h h' x x' named r, P.Values h → P.Values h' → N.Alike h h' →
  (pv → h.las = h'.las) → Unlike pv P x x' → P.depth ≤ r →
  (∀ p, P.Veiled p → P.truth h x (P.run h x named r) p = P.truth h' x' (P.run h' x' named r) p) →
    (∀ j, P.late j (Program.held j h.t) = P.late j (Program.held j h'.t)) ∧ ∀ s o u, P.out s o = some u → u.tag.isSome →
      P.wire u.wire none h (P.run h x named r) = P.wire u.wire none h' (P.run h' x' named r)

theorem ends_of_shields (k : P.Shields N) : Ends False P N := fun h h' x x' named r hh hh' al _ un hr e => by
  obtain rfl : x = x' := funext fun j => (un j).resolve_right fun k => k.1
  exact k h h' x named r hh hh' al hr e

theorem ends_of_guards (hP : P.Good N X) (k : P.Guards N) : Ends True P N := fun h h' x x' named r hh _ al las un hr e => by
  by_cases ns : P.Sealed
  · exact k ns h h' x x' named r hh al (las trivial) (fun j => (un j).imp_right fun b => b.2.2) hr e
  · obtain rfl := un.eq ns
    obtain ⟨-, -, -, a, b⟩ := runs_agree hP hh al (las trivial) hr e
    exact ⟨a, fun s o u c _ => b s o u c⟩

end SeedEngine.Proof.Game.Hide
