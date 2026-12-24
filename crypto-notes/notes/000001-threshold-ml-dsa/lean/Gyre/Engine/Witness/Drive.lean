import Gyre.Engine.Witness.Each
import Gyre.Engine.Witness.Complete
import Gyre.Engine.Proof.Deal
/-! # The steps of a batch for a set of honest members -/
noncomputable section
namespace Gyre.Engine.Witness
open Common Gyre.Circuit Classical Finset Polynomial
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p}

/-- A batch whose dealers are honest, or deal points on polynomials that more than `f` honest members accept. -/
structure Bat (p : Setup) where
  (task : Task p) (M : Members p) (D : Finset (Party p)) (h : Party p → Option (Header p)) (own : Party p → Option (Header p))
  plain : ∀ i ∈ D, ∃ k ∈ h i, k.points = none ∨ ∃ v ∈ k.points, p.N ≤ 128 ∧ p.f < #(passing M k v) ∧
    ∀ t, ∃ P : Fq[X], P.natDegree ≤ p.f ∧ ∀ j, P.eval (point j) = v j t
variable (b : Bat p)
abbrev Bat.sid : Sid p := (b.task, b.M)
/-- The process of member `j` after the events `U`. -/
def Bat.proc (U : View p) (j : Party p) : Proc p := ⟨j, b.task, some b.M, .dealt b.D b.h :: U, false, b.own j⟩
/-- The members of `J` hold true shares of the task's key. -/
def Keyed (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (ω : Coins p) (task : Task p) (J : Finset (Party p)) (s : State p) : Prop :=
  ∀ name w B, task = .sign name w B → (∀ i, (keyPoly Γ H E ω name i).natDegree ≤ p.f) ∧
    ∀ j ∈ J, s.stored j name = some fun i => (keyPoly Γ H E ω name i).eval (point j)
theorem Keyed.mono {task J s s'} (h : Keyed Γ H E ω task J s) (m : Mono Γ H E ω s s') : Keyed Γ H E ω task J s' :=
  fun name w B e => ⟨(h name w B e).1, fun j hj => m.stored ((h name w B e).2 j hj)⟩
/-- The members of `J` with the listed corrupt parties. -/
def Bat.side (J : Finset (Party p)) : Finset (Party p) := {j | (b.M j).isSome ∧ (j ∈ p.C ∨ j ∈ J)}
theorem tape_row (i : Party p) (hi : i ∈ b.D) (ω : Coins p) (t) (j : Party p) : (rowPoly ω b.M b.h i t).natDegree ≤ p.f ∧
    (rowPoly ω b.M b.h i t).eval (point j) = pointsOf ω b.M b.h i j t := by
  obtain ⟨k, hk, hv⟩ := b.plain i hi
  have hk : b.h i = some k := hk
  obtain hv | ⟨v, hv, hN, hc, hP⟩ := hv
  · simp only [rowPoly, pointsOf, hk, hv, Option.bind_some]
    exact ⟨Poly.natDegree_poly _, Poly.eval_poly _ _⟩
  · have hv : k.points = some v := hv
    simp only [rowPoly, pointsOf, hk, hv, Option.bind_some]
    obtain ⟨P, d, e⟩ := hP t
    obtain ⟨d', e'⟩ := interpolate_meets hN (passing b.M k v) (v · t) ⟨P, d, fun j _ => e j⟩
    refine ⟨d', (congrArg (eval (point j)) ?_).trans (e j)⟩
    refine eq_of_degrees_lt_of_eval_index_eq (passing b.M k v) (point_injective hN).injOn
      (degree_le_natDegree.trans_lt (by exact_mod_cast d'.trans_lt hc)) (degree_le_natDegree.trans_lt (by exact_mod_cast d.trans_lt hc))
      fun j hj => (e' j hj).trans (e j).symm
theorem tape_at (j : Party p) (x : ℕ) : (tapePoly ω b.M b.D b.h x).natDegree ≤ p.f ∧
    (tapePoly ω b.M b.D b.h x).eval (point j) = tape b.D (fun i => pointsOf ω b.M b.h i j) x := by
  have one : ∀ i ∈ b.D, ∀ y, (nth (rowPoly ω b.M b.h i) y).natDegree ≤ p.f ∧
      (nth (rowPoly ω b.M b.h i) y).eval (point j) = nth (pointsOf ω b.M b.h i j) y := by
    intro i hi y
    unfold nth
    split
    · exact tape_row b i hi ω _ j
    · simp
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_C_mul_le _ _).trans (one i hi _).1, ?_⟩
  simp only [tapePoly, tape, eval_finsetSum, eval_mul, eval_C]
  exact sum_congr rfl fun i hi => by rw [(one i hi _).2]
variable (G : Γ.Good) {J : Finset (Party p)} {s : State p} {U : View p}
include G
theorem node_at (k : Keyed Γ H E ω b.task J s) {j} (hj : j ∈ J) (U : View p) :
    node Γ H E ω s b.sid j (.dealt b.D b.h :: U) = ((sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).1.map (eval (point j)),
      (sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).2) ∧ (sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).1.Low p.f := by
  have hK : ∀ i, (b.task.keyPoly Γ H E ω i).natDegree ≤ p.f := by
    obtain ⟨task, _⟩ := b
    cases task
    · simp [Task.keyPoly]
    · exact (k _ _ _ rfl).1
  have hs : s.shareOf j b.task = fun i => (b.task.keyPoly Γ H E ω i).eval (point j) := by
    obtain ⟨task, _⟩ := b
    cases task
    · funext i; simp [Task.keyPoly, State.shareOf]
    · simp only [State.shareOf, (k _ _ _ rfl).2 j hj]; rfl
  refine ⟨?_, (low_programIn G H E _ _ _ _ hK fun x => (tape_at b j x).1).run U⟩
  rw [node_dealt, hs, show (tape b.D fun i => pointsOf ω b.M b.h i j) = fun x => (tapePoly ω b.M b.D b.h x).eval (point j) from
    funext fun x => (tape_at b j x).2.symm, programIn_eval G, Plan.run_map]
  rfl
theorem node_is (k : Keyed Γ H E ω b.task J s) {j} (hj : j ∈ J) {U : View p} {c}
    (hc : (sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).1 = c) :
    node Γ H E ω s ((b.proc U j).task, b.M) (b.proc U j).party (b.proc U j).view =
      (c.map (eval (point j)), (sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).2) := hc ▸ (node_at b G k hj U).1
omit G in
theorem mono_of {s s' : State p} (h1 : s.said ⊆ s'.said) (h2 : s'.disk = s.disk) (h3 : s.first ⊆ s'.first)
    (h4 : s'.disclosed = s.disclosed) : Mono Γ H E ω s s' := ⟨fun _ h => .inl (h2 ▸ h), h1, h2 ▸ List.prefix_refl _, h3, h4⟩
omit G in
theorem mark_first (s : State p) (sid V n) : s.first ⊆ (s.mark sid V n).first ∧ ∃ k, (sid, V, k) ∈ (s.mark sid V n).first := by
  unfold State.mark
  split
  · exact ⟨fun _ h => h, ‹_›⟩
  · exact ⟨List.subset_cons_self .., n, List.mem_cons_self ..⟩
/-- The result of a step: all members of `J` have moved, and `Q` holds. -/
def Moved (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (ω : Coins p) (b : Bat p) (J : Finset (Party p)) (s : State p) (U : View p)
    (Q : State p → Prop) : Prop :=
  ∃ s', Later Γ H E ω s s' ∧ Mono Γ H E ω s s' ∧ Frame b.M J s s' ∧ At b.M s' J (b.proc U) ∧ Q s'
variable (k : Keyed Γ H E ω b.task J s) (a : At b.M s J (b.proc U))
include k a
omit G in
/-- A step that only appends an event. -/
theorem all_next (e : Event p) (h : ∀ s', Mono Γ H E ω s s' → Keyed Γ H E ω b.task J s' → ∀ j ∈ J, ∀ n,
      Acts s' n (b.proc U j) b.M → Next Γ H E ω s' (s'.next n (b.proc U j) e)) :
    Moved Γ H E ω b J s (U ++ [e]) fun _ => True := by
  obtain ⟨s', l, m, f, t, -⟩ := each_member (Q := fun _ _ => True) (b := b.proc (U ++ [e])) (fun _ => rfl) (fun _ _ _ _ _ => trivial)
    (fun s' j hj n m _ _ hn => ⟨_, .single (h s' m (k.mono m) j hj n ⟨hn, rfl⟩),
      mono_of (fun _ h => h) rfl (fun _ h => h) rfl, trivial, rfl⟩) a
  exact ⟨s', l, m, f, t, trivial⟩
theorem all_echo {c} (hc : (sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).1 = .echo c) (hT : p.T ≤ #(b.side J)) :
    Moved Γ H E ω b J s (U ++ [.echoed]) fun _ => True := by
  obtain ⟨s₁, l, m, f, t, q⟩ := each_member (Q := fun j s => (j, b.sid, Statement.vouch (.dealt b.D b.h :: U)) ∈ s.said) (b := b.proc U)
    (fun _ => rfl) (fun _ _ _ m h => m.said h) (fun s' j hj n m _ _ hn =>
      ⟨_, .single (next_vouch ⟨hn, rfl⟩ rfl (node_is b G (k.mono m) hj hc)),
        mono_of (List.subset_cons_self ..) rfl (fun _ h => h) rfl, List.mem_cons_self .., set_same hn⟩) a
  obtain ⟨s₂, l', m', f', t', -⟩ := all_next b (k.mono m) t .echoed fun s' m' k' j hj n A => next_pass A rfl
    (node_is b G k' hj hc) (m'.said (q j hj))
    (hT.trans (card_le_card fun i hi => by
      obtain ⟨h1, h2⟩ := (mem_filter.1 hi).2
      exact mem_filter.2 ⟨mem_univ _, h1, h2.imp_right fun x => m'.said (q i x)⟩))
  exact ⟨s₂, l.trans l', m.trans m', ⟨f'.1.trans f.1, fun n hn => (f'.2 n hn).trans (f.2 n hn)⟩, t', trivial⟩
theorem all_tell {v c} (hc : sharing Γ H E ω b.sid (.dealt b.D b.h :: U) = (.tell v c, true)) :
    Moved Γ H E ω b J s (U ++ [.told]) fun s' => ∀ j ∈ J,
      (j, b.sid, Statement.shares (.dealt b.D b.h :: U) (v.map (eval (point j)))) ∈ s'.said ∧
        ∃ n, (b.sid, Event.dealt b.D b.h :: U, n) ∈ s'.first := by
  obtain ⟨s₁, l, m, f, t, q⟩ := each_member
    (Q := fun j s => (j, b.sid, Statement.shares (.dealt b.D b.h :: U) (v.map (eval (point j)))) ∈ s.said ∧
      ∃ n, (b.sid, Event.dealt b.D b.h :: U, n) ∈ s.first) (b := b.proc (U ++ [.told]))
    (fun _ => rfl) (fun _ _ _ m h => ⟨m.said h.1, h.2.imp fun _ y => m.first y⟩) (fun s' j hj n m _ _ hn =>
      ⟨_, .single (next_tell ⟨hn, rfl⟩ rfl 
        ((node_is b G (k.mono m) hj (congrArg Prod.fst hc)).trans (by rw [hc]; rfl))),
        mono_of (List.subset_cons_self ..) rfl (mark_first _ _ _ _).1 rfl,
        ⟨List.mem_cons_self .., (mark_first _ _ _ _).2⟩, rfl⟩) a
  exact ⟨s₁, l, m, f, t, q⟩
omit G k a in
theorem sharing_snoc (U : View p) (e : Event p) : sharing Γ H E ω b.sid (.dealt b.D b.h :: (U ++ [e])) =
    (((sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).1.after e).1, (sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).2 ||
      ((sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).1.after e).2) := Plan.run_snoc _ U e
omit G k a in
theorem coef_at {x : Fq[X]} (hx : x.natDegree ≤ p.f) (j : Party p) : Poly.at (p := p) (fun i => x.coeff i) j = x.eval (point j) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hx), sum_range]; rfl
theorem all_show {v note c} (hc : (sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).1 = .show v note c)
    (hT : 2 * p.f + 1 ≤ #J) (hs : b.task = .keygen ∨ ∀ rho t s1, c (v.map (eval 0)) ≠ .store rho t s1) :
    Moved Γ H E ω b J s (U ++ [.shown (v.map (eval 0))]) fun s' =>
      ((sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).2 = true → ∃ n, (b.sid, Event.dealt b.D b.h :: U, n) ∈ s'.first) ∧
      ∀ rho t s1, c (v.map (eval 0)) = .store rho t s1 → ∀ j ∈ J,
        ∃ x, (j, (⟨b.M, .dealt b.D b.h :: (U ++ [.shown (v.map (eval 0))]), rho, t⟩ : Name p), x) ∈ s'.disk := by
  obtain ⟨j₀, hj₀⟩ : J.Nonempty := card_pos.1 (by omega)
  have low : ∀ x ∈ v, x.natDegree ≤ p.f := (hc ▸ (node_at b G k hj₀ U).2 : (Plan.show v note c).Low p.f).1
  let P : List (Poly p) := v.map fun x i => x.coeff i
  have hP (j) : P.map (·.at j) = v.map (eval (point j)) := by
    rw [List.map_map]; exact List.map_congr_left fun x hx => coef_at (low x hx) j
  have h0 : P.map (· 0) = v.map (eval 0) := by
    rw [List.map_map]; exact List.map_congr_left fun x _ => coeff_zero_eq_eval_zero x
  obtain ⟨s₁, l, m, f, t, q⟩ := each_member (Q := fun j s =>
      (j, b.sid, Statement.shares (.dealt b.D b.h :: U) (v.map (eval (point j)))) ∈ s.said ∧
      ((sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).2 = true → ∃ n, (b.sid, Event.dealt b.D b.h :: U, n) ∈ s.first)) (b := b.proc U)
    (fun _ => rfl) (fun _ _ _ m h => ⟨m.said h.1, fun x => (h.2 x).imp fun _ y => m.first y⟩) (fun s' j hj n m _ _ hn => by
      refine ⟨_, .single (next_show ⟨hn, rfl⟩ rfl (node_is b G (k.mono m) hj hc)), ?_⟩
      cases (sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).2
      · exact ⟨mono_of (List.subset_cons_self ..) rfl (fun _ h => h) rfl, ⟨List.mem_cons_self .., nofun⟩, set_same hn⟩
      · exact ⟨mono_of (List.subset_cons_self ..) rfl (mark_first _ _ _ _).1 rfl,
          ⟨List.mem_cons_self .., fun _ => (mark_first _ _ _ _).2⟩, set_same hn⟩) a
  obtain ⟨s₂, l', m', f', t', q'⟩ := each_member (Γ := Γ) (H := H) (E := E) (ω := ω) (Q := fun j s => ∀ rho t s1,
      c (v.map (eval 0)) = .store rho t s1 → ∃ x, (j, (⟨b.M, .dealt b.D b.h :: (U ++ [.shown (v.map (eval 0))]), rho, t⟩ : Name p), x) ∈ s.disk)
    (b := b.proc (U ++ [.shown (v.map (eval 0))])) (fun _ => rfl)
    (fun _ _ _ m h rho t s1 e => (h rho t s1 e).imp fun _ y => m.disk.subset y) (fun s' j hj n m' _ _ hn => by
      have val (i) (hi : i ∈ J) : s'.valid b.sid (.shares (.dealt b.D b.h :: U) (P.map (·.at i))) i := by
        obtain ⟨n, e, -⟩ := a i hi
        exact ⟨by simp [e], .inr (hP i ▸ m'.said (q i hi).1)⟩
      have nx := next_take (Γ := Γ) (H := H) (E := E) (ω := ω) (s := s') ⟨hn, rfl⟩ rfl P (node_is b G ((k.mono m).mono m') hj hc)
        ⟨by simp [P], val j hj, hT.trans (card_le_card fun i hi => mem_filter.2 ⟨mem_univ _, val i hi⟩)⟩
      rw [h0] at nx
      refine ⟨_, .single nx, ?_⟩
      cases e : c (v.map (eval 0))
      case store rho t s1 =>
        refine ⟨⟨fun x hx => ?_, fun _ h => h, List.prefix_append .., fun _ h => h, rfl⟩, ?_, rfl⟩
        · refine (List.mem_append.1 hx).imp_right fun hx => ?_
          obtain rfl := List.mem_singleton.1 hx
          have hk : b.task = .keygen := hs.resolve_right fun x => x _ _ _ e
          have e' : (sharing Γ H E ω b.sid (.dealt b.D b.h :: (U ++ [.shown (v.map (eval 0))]))).1 = .store rho t s1 := by
            rw [sharing_snoc, hc, Plan.after_eq]; simp only [Plan.pre, e]; rfl
          simp only [sharing, Bat.sid, hk, Task.keyPoly] at e'
          simp only [keyPoly, Bat.proc, List.cons_append, e']
          rfl
        · rintro _ _ _ ⟨⟩
          exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _)⟩
      all_goals exact ⟨mono_of (fun _ h => h) rfl (fun _ h => h) rfl, nofun, rfl⟩) t
  exact ⟨s₂, l.trans l', m.trans m', ⟨f'.1.trans f.1, fun n hn => (f'.2 n hn).trans (f.2 n hn)⟩, t',
    fun x => ((q j₀ hj₀).2 x).imp fun _ y => m'.first y, fun rho t s1 e j hj => q' j hj rho t s1 e⟩
omit G k a
section
/-- The event fits the node and is true. -/
def Fit (key : Prop) (c : Plan Fq) (l : Bool) : Event p → Prop
  | .sums o => ∃ k, c = .sum o k
  | .coin _ => ∃ k, c = .coin k
  | .echoed => ∃ k, c = .echo k
  | .shown o => ∃ n k, c = .show o n k ∧ (key ∨ ∀ rho t s1, k o ≠ .store rho t s1)
  | .told => l = true ∧ ∃ v k, c = .tell v k
  | .message _ => ∃ k, c = .ask k
  | .dealt .. => False
def Path (key : Prop) : Plan Fq → Bool → View p → Prop
  | _, _, [] => True
  | c, l, e :: V => Fit key c l e ∧ Path key (c.after e).1 (l || (c.after e).2) V
theorem Path.append {key c l} {V W : View p} (h : Path key c l V) (h' : Path key (c.run V).1 (l || (c.run V).2) W) :
    Path key c l (V ++ W) := by
  induction V generalizing c l with
  | nil => simpa [Plan.run_nil] using h'
  | cons e V ih => exact ⟨h.1, ih h.2 (by simpa [Plan.run_cons, Bool.or_assoc] using h')⟩
end
include G in
/-- Enough honest members follow any path that is true for their sharings. -/
theorem drive (hT : p.T ≤ #(b.side J)) (hf : 2 * p.f + 1 ≤ #J) (V : View p) {s U} (k : Keyed Γ H E ω b.task J s)
    (a : At b.M s J (b.proc U)) (h : Path (b.task = .keygen) ((sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).1.map (eval 0))
      (sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).2 V) : Moved Γ H E ω b J s (U ++ V) fun _ => True := by
  induction V generalizing s U with
  | nil => exact ⟨s, .refl, .refl _, ⟨rfl, fun _ _ => rfl⟩, by simpa using a, trivial⟩
  | cons e V ih =>
    have one : Moved Γ H E ω b J s (U ++ [e]) fun _ => True := by
      have h1 := h.1
      generalize hc : (sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).1 = c at h1
      cases e <;> simp only [Fit] at h1
      case sums o =>
        obtain ⟨x, h1⟩ := h1
        cases c <;> cases h1
        exact all_next b k a _ fun s' _ k' j hj n A => next_sums A rfl _ (node_is b G k' hj hc) (by simp)
      case coin r =>
        obtain ⟨x, h1⟩ := h1
        cases c <;> cases h1
        exact all_next b k a _ fun s' _ k' j hj n A => next_coin A rfl _ (node_is b G k' hj hc)
      case echoed =>
        obtain ⟨x, h1⟩ := h1
        cases c <;> cases h1
        exact all_echo b G k a hc hT
      case shown o =>
        obtain ⟨n, x, h1, h2⟩ := h1
        cases c <;> cases h1
        obtain ⟨s', l, m, f, t, -⟩ := all_show b G k a hc hf (h2.imp_right fun h2 rho t s1 e => h2 rho t _ (congrArg (Plan.map (eval 0)) e))
        exact ⟨s', l, m, f, t, trivial⟩
      case told =>
        obtain ⟨l, v, x, h1⟩ := h1
        cases c <;> cases h1
        obtain ⟨s', l, m, f, t, -⟩ := all_tell b G k a (Prod.ext hc l)
        exact ⟨s', l, m, f, t, trivial⟩
      case message m =>
        obtain ⟨x, h1⟩ := h1
        cases c <;> cases h1
        exact all_next b k a _ fun s' _ k' j hj n A => next_message A rfl _ (node_is b G k' hj hc)
    obtain ⟨s₁, l, m, f, t, -⟩ := one
    obtain ⟨s₂, l', m', f', t', -⟩ := ih (k.mono m) t (by simpa only [sharing_snoc, Plan.after_map] using h.2)
    exact ⟨s₂, l.trans l', m.trans m', ⟨f'.1.trans f.1, fun n hn => (f'.2 n hn).trans (f.2 n hn)⟩, by simpa using t', trivial⟩
/-- A program that leads to its lock has a true path there, with every challenge 1. -/
theorem Leads.path {key} {c : Plan Fq} {P} (h : Leads c P) (hc : ∀ k, c ≠ .lock k) :
    ∃ V : View p, Path key c false V ∧ (c.run V).2 = true ∧ P (c.run V).1 := by
  have go {c k : Plan Fq} {e : Event p} (f : Fit key c false e) (hk : c.pre e = k) (h : Leads k P)
      (ih : (∀ x, k ≠ .lock x) → ∃ V : View p, Path key k false V ∧ (k.run V).2 = true ∧ P (k.run V).1) :
      ∃ V : View p, Path key c false V ∧ (c.run V).2 = true ∧ P (c.run V).1 := by
    by_cases hl : ∃ x, k = .lock x
    · obtain ⟨x, rfl⟩ := hl
      refine ⟨[e], ⟨f, trivial⟩, ?_⟩
      simpa [Plan.run_cons, Plan.run_nil, Plan.after_eq, hk, Plan.settle] using (show P x from h)
    · obtain ⟨V, h1, h2⟩ := ih fun x e => hl ⟨x, e⟩
      have e' : c.after e = (k, false) := by rw [Plan.after_eq, hk]; cases k <;> first | rfl | exact (hl ⟨_, rfl⟩).elim
      exact ⟨e :: V, ⟨f, by simpa [e'] using h1⟩, by simpa [Plan.run_cons, e'] using h2⟩
  have one : Ext.of (1 : Fq) ≠ 0 := fun x => by simpa [Ext.of] using congrFun x 0
  induction c with
  | sum v k ih => exact go (e := .sums v) ⟨_, rfl⟩ rfl h (ih v h)
  | coin k ih => exact go (e := .coin (.of 1)) ⟨_, rfl⟩ rfl (h _ one) (ih _ (h _ one))
  | echo k ih => exact go (e := .echoed) ⟨_, rfl⟩ rfl h (ih h)
  | «show» v n k ih =>
    refine go (e := .shown v) ⟨_, _, rfl, .inr fun rho t s1 e => ?_⟩ rfl h (ih v h)
    have : Leads (k v) P := h
    rw [e] at this; exact this
  | lock k => exact (hc k rfl).elim
  | _ => exact h.elim
end Gyre.Engine.Witness
