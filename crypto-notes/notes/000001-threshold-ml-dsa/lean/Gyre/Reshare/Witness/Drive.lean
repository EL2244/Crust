import Gyre.Reshare.Witness.Each
import Gyre.Engine.Witness.Drive
import Gyre.Reshare.Proof.Padded
/-! # The steps of a batch for a set of honest members -/
noncomputable section
namespace Gyre.Reshare.Witness
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header)
open Gyre.Engine.Witness (Fit Path Leads)
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p}

/-- A batch with honest dealers alone. -/
structure Bat (p : Setup) where
  (task : Task p) (M : Members p) (D : Finset (Party p)) (h : Party p → Option (Header p)) (own : Party p → Option (Header p))
  plain : ∀ i ∈ D, ∃ k ∈ h i, k.points = none
variable (b : Bat p)
abbrev Bat.sid : Sid p := (b.task, b.M)
/-- The process of member `j` after the events `U`. -/
def Bat.proc (U : View p) (j : Party p) : Proc p := ⟨j, b.task, some b.M, .dealt b.D b.h :: U, false, b.own j⟩
/-- The members of `J` hold true shares of the task's key. -/
def Keyed (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (ω : Coins p) (task : Task p) (J : Finset (Party p)) (s : State p) : Prop :=
  ∀ n ∈ task.name, (∀ i, (keyPoly Γ H E ω n i).natDegree ≤ n.com.f) ∧
    ∀ j ∈ J, s.stored j n = some fun i => (keyPoly Γ H E ω n i).eval (n.com.point j)
theorem Keyed.mono {task J s s'} (h : Keyed Γ H E ω task J s) (m : Mono Γ H E ω s s') : Keyed Γ H E ω task J s' :=
  fun n e => ⟨(h n e).1, fun j hj => m.stored ((h n e).2 j hj)⟩
/-- The members of `J` with the listed corrupt parties. -/
def Bat.side (J : Finset (Party p)) : Finset (Party p) := {j | (b.M j).isSome ∧ (j ∈ p.C ∨ j ∈ J)}
theorem tape_at (j : Party p) (x : ℕ) : (tapePoly ω b.sid b.D b.h x).natDegree ≤ b.task.com.f ∧
    (tapePoly ω b.sid b.D b.h x).eval (b.task.com.point j) = tape b.task.com b.D (fun i => pointsOf ω b.sid b.h i j) x := by
  have one : ∀ i ∈ b.D, ∀ y, (nth (rowPoly ω b.sid b.h i) y).natDegree ≤ b.task.com.f ∧
      (nth (rowPoly ω b.sid b.h i) y).eval (b.task.com.point j) = nth (pointsOf ω b.sid b.h i j) y := by
    intro i hi y
    obtain ⟨k, hk, hv⟩ := b.plain i hi
    have hk : b.h i = some k := hk
    unfold nth
    split
    · simp only [rowPoly, pointsOf, hk, hv, Option.bind_some, Option.map_none]
      exact ⟨b.task.com.natDegree_of_cut (b.task.com.cut_trim_dealt _ _ _ _), b.task.com.eval_poly _ _⟩
    · simp
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_C_mul_le _ _).trans (one i hi _).1, ?_⟩
  simp only [tapePoly, tape, eval_finsetSum, eval_mul, eval_C]
  exact sum_congr rfl fun i hi => by rw [(one i hi _).2]
variable (G : Γ.Good) {J : Finset (Party p)} {s : State p} {U : View p}
include G
theorem node_at (k : Keyed Γ H E ω b.task J s) {j} (hj : j ∈ J) (U : View p) :
    node Γ H E ω s b.sid j (.dealt b.D b.h :: U) = ((sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).1.map (eval (b.task.com.point j)),
      (sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).2) ∧ (sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).1.Low b.task.com.f := by
  have hK : ∀ i, ((b.task.name.elim 0 (keyPoly Γ H E ω)) i).natDegree ≤ b.task.com.f := by
    cases hn : b.task.name with
    | none => simp
    | some n =>
      have := (k n hn).1
      have hc : n.com = b.task.com := by
        unfold Task.name at hn; unfold Task.com
        cases e : b.task.kind <;> rw [e] at hn <;> simp at hn <;> rw [← hn]
      simpa [hc] using this
  have hs : (b.sid.1.name.bind (s.stored j)).getD 0 = fun i => ((b.task.name.elim 0 (keyPoly Γ H E ω)) i).eval (b.task.com.point j) := by
    cases hn : b.task.name with
    | none => funext i; simp [Bat.sid, hn]
    | some n =>
      have hc : n.com = b.task.com := by
        unfold Task.name at hn; unfold Task.com
        cases e : b.task.kind <;> rw [e] at hn <;> simp at hn <;> rw [← hn]
      simp only [Bat.sid, hn, Option.bind_some, (k n hn).2 j hj, Option.getD_some, Option.elim, hc]
  refine ⟨?_, (program_low (Γ := Γ) (H := H) (E := E) G (f := b.task.com.f) _ _ _ _ hK fun x => (tape_at b j x).1).run U⟩
  simp only [node, sharing]
  rw [hs, show (tape b.task.com b.D fun i => pointsOf ω b.sid b.h i j) = fun x => (tapePoly ω b.sid b.D b.h x).eval (b.task.com.point j) from
    funext fun x => (tape_at b j x).2.symm, run_eval G]
theorem node_is (k : Keyed Γ H E ω b.task J s) {j} (hj : j ∈ J) {U : View p} {c}
    (hc : (sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).1 = c) :
    node Γ H E ω s ((b.proc U j).task, b.M) (b.proc U j).party (b.proc U j).view =
      (c.map (eval (b.task.com.point j)), (sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).2) := hc ▸ (node_at b G k hj U).1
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
theorem all_echo {c} (hc : (sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).1 = .echo c) (hT : b.task.com.T ≤ #(b.side J)) :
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
theorem all_tell {v c} (hk : ∀ old new, b.task.kind ≠ .reshare old new)
    (hc : sharing Γ H E ω b.sid (.dealt b.D b.h :: U) = (.tell v c, true)) :
    Moved Γ H E ω b J s (U ++ [.told]) fun s' => ∀ j ∈ J,
      (j, b.sid, Statement.shares (.dealt b.D b.h :: U) (v.map (eval (b.task.com.point j)))) ∈ s'.said ∧
        ∃ n, (b.sid, Event.dealt b.D b.h :: U, n) ∈ s'.first := by
  obtain ⟨s₁, l, m, f, t, q⟩ := each_member
    (Q := fun j s => (j, b.sid, Statement.shares (.dealt b.D b.h :: U) (v.map (eval (b.task.com.point j)))) ∈ s.said ∧
      ∃ n, (b.sid, Event.dealt b.D b.h :: U, n) ∈ s.first) (b := b.proc (U ++ [.told]))
    (fun _ => rfl) (fun _ _ _ m h => ⟨m.said h.1, h.2.imp fun _ y => m.first y⟩) (fun s' j hj n m _ _ hn =>
      ⟨_, .single (next_tell ⟨hn, rfl⟩ rfl hk
        ((node_is b G (k.mono m) hj (congrArg Prod.fst hc)).trans (by rw [hc]; rfl))),
        mono_of (List.subset_cons_self ..) rfl (mark_first _ _ _ _).1 rfl,
        ⟨List.mem_cons_self .., (mark_first _ _ _ _).2⟩, rfl⟩) a
  exact ⟨s₁, l, m, f, t, q⟩
/-- All members of a resharing send their gifts. -/
theorem all_gift {v c old new} (hk : b.task.kind = .reshare old new)
    (hc : sharing Γ H E ω b.sid (.dealt b.D b.h :: U) = (.tell v c, true)) :
    Moved Γ H E ω b J s (U ++ [.told]) fun s' => ∀ j ∈ J,
      (j, b.sid, Statement.shares (.dealt b.D b.h :: U) []) ∈ s'.said ∧ ∃ n, (b.sid, Event.dealt b.D b.h :: U, n) ∈ s'.first := by
  obtain ⟨s₁, l, m, f, t, q⟩ := each_member
    (Q := fun j s => (j, b.sid, Statement.shares (.dealt b.D b.h :: U) []) ∈ s.said ∧
      ∃ n, (b.sid, Event.dealt b.D b.h :: U, n) ∈ s.first) (b := b.proc (U ++ [.told]))
    (fun _ => rfl) (fun _ _ _ m h => ⟨m.said h.1, h.2.imp fun _ y => m.first y⟩) (fun s' j hj n m _ _ hn =>
      ⟨_, .single (next_gift ⟨hn, rfl⟩ rfl hk
        ((node_is b G (k.mono m) hj (congrArg Prod.fst hc)).trans (by rw [hc]; rfl))),
        mono_of (List.subset_cons_self ..) rfl (mark_first _ _ _ _).1 rfl,
        ⟨List.mem_cons_self .., (mark_first _ _ _ _).2⟩, rfl⟩) a
  exact ⟨s₁, l, m, f, t, q⟩
omit G k a in
theorem sharing_snoc (U : View p) (e : Event p) : sharing Γ H E ω b.sid (.dealt b.D b.h :: (U ++ [e])) =
    (((sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).1.after e).1, (sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).2 ||
      ((sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).1.after e).2) := Plan.run_snoc _ U e
omit G k a in
theorem coef_at (c : Committee p) {x : Fq[X]} (hx : x.natDegree ≤ p.f) (j : Party p) :
    c.at (fun i => x.coeff i) j = x.eval (c.point j) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hx), sum_range]; rfl
theorem all_show {v note c} (hc : (sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).1 = .show v note c)
    (hT : 2 * b.task.com.f + 1 ≤ #J) (hf : b.task.com.f ≤ p.f)
    (hs : (∃ c, b.task.kind = .keygen c) ∨ ∀ rho t s1, c (v.map (eval 0)) ≠ .store rho t s1) :
    Moved Γ H E ω b J s (U ++ [.shown (v.map (eval 0))]) fun s' =>
      ((sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).2 = true → ∃ n, (b.sid, Event.dealt b.D b.h :: U, n) ∈ s'.first) ∧
      ∀ rho t s1, c (v.map (eval 0)) = .store rho t s1 → ∀ j ∈ J,
        ∃ x, (j, (.born b.task.com b.task.rows b.M (.dealt b.D b.h :: (U ++ [.shown (v.map (eval 0))])) rho t : Name p), x) ∈ s'.disk := by
  obtain ⟨j₀, hj₀⟩ : J.Nonempty := card_pos.1 (by omega)
  have low : ∀ x ∈ v, x.natDegree ≤ b.task.com.f := (hc ▸ (node_at b G k hj₀ U).2 : (Plan.show v note c).Low b.task.com.f).1
  let P : List (Poly p) := v.map fun x i => x.coeff i
  have hP (j) : P.map (b.task.com.at · j) = v.map (eval (b.task.com.point j)) := by
    rw [List.map_map]; exact List.map_congr_left fun x hx => coef_at _ ((low x hx).trans hf) j
  have h0 : P.map (· 0) = v.map (eval 0) := by
    rw [List.map_map]; exact List.map_congr_left fun x _ => coeff_zero_eq_eval_zero x
  have hcut : ∀ y ∈ P, b.task.com.cut y = y := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    funext i; simp only [Committee.cut]; split
    · rfl
    · exact (coeff_eq_zero_of_natDegree_lt (by have := low x hx; omega)).symm
  obtain ⟨s₁, l, m, f, t, q⟩ := each_member (Q := fun j s =>
      (j, b.sid, Statement.shares (.dealt b.D b.h :: U) (v.map (eval (b.task.com.point j)))) ∈ s.said ∧
      ((sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).2 = true → ∃ n, (b.sid, Event.dealt b.D b.h :: U, n) ∈ s.first)) (b := b.proc U)
    (fun _ => rfl) (fun _ _ _ m h => ⟨m.said h.1, fun x => (h.2 x).imp fun _ y => m.first y⟩) (fun s' j hj n m _ _ hn => by
      refine ⟨_, .single (next_show ⟨hn, rfl⟩ rfl (node_is b G (k.mono m) hj hc)), ?_⟩
      cases (sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).2
      · exact ⟨mono_of (List.subset_cons_self ..) rfl (fun _ h => h) rfl, ⟨List.mem_cons_self .., nofun⟩, set_same hn⟩
      · exact ⟨mono_of (List.subset_cons_self ..) rfl (mark_first _ _ _ _).1 rfl,
          ⟨List.mem_cons_self .., fun _ => (mark_first _ _ _ _).2⟩, set_same hn⟩) a
  obtain ⟨s₂, l', m', f', t', q'⟩ := each_member (Γ := Γ) (H := H) (E := E) (ω := ω) (Q := fun j s => ∀ rho t s1,
      c (v.map (eval 0)) = .store rho t s1 →
        ∃ x, (j, (.born b.task.com b.task.rows b.M (.dealt b.D b.h :: (U ++ [.shown (v.map (eval 0))])) rho t : Name p), x) ∈ s.disk)
    (b := b.proc (U ++ [.shown (v.map (eval 0))])) (fun _ => rfl)
    (fun _ _ _ m h rho t s1 e => (h rho t s1 e).imp fun _ y => m.disk.subset y) (fun s' j hj n m' _ _ hn => by
      have val (i) (hi : i ∈ J) : s'.valid b.sid (.shares (.dealt b.D b.h :: U) (P.map (b.task.com.at · i))) i := by
        obtain ⟨n, e, -⟩ := a i hi
        exact ⟨by simp [e], .inr (hP i ▸ m'.said (q i hi).1)⟩
      have nx := next_take (Γ := Γ) (H := H) (E := E) (ω := ω) (s := s') ⟨hn, rfl⟩ rfl P (node_is b G ((k.mono m).mono m') hj hc)
        ⟨by simp [P], hcut, val j hj, hT.trans (card_le_card fun i hi => mem_filter.2 ⟨mem_univ _, val i hi⟩)⟩
      rw [h0] at nx
      refine ⟨_, .single nx, ?_⟩
      cases e : c (v.map (eval 0))
      case store rho t s1 =>
        refine ⟨⟨fun x hx => ?_, fun _ h => h, List.prefix_append .., fun _ h => h, rfl⟩, ?_, rfl⟩
        · refine (List.mem_append.1 hx).imp_right fun hx => ?_
          obtain rfl := List.mem_singleton.1 hx
          obtain ⟨cc, hk⟩ := hs.resolve_right fun x => x _ _ _ e
          have e' : (sharing Γ H E ω b.sid (.dealt b.D b.h :: (U ++ [.shown (v.map (eval 0))]))).1 = .store rho t s1 := by
            rw [sharing_snoc, hc, Plan.after_eq]; simp only [Plan.pre, e]; rfl
          have hsid : b.sid = (⟨.keygen b.task.com, b.task.rows⟩, b.M) := by
            obtain ⟨⟨kind, r⟩, M, D, h, own, pl⟩ := b
            simp only [Task.com] at hk ⊢; subst hk; rfl
          have kb := keyPoly_born (Γ := Γ) (H := H) (E := E) ω b.task.com b.task.rows b.M b.D b.h (U ++ [.shown (v.map (eval 0))]) rho t
          rw [← hsid, e'] at kb
          simp only [Bat.proc, List.cons_append, kb, storedBy, Name.com]
          rfl
        · rintro _ _ _ ⟨⟩
          exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _)⟩
      all_goals exact ⟨mono_of (fun _ h => h) rfl (fun _ h => h) rfl, nofun, rfl⟩) t
  exact ⟨s₂, l.trans l', m.trans m', ⟨f'.1.trans f.1, fun n hn => (f'.2 n hn).trans (f.2 n hn)⟩, t',
    fun x => ((q j₀ hj₀).2 x).imp fun _ y => m'.first y, fun rho t s1 e j hj => q' j hj rho t s1 e⟩
omit G k a
include G in
/-- Enough honest members follow any path that is true for their sharings. -/
theorem drive (hT : b.task.com.T ≤ #(b.side J)) (hf : 2 * b.task.com.f + 1 ≤ #J) (hfp : b.task.com.f ≤ p.f) (V : View p) {s U} (k : Keyed Γ H E ω b.task J s)
    (a : At b.M s J (b.proc U)) (h : Path (∃ c, b.task.kind = .keygen c) ((sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).1.map (eval 0))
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
        obtain ⟨s', l, m, f, t, -⟩ := all_show b G k a hc hf hfp (h2.imp_right fun h2 rho t s1 e => h2 rho t (eval 0 ∘ s1) (by simp only [e]; rfl))
        exact ⟨s', l, m, f, t, trivial⟩
      case told =>
        obtain ⟨l, v, x, h1⟩ := h1
        cases c <;> cases h1
        by_cases hk : ∃ old new, b.task.kind = .reshare old new
        · obtain ⟨old, new, hk⟩ := hk
          obtain ⟨s', l, m, f, t, -⟩ := all_gift b G k a hk (Prod.ext hc l)
          exact ⟨s', l, m, f, t, trivial⟩
        · obtain ⟨s', l, m, f, t, -⟩ := all_tell b G k a (fun old new e => hk ⟨old, new, e⟩) (Prod.ext hc l)
          exact ⟨s', l, m, f, t, trivial⟩
      case message m =>
        obtain ⟨x, h1⟩ := h1
        cases c <;> cases h1
        exact all_next b k a _ fun s' _ k' j hj n A => next_message A rfl _ (node_is b G k' hj hc)
    obtain ⟨s₁, l, m, f, t, -⟩ := one
    obtain ⟨s₂, l', m', f', t', -⟩ := ih (k.mono m) t (by simpa only [sharing_snoc, Plan.after_map] using h.2)
    exact ⟨s₂, l.trans l', m.trans m', ⟨f'.1.trans f.1, fun n hn => (f'.2 n hn).trans (f.2 n hn)⟩, by simpa using t', trivial⟩
/-- A program that leads to its lock has a true path there, with every challenge 1. -/
theorem Leads.path' {key} {c : Plan Fq} {P} (h : Leads c P) (hc : ∀ k, c ≠ .lock k) :
    ∃ V : View p, (∀ r, .coin r ∈ V → r = .of 1) ∧ Path key c false V ∧ (c.run V).2 = true ∧ P (c.run V).1 := by
  have go {c k : Plan Fq} {e : Event p} (f : Fit key c false e) (hk : c.pre e = k) (he : ∀ r, .coin r = e → r = .of 1) (h : Leads k P)
      (ih : (∀ x, k ≠ .lock x) → ∃ V : View p, (∀ r, .coin r ∈ V → r = .of 1) ∧ Path key k false V ∧ (k.run V).2 = true ∧ P (k.run V).1) :
      ∃ V : View p, (∀ r, .coin r ∈ V → r = .of 1) ∧ Path key c false V ∧ (c.run V).2 = true ∧ P (c.run V).1 := by
    by_cases hl : ∃ x, k = .lock x
    · obtain ⟨x, rfl⟩ := hl
      refine ⟨[e], fun r x => he r (List.mem_singleton.1 x), ⟨f, trivial⟩, ?_⟩
      simpa [Plan.run_cons, Plan.run_nil, Plan.after_eq, hk, Plan.settle] using (show P x from h)
    · obtain ⟨V, h0, h1, h2⟩ := ih fun x e => hl ⟨x, e⟩
      have e' : c.after e = (k, false) := by rw [Plan.after_eq, hk]; cases k <;> first | rfl | exact (hl ⟨_, rfl⟩).elim
      exact ⟨e :: V, fun r x => (List.mem_cons.1 x).elim (he r) (h0 r), ⟨f, by simpa [e'] using h1⟩, by simpa [Plan.run_cons, e'] using h2⟩
  have one : Ext.of (1 : Fq) ≠ 0 := fun x => by simpa [Ext.of] using congrFun x 0
  induction c with
  | sum v k ih => exact go (e := .sums v) ⟨_, rfl⟩ rfl nofun h (ih v h)
  | coin k ih => exact go (e := .coin (.of 1)) ⟨_, rfl⟩ rfl (fun _ x => by cases x; rfl) (h _ one) (ih _ (h _ one))
  | echo k ih => exact go (e := .echoed) ⟨_, rfl⟩ rfl nofun h (ih h)
  | «show» v n k ih =>
    refine go (e := .shown v) ⟨_, _, rfl, .inr fun rho t s1 e => ?_⟩ rfl nofun h (ih v h)
    have : Leads (k v) P := h
    rw [e] at this; exact this
  | lock k => exact (hc k rfl).elim
  | _ => exact h.elim
end Gyre.Reshare.Witness
