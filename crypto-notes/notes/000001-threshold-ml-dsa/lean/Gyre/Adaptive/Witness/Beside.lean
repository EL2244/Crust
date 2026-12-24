import Gyre.Adaptive.Witness.Runs
import Gyre.Engine.Witness.Controls
/-! # Signing after falls, beside the fallen parties -/
noncomputable section
namespace Gyre.Adaptive.Witness
open Common Gyre.Circuit Gyre.Engine Gyre.Engine.Witness Classical Finset Polynomial
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p} {F J : Finset (Party p)} {s : State p}

variable (Γ H E ω) in
/-- One move of the real game, between states with their fallen parties. -/
def Plays (a b : State p × Finset (Party p)) : Prop :=
  ∃ mv r, Returns (host Γ H E mv ((a.1, ⟨a.2, ω, 0⟩), ())) (r, (b.1, ⟨b.2, ω, 0⟩), ())
variable (Γ H E ω) in
abbrev Among (F : Finset (Party p)) (s s' : State p) : Prop := Plays Γ H E ω (s, F) (s', F)
theorem lift {s'} (h : Relation.ReflTransGen (Among Γ H E ω F) s s') : Relation.ReflTransGen (Plays Γ H E ω) (s, F) (s', F) :=
  h.lift (·, F) fun _ _ h => h
theorem falls (hF : #F ≤ p.f) : Relation.ReflTransGen (Plays Γ H E ω) (s, ∅) (s, F) := by
  induction F using Finset.induction with
  | empty => exact .refl
  | insert j F hj ih =>
    rw [card_insert_of_notMem hj] at hF
    refine (ih (by omega)).tail ⟨.fall j, history ω s j, ?_⟩
    simp only [host, answer]
    rw [if_pos ⟨hj, hF⟩]; exact returns_pure.2 rfl
theorem say_all (sid : Sid p) (y : Party p → Statement p) (hl : ∀ j ∈ F, (sid.2 j).isSome) (I) (hI : I ⊆ F) : ∃ s',
    Relation.ReflTransGen (Among Γ H E ω F) s s' ∧ Mono Γ H E ω s s' ∧ s'.procs = s.procs ∧ ∀ j ∈ I, (j, sid, y j) ∈ s'.said := by
  induction I using Finset.induction with
  | empty => exact ⟨s, .refl, .refl _, rfl, by simp⟩
  | insert j I hj ih =>
    obtain ⟨s', l, m, e, q⟩ := ih ((subset_insert _ _).trans hI)
    have hj := hI (mem_insert_self j I)
    refine ⟨s'.say j sid (y j), l.tail ⟨.say j sid (y j), [], ?_⟩,
      m.trans (mono_of (List.subset_cons_self ..) rfl (fun _ h => h) rfl), e, fun i hi => ?_⟩
    · simp only [host, answer]
      rw [if_pos ⟨hj, hl j hj⟩]; exact returns_pure.2 rfl
    · rcases mem_insert.1 hi with rfl | hi
      exacts [List.mem_cons_self .., List.mem_cons_of_mem _ (q i hi)]

/-! ## Moves of a member that has not fallen -/
section
variable {n : ℕ} {x : Proc p} {M : Members p} (A : Acts s n x M) (hx : x.party ∉ F) (h0 : x.halted = false)
include A hx
theorem own_move (mv : Engine.Move p) (hn : mv.proc = n)
    (hm : match mv with | .hash _ | .pad _ | .start .. | .deal .. | .test .. => False | _ => True) (r) {s'}
    (h : Returns (step Γ H E realHook ω n x (x.task, M) mv s ()) (r, s', ())) : Among Γ H E ω F s s' := by
  rw [← answer_step A mv hn (by cases mv <;> first | exact hm.elim | trivial)] at h
  have run := returns_of_map (f := fun y : List Fq × State p × Unit => (y.1, (y.2.1, (⟨F, ω, 0⟩ : Inner p)), y.2.2)) (returns_extra 0 h)
  have hp := A.proc
  subst hn
  refine ⟨.old mv, r, ?_⟩
  cases mv <;> first | exact hm.elim | simpa only [host, answer, hp, hx, if_false] using run
include h0
theorem go_message {k b} (m) (hn : node Γ H E ω s (x.task, M) x.party x.view = (.ask k, b)) :
    Among Γ H E ω F s (s.next n x (.message m)) := by
  refine own_move A hx (.message n m) rfl trivial [] ?_
  simp only [step, hn, h0, Bool.false_eq_true, if_false]
  exact returns_pure.2 (by simp only [State.next, h0])
theorem go_vouch {k b} (hn : node Γ H E ω s (x.task, M) x.party x.view = (.echo k, b)) :
    Among Γ H E ω F s (s.say x.party (x.task, M) (.vouch x.view)) := by
  refine own_move A hx (.vouch n) rfl trivial [] ?_
  simp only [step, hn, h0, Bool.false_eq_true, if_false]
  exact returns_pure.2 rfl
theorem go_pass {k b} (hn : node Γ H E ω s (x.task, M) x.party x.view = (.echo k, b))
    (h1 : (x.party, (x.task, M), .vouch x.view) ∈ s.said) (h2 : p.T ≤ s.count (x.task, M) (.vouch x.view)) :
    Among Γ H E ω F s (s.next n x .echoed) := by
  refine own_move A hx (.pass n) rfl trivial [] ?_
  simp only [step, hn, h0, h1, h2, Bool.false_eq_true, if_false, and_self, if_true]
  exact returns_pure.2 (by simp only [State.next, h0])
theorem go_show {v note k b} (hn : node Γ H E ω s (x.task, M) x.party x.view = (.show v note k, b)) :
    Among Γ H E ω F s ((if b then s.mark (x.task, M) x.view note.length else s).say x.party (x.task, M) (.shares x.view v)) := by
  refine own_move A hx (.release n) rfl trivial v ?_
  simp only [step, hn, h0, Bool.false_eq_true, if_false]
  cases b <;> exact returns_pure.2 rfl
theorem go_tell {v k} (hn : node Γ H E ω s (x.task, M) x.party x.view = (.tell v k, true)) :
    Among Γ H E ω F s (((s.next n x .told).mark (x.task, M) x.view 0).say x.party (x.task, M) (.shares x.view v)) := by
  refine own_move A hx (.release n) rfl trivial v ?_
  simp only [step, hn, h0, Bool.false_eq_true, if_false, if_true]
  exact returns_pure.2 (by simp only [State.next, State.mark, State.say, h0]; rfl)
theorem go_take {v note k b} (P) (hn : node Γ H E ω s (x.task, M) x.party x.view = (.show v note k, b))
    (hT : Takes s (x.task, M) x.party x.view v P) (hs : ∀ rho t s1, k (P.map (· 0)) ≠ .store rho t s1) :
    Among Γ H E ω F s (s.next n x (.shown (P.map (· 0)))) := by
  refine own_move A hx (.take n P) rfl trivial [] ?_
  simp only [step, hn, h0, Bool.false_eq_true, if_false]
  rw [if_pos ⟨hT.length, hT.own, hT.many⟩]
  refine returns_pure.2 ?_
  cases e : k (P.map (· 0)) <;> first | exact absurd e (hs _ _ _) | simp only [State.next, h0]
end

/-! ## The members of `J` go on, and the fallen parties speak -/
variable (Γ H E ω F J) in
def Went (b : Bat p) (s : State p) (U : View p) (Q : State p → Prop) : Prop := ∃ s', Relation.ReflTransGen (Among Γ H E ω F) s s' ∧
  Mono Γ H E ω s s' ∧ Frame b.M J s s' ∧ Engine.Witness.At b.M s' J (b.proc U) ∧ Q s'
theorem Went.then {b : Bat p} {U U' Q Q'} (h : Went Γ H E ω F J b s U Q) (h' : ∀ s', Mono Γ H E ω s s' →
    Engine.Witness.At b.M s' J (b.proc U) → Q s' → Went Γ H E ω F J b s' U' Q') : Went Γ H E ω F J b s U' Q' := by
  obtain ⟨s₁, l, m, f, t, q⟩ := h
  obtain ⟨s₂, l', m', f', t', q'⟩ := h' s₁ m t q
  exact ⟨s₂, l.trans l', m.trans m', ⟨f'.1.trans f.1, fun n hn => (f'.2 n hn).trans (f.2 n hn)⟩, t', q'⟩
section
variable {b : Bat p} {U : View p} (G : Γ.Good) (hp : p.Ok) (d : Disjoint J F) (hl : ∀ j ∈ J ∪ F, (b.M j).isSome) (hT : p.T ≤ #(J ∪ F))
  (hJ : J.Nonempty) (k : Keyed Γ H E ω b.task J s) (a : Engine.Witness.At b.M s J (b.proc U))
include a in
theorem all_go (e : Event p) (h : ∀ s', Mono Γ H E ω s s' → ∀ j ∈ J, ∀ n, Acts s' n (b.proc U j) b.M →
    Among Γ H E ω F s' (s'.next n (b.proc U j) e)) : Went Γ H E ω F J b s (U ++ [e]) fun _ => True := by
  obtain ⟨s', l, m, f, t, -⟩ := each_member (Γ := Γ) (H := H) (E := E) (ω := ω) (Q := fun _ _ => True) (b := b.proc (U ++ [e]))
    (fun _ => rfl) (fun _ _ _ _ _ => trivial) (fun s' j hj n m _ _ hn => ⟨_, .single (h s' m j hj n ⟨hn, rfl⟩),
      mono_of (fun _ h => h) rfl (fun _ h => h) rfl, trivial, rfl⟩) a
  exact ⟨s', l, m, f, t, trivial⟩
include a hl in
theorem all_speak (y : Party p → Statement p) (h : ∀ s', Mono Γ H E ω s s' → ∀ j ∈ J, ∀ n, Acts s' n (b.proc U j) b.M →
    ∃ t, Among Γ H E ω F s' t ∧ Mono Γ H E ω s' t ∧ (j, b.sid, y j) ∈ t.said ∧ t.procs = s'.procs) :
    Went Γ H E ω F J b s U fun s' => ∀ j ∈ J ∪ F, s'.valid b.sid (y j) j := by
  obtain ⟨s₁, l, m, f, t, q⟩ := each_member (Γ := Γ) (H := H) (E := E) (ω := ω) (Nx := Among Γ H E ω F)
    (Q := fun j s => (j, b.sid, y j) ∈ s.said) (b := b.proc U) (fun _ => rfl) (fun _ _ _ m h => m.said h)
    (fun s' j hj n m _ _ hn => (h s' m j hj n ⟨hn, rfl⟩).imp fun t h => ⟨.single h.1, h.2.1, h.2.2.1, h.2.2.2.trans (set_same hn)⟩) a
  obtain ⟨s₂, l', m', e, q'⟩ := say_all (Γ := Γ) (H := H) (E := E) (ω := ω) (s := s₁) b.sid y
    (fun j hj => hl j (mem_union_right _ hj)) F Subset.rfl
  exact ⟨s₂, l.trans l', m.trans m', ⟨e ▸ f.1, e ▸ f.2⟩, fun j hj => e ▸ t j hj,
    fun j hj => ⟨hl j hj, .inr ((mem_union.1 hj).elim (fun h => m'.said (q j h)) (q' j))⟩⟩
include G hp d hl hT hJ in
/-- They follow any true path after the lock of a signing batch. -/
theorem go (h0 : p.C = ∅) (V : View p) (hV : ∀ e ∈ V, !(e matches .sums _ || e matches .coin _ || e matches .told)) {s U}
    (k : Keyed Γ H E ω b.task J s) (a : Engine.Witness.At b.M s J (b.proc U))
    (h : Path False ((sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).1.map (eval 0)) (sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).2 V) :
    Went Γ H E ω F J b s (U ++ V) fun _ => True := by
  have out {j} (hj : j ∈ J) : j ∉ F := disjoint_left.1 d hj
  have said {s : State p} {y j} (h : s.valid b.sid y j) : (j, b.sid, y) ∈ s.said := h.2.resolve_left (by simp [h0])
  induction V generalizing s U with
  | nil => exact ⟨s, .refl, .refl _, ⟨rfl, fun _ _ => rfl⟩, by simpa using a, trivial⟩
  | cons e V ih =>
    suffices one : Went Γ H E ω F J b s (U ++ [e]) fun _ => True by
      simpa using one.then fun s' m t _ => ih (fun e he => hV e (List.mem_cons_of_mem _ he)) (k.mono m) t
        (by simpa only [sharing_snoc, Plan.after_map] using h.2)
    have h1 := h.1
    have he := hV e (List.mem_cons_self ..)
    generalize hc : (sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).1 = c at h1
    cases e <;> simp only [Engine.Witness.Fit] at h1
    case sums | coin | told => cases he
    case message m =>
      obtain ⟨x, h1⟩ := h1
      cases c <;> cases h1
      exact all_go a _ fun s' m j hj n A => go_message A (out hj) rfl _ (node_is b G (k.mono m) hj hc)
    case echoed =>
      obtain ⟨x, h1⟩ := h1
      cases c <;> cases h1
      exact (all_speak hl a (fun _ => .vouch (.dealt b.D b.h :: U)) fun s' m j hj n A =>
        ⟨_, go_vouch A (out hj) rfl (node_is b G (k.mono m) hj hc), mono_of (List.subset_cons_self ..) rfl (fun _ h => h) rfl,
          List.mem_cons_self .., rfl⟩).then fun s₁ m a q => all_go a _ fun s' m' j hj n A =>
        go_pass A (out hj) rfl (node_is b G ((k.mono m).mono m') hj hc) (m'.said (said (q j (mem_union_left _ hj))))
          (hT.trans (card_le_card fun i hi => mem_filter.2 ⟨mem_univ _, m'.valid (q i hi)⟩))
    case shown o =>
      obtain ⟨_, x, h1, h2⟩ := h1
      cases c <;> cases h1
      rename_i note v c
      obtain ⟨j₀, hj₀⟩ := hJ
      have low : ∀ x ∈ v, x.natDegree ≤ p.f := (hc ▸ (node_at b G k hj₀ U).2 : (Plan.show v note c).Low p.f).1
      let P : List (Poly p) := v.map fun x i => x.coeff i
      have hP (j) : P.map (·.at j) = v.map (eval (point j)) := by
        rw [List.map_map]; exact List.map_congr_left fun x hx => coef_at (low x hx) j
      have e0 : P.map (· 0) = v.map (eval 0) := by
        rw [List.map_map]; exact List.map_congr_left fun x _ => coeff_zero_eq_eval_zero x
      refine (all_speak hl a (fun j => .shares (.dealt b.D b.h :: U) (P.map (·.at j))) fun s' m j hj n A =>
        ⟨_, go_show A (out hj) rfl (node_is b G (k.mono m) hj hc), ?_⟩).then fun s₁ m a q => all_go a _ fun s' m' j hj n A => ?_
      · rw [hP]
        cases (sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).2
        · exact ⟨mono_of (List.subset_cons_self ..) rfl (fun _ h => h) rfl, List.mem_cons_self .., rfl⟩
        · exact ⟨mono_of (List.subset_cons_self ..) rfl (mark_first _ _ _ _).1 rfl, List.mem_cons_self .., rfl⟩
      · rw [← e0]
        refine go_take A (out hj) rfl P (node_is b G ((k.mono m).mono m') hj hc) ⟨by simp [P], m'.valid (q j (mem_union_left _ hj)),
          (hp.2.1.trans hT).trans (card_le_card fun i hi => mem_filter.2 ⟨mem_univ _, m'.valid (q i hi)⟩)⟩ fun rho t s1 e => ?_
        rw [e0] at e
        have h2 := h2.resolve_left id
        dsimp only at e h2
        generalize c (v.map (eval 0)) = z at e h2
        cases z <;> first | exact h2 _ _ _ rfl | cases e
include G d k a in
theorem all_send {v c} (hc : sharing Γ H E ω b.sid (.dealt b.D b.h :: U) = (.tell v c, true)) :
    Went Γ H E ω F J b s (U ++ [.told]) fun s' => ∀ j ∈ J,
      (j, b.sid, Statement.shares (.dealt b.D b.h :: U) (v.map (eval (point j)))) ∈ s'.said :=
  each_member (Γ := Γ) (H := H) (E := E) (ω := ω) (Nx := Among Γ H E ω F)
    (Q := fun j s => (j, b.sid, Statement.shares (.dealt b.D b.h :: U) (v.map (eval (point j)))) ∈ s.said)
    (b := b.proc (U ++ [Event.told])) (fun _ => rfl) (fun _ _ _ m h => m.said h) (fun s' j hj n m _ _ hn =>
      ⟨_, .single (go_tell ⟨hn, rfl⟩ (disjoint_left.1 d hj) rfl ((node_is b G (k.mono m) hj (congrArg Prod.fst hc)).trans (by rw [hc]; rfl))),
        mono_of (List.subset_cons_self ..) rfl (mark_first _ _ _ _).1 rfl, List.mem_cons_self .., rfl⟩) a
end
theorem path_split {key c l} {V W : View p} (h : Path key c l (V ++ W)) :
    Path key c l V ∧ Path key (c.run V).1 (l || (c.run V).2) W := by
  induction V generalizing c l with
  | nil => exact ⟨trivial, by simpa [Plan.run_nil] using h⟩
  | cons e V ih => exact ⟨⟨h.1, (ih h.2).1⟩, by simpa [Plan.run_cons, Bool.or_assoc] using (ih h.2).2⟩

variable (Γ H E ω F J) in
/-- All parties stand at `V` when those of `F` fall. Then the members of `J` alone go on, pass the events `W`, and send their
points of the polynomials `P`. -/
structure Late (name : Name p) (M : Members p) (V W : View p) (P : List Fq[X]) (s₀ s : State p) : Prop where
  start : Relation.ReflTransGen (Plays Γ H E ω) (⟨[], [], [], [], []⟩, ∅) (s₀, ∅)
  fall : Relation.ReflTransGen (Plays Γ H E ω) (s₀, ∅) (s₀, F)
  rest : Relation.ReflTransGen (Plays Γ H E ω) (s₀, F) (s, F)
  stored : ∀ j, (s.stored j name).isSome
  before : ∀ j, ∃ x ∈ s₀.member (.sign name 0 1, M) j, x.view = V
  idle : ∀ j ∉ J, ∃ x ∈ s.member (.sign name 0 1, M) j, x.view = V
  sent : ∀ j ∈ J, (j, (.sign name 0 1, M), .shares (V ++ W) (P.map (eval (point j)))) ∈ s.said
  low : ∀ x ∈ P, x.natDegree ≤ p.f
theorem late (G : Γ.Good) (hp : p.Ok) (h0 : p.C = ∅) (hF : #F ≤ p.f) (d : Disjoint J F) (hT : p.T ≤ #(J ∪ F)) {b : Bat p} {name}
    (hb : b.task = .sign name 0 1) {U W : View p} {o y} (l : Engine.Reached Γ H E ω s) (k : Keyed Γ H E ω b.task (honest p) s)
    (a : Engine.Witness.At b.M s (honest p) (b.proc U)) (lk : (sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).2 = true)
    (hW : ∀ e ∈ W, !(e matches .sums _ || e matches .coin _ || e matches .told))
    (pth : Path False ((sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).1.map (eval 0)) true W)
    (f : (((sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).1.map (eval 0)).run W).1 = .tell o y) (i : ℕ) :
    ∃ P s₀ s', P.map (eval 0) = o ∧ Late Γ H E ω F J name b.M (.dealt b.D b.h :: U ++ W.take i) (W.drop i) P s₀ s' := by
  have hh : honest p = univ := by rw [honest, h0, compl_empty]
  rw [hh] at k a
  have run (U V : View p) : sharing Γ H E ω b.sid (.dealt b.D b.h :: (U ++ V)) =
      (((sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).1.run V).1, (sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).2 ||
        ((sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).1.run V).2) := Plan.run_append _ U V
  have hl (j) : (b.M j).isSome := by obtain ⟨n, e, -⟩ := a j (mem_univ j); rw [e]; rfl
  obtain ⟨j₀, hj₀⟩ : J.Nonempty := card_pos.1 (by have := card_union_le J F; have := hp.2.1; omega)
  rw [← List.take_append_drop i W] at pth
  obtain ⟨p1, p2⟩ := path_split pth
  obtain ⟨s₀, l₀, m₀, -, a₀, -⟩ := go (F := ∅) G hp (disjoint_empty_right _) (fun j _ => hl j) (hT.trans (card_le_card (by simp)))
    ⟨j₀, mem_univ _⟩ h0 _ (fun e he => hW e (List.mem_of_mem_take he)) k a (lk ▸ p1)
  have kJ : Keyed Γ H E ω b.task J s₀ := fun _ _ _ e => ⟨(k _ _ _ e).1, fun j _ => ((k.mono m₀) _ _ _ e).2 j (mem_univ j)⟩
  have low := (node_at b G k (mem_univ j₀) (U ++ W)).2
  rw [Plan.run_map] at f
  have e := run U W
  rw [lk, Bool.true_or] at e
  rw [e] at low
  generalize ((sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).1.run W).1 = c at e f low
  obtain ⟨P, c, rfl⟩ : ∃ v c', c = .tell v c' := by cases c <;> first | exact ⟨_, _, rfl⟩ | cases f
  have e' : U ++ W.take i ++ W.drop i = U ++ W := by rw [List.append_assoc, List.take_append_drop]
  obtain ⟨s', l', m', f', -, q⟩ := (go G hp d (fun j _ => hl j) hT ⟨j₀, hj₀⟩ h0 _ (fun e he => hW e (List.mem_of_mem_drop he)) kJ
    (a₀.sub (subset_univ _)) (by simpa only [run, Plan.run_map, lk] using p2)).then
      fun s' m a _ => all_send G d (kJ.mono m) a (e' ▸ e)
  have sid : b.sid = (.sign name 0 1, b.M) := by rw [Bat.sid, hb]
  refine ⟨P, s₀, s', (Plan.tell.inj f).1, (lift (plays G hp h0 l)).trans (lift l₀), falls hF, lift l', fun j => ?_,
    fun j => ⟨_, sid ▸ a₀.member (mem_univ j), rfl⟩, fun j hj => ⟨_, sid ▸ At.member (J := {j}) ((a₀.sub (subset_univ _)).frame
      (a₀.sub (subset_univ J)) (by simpa using hj) f') (mem_singleton_self j), rfl⟩, fun j hj => sid ▸ q j hj, low.1⟩
  rw [((k.mono (m₀.trans m')) _ _ _ hb).2 j (mem_univ j)]; rfl
/-- Witness. At 17 of 25, for every hash, ExpandA, key and message, all parties store that key and prepare an attempt. After any number `i` of the
four events that follow, eight parties fall. Nine others finish beside their statements, and the stock verifier accepts. -/
theorem signsBeside (H E) (k : KeyDraw) (m : Bytes) (F J : Finset (Party big)) (hF : #F = 8) (hJ : #J = 9) (d : Disjoint J F) (i : ℕ) :
    ∃ ω name M V r o₁ o₂ P σ s₀ s, let W : View big := [.message m, .echoed, .shown o₁, .shown o₂]
      Late gyre H E ω F J name M (V ++ W.take i) (W.drop i) P s₀ s ∧ Valid H (name.rho, E name.rho) name.t m σ ∧
      (finish H (E name.rho) name.t (modq k.key.1) r (muOf H (.of (name.rho, E name.rho) name.t) m)).run =
        ([o₁, o₂, P.map (eval 0)], some σ) ∧ name.rho = k.2.2 ∧ name.t = image (E k.2.2) k.key := by
  obtain ⟨ω, h⟩ := armedAt H E roomy k ∅ m
  obtain ⟨s, name, U, r, s1, os, σ, l, A, e₁, e₂, e₃⟩ := h _ (fun _ _ x => x) (.inl (listing_le roomy _))
  obtain ⟨o₁, o₂, o₃, rfl⟩ := List.length_eq_three.1 A.three
  obtain ⟨pth, y, f⟩ := set_path (p := big) H gyreGood rfl (.of (name.rho, E name.rho) name.t) name.t s1 m r False true
    (congrArg Prod.fst A.opens)
  rw [← A.node] at pth f
  obtain ⟨P, s₀, s', rfl, L⟩ := late (b := whole ω (.sign name 0 1) _) gyreGood roomy.ok rfl hF.le d
    (by rw [card_union_of_disjoint d, hF, hJ]) rfl l A.keyed A.here A.locked (by simp) pth f i
  exact ⟨ω, name, _, _ :: U, r, o₁, o₂, P, σ, s₀, s', L, A.valid, e₃ ▸ A.opens, e₁, e₂⟩
/-- Witness. The same for band opening, with its five events. -/
theorem signsBesideBand (H E) (k : KeyDraw) (m : Bytes) (F J : Finset (Party bigB)) (hF : #F = 8) (hJ : #J = 9) (d : Disjoint J F) (i : ℕ) :
    ∃ ω name M V r o₁ o₂ o₃ P σ s₀ s, let W : View bigB := [.message m, .echoed, .shown o₁, .shown o₂, .shown o₃]
      Late Gyre.Band.Engine.band H E ω F J name M (V ++ W.take i) (W.drop i) P s₀ s ∧ Valid H (name.rho, E name.rho) name.t m σ ∧
      (Gyre.Band.Engine.band.finish H (E name.rho) name.t (modq k.key.1) r (muOf H (.of (name.rho, E name.rho) name.t) m)).run =
        ([o₁, o₂, o₃, P.map (eval 0)], some σ) ∧ name.rho = k.2.2 ∧ name.t = image (E k.2.2) k.key := by
  obtain ⟨ω, h⟩ := Gyre.Band.Engine.Witness.armedAt H E roomyB k ∅ m
  obtain ⟨s, name, U, r, s1, os, σ, l, A, e₁, e₂, e₃⟩ := h _ (fun _ _ x => x) (.inl (listing_le roomyB.room _))
  obtain ⟨o₁, o₂, o₃, o₄, rfl⟩ : ∃ a b c d, os = [a, b, c, d] := by
    match os, A.four with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  obtain ⟨pth, y, f⟩ := Gyre.Band.Engine.Witness.set_path3 (p := bigB) H Gyre.Band.Engine.good rfl
    (.of (name.rho, E name.rho) name.t) name.t s1 m r False true (congrArg Prod.fst A.opens)
  rw [← A.node] at pth f
  obtain ⟨P, s₀, s', rfl, L⟩ := late (b := whole ω (.sign name 0 1) _) Gyre.Band.Engine.good roomyB.room.ok rfl hF.le d
    (by rw [card_union_of_disjoint d, hF, hJ]) rfl l A.keyed A.here A.locked (by simp) pth f i
  exact ⟨ω, name, _, _ :: U, r, o₁, o₂, o₃, P, σ, s₀, s', L, A.valid, e₃ ▸ A.opens, e₁, e₂⟩
theorem unexcused (hF : #F < p.T) (s : State p) (name) : ∃ m, ¬ Excused s F name m := by
  refine ⟨List.replicate ((s.said.map fun x => msgLen x.2.2).sum + 1) 0, ?_⟩
  rintro ⟨w, B, M', V', h⟩
  refine absurd (h.trans (card_le_card (t := F) fun j hj => ?_)) hF.not_ge
  simp only [mem_filter, mem_univ, true_and] at hj
  refine hj.2.elim id fun hj => ?_
  have := List.single_le_sum (l := s.said.map fun x => msgLen x.2.2) (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hj)
  simp [msgLen] at this
/-- Witness. Under a constant hash each part of the win holds at the end of such a run, for both circuits. -/
theorem winnableBeside (c : Out) (E) (F J : Finset (Fin 25)) (hF : #F = 8) (hJ : #J = 9) (d : Disjoint J F) :
    (∃ ω name M V W P σ s₀ s m, Late (p := big) gyre (fun _ => c) E ω F J name M V W P s₀ s ∧ W ≠ [] ∧
      Valid (fun _ => c) (name.rho, E name.rho) name.t m σ ∧ ¬ Excused s F name m) ∧
    ∃ ω name M V W P σ s₀ s m, Late (p := bigB) Gyre.Band.Engine.band (fun _ => c) E ω F J name M V W P s₀ s ∧ W ≠ [] ∧
      Valid (fun _ => c) (name.rho, E name.rho) name.t m σ ∧ ¬ Excused s F name m := by
  constructor
  · obtain ⟨ω, name, M, V, r, o₁, o₂, P, σ, s₀, s, L, v, -⟩ := signsBeside (fun _ => c) E (0, 0, 0) [] F J hF hJ d 0
    obtain ⟨m, hm⟩ := unexcused (p := big) (F := F) (by rw [hF]; decide) s name
    exact ⟨ω, name, M, _, _, P, σ, s₀, s, m, L, by simp, v, hm⟩
  · obtain ⟨ω, name, M, V, r, o₁, o₂, o₃, P, σ, s₀, s, L, v, -⟩ := signsBesideBand (fun _ => c) E (0, 0, 0) [] F J hF hJ d 0
    obtain ⟨m, hm⟩ := unexcused (p := bigB) (F := F) (by rw [hF]; decide) s name
    exact ⟨ω, name, M, _, _, P, σ, s₀, s, m, L, by simp, v, hm⟩
end Gyre.Adaptive.Witness
