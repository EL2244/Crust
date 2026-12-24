import MoulinHelped.Sealed.Keys.Witness
import MoulinHelped.Sealed.Witness.Eval
/-! # The game and the network at a fixed table whose halves of pair keys are 0 -/
noncomputable section
namespace MoulinHelped.Sealed.Keys.Seen
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority
open MoulinHelped.Sessions (types pairOf)
open Common.Hop (fixed_bind)
variable {G : Setup} {α β : Type} {W : Wire G}

theorem lookup_mem {γ δ : Type} [BEq γ] [LawfulBEq γ] {l : List (γ × δ)} {a b} (h : l.lookup a = some b) : (a, b) ∈ l := by
  obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 h; rw [e]; simp
abbrev Tables (G : Setup) := (z : Oracle G) → Oracle.Ans G z
/-- The part of the table that Sealed/Layer reads. -/
abbrev inner (o : Tables G) : Sealed.Seen.Tables G := fun z => o (.inl z)
def Flat (o : Tables G) : Prop := ∀ k a b h, o (.inr (.half k a b h)) = 0
/-- The ciphertext that each draw gives. -/
def ct₀ : Ct := (unif Ct).support_nonempty.some
def Plain (z : Vault G) : Prop := ∀ y ∈ z.made, y.2 = ct₀
variable (o : Tables G)
def link (i : Party G) : (x : Oracle G ⊕ Kem G) → Vault G → Prog (Oracle G) (Oracle.Ans G) (Two (Oracle.Ans G) Kem.Ans x × Vault G)
  | .inl x, z => (·, z) <$> call x
  | .inr x, z => x.serve (some i) z
/-- Code of party i at the table, from a state of the KEM. -/
def did (i : Party G) (p : Real G α) (z : Vault G) : α × Vault G := eval o (p.serve (link i) z)
theorem did_bind (i) (p : Real G α) (f : α → Real G β) (z) : did o i (p >>= f) z = did o i (f (did o i p z).1) (did o i p z).2 := by
  unfold did; exact (congrArg _ (Prog.serve_bind ..)).trans (eval_bind ..)
/-- The code gives a at each plain state, and leaves a plain state. -/
def Gives (i : Party G) (p : Real G α) (a : α) : Prop := ∀ z, Plain z → (did o i p z).1 = a ∧ Plain (did o i p z).2
variable {o} {i : Party G}
theorem Gives.pure (a : α) : Gives o i (pure a) a := fun _ h => ⟨rfl, h⟩
theorem Gives.bind {p : Real G α} {f : α → Real G β} {a b} (h : Gives o i p a) (h' : Gives o i (f a) b) : Gives o i (p >>= f) b := fun z u => by
  rw [did_bind, (h z u).1]; exact h' _ (h z u).2
theorem Gives.bind' {p : Real G α} {f : α → Real G β} {b} (h : ∀ z, Plain z → Plain (did o i p z).2) (h' : ∀ a, Gives o i (f a) b) : Gives o i (p >>= f) b :=
  fun z u => by rw [did_bind]; exact h' _ _ (h z u)
theorem gives_point (x : Point G) : Gives o i (point x) (o (.inl (.inr x))) := fun _ h => ⟨rfl, h⟩
theorem gives_more (x : More G) : Gives o i (more x) (o (.inr x)) := fun _ h => ⟨rfl, h⟩
theorem secret_plain (j c z) (h : Plain z) : Plain (did o i (kem (.secret j c)) z).2 := by
  have : (did o i (kem (.secret j c)) z).2 = (eval o ((Kem.secret j c).serve (some i) z : Prog (Oracle G) (Oracle.Ans G) _)).2 :=
    congrArg Prod.snd (eval_bind ..)
  rw [this, Kem.serve]; split_ifs
  · rw [eval_map]; exact h
  · exact h
theorem gives_encaps (j m) : Gives o i (kem (.encaps j m)) ct₀ := fun z h => by
  have e : eval o ((z.made.lookup (j, m)).elim (sample (unif Ct)) Pure.pure : Prog (Oracle G) (Oracle.Ans G) Ct) = ct₀ := by
    cases u : z.made.lookup (j, m) with
    | none => rfl
    | some c => exact h _ (lookup_mem u)
  have : did o i (kem (.encaps j m)) z = (ct₀, { z with made := ((j, m), ct₀) :: z.made, knows := (some i, j, ct₀) :: z.knows }) := by
    show eval o ((Kem.encaps j m).serve (some i) z >>= _) = _
    rw [eval_bind]; unfold Kem.serve; rw [eval_map, e]; rfl
  rw [this]
  exact ⟨rfl, fun y u => (List.mem_cons.1 u).elim (· ▸ rfl) (h y)⟩
theorem gives_lift (p : Prog (Sealed.Oracle G) (Sealed.Oracle.Ans G) α) :
    Gives o i (p.via fun z => .ask (.inl (.inl z)) .ret) (eval (inner o) p) := fun z h => by
  have : did o i (p.via fun z => .ask (.inl (.inl z)) .ret) z = (eval (inner o) p, z) := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact ih _
    | ask x k ih => exact ih _
  rw [this]; exact ⟨rfl, h⟩
theorem gives_key (f : Flat o) (j h) : Gives o i (keyOf i 0 j h) 0 := by
  cases h with
  | none => exact .pure _
  | some h =>
    refine .bind' (secret_plain _ _) fun k => (gives_more _).bind (.bind' (secret_plain _ _) fun k' => (gives_more _).bind ?_)
    rw [f, f]; exact .pure _
theorem gives_keys (f : Flat o) (κ : Ring G) (l : List (Party G)) :
    Gives o i (l.mapM fun j => (j, ·) <$> keyOf i 0 j (κ j)) (l.map (·, 0)) := by
  induction l with
  | nil => exact .pure _
  | cons j l ih => rw [List.mapM_cons]; exact Gives.bind (Gives.bind (gives_key f j _) (.pure _)) (ih.bind (.pure _))
variable (o i) in
/-- The answers to party i, whose spare keys and hedge are 0. -/
def wishes : (x : Wish G) → x.Ans
  | .old _ x => eval (inner o) (x.real i 0 0)
  | .cts c => o (.inr (.cts c))
  | .send .. => ct₀
  | .flow j _ rid out => let rk : Dig := o (.inl (.inr (.keyed 0 (.run rid (pairOf i j)))))
    if out then o (.inl (.inr (.streams rk i j))) else o (.inl (.inr (.streams rk j i)))
  | .wide s th => wideOf (o (.inr (.wide (eval (inner o) ((Want.seeds s th).real i 0 0) 0))))
theorem gives_wish (f : Flat o) (x : Wish G) : Gives o i (x.real i 0 0) (wishes o i x) := by
  cases x with
  | old κ x =>
    refine (gives_keys f κ _).bind ?_
    have : (fun j => (((peers i x).map (·, (0 : Dig))).lookup j).getD 0) = 0 := funext fun j => by
      cases u : ((peers i x).map (·, (0 : Dig))).lookup j with
      | none => rfl
      | some c => obtain ⟨_, -, e⟩ := List.mem_map.1 (lookup_mem u); cases e; rfl
    rw [this]; exact gives_lift _
  | cts c => exact gives_more _
  | send s t j => exact Gives.bind ((gives_point _).bind (gives_point _)) ((gives_more _).bind (gives_encaps _ _))
  | flow j h rid out => refine (gives_key f j h).bind ((gives_point _).bind ?_); cases out <;> exact gives_point _
  | wide s th => exact Gives.bind ((gives_point _).bind (gives_point _)) ((gives_point _).bind ((gives_more _).bind (.pure _)))
theorem gives_acts (f : Flat o) (p : Acts G α) : Gives o i (p.via (Wish.real i 0 0)) (eval (wishes o i) p) := by
  induction p with
  | ret a => exact .pure _
  | draw q k ih => exact ih _
  | ask x k ih => exact (gives_wish f x).bind (ih _)
theorem eval_old (κ : Ring G) (l) (p : Steps G α) : eval (wishes o i) (old κ p) = eval (Sealed.Seen.wants (inner o) i (l, 0, 0)) p := eval_via ..

variable (o)
def ran (p : Net W α) (c : Config (layered W)) : α × Config (layered W) := eval o (p.serve (model W).answer c)
theorem ran_pure (a : α) (c) : ran o (pure a : Net W α) c = (a, c) := rfl
theorem ran_bind (p : Net W α) (f : α → Net W β) (c) : ran o (p >>= f) c = ran o (f (ran o p c).1) (ran o p c).2 := by
  unfold ran; exact (congrArg _ (Prog.serve_bind ..)).trans (eval_bind ..)
theorem ran_then {p : Net W α} {f : α → Net W β} {c a c'} (h : ran o p c = (a, c')) : ran o (p >>= f) c = ran o (f a) c' := by rw [ran_bind, h]
theorem ran_map (f : α → β) (p : Net W α) (c) : ran o (f <$> p) c = (f (ran o p c).1, (ran o p c).2) := ran_bind o p _ c
theorem ran_oracle (x : Oracle G) (c) : ran o (.ask (.oracle x) .ret : Net W _) c = (o x, c) := rfl
theorem ran_each {n : ℕ} {f : Fin n → Net W α} {v : Fin n → α} {c} (h : ∀ i, ran o (f i) c = (v i, c)) : ran o (each n f) c = (v, c) := by
  induction n with
  | zero => exact Prod.ext (Subsingleton.elim _ _) rfl
  | succ n ih => rw [each_succ, ran_then o (h 0), ran_then o (ih fun i => h i.succ), ran_pure]; exact congrArg (·, c) (Fin.cons_self_tail v)
/-- Nobody is corrupt, all spare keys and hedges are 0, and the state of the KEM is plain. -/
structure Clear (c : Config (layered W)) : Prop where
  (clean : ∀ i, ¬ c.log.Corrupt i) (zero : ∀ i, (c.state i).1 = (0, 0)) (plain : Plain c.shared)
def stepAt (c : Config (layered W)) (i : Party G) (x : Command (types G Unit) ⊕ Order G) : Said G × Desk G :=
  eval (wishes o i) ((c.state i).2.step i W x)
variable {o}
theorem answer_step (f : Flat o) {c : Config (layered W)} (h : Clear c) {i run x} (h' : x.isLeft → ∀ t, ¬ c.log.Started i run t) :
    ∃ z, Plain z ∧ eval o ((model W).answer (.step i run x) c) = (some (stepAt o c i x |>.1, []),
      ⟨c.log.add (.step i run x (stepAt o c i x).1 []), update c.state i ((0, 0), (stepAt o c i x).2), z⟩) := by
  obtain ⟨e, p⟩ := (gives_acts (i := i) f ((c.state i).2.step i W x)).bind (f := fun y => Pure.pure ((y.1, ([] : List (Note (types G Unit)))), (c.state i).1, y.2))
    (.pure _) c.shared h.plain
  refine ⟨_, p, ?_⟩
  rw [Model.answer, if_pos ⟨h.clean i, trivial, h'⟩, eval_bind, eval_bind]
  have : eval o (((layered W).step i run x () (c.state i)).serve ((layered W).link c.log.Corrupt i) c.shared) =
      did o i (((c.state i).2.step i W x).via (Wish.real i 0 0) >>= fun y => Pure.pure ((y.1, []), (c.state i).1, y.2)) c.shared := by
    show eval o (((fun y => ((y.1, []), (c.state i).1, y.2)) <$> ((c.state i).2.step i W x).via (Wish.real i (c.state i).1.1 (c.state i).1.2)).serve _ _) = _
    rw [h.zero i]
    rw [show (layered W).link c.log.Corrupt i = link i from funext fun x => by cases x <;> rfl]; rfl
  erw [this]
  rw [show did o i _ c.shared = (_, _) from Prod.ext e rfl, h.zero i]
  dsimp only [eval_pure, stepAt]; congr!
theorem ran_tell (f : Flat o) {c : Config (layered W)} (h : Clear c) {i run x} (h' : x.isLeft → ∀ t, ¬ c.log.Started i run t) :
    ∃ z, Plain z ∧ ran o (tell W i run x) c = ((stepAt o c i x).1,
      ⟨c.log.add (.step i run x (stepAt o c i x).1 []), update c.state i ((0, 0), (stepAt o c i x).2), z⟩) := by
  obtain ⟨z, p, e⟩ := answer_step f h h'
  exact ⟨z, p, (eval_bind ..).trans (by rw [e]; rfl)⟩
theorem Clear.step {c : Config (layered W)} (h : Clear c) (i run x y d) {z} (p : Plain z) :
    Clear ⟨c.log.add (.step i run x y []), update c.state i ((0, 0), d), z⟩ :=
  ⟨fun j u => h.clean j (by simpa [Log.Corrupt, Log.add] using u), fun j => by
    by_cases u : j = i
    · subst u; dsimp only; rw [update_self]
    · dsimp only; rw [update_of_ne u]; exact h.zero j, p⟩
/-- Machines step one after another. -/
theorem ran_tells (f : Flat o) {n : ℕ} (e : Fin n → Party G) (inj : Injective e) (run : ℕ) (x : Fin n → Command (types G Unit) ⊕ Order G) (g : Said G → α)
    (c : Config (layered W)) (h : Clear c) (h' : ∀ j, (x j).isLeft → ∀ t, ¬ c.log.Started (e j) run t) :
    ∃ c', ran o (each n fun j => g <$> tell W (e j) run (x j)) c = (fun j => g (stepAt o c (e j) (x j)).1, c') ∧ Clear c' ∧ c'.log.pub = c.log.pub ∧
      c'.log.events = (List.ofFn fun j => Event.step (e j) run (x j) (stepAt o c (e j) (x j)).1 []).reverse ++ c.log.events ∧
      (∀ j, (c'.state (e j)).2 = (stepAt o c (e j) (x j)).2) ∧ ∀ i, (∀ j, e j ≠ i) → c'.state i = c.state i := by
  induction n generalizing c with
  | zero => exact ⟨c, Prod.ext (Subsingleton.elim _ _) rfl, h, rfl, rfl, nofun, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨z, pz, r₀⟩ := ran_tell f h (h' 0)
    let c₁ : Config (layered W) := ⟨c.log.add (.step (e 0) run (x 0) (stepAt o c (e 0) (x 0)).1 []),
      update c.state (e 0) ((0, 0), (stepAt o c (e 0) (x 0)).2), z⟩
    have ne (j : Fin n) : e j.succ ≠ e 0 := fun u => Fin.succ_ne_zero j (inj u)
    have same (j : Fin n) : stepAt o c₁ (e j.succ) (x j.succ) = stepAt o c (e j.succ) (x j.succ) := by
      simp only [stepAt, c₁, update_of_ne (ne j)]
    obtain ⟨c', r, cl, p, ev, st, off⟩ := ih (fun j => e j.succ) (fun _ _ u => Fin.succ_injective _ (inj u)) (fun j => x j.succ) c₁
      (h.step _ _ _ _ _ pz) fun j l t ⟨y, n, u⟩ => by
        rcases List.mem_cons.1 u with u | u
        · exact ne j (by injection u)
        · exact h' _ l t ⟨y, n, u⟩
    refine ⟨c', ?_, cl, p, ?_, fun j => ?_, fun i u => ?_⟩
    · rw [each_succ, ran_bind, ran_map, r₀, ran_then o r, ran_pure]
      refine congrArg (·, c') (funext fun j => ?_)
      refine Fin.cases rfl (fun j => ?_) j
      simp only [Fin.cons_succ, same]
    · rw [ev, List.ofFn_succ, List.reverse_cons, List.append_assoc]; simp only [same]; rfl
    · refine Fin.cases ?_ (fun j => ?_) j
      · rw [off _ fun j => ne j]; simp only [c₁, update_self]
      · rw [st, same]
    · rw [off _ fun j => u j.succ]; exact update_of_ne (u 0).symm ..
/-- The number that the event adds to the ages of j under rid. -/
def aged (j : Party G) (rid : Dig) (i : Party G) (y : Said G) : Option ℕ := if i = j then (y.mark.filter (·.2.1 = rid)).map (·.2.2) else none
theorem ages_cons (w : Log (layered W)) (i run x y n j rid) : ages (w.add (.step i run x y n)) j rid = (aged j rid i y).toList ++ ages w j rid := by
  obtain ⟨_, _, _ | ⟨_, r, k⟩, _⟩ := y
  · simp [ages, Log.add, aged]
  · by_cases u : i = j <;> by_cases v : r = rid <;> simp [ages, Log.add, aged, u, v, Option.filter]
theorem ages_round {n : ℕ} (e : Fin n → Party G) (inj : Injective e) (w w' : Log (layered W)) (run) (x : Fin n → Command (types G Unit) ⊕ Order G) (y : Fin n → Said G)
    (ev : w'.events = (List.ofFn fun j => Event.step (e j) run (x j) (y j) []).reverse ++ w.events) (rid) :
    (∀ j, ages w' (e j) rid = (((y j).mark.filter (·.2.1 = rid)).map (·.2.2)).toList ++ ages w (e j) rid) ∧ ∀ i, (∀ j, e j ≠ i) → ages w' i rid = ages w i rid := by
  induction n generalizing w with
  | zero => exact ⟨nofun, fun i _ => by unfold ages; rw [ev]; rfl⟩
  | succ n ih =>
    obtain ⟨a, b⟩ := ih (fun j => e j.succ) (fun _ _ u => Fin.succ_injective _ (inj u)) (w.add (.step (e 0) run (x 0) (y 0) [])) (fun j => x j.succ) (fun j => y j.succ)
      (by rw [ev, List.ofFn_succ, List.reverse_cons, List.append_assoc]; rfl)
    have ne (j : Fin n) : e j.succ ≠ e 0 := fun u => Fin.succ_ne_zero j (inj u)
    refine ⟨fun j => ?_, fun i u => by rw [b _ fun j => u j.succ, ages_cons, aged, if_neg (u 0)]; rfl⟩
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [b _ ne, ages_cons, aged, if_pos rfl]
    · rw [a, ages_cons, aged, if_neg (ne j).symm]; rfl
theorem play_mem (hC : G.corrupt = ∅) (p : Net W α) :
    ran o p ⟨⟨([], ()), []⟩, fun _ => ((0, 0), {}), {}⟩ ∈ (fixed o ((model W).play G.corrupt fun _ => p)).support := by
  rw [Model.play, fixed_bind]
  refine (PMF.mem_support_bind_iff ..).2 ⟨(([], ()), fun _ => ((0, 0), {}), {}), ?_, by rw [hC, toList_empty]; exact Sealed.Seen.eval_mem o _⟩
  refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
  exact (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩
theorem clear_start : Clear (W := W) ⟨⟨([], ()), []⟩, fun _ => ((0, 0), {}), {}⟩ := ⟨nofun, fun _ => rfl, nofun⟩
end MoulinHelped.Sealed.Keys.Seen
