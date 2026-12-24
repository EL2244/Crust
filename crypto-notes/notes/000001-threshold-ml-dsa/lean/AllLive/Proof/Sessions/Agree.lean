import AllLive.Proof.Sessions.Calls
import AllLive.Proof.Tools.Hide
/-! # Two ways to answer that agree on honest parties and on numbers below the cap give one run -/
noncomputable section
namespace AllLive.Proof
open Classical Common Common.Hop Function
variable {G : Setting} {Q α β : Type} {R : Q → Type}

/-- Each result of the code meets `P`. -/
structure KL (P : α → Prop) (p : KS G R α) : Prop where run : ∀ K, Leaves (fun r => P r.1) (p K)
namespace KL
variable {P : α → Prop} {P' : β → Prop}
theorem pure' {a : α} (h : P a) : KL P (pure a : KS G R α) := ⟨fun _ => h⟩
theorem bind {p : KS G R α} {f : α → KS G R β} (h : KL P p) (h' : ∀ a, P a → KL P' (f a)) : KL P' (p >>= f) :=
  ⟨fun K => leaves_bind (p := p K) (h.run K) fun r m => (h' r.1 m).run r.2⟩
theorem any (p : KS G R α) : KL (fun _ => True) p := ⟨fun _ => leaves_true _⟩
theorem next {p : KS G R α} {f : α → KS G R β} (h' : ∀ a, KL P' (f a)) : KL P' (p >>= f) := (any p).bind fun a _ => h' a
theorem map {p : KS G R α} {f : α → β} (h' : ∀ a, P' (f a)) : KL P' (f <$> p) := next fun a => pure' (h' a)
theorem up {p : Prog Q R α} (h : Leaves P p) : KL P (up p : KS G R α) := ⟨fun _ => leaves_bind h fun _ m => m⟩
theorem ite {p p' : KS G R α} {b : Prop} {_ : Decidable b} (h : b → KL P p) (h' : KL P p') : KL P (if b then p else p') := by
  split_ifs with c <;> [exact h c; exact h']
end KL
def Phase.tok : Phase G.r → Option (Tok G.r) | .committed a | .revealed a _ | .flagged a .. => some a | .spent => none
/-- Loaded parties and the parties of states are honest, and the numbers of states lie below the cap. -/
def Front.Sane (s : Front G) : Prop :=
  (∀ i, (s.loaded i).isSome → i ∉ G.C) ∧ ∀ e ∈ s.states, e.1 ∉ G.C ∧ ∀ a ∈ e.2.2.tok, a.n < G.qc
theorem Front.Sane.put {s : Front G} (h : s.Sane) (n : ℕ) {i : G.Party} (gid : Dig) {p : Phase G.r} (hi : i ∉ G.C)
    (hp : ∀ a ∈ p.tok, a.n < G.qc) : (s.put n i gid p).Sane :=
  ⟨h.1, fun e m => (List.mem_or_eq_of_mem_set m).elim (h.2 e) fun c => c ▸ ⟨hi, hp⟩⟩
theorem Front.Sane.push {s : Front G} (h : s.Sane) {i : G.Party} (gid : Dig) {p : Phase G.r} (hi : i ∉ G.C)
    (hp : ∀ a ∈ p.tok, a.n < G.qc) : Front.Sane { s with states := s.states ++ [(i, gid, p)] } :=
  ⟨h.1, fun e m => (List.mem_append.1 m).elim (h.2 e) fun c => List.mem_singleton.1 c ▸ ⟨hi, hp⟩⟩
/-- A state keeps the number under which it was made. -/
structure Sim.Numbers (m : Sim G R) : Prop where
  close : ∀ b g i n, Leaves (fun o => ∀ a ∈ o, a.n = n) (m.close b g i n)
  shown : ∀ a, Leaves (·.n = a.n) (m.shown a)
theorem step_sane {m : Sim G R} (hm : m.Numbers) (b x) {s : Front G} (h : s.Sane) : KL (·.2.Sane) (step m b x s) := by
  have none' {p : Tok G.r → Prop} : ∀ a ∈ (Phase.spent : Phase G.r).tok, p a := fun _ m => nomatch m
  cases x with
  | deal ek => rw [step]; exact .ite (fun _ => .pure' h) (.ite (fun _ => .map fun _ => h) (.pure' h))
  | load i p =>
    rw [step]; split
    · refine .ite (fun c => .map fun gid => ⟨fun j m => ?_, h.2⟩) (.pure' h)
      by_cases e : j = i
      · exact e ▸ c.1
      · exact h.1 j (by simpa [update_of_ne e] using m)
    · exact .pure' h
  | commit i =>
    rw [step]; split
    · rename_i gid e
      have hi := h.1 i (by simp [e])
      refine .ite (fun c => .bind (.up (hm.close ..)) fun o ho => ?_) (.pure' h)
      cases o with
      | none => exact .pure' (h.push _ hi none')
      | some a => exact .next fun _ => .pure' (h.push _ hi fun a' m => by cases m; exact ho a rfl ▸ c)
    · exact .pure' h
  | reveal n ctx msg cms sum =>
    rw [step]; split
    · rename_i i gid a e
      have ⟨hi, ha⟩ := h.2 _ (List.mem_of_getElem? e)
      refine .ite (fun _ => .ite (fun _ => .next fun _ => .next fun _ => .bind (.up (hm.shown _)) fun a' e' => .next fun _ =>
        .pure' (h.put n gid (p := .revealed a' _) hi fun a'' m => ?_)) (.pure' (h.put _ _ hi none'))) (.pure' h)
      cases m; exact e' ▸ ha a rfl
    · exact .pure' h
  | flag n sds =>
    rw [step]; split
    · rename_i i gid a _ e
      have ⟨hi, ha⟩ := h.2 _ (List.mem_of_getElem? e)
      refine .next fun _ => .ite (fun _ => .next fun _ => .next fun _ => .next fun _ => .next fun o => ?_) (.pure' (h.put _ _ hi none'))
      cases o with
      | none => exact .pure' (h.put _ _ hi none')
      | some u => exact .next fun _ => .pure' (h.put n gid (p := .flagged a ..) hi ha)
    · exact .pure' h
  | respond n want =>
    rw [step]; split
    · rename_i i gid _ _ _ _ _ e
      have hi := (h.2 _ (List.mem_of_getElem? e)).1
      exact .ite (fun _ => .next fun _ => .pure' (h.put _ _ hi none')) (.pure' (h.put _ _ hi none'))
    · exact .pure' h

structure Agree (m m' : Sim G R) (b b' : Fixed G) : Prop where
  k : b.k = b'.k
  ek : b.ek = b'.ek
  key : ∀ i j, i ∈ G.C ∨ j ∈ G.C → b.key i j = b'.key i j
  h : m.h b = m'.h b'
  f : m.f = m'.f
  close : ∀ gid i n, i ∉ G.C → n < G.qc → m.close b gid i n = m'.close b' gid i n
  shown : m.shown = m'.shown
  test : ∀ gid i a lb, i ∉ G.C → a.n < G.qc → m.test b gid i a lb = m'.test b' gid i a lb
  mask : ∀ i, i ∉ G.C → m.mask b i = m'.mask b' i
variable {m m' : Sim G R} {b b' : Fixed G} (e : Agree m m' b b')
include e
theorem Agree.onF (p : P α) : onF m p = onF m' p := by funext K; simp only [Proof.onF, e.f]
theorem Agree.step (x) {s : Front G} (h : s.Sane) : step m b x s = step m' b' x s := by
  have a : ask m b = ask m' b' := by funext x K; simp only [ask, e.h]
  have n : noted m b = noted m' b' := by funext x d K; simp only [noted, e.h]
  have o : opens m b = opens m' b' := by funext g j sd K; simp only [opens, e.h]
  have k : known m b = known m' b' := by
    funext i lb k; unfold known; congr 2; funext j
    split_ifs with c <;> [rw [a, e.key i j (.inr c)]; rfl]
  have d : dealing m b = dealing m' b' := by
    funext ek; unfold dealing; simp only [a, e.k]; congr 2; funext i; congr 1; funext c
    split_ifs with c
    · rw [show b.key i = b'.key i from funext fun j => e.key i j (.inl c), e.k]
    · rfl
  cases x with
  | deal ek => simp only [Proof.step, d, e.ek]
  | load i p => simp only [Proof.step, a]
  | commit i =>
    rw [Proof.step, Proof.step]; split
    · rename_i gid c
      split_ifs with l <;> [rw [e.close _ _ _ (h.1 i (by simp [c])) l]; rfl]
    · rfl
  | reveal _ ctx msg cms sum => simp only [Proof.step, n, e.onF, e.shown, e.k]
  | flag _ sds =>
    rw [Proof.step, Proof.step]; split
    · rename_i i gid t _ c
      have ⟨hi, ha⟩ := h.2 _ (List.mem_of_getElem? c)
      simp only [a, n, o, e.k, e.f, fun lb => e.test gid i t lb hi (ha t rfl)]
    · rfl
  | respond _ want =>
    rw [Proof.step, Proof.step]; split
    · rename_i i gid _ _ _ _ _ c
      simp only [k, e.k, e.mask i (h.2 _ (List.mem_of_getElem? c)).1]
    · rfl
/-- The two runs from one sane state. -/
theorem Agree.run (hm : m.Numbers) (sharp : Bool) (p : Prog _ (Reply G) Output) {s : Front G} (K : Kept G) (h : s.Sane) :
    (p.serve (reply m) (b, s, K) >>= fun r => final m sharp r.1 r.2) =
      p.serve (reply m') (b', s, K) >>= fun r => final m' sharp r.1 r.2 := by
  induction p using Prog.induction_do generalizing s K with
  | hp a => simp only [serve_pure, pure_bind, final, e.onF, e.k]
  | hs γ l c ih => exact congrArg (Prog.draw l) (funext fun y => ih y K h)
  | hc x c ih =>
    simp only [serve_seq, serve_call, LawfulMonad.bind_assoc] at ih ⊢
    rcases x with (y | x) | x
    · simp only [reply, bind_map_left, e.f, ih _ K h]
    · simp only [reply, bind_map_left, e.h, ih _ K h]
    · simp only [reply, bind_map_left, ← e.step x h]
      exact bind_leaves ((step_sane hm b x h).run K) fun r m => ih _ _ m
omit e in
theorem sane_start : Front.Sane (G := G) ⟨false, none, fun _ => none, [], []⟩ := ⟨fun _ m => (nomatch m), fun _ m => (nomatch m)⟩

/-! ## The games in which a state reads under its token -/
omit e
theorem numbers_tokened (tok : Token G) (keyed : Bool) : (tokened tok keyed).Numbers :=
  ⟨fun _ _ _ _ => leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun o _ => by
    cases o with
    | none => exact fun _ m => nomatch m
    | some y => exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ =>
        leaves_bind (leaves_true _) fun _ _ a m => by cases m; rfl, fun _ => rfl⟩
theorem leaves_via {Q' : Type} {R' : Q' → Type} {P : α → Prop} {p : Prog Q R α} (r : (x : Q) → Prog Q' R' (R x)) (h : Leaves P p) :
    Leaves P (p.via r) := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact leaves_bind (leaves_true (r x)) fun y _ => ih y (h y)
theorem Sim.Numbers.via {Q' : Type} {R' : Q' → Type} {m : Sim G R} (h : m.Numbers) (r : (x : Q) → Prog Q' R' (R x)) :
    (m.via r).Numbers := ⟨fun _ _ _ _ => leaves_via r (h.close ..), fun _ => leaves_via r (h.shown _)⟩
/-- A token that makes two calls at most for each use, under a route that makes one marked call at most. -/
theorem few_tokened {tok : Token G} (ht : ∀ b g i n fr u, Law.Calls (fun _ => true) (tok b g i n fr u) 2) {c : Q → Bool}
    {r : (z : Low G) → Prog Q R z.Ans} (hr : ∀ z, Law.Calls c (r z) 1) : ((tokened tok false).via r).Few c := by
  have v {γ : Type} {p : L G γ} {n : ℕ} (h : Law.Calls (fun _ => true) p n) : Law.Calls c (p.via r) n := by
    have := calls_via (k := 1) h hr; rwa [one_mul] at this
  have K : G.r.padDraws ≤ G.r.K + 1 := by unfold Row.padDraws; omega
  refine ⟨fun b w x => v ?_, fun y => v (calls_one _), fun b g i n => v ?_, fun a => trivial, fun b g i a lb => v ?_,
    fun b i s lb k x K => v ?_⟩
  · cases x <;> first | exact Law.calls_mono (calls_one _) one_le_two | exact calls_ite trivial (Law.calls_mono (calls_one _) one_le_two)
  · refine calls_le (n := 0) (calls_sample _) (fun _ => calls_add (calls_map _ (calls_each fun _ => calls_map _ (ht ..))) fun _ =>
      calls_elim trivial fun _ => calls_add (ht ..) fun _ => calls_add (calls_one _) fun _ =>
        calls_add (m := 0) (calls_each fun _ => calls_one _) fun _ => trivial) (by omega)
  · exact calls_le (calls_each fun _ => calls_map _ (ht ..)) (fun _ => calls_add (m := 0) (ht ..) fun _ => trivial) (by omega)
  · exact Law.calls_mono (calls_map _ (calls_each (n := 1) fun _ => calls_ite (calls_one _) trivial)) (by omega)
end AllLive.Proof
