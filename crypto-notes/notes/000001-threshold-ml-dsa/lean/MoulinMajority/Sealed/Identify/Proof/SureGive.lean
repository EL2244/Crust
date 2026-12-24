import MoulinMajority.Sealed.Identify.Proof.SureBase
/-! # Moves of the machines, and one round of inputs -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sessions (types Mac pairOf mine Shares Batch Phase answered holding)
open MoulinMajority.Sealed.Seen (wants stepAt markAt echoAt dueAt)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : World D} {m : Held G} {z z' : St D} {t : Task G} {h : Record G} {e : Seat G} {dec : Reader G} {c : Party G → ℕ}
section
variable {o : Table G}
theorem eval_on {c : Config (layered D)} {i run x} (h : ¬ c.log.Corrupt i) (h' : x.isLeft → ∀ t, ¬ c.log.Started i run t) :
    eval o ((model D).answer (.step i run x) c) = (some ((stepAt o c i x).1, []),
      ⟨c.log.add (.step i run x (stepAt o c i x).1 []), update c.state i ((c.state i).1, (stepAt o c i x).2), ()⟩) := by
  rw [Model.answer, if_pos ⟨h, trivial, h'⟩, eval_bind, eval_bind, Seen.eval_link, eval_map, eval_via]
  dsimp only [eval_pure, stepAt]; unfold wants; congr!
theorem does_on {i run x} (h : ¬ z.1.log.Corrupt i) (h' : x.isLeft → ∀ t, ¬ z.1.log.Started i run t) :
    does o (.step i run x) z = (some ((stepAt o z.1 i x).1, []),
      ⟨z.1.log.add (.step i run x (stepAt o z.1 i x).1 []), update z.1.state i ((z.1.state i).1, (stepAt o z.1 i x).2), ()⟩, z.2) := by
  unfold does; rw [eval_on h h']
/-- A move changes nothing, or it is one step of a machine that is not corrupt. -/
theorem does_cases (x) (z : St D) : (does o x z).2 = z ∨ ∃ i run y, x = .step i run y ∧ ¬ z.1.log.Corrupt i ∧ (does o x z).2 =
    (⟨z.1.log.add (.step i run y (stepAt o z.1 i y).1 []), update z.1.state i ((z.1.state i).1, (stepAt o z.1 i y).2), ()⟩, z.2) := by
  cases x with
  | oracle x => exact .inl rfl
  | step i run y =>
    by_cases u : ¬ z.1.log.Corrupt i ∧ (y.isLeft → ∀ t, ¬ z.1.log.Started i run t)
    · exact .inr ⟨i, run, y, rfl, u.1, by rw [does_on u.1 u.2]⟩
    · refine .inl ?_
      unfold does; rw [Model.answer, if_neg fun v => u ⟨v.1, v.2.2⟩]; rfl
  | corrupt i =>
    refine .inl ?_
    unfold does; rw [Model.answer, if_neg fun v => v.1]; rfl
  | ideal c x => exact x.elim
theorem noDraw_real (i : Party G) (keys hedge) (x : Want G) : NoDraw (x.real i keys hedge) := by
  have a (x : Point G) : Sessions.Still (at' x) := ⟨fun _ => trivial⟩
  have l {γ δ : Type} (f : γ → Prog (Oracle G) (Oracle.Ans G) δ) (u : ∀ y, Sessions.Still (f y)) (l : List γ) : Sessions.Still (l.mapM f) :=
    ⟨noDraw_mapM (fun y => (u y).1) l⟩
  refine Sessions.Still.out ?_
  cases x with
  | ora z => exact ⟨fun _ => trivial⟩
  | hash | pub | runKey | tag => exact a _
  | nonce => exact (a _).bind fun _ => a _
  | seeds => exact (a _).bind fun _ => (a _).bind fun _ => a _
  | check | expects => exact (a _).map _
  | due => rw [Want.real]; exact Sessions.Still.map _ (l _ (fun _ => by exact a _) _)
  | close l' v s last m =>
    rw [Want.real]
    refine Sessions.Still.bind (l _ (fun _ => by exact a _) _) fun _ => Sessions.Still.bind (l _ (fun _ => by exact a _) _) fun _ => ?_
    cases last
    · exact (Sessions.Still.ret _).bind fun _ => (a _).bind fun _ => .ret _
    · exact Sessions.Still.bind (l _ (fun _ => by exact a _) _) fun _ => (a _).bind fun _ => .ret _
theorem noDraw_link (bad i) {p : Prog (Oracle G) (Oracle.Ans G) α} (h : NoDraw p) (u : (layered D).Shared) :
    NoDraw ((onOracles p).serve ((layered D).link bad i) u) := by
  induction p with
  | ret a => exact trivial
  | draw q k ih => exact h.elim
  | ask x k ih => exact fun v => ih v (h v)
theorem fixed_answer (x) (c : Config (layered D)) : fixed o ((model D).answer x c) = .pure (eval o ((model D).answer x c)) := by
  cases x with
  | oracle x => rfl
  | step i run y =>
    rw [Model.answer]
    split
    · have unit {β} (k : Unit → Prog (Oracle G) (Oracle.Ans G) β) (u : NoDraw (k ())) :
          fixed o (sample (.pure ()) >>= k) = .pure (eval o (sample (.pure ()) >>= k)) := (PMF.pure_bind () _).trans (Hop.fixed_eval o u)
      exact unit _ (Hop.noDraw_bind (noDraw_link _ _ (Hop.noDraw_map _ (Hop.noDraw_via (still_desk ..).1 (noDraw_real i _ _))) _) fun _ => trivial)
    · rfl
  | corrupt i => rfl
  | ideal c x => exact x.elim
end
theorem base_steady : Steady w.o (Base w (D := D)) := by
  refine ⟨fun x z b => ?_, fun _ _ b => ⟨b.pub, b.bad, b.st, b.kept⟩⟩
  obtain e | ⟨i, run, y, -, -, e⟩ := does_cases (o := w.o) x z <;> rw [e]
  · exact b
  refine ⟨b.pub, fun j => Iff.trans (by simp [Log.Corrupt, Log.add]) (b.bad j), fun j => ?_, b.kept⟩
  by_cases u : j = i
  · subst u; dsimp only; rw [update_self]; exact b.st j
  · dsimp only; rw [update_of_ne u]; exact b.st j
/-- A step keeps each process to which it gives no input. -/
theorem step_keeps (g : (x : Want G) → x.Ans) {d : Desk G V} {i l x p a} (ha : d.procs p = some a) (u : ∀ y, x ≠ .inr (.give p y)) :
    (eval g (d.step i D l x)).2.procs p = some a := by
  rcases x with x | ⟨q, t, s⟩ | ⟨q, q'⟩ | ⟨q, y⟩
  · cases x <;> exact ha
  · rw [Desk.step]; split
    · rename_i v
      have : p ≠ q := fun e => by rw [e, v.1] at ha; cases ha
      rw [eval_map]; exact (update_of_ne this ..).trans ha
    · exact ha
  · rw [Desk.step, eval_pure]; dsimp only; split
    · rename_i v
      have : p ≠ q' := fun e => by rw [e, v] at ha; cases ha
      exact (update_of_ne this ..).trans ha
    · exact ha
  · have : p ≠ q := fun e => u y (by rw [e])
    rw [Desk.step]; split
    · rw [eval_bind]; split
      · exact (update_of_ne this ..).trans ha
      · exact ha
    · exact ha
theorem does_keeps {o : Table G} {x j p a} (ha : proc z j p = some a) (u : ∀ run y, x ≠ .step j run (.inr (.give p y))) : proc (does o x z).2 j p = some a := by
  obtain e | ⟨i, run, y, rfl, -, e⟩ := does_cases (o := o) x z <;> rw [e]
  · exact ha
  by_cases v : j = i
  · subst v; unfold proc; dsimp only; rw [update_self]; exact step_keeps _ ha fun y' e' => u run y' (by rw [e'])
  · unfold proc; dsimp only; rw [update_of_ne v]; exact ha
/-- The cheaters leave held processes as they are. -/
theorem free_proc (b : Base w z) (f : Free w.o m z z') {j p a} (hp : (j, p) ∈ m.procs) (hj : j ∉ G.corrupt) (ha : proc z j p = some a) : proc z' j p = some a := by
  induction f with
  | refl => exact ha
  | tail _ h ih => obtain ⟨x, u, rfl⟩ := h; exact does_keeps ih fun run y e => u (by rw [e]; exact hp)
theorem serve_then {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (f : α → Prog Q R β) (s : σ) :
    (p >>= f).serve h s = p.serve h s >>= fun r => (f r.1).serve h r.2 := Prog.serve_bind ..
theorem free_of_calls {o : Table G} {p : Prog (Threshold.Move (layered D)) Threshold.Move.Reply α} (hp : Law.Calls (fun x => decide (m.Holds x)) p 0) :
    ∀ r ∈ (fixed o (p.serve (model D).answer z.1)).support, Free o m z (r.2, z.2) := by
  induction p generalizing z with
  | ret a => intro r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact .refl
  | draw p k ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih b (hp b hb) r hr
  | ask x k ih =>
    intro r hr
    rw [Prog.serve, show ∀ (p : Prog _ _ _) f, Prog.bind p f = p >>= f from fun _ _ => rfl, Hop.fixed_bind, fixed_answer, PMF.pure_bind] at hr
    have hx : ¬ m.Holds x := fun e => by simpa [e] using hp.1
    exact Relation.ReflTransGen.head ⟨x, hx, rfl⟩ (ih (does o x z).1 (z := (does o x z).2) (by simpa using hp.2 _) r hr)
/-- The cheaters' side of the coordinator's calls, with uniform salts. -/
def cheat (B : Cheaters D) : (x : Threshold.Move (layered D) ⊕ Held G × Seen G V) → B.σ →
    Prog (Threshold.Move (layered D)) Threshold.Move.Reply (Two Threshold.Move.Reply (fun _ => Answer G) x × B.σ)
  | .inl x, s => .ask x fun y => .ret (y, s)
  | .inr x, s => B.act x s >>= fun y => x.2.salt.elim (pure y) fun _ => .draw (unif Dig) fun v => .ret ({ y.1 with salt := v }, y.2)
theorem Wp.sound {o : Table G} (B : Cheaters D) {p : Code D α} {Q : α → St D → Prop} (h : Wp o p z Q) (σ : B.σ) :
    ∀ r ∈ (fixed o ((p.serve (cheat B) σ).serve (model D).answer z.1)).support, ∃ tr, Q r.1.1 (r.2, tr) := by
  induction p generalizing z σ with
  | ret a => intro r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨z.2, h⟩
  | draw p k ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih b (h b hb) σ r hr
  | ask x k ih =>
    intro r hr
    rw [Prog.serve, show ∀ (p : Prog _ _ _) f, Prog.bind p f = p >>= f from fun _ _ => rfl, serve_then, Hop.fixed_bind] at hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rcases x with x | x
    · rw [cheat, Prog.serve, show ∀ (p : Prog _ _ _) f, Prog.bind p f = p >>= f from fun _ _ => rfl, Hop.fixed_bind, fixed_answer, PMF.pure_bind] at hy
      cases (PMF.mem_support_pure_iff ..).1 hy
      exact ih _ (z := (does o x z).2) h σ r hr
    · rw [cheat, serve_then, Hop.fixed_bind] at hy
      obtain ⟨u, hu, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
      have f := free_of_calls (B.apart x σ) u hu
      have e : y.2 = u.2 := by
        cases hs : x.2.salt <;> rw [hs] at hy
        · cases (PMF.mem_support_pure_iff ..).1 hy; rfl
        · obtain ⟨v, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
          cases (PMF.mem_support_pure_iff ..).1 hy; rfl
      exact ih y.1.1 (z := noted x (u.2, z.2)) (h y.1.1 _ f) y.1.2 r (by rw [e] at hr; exact hr)
theorem via_serve {Q Q' Q'' σ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ))
    (r : (x : Q') → Prog Q'' R'' (R' x)) (p : Prog Q R α) (s : σ) : (p.serve h s).via r = p.serve (fun x s => (h x s).via r) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih => exact (via_bind ..).trans (congrArg _ (funext fun y => ih y.1 y.2))
theorem joined_eq (B : Cheaters D) (n) (y : Start D) : B.joined dec n y = (fun u => ((u.1.1.1, u.1.1.2.1, u.1.1.2.2, u.1.2.missed), u.1.2.read)) <$>
    ((do let a ← askCorrupt {}; pure (a.key, ← lifetime dec y.1.1 a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {}) :
      Coordinator D _).run {}).serve (cheat B) (B.first y) := by
  have back {β} (p : Prog (Threshold.Move (layered D)) Threshold.Move.Reply β) : ((p.via fun m => (.ask (.inl m) .ret :
      Prog (Threshold.Move (layered D) ⊕ Shot G) (Two Threshold.Move.Reply fun _ => Dig) _)).via fun | .inl x => call x | .inr _ => sample (unif Dig)) = p := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg _ (funext ih)
    | ask x k ih => exact congrArg _ (funext ih)
  unfold Cheaters.joined Cheaters.opened
  rw [show ∀ {β γ : Type} (f : β → γ) (p : Prog _ _ β) r, Prog.via r (f <$> p) = f <$> p.via r from fun f p r => via_bind .., via_serve, Functor.map_map]
  refine congrArg (_ <$> Prog.serve · _ _) (funext fun x => funext fun s => ?_)
  rcases x with x | x
  · rfl
  · refine (via_bind ..).trans ?_
    refine congrArg₂ Prog.bind (back _) (funext fun u => ?_)
    cases x.2.salt <;> rfl
/-- What holds after the code of the coordinator holds at each end of the game. -/
theorem joined_sound {o : Table G} (B : Cheaters D) {n} {y : Start D} {z : Config (layered D)} {Q : RunSummary G → Held G → St D → Prop}
    (h : ∀ (a : Answer G) z', Free o {} (z, []) z' → Gives o (lifetime (D := D) dec y.1.1 a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {}) {} z'
      fun r m z'' => Q (a.key, r.1, r.2, m.missed) m z'') :
    ∀ r ∈ (fixed o ((B.joined dec n y).serve (model D).answer z)).support, ∃ m tr, r.1.2 = m.read ∧ Q r.1.1 m (r.2, tr) := by
  intro r hr
  rw [joined_eq, show ∀ {β γ : Type} (f : β → γ) (p : Prog _ _ β), f <$> p = p >>= fun a => pure (f a) from fun _ _ => rfl, serve_then, Hop.fixed_bind] at hr
  obtain ⟨u, hu, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  cases (PMF.mem_support_pure_iff ..).1 hr
  have g : Gives o (do let a ← askCorrupt {}; pure (a.key, ← lifetime dec y.1.1 a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {}) :
      Coordinator D _) {} (z, []) fun r m z' => Q (r.1, r.2.1, r.2.2, m.missed) m z' :=
    Gives.bind (Gives.hear fun a z' f => Gives.bind ((h a z' f).mono fun _ _ _ q => Gives.pure q))
  obtain ⟨tr, q⟩ := Wp.sound B g (B.first y) u hu
  exact ⟨_, tr, rfl, q⟩
/-- The machines of s take their orders one after another. -/
theorem tells {n : ℕ} (e : Fin n → Party G) (inj : Injective e) (s : Finset (Party G)) (hs : ∀ i ∈ s, i ∉ G.corrupt) (x : Party G → Order G V) (b : Base w z) :
    ∃ z', (∀ m Q, Q (fun k => if e k ∈ s then (stepAt w.o z.1 (e k) (.inr (x (e k)))).1.1 else .nothing) m z' →
        Gives w.o (each n fun k => if e k ∈ s then tell (e k) (x (e k)) else pure .nothing) m z Q) ∧ Base w z' ∧ z'.2 = z.2 ∧
      (∀ k, e k ∈ s → (z'.1.state (e k)).2 = (stepAt w.o z.1 (e k) (.inr (x (e k)))).2) ∧
      ∀ i, (∀ k, e k = i → i ∉ s) → z'.1.state i = z.1.state i := by
  induction n generalizing z with
  | zero => exact ⟨z, fun m Q u => Gives.pure (by convert u), b, rfl, nofun, fun _ _ => rfl⟩
  | succ n ih =>
    have ne (k : Fin n) : e k.succ ≠ e 0 := fun u => Fin.succ_ne_zero k (inj u)
    obtain ⟨z₁, g₁, b₁, t₁, s₁, o₁⟩ : ∃ z₁ : St D, (∀ m Q, Q (if e 0 ∈ s then (stepAt w.o z.1 (e 0) (.inr (x (e 0)))).1.1 else .nothing) m z₁ →
        Gives w.o (if e 0 ∈ s then tell (e 0) (x (e 0)) else pure .nothing) m z Q) ∧ Base w z₁ ∧ z₁.2 = z.2 ∧
        (e 0 ∈ s → (z₁.1.state (e 0)).2 = (stepAt w.o z.1 (e 0) (.inr (x (e 0)))).2) ∧
        ∀ i, (e 0 = i → i ∉ s) → z₁.1.state i = z.1.state i := by
      by_cases u : e 0 ∈ s
      · have d := does_on (o := w.o) (z := z) (run := 0) (x := .inr (x (e 0))) (fun v => hs _ u ((b.bad _).1 v)) nofun
        refine ⟨(does w.o (.step (e 0) 0 (.inr (x (e 0)))) z).2, fun m Q q => ?_, base_steady.1 _ _ b, rfl, fun _ => by rw [d]; dsimp only; rw [update_self],
          fun i v => by rw [d]; exact update_of_ne (fun c => v c.symm (c ▸ u)) ..⟩
        rw [if_pos u] at q ⊢
        refine Gives.map (Gives.move ?_)
        rw [d] at q ⊢; exact q
      · exact ⟨z, fun m Q q => by rw [if_neg u] at q ⊢; exact q, b, rfl, fun v => (u v).elim, fun _ _ => rfl⟩
    have same (k : Fin n) : stepAt w.o z₁.1 (e k.succ) (.inr (x (e k.succ))) = stepAt w.o z.1 (e k.succ) (.inr (x (e k.succ))) := by
      simp only [stepAt, o₁ _ fun u => (ne k u.symm).elim]
    obtain ⟨z₂, g₂, b₂, t₂, s₂, o₂⟩ := ih (fun k => e k.succ) (fun _ _ u => Fin.succ_injective _ (inj u)) b₁
    refine ⟨z₂, fun m Q q => Gives.bind (g₁ m _ (Gives.bind (g₂ m _ (Gives.pure ?_)))), b₂, t₂.trans t₁, fun k => ?_, fun i u => ?_⟩
    · convert q using 1
      funext k
      refine Fin.cases rfl (fun k => ?_) k
      simp only [Fin.cons_succ, same]
    · refine Fin.cases (fun u => ?_) (fun k u => ?_) k
      · rw [o₂ _ fun k v => (ne k v).elim]; exact s₁ u
      · rw [s₂ k u, same]
    · rw [o₂ _ fun k => u k.succ, o₁ _ (u 0)]
theorem gather_rule {s : Finset (Party G)} {v : Seen G V} {opens : Bool} {x : Party G → Order G V} (hv : v.salt = none) (b : Base w z) :
    Gives w.o (gather s v opens x) m z fun y m' z' => ∃ (z₀ : St D) (lost : Finset (Party G)), Base w z₀ ∧ Free w.o m z z₀ ∧ Base w z' ∧ Le m m' ∧
      m' = { m with missed := m'.missed } ∧ z'.2 = z.2 ∧ Heard s opens y (fun j => (stepAt w.o z₀.1 j (.inr (x j))).1.1) m' ∧
      (∀ j ∈ lost, j ∉ G.corrupt → y j = .nothing ∧ j ∈ m'.missed) ∧ ∀ j p a, (j, p) ∈ m.procs → j ∉ G.corrupt →
        (if j ∈ s \ lost then (stepAt w.o z₀.1 j (.inr (x j))).2 else (z₀.1.state j).2).procs p = some a → proc z' j p = some a := by
  have nt (u : Seen G V) (e : u.salt = none) (z : St D) : noted (m, u) z = z := by simp only [noted, e, Option.elim]
  refine Gives.bind (Gives.hear fun a₀ z₀ f₀ => ?_)
  rw [nt v hv]
  have b₀ := base_steady.free f₀ b
  obtain ⟨z₁, g, b₁, t₁, s₁, o₁⟩ := tells id injective_id ((s \ G.corrupt) \ a₀.mute) (fun i u => (mem_sdiff.1 (mem_sdiff.1 u).1).2) x b₀
  refine Gives.bind (g m _ (Gives.bind (Gives.hear fun a z₂ f => Gives.bind (Gives.modify (Gives.pure ?_)))))
  rw [nt _ (by exact hv)]
  have lost (j) (u : j ∈ a₀.mute) : j ∉ (s \ G.corrupt) \ a₀.mute := fun c => (mem_sdiff.1 c).2 u
  refine ⟨z₀, a₀.mute, b₀, f₀, base_steady.free f b₁, ⟨List.Subset.refl _, fun j u => mem_union_left _ (mem_union_left _ (mem_union_left _ u)), List.Subset.refl _⟩,
    rfl, f.trace.trans (t₁.trans f₀.trace), fun j hj => ?_, fun j u hj => ⟨?_, mem_union_left _ (mem_union_left _ (mem_union_right _ u))⟩, fun j p q hp hj u => ?_⟩
  · simp only [id, if_neg (mem_sdiff.1 hj).2]
    by_cases u : j ∈ a.mute
    · exact .inl ⟨if_pos u, mem_union_left _ (mem_union_right _ u)⟩
    rw [if_neg u]
    by_cases u₀ : j ∈ a₀.mute
    · exact .inl ⟨if_neg (lost j u₀), mem_union_left _ (mem_union_left _ (mem_union_right _ u₀))⟩
    have k : j ∈ (s \ G.corrupt) \ a₀.mute := mem_sdiff.2 ⟨hj, u₀⟩
    rw [if_pos k]
    by_cases u' : opens ∧ (stepAt w.o z₀.1 j (.inr (x j))).1.1 = .nothing
    · exact .inl ⟨u'.2, mem_union_right _ (mem_filter.2 ⟨(mem_sdiff.1 hj).1, u'.1, by simp only [if_pos k, u'.2]⟩)⟩
    · exact .inr ⟨rfl, fun o c => u' ⟨o, c⟩⟩
  · simp only [id, if_neg hj, if_neg (lost j u), ite_self]
  · refine free_proc (z' := z₂) b₁ f hp hj ?_
    unfold proc
    split_ifs at u with c
    · rw [show (z₁.1.state j).2 = _ from s₁ j (mem_sdiff.2 ⟨mem_sdiff.2 ⟨(mem_sdiff.1 c).1, hj⟩, (mem_sdiff.1 c).2⟩)]; exact u
    · rw [o₁ j fun _ _ v => c (mem_sdiff.2 ⟨(mem_sdiff.1 (mem_sdiff.1 v).1).1, (mem_sdiff.1 v).2⟩)]; exact u
theorem stepAt_give (b : Base w z) {j p a} (ha : proc z j p = some a) (x : Input G V) : let r := took w (z.1.state j).2.armed j a x
    (stepAt w.o z.1 j (.inr (.give p x))).1.1 = r.elim .nothing (·.1) ∧ (stepAt w.o z.1 j (.inr (.give p x))).2.procs p = some (r.elim a fun u => aged a u.2) := by
  unfold proc at ha
  simp only [stepAt, Desk.step, ha, eval_bind, b.st, took]
  cases eval (wants w.o j (w.st j)) (a.take j D (w.st j).1 (z.1.state j).2.armed x) with
  | none => exact ⟨rfl, ha⟩
  | some u => exact ⟨rfl, update_self ..⟩
/-- Each held process takes its input once. -/
theorem give_rule {s : Finset (Party G)} {opens : Bool} {x : Party G → Input G V} {a : Party G → Proc G} (b : Base w z)
    (held : ∀ j ∈ s \ G.corrupt, (j, c j) ∈ m.procs ∧ proc z j (c j) = some (a j)) :
    Gives w.o (give s opens c x) m z fun y m' z' => ∃ armed : Party G → _, let r (j : Party G) := took w (armed j) j (a j) (x j)
      Base w z' ∧ Le m m' ∧ m' = { m with missed := m'.missed } ∧ z'.2 = z.2 ∧ Heard s opens y (fun j => (r j).elim .nothing (·.1)) m' ∧
        ∀ j ∈ s \ G.corrupt, y j = .nothing ∧ j ∈ m'.missed ∧ proc z' j (c j) = some (a j) ∨ proc z' j (c j) = some ((r j).elim (a j) fun u => aged (a j) u.2) :=
  (gather_rule rfl b).mono fun y m' z' ⟨z₀, lost, b₀, f, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ => by
    have at' (j) (hj : j ∈ s \ G.corrupt) := free_proc b f (held j hj).1 (mem_sdiff.1 hj).2 (held j hj).2
    refine ⟨fun j => (z₀.1.state j).2.armed, h₁, h₂, h₃, h₄, fun j hj => ?_, fun j hj => ?_⟩
    · have := h₅ j hj; dsimp only at this ⊢; rwa [(stepAt_give b₀ (at' j hj) (x j)).1] at this
    by_cases u : j ∈ lost
    · exact .inl ⟨(h₆ j u (mem_sdiff.1 hj).2).1, (h₆ j u (mem_sdiff.1 hj).2).2, h₇ j _ _ (held j hj).1 (mem_sdiff.1 hj).2 (by
        rw [if_neg fun c => (mem_sdiff.1 c).2 u]; exact at' j hj)⟩
    · exact .inr (h₇ j _ _ (held j hj).1 (mem_sdiff.1 hj).2 (by rw [if_pos (mem_sdiff.2 ⟨(mem_sdiff.1 hj).1, u⟩)]; exact (stepAt_give b₀ (at' j hj) (x j)).2))
/-- Round 1: a party that sends a nonce has a new process. -/
theorem start_rule {src : Party G → Source} {v : Seen G V} (hv : v.salt = none) (b : Base w z) (held : ∀ j ∈ t.parties, (j, c j) ∈ m.procs) :
    Gives w.o (gather t.parties v true fun j => (.start (c j) t (src j) : Order G V)) m z fun y m' z' =>
      Base w z' ∧ Le m m' ∧ m' = { m with missed := m'.missed } ∧ z'.2 = z.2 ∧ Spared ∅ c m z z' ∧ ∀ j ∈ t.parties \ G.corrupt, y j = .nothing ∧ j ∈ m'.missed ∨
        ∃ u, y j = .nonce u ∧ proc z j (c j) = none ∧ Admits j (w.st j).1 t ∧ proc z' j (c j) = some { t := t, source := src j, nonce := u } := by
  refine (gather_rule hv b).mono fun y m' z' ⟨z₀, lost, b₀, f, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ =>
    ⟨h₁, h₂, h₃, h₄, fun j p a hp hj _ ha => h₇ j p a hp hj ?_, fun j hj => ?_⟩
  · split_ifs
    exacts [step_keeps _ (free_proc b f hp hj ha) nofun, free_proc b f hp hj ha]
  by_cases l : j ∈ lost
  · exact .inl (h₆ j l (mem_sdiff.1 hj).2)
  refine (h₅ j hj).imp_right fun ⟨e, u⟩ => ?_
  have hp := held j (mem_sdiff.1 hj).1
  by_cases k : (z₀.1.state j).2.procs (c j) = none ∧ Admits j (w.st j).1 t
  · have s : stepAt w.o z₀.1 j (.inr (.start (c j) t (src j))) = ((.nonce (wants w.o j (w.st j) (.nonce (src j))), none),
        { (z₀.1.state j).2 with procs := update (z₀.1.state j).2.procs (c j) (some { t := t, source := src j, nonce := wants w.o j (w.st j) (.nonce (src j)) }) }) := by
      simp only [stepAt, Desk.step, b₀.st]; rw [if_pos k]; rfl
    refine ⟨_, by rw [e]; dsimp only; rw [s], ?_, k.2, h₇ j _ _ hp (mem_sdiff.1 hj).2 (by
      rw [if_pos (mem_sdiff.2 ⟨(mem_sdiff.1 hj).1, l⟩), s]; exact update_self ..)⟩
    cases q : proc z j (c j) with
    | none => rfl
    | some a => have := free_proc b f hp (mem_sdiff.1 hj).2 q; rw [proc, k.1] at this; cases this
  · refine (u rfl ?_).elim
    simp only [stepAt, Desk.step, b₀.st]; rw [if_neg k]; rfl
theorem mem_pairs {s S : Finset (Party G)} {x : Party G → Word G} {due e} :
    e ∈ (sorted s S x due).disputes ↔ ∃ j ∈ s, ∃ i ∈ S.erase j, x j = .complaint i ∧ e = {j, i} := by
  simp only [sorted, List.mem_filterMap, mem_sort]
  refine exists_congr fun j => and_congr_right fun _ => ?_
  cases x j <;> simp [eq_comm, and_left_comm]
/-- The finding of a round is sound if honest words are due, late, or complaints about corrupt parties. -/
theorem sorted_sound {s S : Finset (Party G)} {x : Party G → Word G} {due} {ρ} (hs : s ⊆ S)
    (u : ∀ j ∈ s \ G.corrupt, x j = .nothing ∧ j ∈ m.missed ∨ Blames S j (x j) ∨ due j (x j) ∧ x j ≠ .nothing ∧ ∀ i, x j ≠ .complaint i) :
    (sorted s S x due).Sound ρ G.corrupt (G.corrupt ∪ m.missed) (S.sort (· ≤ ·)) ∧ (sorted s S x due).misfit = none := by
  refine ⟨⟨fun j hj => ?_, fun e he => ?_, ⟨(sort_nodup _ _).filter _, fun j hj => ?_⟩, nofun⟩, rfl⟩
  · obtain ⟨hj, hn⟩ := List.mem_filter.1 hj
    have hj := (mem_sort _).1 hj
    refine ⟨(mem_sort _).2 (hs hj), by_contra fun hc => of_decide_eq_true hn ?_⟩
    rcases u j (mem_sdiff.2 ⟨hj, hc⟩) with e | ⟨i, hi, e⟩ | e
    · exact .inr (.inl (by rw [e.1]))
    · exact .inr (.inr ⟨i, (mem_inter.1 hi).1, e⟩)
    · exact .inl e.1
  · obtain ⟨j, hj, i, hi, hw, rfl⟩ := mem_pairs.1 he
    refine ⟨card_pair (mem_erase.1 hi).1.symm, ?_, fun hd => ?_⟩
    · rw [sort_toFinset]; exact insert_subset (hs hj) (singleton_subset_iff.2 (mem_of_mem_erase hi))
    · rw [disjoint_insert_left, disjoint_singleton_left] at hd
      rcases u j (mem_sdiff.2 ⟨hj, hd.1⟩) with e | ⟨i', hi', e⟩ | e
      · rw [hw] at e; cases e.1
      · rw [hw] at e; cases e; exact hd.2 (mem_inter.1 hi').2
      · exact e.2.2 i hw
  · obtain ⟨hj, hq⟩ := List.mem_filter.1 hj
    have hj := (mem_sort _).1 hj
    refine ⟨(mem_sort _).2 (hs hj), by_contra fun hc => ?_⟩
    rw [mem_union, not_or] at hc
    have e : x j = .nothing := by revert hq; cases x j <;> simp
    rcases u j (mem_sdiff.2 ⟨hj, hc.1⟩) with e' | ⟨i, -, e'⟩ | e'
    · exact hc.2 e'.2
    · rw [e] at e'; cases e'
    · exact e'.2.1 e
theorem sorted_none {s S : Finset (Party G)} {x : Party G → Word G} {due} (u : ¬ (sorted s S x due).Nonempty) {j} (hj : j ∈ s) :
    x j ≠ .nothing ∧ (∀ i ∈ S.erase j, x j ≠ .complaint i) ∧ due j (x j) := by
  simp only [Finding.Nonempty, not_or, ne_eq, not_not] at u
  obtain ⟨h1, h2, h3, -⟩ := u
  have q : x j ≠ .nothing := fun e => by
    have : j ∈ (sorted s S x due).silent := List.mem_filter.2 ⟨(mem_sort _).2 hj, by simp only [e]⟩
    rw [h3] at this; cases this
  have b : ∀ i ∈ S.erase j, x j ≠ .complaint i := fun i hi e' => by
    have : ({j, i} : Finset _) ∈ (sorted s S x due).disputes := mem_pairs.2 ⟨j, hj, i, hi, e', rfl⟩
    rw [h2] at this; cases this
  refine ⟨q, b, by_contra fun hd => ?_⟩
  have : j ∈ (sorted s S x due).blamed := List.mem_filter.2 ⟨(mem_sort _).2 hj, decide_eq_true fun h' => by
    rcases h' with h' | h' | ⟨i, hi, h'⟩
    · exact hd h'
    · revert h' q; cases x j <;> simp
    · exact b i hi h'⟩
  rw [h1] at this; cases this
end MoulinMajority.Sealed.Identify.Sure
