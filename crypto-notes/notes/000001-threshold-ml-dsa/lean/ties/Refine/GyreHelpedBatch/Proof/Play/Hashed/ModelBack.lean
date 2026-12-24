import Refine.GyreHelpedBatch.Proof.Play.Hashed.ModelGives
/-! # The game between, under one function for reads -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open scoped ENNReal
variable {c : Scene} {α β : Type} {u : (s : Spot c) → s.V} (ω : Table c.p lock)

/-- The model's host with values for pairs, and streams drawn at each join. -/
def paired (mv : Move c.p lock) (B : Back c) : Pg (mv.Reply × Back c) := do
  let y ← raws (model (tableOf ω B.C) mv B.s) B.T
  (fun C => (y.1.1, ⟨y.1.2, y.2, C⟩)) <$> refill B.C (joins mv y.1.2)
theorem leaves_meet {Q : Type} {R : Q → Type} (ne : ∀ x, Nonempty (R x)) {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (h' : Leaves P' p) :
    ∃ a, P a ∧ P' a := by
  induction p with
  | ret a => exact ⟨a, h, h'⟩
  | draw l k ih => exact let ⟨b, _⟩ := l.support_nonempty; ih b (h b) (h' b)
  | ask x k ih => exact let ⟨v⟩ := ne x; ih v (h v) (h' v)
theorem third_goes (a j psi psi' s) : (∀ g, answerAt g ω (.round3 a j psi psi') s = model ω (.round3 a j psi psi') s) ∨
    Goes ω s a j psi psi' ∧ model ω (.round3 a j psi psi') s = sample (unif F11) >>= fun g => answerAt g ω (.round3 a j psi psi') s := by
  simp only [Goes, answerAt, model, answer, answerWith]
  generalize s.took a j = t1
  generalize a.pub = t2
  generalize s.msg1 a j = t3
  generalize s.e2 a j = t4
  generalize holderKey GyreHelped.expand slots ω s j a.1.rid.run = t5
  rcases t1 with _ | _ <;> rcases t2 with _ | ⟨_ | _, d⟩ <;> rcases t3 with _ | _ <;> rcases t4 with _ | _ <;>
    rcases t5 with _ | ⟨sk, rho, t⟩ <;> first | exact .inl fun _ => rfl | skip
  simp only [digest, pure_bind]
  split
  · split
    · refine .inr ⟨fun h => ?_, rfl⟩
      obtain ⟨y, e1, e2⟩ := leaves_meet (fun x => by
        rcases x with y | x
        · exact y.elim
        · exact let ⟨v, _⟩ := (Oracle.law x).support_nonempty; ⟨v⟩) h (P' := (·.1 ≠ none))
        (leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => by exact nofun)
      exact e2 e1
    · exact .inl fun _ => rfl
  · exact .inl fun _ => rfl
theorem law_ret {γ : Type} (f : β → γ) (b : β) : lawOf (f <$> (pure b : Pg β)) = .pure (f b) := Env.law_pure _ _
theorem Gives.last {m : Traced c α} {a} (h : Gives u m (.pure a)) (f : α → β) : Gives u (m >>= fun x => Pure.pure (f x)) (.pure (f a)) :=
  h.next (.pure (f a))
theorem back_gives {w : Where c} (h : OnlyReads u w) (mv B) : Gives u (back ω w mv B) (lawOf (paired ω mv B)) := by
  have other {p : Host c (mv.Reply × Rec c)} {l} (e : ∀ s, joins mv s = none) (g : Gives u (serveT (cached w) p B.T) l) :
      Gives u (serveT (cached w) p B.T >>= fun y => pure (y.1.1, (⟨y.1.2, y.2, B.C⟩ : Back c)))
        (l.bind fun y => lawOf ((fun C => (y.1.1, (⟨y.1.2, y.2, C⟩ : Back c))) <$> refill B.C (joins mv y.1.2))) :=
    g.bind fun y => (Gives.pure _).eqv (by rw [e]; exact (law_ret _ _).symm)
  rw [paired, lawOf, law_seq]
  cases mv with
  | join n ns =>
    refine (raws_gives h _ _).bind fun y => ?_
    simp only [joins]
    rcases y.1.2.batches[n]? with _ | ⟨j | _, r, t, _ | ns', _⟩
    any_goals exact (Gives.pure _).eqv (law_ret _ _).symm
    refine .any' h.rid fun rid => ((cells_gives _ _ _ _ _).bind fun C => .pure _).eqv ?_
    rw [Env.law_map]; exact PMF.bind_pure_comp _ _
  | round3 a j psi psi' =>
    have go (g) := other (fun _ => rfl) (raws_gives h (answerAt g (tableOf ω B.C) (.round3 a j psi psi') B.s) B.T)
    have seed {γ : Type} {f : F11 → Traced c γ} {l} (hf : ∀ g, Gives u (f g) (l g)) : Gives u (w.link >>= fun d =>
        hidden w.run (label "draw", [zeroKey, d, le 4 j]) >>= fun s =>
        (flag fun t => w.run.isSome ∧ ¬ t.twice ∧ Spot.front (lockInp d j (elem fun b => flat s b)) ∈ t.read) >>= fun _ =>
        pure (elem fun b => flat s b) >>= f) ((unif F11).bind l) := .any' h.link fun d =>
      ((Gives.hidden _ _).bind fun s => (Gives.flag _).next ((Gives.pure _).next (hf _))).eqv (by rw [← seed_law, PMF.bind_map]; rfl)
    unfold back
    dsimp only
    rcases third_goes (tableOf ω B.C) a j psi psi' B.s with t | ⟨t, e⟩
    · split_ifs
      · exact (seed go).eqv (by simp only [t, PMF.bind_const])
      · exact ((Gives.pure _).next (go 0)).eqv (by rw [t])
    · rw [if_pos t]
      refine (seed go).eqv ?_
      rw [e, ← PMF.bind_bind]
      exact congrArg (PMF.bind · _) (Env.law_sample_seq ..).symm
  | _ => exact other (fun _ => rfl) (raws_gives h _ _)

/-- The values of the reduction's tables. -/
def ownValue (u : (s : Spot c) → s.V) : (x : Point ⊕ Run c.p × Point) → Own c x
  | .inl (.dig z) => u (.dig z)
  | .inl (.mac z) => u (.mac z)
  | .inl (.val z) => lead (u (.front z)) (u (.back z))
  | .inr x => u (.hid x.1 x.2)
theorem own_gives (x) : Gives u (own x) (.pure (ownValue u x)) := by
  rcases x with (z | z | z) | x
  · exact .use _
  · exact .use _
  · exact (Gives.use _).next (((Gives.use _).map _).eqv (PMF.pure_map ..))
  · exact .use _
def plainly (u : (s : Spot c) → s.V) : (x : Call c) → Back c → Pg (Two Move.Reply (Own c) x × Back c)
  | .inl mv, B => paired ω mv B
  | .inr x, B => pure (ownValue u x, B)
theorem serve_gives {w : Where c} (h : OnlyReads u w) (p : Steps c α) (B) : Gives u (serveT (serve ω w) p B) (lawOf (p.serve (plainly ω u) B)) :=
  .serveT (fun x B => by
    rcases x with mv | x
    · exact back_gives ω h mv B
    · exact ((own_gives x).map _).eqv ((PMF.pure_map ..).trans (Env.law_pure _ _).symm)) p B
theorem cut_lock (d) (j : Fin c.N) (g) : cut (lockInp d j g) = 640 := by
  unfold cut lockInp; rw [if_neg (by dsimp only; decide), if_pos rfl]
theorem leaves_if {Q : Type} {R : Q → Type} {P : α → Prop} {b : Prop} {_ : Decidable b} {p q : Prog Q R α} (h : b → Leaves P p) (h' : ¬ b → Leaves P q) :
    Leaves P (if b then p else q) := by split_ifs with e; exacts [h e, h' e]
attribute [local irreducible] trail unwind signOn in
theorem coinAt_cut (k : Notes c) (x : Inp) : Leaves (fun y => y.1.isSome → cut x = 16) (coinAt k x) := by
  have coin {y : Helper c.g} {t} (e : x = coinInput y t) : cut x = 16 := by
    subst e; cases t <;> simp [cut, coinInput]
  have no (k' : Notes c) : Leaves (fun y => y.1.isSome → cut x = 16) (pure (none, k') : Steps c (Option (Ext Fq) × Notes c)) := fun h => by cases h
  by_cases hd : x.1 = label "degree"
  · exact leaves_all _ fun _ _ => if_pos (.inr hd)
  rw [coinAt]
  split
  swap; · exact no _
  split
  swap; · exact no _
  refine leaves_if (fun _ => no _) fun _ => ?_
  extract_lets k' rid K cn
  generalize trail (g := c.g) K false _ _ _ = t₁
  generalize trail (g := c.g) K true _ _ _ = t₂
  clear_value cn K rid k'
  split
  swap; · exact no _
  refine leaves_if (fun e => leaves_all _ fun _ _ => coin e) fun _ => ?_
  split
  · exact leaves_if (fun _ => no _) fun t => absurd hd t
  · exact no _
theorem bind_on {l : PMF α} {f g : α → PMF β} (h : ∀ a ∈ l.support, f a = g a) : l.bind f = l.bind g :=
  ext_mean fun φ => by rw [mean_bind, mean_bind]; exact mean_congr _ fun a ha => by rw [h a ha]
theorem served_gives (key k) (q : Query c) (B) : Gives u (served ω key k q B) (lawOf ((shim key q k).serve (plainly ω u) B)) := by
  have n (q) := still_where (u := u) key k q
  rcases q with q | x | x | x
  · exact serve_gives ω (n _) _ _
  · exact serve_gives ω (n _) _ _
  · exact serve_gives ω (n _) _ _
  show Gives u (streamAt ω key k x B) (lawOf ((query k (.val x)).serve (plainly ω u) B))
  unfold streamAt query
  dsimp only
  cases e : some? fun y => x ∉ k.asked ∧ Locks k x y with
  | some y =>
    obtain ⟨-, _, _, -, -, _, -, _, -, d, -, rfl⟩ := some?_spec e
    dsimp only
    refine ((back_gives ω (n _) _ _).bind fun v => (Gives.use _).last _).eqv ?_
    rw [serve_seq, play, serve_call, lawOf, lawOf, law_seq]
    refine congrArg _ (funext fun v => Eq.symm ((Env.law_pure _ _).trans ?_))
    exact congrArg (fun s => PMF.pure ((s, k), v.2)) (lead_lead (cut_lock ..).le ..)
  | none =>
    dsimp only
    refine ((serve_gives ω (n _) _ _).bind (g := fun y => .pure (y.1.1.elim (lead (u (.front x)) (u (.back x)), { y.1.2 with asked := x :: y.1.2.asked })
      (fun v => (lead v (u (.back x)), y.1.2)), y.2)) fun y => (Gives.use _).next ?_).eqv ?_
    · cases y.1.1
      · exact ((Gives.use _).map _).eqv (PMF.pure_map ..)
      · exact .pure _
    · rw [serve_seq, lawOf, lawOf, law_seq]
      refine bind_on fun y hy => Eq.symm ((Env.law_pure _ _).trans ?_)
      have := leaves_support (leaves_served (coinAt_cut k x) _ _) y hy
      obtain ⟨⟨_ | v, k'⟩, B'⟩ := y
      · rfl
      · exact congrArg (fun s => PMF.pure ((s, k'), B')) (lead_lead (this rfl).le ..)
theorem step_gives (key) (q : Query c) (st) : Gives u (step ω key q st)
    (lawOf ((fun y => (y.1.1, y.1.2, y.2)) <$> (shim key q st.1).serve (plainly ω u) st.2)) := by
  refine .any' (plain_probes key st.1 q) fun _ => ((served_gives ω key st.1 q st.2).bind fun y =>
    (Gives.note _).next ((Gives.flag _).last fun _ => (y.1.1, y.1.2, y.2))).eqv ?_
  rw [lawOf, lawOf, Env.law_map]; exact PMF.bind_pure_comp _ _
/-- The reduction under `u`. -/
def movesAt (u : (s : Spot c) → s.V) : (x : Call c) → Moves c (Two Move.Reply (Own c) x)
  | .inl mv => move mv
  | .inr x => pure (ownValue u x)
theorem plainly_eq (p : Steps c α) (B) : p.serve (plainly ω u) B = (p.via (movesAt u)).serve (paired ω) B := by
  rw [serve_via]
  refine congrArg (p.serve · B) (funext fun x => funext fun B => ?_)
  rcases x with mv | x
  · exact (serve_call ..).symm
  · rfl
theorem paired_late (p : Moves c α) : Sim (fun r r' => r.1 = r'.1 ∧ r.2.s = r'.2.1.1) (p.serve (paired ω) .empty)
    (p.serve (late ω) ((.empty, fun _ => none), .none)) := by
  refine Sim.weaken (Sim.serve (Inv := fun (B : Back c) (z : (Rec c × Cooked c) × Cells c) => B.s = z.1.1 ∧ Cooks B.T z.1.2 ∧ B.C = z.2)
    (fun mv B z h => ?_) p ⟨rfl, fun _ => rfl, rfl⟩) fun _ _ h => ⟨h.1, h.2.1⟩
  obtain ⟨s, T, C⟩ := B
  obtain ⟨⟨_, U⟩, _⟩ := z
  obtain ⟨rfl, hU, rfl⟩ := h
  simp only [paired, late, whole, bind_map_left]
  refine (sim_cook _ hU).bind ?_
  rintro ⟨y, T'⟩ ⟨_, U'⟩ ⟨rfl, hU', -⟩
  simp only [← bind_pure_comp]
  exact Sim.same _ fun C' => .pure ⟨rfl, rfl, hU', rfl⟩
end Refine.GyreHelpedBatch.Play.Hashed
