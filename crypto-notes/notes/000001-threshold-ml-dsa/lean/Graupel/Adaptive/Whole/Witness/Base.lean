import Graupel.Adaptive.Whole.Witness.Spec
import Graupel.Witness.Release.Claims
/-! # The adaptive game at fixed answers of the oracles, read in the static game -/
noncomputable section
namespace Graupel.Adaptive.Control
open Classical Finset Function Common Common.Threshold Graupel.Control
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {α β : Type}

/-! ## From chances to paths -/
section
variable {Z Z' Q Q' σ σ' : Type} {V : Z → Type} {V' : Z' → Type} {R : Q → Type} {R' : Q' → Type} {g : (z : Z) → V z} {g' : (z : Z') → V' z}
theorem may_not {p : Prog Z V α} {P : α → Prop} (h : ¬ Sure g p P) : May g p (¬ P ·) := by
  induction p with
  | ret a => exact h
  | draw q k ih => obtain ⟨b, h⟩ := not_forall.1 h; exact ⟨b, (Classical.not_imp.1 h).1, ih b (Classical.not_imp.1 h).2⟩
  | ask z k ih => exact ih _ h
theorem mem_law (ν : (z : Z) → PMF (V z)) (full : ∀ z, g z ∈ (ν z).support) {p : Prog Z V α} {P : α → Prop} (h : May g p P) :
    ∃ a ∈ ((Env.random ν).law p).support, P a :=
  let ⟨r, m, u⟩ := may_random ν full h (fun _ => none) nofun
  ⟨r.1, (PMF.mem_support_bind_iff _ _ _).2 ⟨_, (PMF.mem_support_pure_iff _ _).2 rfl, (PMF.mem_support_map_iff _ _ _).2 ⟨r, m, rfl⟩⟩, u⟩
theorem sure_of_one (ν : (z : Z) → PMF (V z)) (full : ∀ z, g z ∈ (ν z).support) {p : Prog Z V Prop} (h : (Env.random ν).Pr p = 1) :
    Sure g p id := by_contra fun n => by
  obtain ⟨a, m, u⟩ := mem_law ν full (may_not n)
  rw [(PMF.apply_eq_one_iff _ _).1 ((ENNReal.toReal_eq_one_iff _).1 h)] at m
  exact u (of_eq_true m)
theorem sure_of_zero (ν : (z : Z) → PMF (V z)) (full : ∀ z, g z ∈ (ν z).support) {p : Prog Z V Prop} (h : (Env.random ν).Pr p = 0) :
    Sure g p Not := by_contra fun n => by
  obtain ⟨a, m, u⟩ := mem_law ν full (may_not n)
  obtain rfl := eq_true (not_not.1 u)
  exact m (((ENNReal.toReal_eq_zero_iff _).1 h).resolve_right (PMF.apply_ne_top _ _))
theorem sure_relay {h : (x : Q) → σ → Prog Z V (R x × σ)} {h' : (x : Q') → σ' → Prog Z' V' (R' x × σ')} {r : (x : Q') → Prog Q R (R' x)}
    {abs : σ → σ'} (move : ∀ x s P, Sure g' (h' x (abs s)) P → Sure g ((r x).serve h s) fun y => P (y.1, abs y.2))
    {p : Prog Q' R' α} {s P} (u : Sure g' (p.serve h' (abs s)) P) : Sure g ((p.via r).serve h s) fun y => P (y.1, abs y.2) := by
  induction p generalizing s with
  | ret a => exact u
  | draw q k ih => exact fun b m => ih b (u b m)
  | ask x k ih => exact sure_serve_bind.2 ((move x s _ (sure_bind.1 u)).mono fun _ => ih _)
end

/-! ## Two logs that the notions cannot tell apart -/
section
variable {O O' : Type} {RO : O → Type} {RO' : O' → Type} {S : Scheme types O RO} {S' : Scheme types O' RO'}
structure Alike (M : Model S) (w : Log S) (M' : Model S') (w' : Log S') : Prop where
  (card : S.card w.pub = S'.card w'.pub) (given : S.given w.pub = S'.given w'.pub) (echo : S.echo = S'.echo)
  (tolerates : M.tolerates = M'.tolerates) (mobile : M.mobile = M'.mobile) (corrupt : w.Corrupt = w'.Corrupt)
  (started : w.Started = w'.Started) (noted : w.Noted = w'.Noted)
variable {M : Model S} {w : Log S} {M' : Model S'} {w' : Log S'} (h : Alike M w M' w')
include h
theorem Alike.symm : Alike M' w' M w := ⟨h.1.symm, h.2.symm, h.3.symm, h.4.symm, h.5.symm, h.6.symm, h.7.symm, h.8.symm⟩
theorem Alike.party : w.Party = w'.Party := by funext c P; simp only [Log.Party, h.card]
theorem Alike.honest : M.Honest w = M'.Honest w' := by funext k c; simp only [Model.Honest, h.party, h.corrupt, h.mobile, h.noted]
theorem Alike.enough : M.Enough w = M'.Enough w' := by funext k P; simp only [Model.Enough, h.honest]
theorem Alike.agreed : M.Agreed w = M'.Agreed w' := by funext b k new; simp only [Model.Agreed, h.party, h.started, h.enough]
theorem Alike.released : w.Released = w'.Released := by funext y c r; simp only [Log.Released, h.party, h.started, h.noted]
theorem Alike.reach {b k k'} (l : M.Reach w b k k') : M'.Reach w' b k k' := by
  induction l with
  | first => exact .first
  | next _ s ih => exact .next ih (h.agreed ▸ s)
theorem Alike.line {b k k'} (l : M.Line w b k k') : M'.Line w' b k k' := by
  induction l with
  | first => exact .first
  | next _ s m u ih => exact .next ih (h.agreed ▸ s) m (h.party ▸ h.started ▸ h.noted ▸ u)
theorem Alike.protects {b k} : M.Protects w b k ↔ M'.Protects w' b k := by
  simp only [Model.Protects, Log.Born, Model.Fit, h.given, h.party, h.started, h.noted, h.tolerates, h.honest]
  exact and_congr_right fun _ => forall_congr' fun _ => imp_congr_left ⟨h.reach, h.symm.reach⟩
theorem Alike.new {did exact level f} : M.New w did exact level f ↔ M'.New w' did exact level f := by
  simp only [Model.New, Model.Trivial, Log.Answered, Log.Echoed, h.honest, h.enough, h.released, h.echo, h.party, h.noted]
  exact forall_congr' fun _ => imp_congr_left ⟨h.line, h.symm.line⟩
end

/-! ## The static game under a table of the PRF -/
variable (F) in
/-- The hash of F with another PRF. -/
abbrev keyed (prf : Key → (x : PrfInput) → x.Ans) : Primitives E := ⟨F.hash, prf⟩
variable (g : (z : Query) → z.Ans)
def prfOf (k : Key) (x : PrfInput) : x.Ans := g (.inr (k, x))
def oraOf (z : Oracle) : z.Ans := g (.inl z)
variable (F T N) in
abbrev Conf := Config (scheme F T N)
variable {prf : Key → (x : PrfInput) → x.Ans} (prf)
def downEvent : Event (scheme F T N) → Event (Graupel.scheme (keyed F prf) T N)
  | .step i run x o n => .step i run x o n
  | .corrupt i => .corrupt i
def downLog (w : Log (scheme F T N)) : Log (Graupel.scheme (keyed F prf) T N) := ⟨w.pub, w.events.map (downEvent prf)⟩
def down (w : Conf F T N) : Graupel.Control.Conf (keyed F prf) T N := ⟨downLog prf w.log, fun i => (w.state i).1, ()⟩
variable {prf g} {w : Log (scheme F T N)}
theorem down_inj : Injective (downEvent (F := F) (T := T) (N := N) prf) := by rintro (_ | _) (_ | _) h <;> cases h <;> rfl
theorem mem_down {e} : downEvent prf e ∈ (downLog prf w).events ↔ e ∈ w.events := List.mem_map_of_injective down_inj
theorem step_down {i run x o n} : .step i run x o n ∈ (downLog prf w).events ↔ .step i run x o n ∈ w.events := mem_down (e := .step ..)
theorem alike : Alike (model F T N) w (Graupel.model (keyed F prf) T N) (downLog prf w) :=
  ⟨rfl, rfl, rfl, rfl, rfl, funext fun i => propext (mem_down (e := .corrupt i)).symm,
    by funext i run c; simp only [Log.Started, step_down]; rfl, by funext i run c; simp only [Log.Noted, step_down]; rfl⟩
theorem finished_down : Graupel.Finished (keyed F prf) T N (downLog prf w) = Finished F T N w := by
  funext y c r; simp only [Graupel.Finished, Finished, ← (alike (prf := prf)).started, ← (alike (prf := prf)).noted]
  exact propext (and_congr_right fun _ => exists₃_congr fun _ _ _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr step_down step_down)
theorem unsigned_down {m f} : Graupel.Unsigned (keyed F prf) T N m (downLog prf w) f ↔ Unsigned F T N m w f := by
  cases m
  · exact forall_congr' fun y => by rw [← (alike (prf := prf)).released]; exact alike.new.symm
  · exact forall_congr' fun y => by rw [finished_down]; exact alike.new.symm
theorem released_down {l} : Release.Released (keyed F prf) T N l (downLog prf w) = Released F T N l w := by
  funext y z c r; simp only [Release.Released, Released, finished_down, ← (alike (prf := prf)).started]
theorem allows_down {i run x} : (Graupel.model (keyed F prf) T N).allows (downLog prf w) i run x ↔ (model F T N).allows w i run x := by
  have b (w : Log (scheme F T N)) : Graupel.blocks (keyed F prf) T N (downLog prf w) = blocks F T N w := by
    rw [Graupel.blocks, blocks, downLog, List.map_map]
    refine congrArg _ (List.map_congr_left fun e _ => ?_)
    rcases e with ⟨_, _, (_ | _ | _ | _ | _ | _) | _, _, _⟩ | _ <;> rfl
  have a (w : Log (scheme F T N)) : Graupel.attempts (keyed F prf) T N (downLog prf w) = attempts F T N w := by
    simp only [Graupel.attempts, attempts, ← (alike (prf := prf)).started]
  exact and_congr (by rw [← b]; rfl) (by rw [← a]; rfl)
theorem sure_left {p : Prog Oracle Oracle.Ans α} {P} (h : Sure (oraOf g) p P) :
    Sure g (p.via fun z => call (R := Query.Ans) (.inl z)) P := h.via fun _ => rfl
/-- The verdicts agree. -/
theorem sure_forged {level Q Q' f P} {c : Conf F T N} (e : Q' (downLog (prfOf g) c.log) f ↔ Q c.log f)
    (h : Sure (oraOf g) ((Graupel.model (keyed F (prfOf g)) T N).forged level Q' f (down (prfOf g) c)) P) :
    Sure g ((model F T N).forged level Q f c) P := by
  have v := sure_bind.1 (sure_bind.1 h)
  have u : (accepts (fun x => call (R := Query.Ans) (.inl (Oracle.H x))) 55 f.origin.key f.msg f.sig) =
      Prog.via (accepts (fun x => call (R := Oracle.Ans) (Oracle.H x)) 55 f.origin.key f.msg f.sig) (h := fun z => call (R := Query.Ans) (.inl z)) := rfl
  refine sure_bind.2 (sure_bind.2 ((congrArg (Sure g · _) u).mpr (sure_left (v.mono fun a q => ?_))))
  exact (congrArg P (propext (and_congr (and_congr_right fun _ => alike.protects) e.symm))).mpr q
/-- The relay from the static game under another PRF. -/
def relay' : (x : Move (Graupel.scheme (keyed F prf) T N)) → Player F T N x.Reply
  | .oracle z => call (Move.oracle (S := scheme F T N) (.inl z))
  | .step i run x => call (Move.step (S := scheme F T N) i run x)
  | .corrupt _ => pure none
  | .ideal _ x => x.elim
theorem sure_aside {Z : Type} {V : Z → Type} {g : (z : Z) → V z} {p : Prog Z V α} {P}
    {r : (x : Z ⊕ Empty) → Unit → Prog Z V (Two V (fun _ => Unit) x × Unit)} (hr : ∀ z, r (.inl z) () = (·, ()) <$> call z) :
    Sure g ((onOracles p).serve r ()) P ↔ Sure g p fun a => P (a, ()) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact forall₂_congr fun b _ => ih b
  | ask z k ih => exact (congrArg (Sure g · P) (congrArg (· >>= _) (hr z))).to_iff.trans (ih _)
theorem sure_via {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} {g : (z : Z) → V z} {g' : (z : Z') → V' z} {r : (z : Z) → Prog Z' V' (V z)}
    (hr : ∀ z {β : Type} (k : V z → Prog Z' V' β) P, Sure g' (r z >>= k) P ↔ Sure g' (k (g z)) P) {p : Prog Z V α} {P} :
    Sure g' (p.via r) P ↔ Sure g p P := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact forall₂_congr fun b _ => ih b
  | ask z k ih => exact (hr z _ P).trans (ih _)
/-- A step of the party's code, on either side. -/
theorem code_down {p : Code E α} {keys P} (h : Sure (oraOf g) (p.via (primitives (keyed F (prfOf g)) keys)) P) :
    Sure g (p.via (Adaptive.answers F keys)) P :=
  (sure_via (g := Graupel.Control.answers (keyed F (prfOf g)) (oraOf g) keys) (by rintro (_ | _ | _) _ _ _ <;> rfl)).2
    ((sure_via (by rintro (_ | _ | _) _ _ _ <;> rfl)).1 h)
theorem fst_update {ι γ δ : Type} {i : DecidableEq ι} (f : ι → γ × δ) (a : ι) (x : γ) (y : δ) :
    (fun j => (update f a (x, y) j).1) = update (fun j => (f j).1) a x := by
  funext j; by_cases e : j = a <;> simp [e]
theorem move_down (x) (c : Conf F T N) (P) (h : Sure (oraOf g) ((Graupel.model (keyed F (prfOf g)) T N).answer x (down (prfOf g) c)) P) :
    Sure g ((relay' x).serve (model F T N).answer c) fun y => P (y.1, down (prfOf g) y.2) := by
  cases x with
  | oracle z => exact h
  | corrupt i => exact (congrArg P (if_neg fun c => c.1)).mp h
  | ideal _ x => exact x.elim
  | step i run x =>
    refine sure_bind.2 ?_
    change Sure g ((model F T N).answer (Move.step (S := scheme F T N) i run x) c) _
    rw [Model.answer] at h
    erw [Model.answer.eq_2]
    have same : (¬ (down (prfOf g) c).log.Corrupt i ∧ (Graupel.model (keyed F (prfOf g)) T N).allows (down (prfOf g) c).log i run x ∧
        (x.isLeft → ∀ t, ¬ (down (prfOf g) c).log.Started i run t)) ↔
        ¬ c.log.Corrupt i ∧ (model F T N).allows c.log i run x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i run t) := by
      rw [(alike (prf := prfOf g)).corrupt, (alike (prf := prfOf g)).started]; exact and_congr_right fun _ => and_congr_left fun _ => allows_down
    by_cases ok : ¬ c.log.Corrupt i ∧ (model F T N).allows c.log i run x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i run t)
    swap; · erw [if_neg ok]; rw [if_neg (mt same.1 ok)] at h; exact h
    erw [if_pos ok]; rw [if_pos (same.2 ok)] at h
    refine fun b m => sure_bind.2 (sure_pure.2 (sure_bind.2 ((sure_aside fun _ => rfl).2 ?_)))
    have u := (sure_aside fun _ => rfl).1 (sure_bind.1 (sure_bind.1 h b m))
    have fin (y : Output × List (Note types)) (s : State E) (h') : down (prfOf g) (⟨c.log.add (.step i run x y.1 y.2), @update _ _ (fun a b => propDecidable (a = b)) c.state i (s, h'), ()⟩ : Conf F T N) =
        ⟨(down (prfOf g) c).log.add (.step i run x y.1 y.2), @update _ _ (fun a b => propDecidable (a = b)) (down (prfOf g) c).state i s, ()⟩ := by
      unfold down; congr 1
      exact fst_update (i := fun a b => propDecidable (a = b)) c.state i s h'
    revert u
    show Sure _ ((input (c.state i).1.secrets x).elim _ _) _ → Sure _ ((input (c.state i).1.secrets x).elim _ _) _
    cases input (c.state i).1.secrets x with
    | none => exact fun u => (congrArg (fun v => P (some (Output.refused, []), v)) (fin (.refused, []) (c.state i).1 (c.state i).2)).mpr u
    | some x' => exact fun u => sure_map.2 ((code_down (sure_map.1 u)).mono fun y q => 
        (congrArg (fun v => P (some (y.1, notes y.1), v)) (fin (y.1, notes y.1) y.2 ((c.state i).1 :: (c.state i).2))).mpr q)
theorem entries_down (x : Party × ℕ × (Command types ⊕ Input)) (r) (c : Conf F T N) : Release.entries (keyed F prf) T N (down prf c) (.step x.1 x.2.1 x.2.2) r =
    entries F T N c (.step x.1 x.2.1 x.2.2) r := by
  obtain ⟨i, run, (_ | _ | _ | _ | _ | _ | _ | _)⟩ := x <;> rcases r with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _, _⟩ <;> rfl
theorem noted_down (x) (c : Conf F T N × List Release.Entry) (P)
    (h : Sure (oraOf g) (Release.answer (keyed F (prfOf g)) T N x (down (prfOf g) c.1, c.2)) P) :
    Sure g ((relay' x).serve (answer F T N) c) fun y => P (y.1, down (prfOf g) y.2.1, y.2.2) := by
  have u := move_down x c.1 _ (sure_map.1 h)
  cases x with
  | oracle z => exact u
  | corrupt i => exact u
  | ideal _ x => exact x.elim
  | step i run x => exact sure_bind.2 (sure_map.2 ((sure_bind.1 u).mono fun y q => entries_down (i, run, x) y.1 c.1 ▸ q))

/-! ## Programs -/
theorem relay_round (run x) (l : List Party) : (round (keyed F prf) T N run x l).via relay' = lifted F T N (round F T N run x l) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [lifted] at ih
    simp only [Graupel.Control.round, lifted, Hop.via_bind, Hop.via_pure, ih]; rfl
theorem relay_asks (p : Prog Oracle Oracle.Ans α) : (asks (keyed F prf) T N p).via relay' = lifted F T N (asks F T N p) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask z k ih => exact congrArg (Prog.ask (Move.oracle (S := scheme F T N) (.inl z))) (funext ih)
theorem relay_breaker (pk msg) : (breaker (keyed F prf) T N pk msg).via relay' = lifted F T N (breaker F T N pk msg) := relay_asks _
theorem relay_requested (pk t I msg l) :
    (requested (keyed F prf) T N pk t I msg l).via relay' = lifted F T N (requested F T N pk t I msg l) := by
  have r := @relay_round E F T N prf
  simp only [lifted] at r
  simp only [requested, prepare, lifted, Hop.via_bind, Hop.via_map, Hop.via_pure, r]
end Graupel.Adaptive.Control
