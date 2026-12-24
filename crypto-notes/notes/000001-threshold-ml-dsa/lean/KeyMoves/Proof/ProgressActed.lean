import KeyMoves.Proof.BlameActed

/-! # Rounds of requests are courses of acts -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {D : Design T} {C : Picks T} {X ι : Type} {q : ℕ} {c d : State T → Tab T (State T)} {K : Com T} {G : Finset ℕ}

/-- Code on the state alone, beside the memory and the keys. -/
def onState (c : State T → Tab T (State T)) : Led T X Unit := fun z => (fun s => ((), z.1, s, z.2.2)) <$> c z.2.1
/-- The code makes acts, and no reply to round 3. -/
abbrev Acts (D : Design T) (C : Picks T) (X : Type) (c : State T → Tab T (State T)) : Prop := Acted D C 0 (fun _ : Stage T X => True) (onState c)
/-- The exchanges of a round, where place `u` names `n u`, and what a place names. -/
def askAll (D : Design T) (K : Com T) (l : List (ℕ × ℕ)) (n : ℕ → List T.Name) (s : State T) : Tab T (State T) :=
  l.foldlM (fun st z => exchange D K (n z.1) st z) s
def wanted (D : Design T) (K : Com T) (sh : Sheet T) (s : State T) (u : ℕ) : List T.Name := if K.f + 1 ≤ #(claimed D K sh s u) then [D.H (.sheet sh)] else []
namespace Acts
theorem pure : Acts D C X Pure.pure := Acted.pure ()
theorem bind (a : Acts D C X c) (b : Acts D C X d) : Acts D C X fun s => c s >>= d :=
  Enacts.congr (Acted.bind a fun _ => b) fun z _ => by
    show _ = onState c z >>= fun p => onState d p.2
    simp only [onState, map_bind, bind_map_left]
theorem now {f : State T → State T → Tab T (State T)} (same : ∀ s, c s = f s s) (e : ∀ s, f s = f s.seen) (h : ∀ σ, Acts D C X (f σ)) : Acts D C X c :=
  Enacts.congr (Acted.now (f := fun σ => onState (f σ)) (fun s => congrArg onState (e s)) h) fun z _ => by
    show _ = onState (f z.2.1) z
    simp only [onState, same]
theorem act (x : Act T) {c : State T → Step T} (h : ∀ k s, step D C k x s = c s) (bears : x.bears = false) (opens : x.opensCoin = false) :
    Acts D C X fun s => attempt s (c s) :=
  Enacts.congr ((Acted.other opens).map fun _ => ()) fun z _ => by
    show _ = doAct D C x z >>= fun p => Pure.pure ((), p.2)
    simp only [onState, attempt, doAct, keyed_eq, real, host, h, (handed_of (D := D) bears).1, ite_self, Functor.map_map, bind_pure_comp]
    exact congrArg (· <$> _) (funext fun r => by cases r <;> rfl)
theorem fold {f : State T → ι → Tab T (State T)} (h : ∀ i, Acts D C X (f · i)) (l : List ι) : Acts D C X (l.foldlM f) := by
  induction l with
  | nil => exact pure
  | cons i l ih => exact (h i).bind ih
theorem exchange (names z) : Acts D C X (exchange D K names · z) := by
  refine now (f := fun σ s => attempt s (ask D s (K.owner z.1) K z.2 names) >>= _) (fun _ => rfl) (fun _ => rfl) fun σ =>
    (act (.ask ..) (fun _ _ => rfl) rfl rfl).bind (now (f := fun σ' => match (σ'.place (K.owner z.1)).asked (σ.place (K.owner z.1)).count with
      | none => Pure.pure
      | some (q, _) => fun s => attempt s (answer D s (K.owner z.2) q) >>= fun s =>
        if h : ∃ a : Answer T, s.logs.tags.getLast? = some (q.ct.secret, D.H (.answer q (a.ct.map fun _ => K.owner z.1) a)) then
          attempt s (file D s (K.owner z.1) (σ.place (K.owner z.1)).count h.choose) else Pure.pure s) (fun s => by split <;> simp only [*]) (fun _ => rfl) fun σ' => ?_)
  split
  · exact pure
  rename_i q _ _
  refine (act (.answer ..) (fun _ _ => rfl) rfl rfl).bind (now (f := fun σ'' s =>
    if h : ∃ a : Answer T, σ''.logs.tags.getLast? = some (q.ct.secret, D.H (.answer q (a.ct.map fun _ => K.owner z.1) a)) then
      attempt s (file D s (K.owner z.1) (σ.place (K.owner z.1)).count h.choose) else Pure.pure s) (fun _ => rfl) (fun _ => rfl) fun σ'' => ?_)
  by_cases h : ∃ a : Answer T, σ''.logs.tags.getLast? = some (q.ct.secret, D.H (.answer q (a.ct.map fun _ => K.owner z.1) a))
  · simp only [dif_pos h]; exact act (.file ..) (fun _ _ => rfl) rfl rfl
  · simp only [dif_neg h]; exact pure
theorem claimed_seen (sh : Sheet T) (s : State T) : claimed D K sh s = claimed D K sh s.seen := rfl
theorem mend (sh : Sheet T) (z : ℕ × List ℕ) : Acts D C X fun st => attempt st (mend D st (K.owner z.1) sh (claimed D K sh st z.1) z.2.toFinset) :=
  now (f := fun σ s => attempt s (KeyMoves.mend D s (K.owner z.1) sh (claimed D K sh σ z.1) z.2.toFinset)) (fun _ => rfl) (fun s => by rw [claimed_seen sh s])
    fun σ => act (.mend (K.owner z.1) sh (claimed D K sh σ z.1) z.2.toFinset) (c := fun s => KeyMoves.mend D s _ sh _ _) (fun _ _ => rfl) rfl rfl
theorem reads {Y : Type} {g : Y → State T → Tab T (State T)} {y : State T → Y} (e : ∀ s, y s = y s.seen) (h : ∀ n, Acts D C X (g n)) :
    Acts D C X fun s => g (y s) s := now (f := fun σ => g (y σ)) (fun _ => rfl) (fun s => congrArg g (e s)) fun _ => h _
theorem asks (l : List (ℕ × ℕ)) (n : ℕ → List T.Name) : Acts D C X (askAll D K l n) :=
  have h (z : ℕ × ℕ) : Acts D C X fun s => KeyMoves.exchange D K (n z.1) s z := exchange (n z.1) z
  fold h l
theorem requests (sh : Sheet T) : Acts D C X (requests D K G sh) :=
  (reads (g := askAll D K _) (y := wanted D K sh) (fun s => by unfold wanted; rw [claimed_seen sh s]) (asks _)).bind (fold (mend sh) _)
end Acts

/-- Rounds, each with the turn of the adversary after it. -/
theorem Acted.rounds {B : X → Environment T X} (hB : ∀ x, Law.Calls Act.opensCoin (B x) q) (h : Acts D C X c) (n : ℕ) :
    Acted D C (n * q) (fun _ => True) fun z : Stage T X => ((), ·) <$> (List.replicate n ()).foldlM
      (fun z _ => do (B z.1).serve (keyed (calm D C K G)) (← c z.2.1, z.2.2)) z := by
  have turn : Acted D C q (fun _ => True) fun z : Stage T X => ((), ·) <$> (B z.1).serve (keyed (calm D C K G)) z.2 :=
    .of_serve (fun m => ((), ·) <$> (B m).via fun x => if decide (¬ ∃ j ∈ G, x.stops = some (K.owner j)) then call x else Pure.pure none)
      (fun _ => calls_map _ (calls_filter _ (hB _))) fun z _ => by
      rw [serve_map, serve_via, Functor.map_map]
      congr 2; funext x s; rw [keyed_calm]
      by_cases e : ∃ j ∈ G, x.stops = some (K.owner j)
      · rw [if_pos e, if_neg (by simpa using e)]; rfl
      · rw [if_neg e, if_pos (by simpa using e), serve_call]
  induction n with
  | zero => exact Acted.pure ()
  | succ n ih =>
    refine Acted.le (Enacts.congr (Acted.bind h fun _ => turn.bind fun _ => ih) fun z _ => ?_) (by rw [add_mul]; omega)
    show _ = onState c z >>= fun p => (((), ·) <$> (B p.2.1).serve (keyed (calm D C K G)) p.2.2) >>= fun p => _
    simp only [onState, List.replicate_succ, List.foldlM_cons, map_bind, bind_map_left, bind_assoc]

end KeyMoves
