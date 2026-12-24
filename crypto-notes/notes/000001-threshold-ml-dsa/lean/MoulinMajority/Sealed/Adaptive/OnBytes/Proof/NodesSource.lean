import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.Eval
/-! # The service refuses no call of a standing machine

A process draws when it starts, and later reads seeds on the source of this draw alone. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac Still)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {V α β : Type}

/-- The steps make no call that c marks, and each result meets P. -/
def Avoids (c : Want G → Bool) (P : α → Prop) : Steps G α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Avoids c P (k b)
  | .ask x k => c x = false ∧ ∀ r, Avoids c P (k r)
section
variable {c : Want G → Bool} {P : α → Prop} {P' : β → Prop}
theorem Avoids.ret {a : α} (h : P a) : Avoids c P (pure a) := h
theorem Avoids.bind {p : Steps G α} {f : α → Steps G β} (h : Avoids c P p) (h' : ∀ a, P a → Avoids c P' (f a)) : Avoids c P' (p >>= f) := by
  show Avoids c P' (p.bind f)
  induction p with
  | ret a => exact h' a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Avoids.mono {Q : α → Prop} {p : Steps G α} (h : Avoids c P p) (u : ∀ a, P a → Q a) : Avoids c Q p := by
  induction p with
  | ret a => exact u a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Avoids.leaves {p : Steps G α} (h : Avoids c P p) : Leaves P p := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h.2 r)
theorem avoids_want {x : Want G} (h : c x = false) : Avoids c (fun _ => True) (want x) := ⟨h, fun _ => trivial⟩
theorem avoids_mapM {f : α → Steps G β} (h : ∀ a, Avoids c (fun _ => True) (f a)) (l : List α) : Avoids c (fun _ => True) (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ _ => ih.bind fun _ _ => trivial
theorem avoids_each {n} {f : Fin n → Steps G β} (h : ∀ a, Avoids c (fun _ => True) (f a)) : Avoids c (fun _ => True) (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ _ => (ih fun j => h j.succ).bind fun _ _ => trivial
theorem avoids_via {Q : Type} {R : Q → Type} {p : Prog Q R α} (h : Leaves P p) {r : (x : Q) → Steps G (R x)} (h' : ∀ x, Avoids c (fun _ => True) (r x)) :
    Avoids c P (p.via r) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact (h' x).bind fun y _ => ih y (h y)
end
/-- A draw, or seeds on a source other than u. -/
def strays (u : Source) : Want G → Bool | .nonce _ => true | .seeds s _ => s ≠ u | _ => false
variable (a : Proc G) (i : Party G) (D : Form G V) (l : Shares G)
theorem avoids_seeds (th) : Avoids (strays (G := G) a.source) (fun _ => True) (want (.seeds a.source th)) := avoids_want (by simp [strays])
theorem avoids_needs (u rid old f) (x : Need G) : Avoids (strays u) (fun _ => True) (needs i D rid old f x) := by
  rcases x with _ | ⟨_, _, _ | _⟩ | _ | _
  exacts [avoids_want rfl, (avoids_want rfl).bind fun _ _ => avoids_want rfl, (avoids_want rfl).bind fun _ _ => avoids_want rfl, trivial, avoids_want rfl]
theorem avoids_inner (u c old new k x) : Avoids (strays u) (fun _ => True) (a.inner i D l c old new k x) := by
  refine (avoids_via (Hop.leaves_true _) (avoids_needs i D u _ _ _)).bind fun y _ => ?_
  dsimp only
  split
  · split
    exacts [Avoids.bind (avoids_each fun _ => by exact avoids_want (x := .tag ..) rfl) fun _ _ => trivial, trivial]
  · trivial
theorem avoids_coins (salt) : Avoids (strays a.source) (fun _ => True) (a.coins i salt) := by
  unfold Proc.coins; split
  · exact (avoids_seeds ..).bind fun _ _ => Avoids.bind (avoids_each fun _ => by
      exact (avoids_want (x := .pub _) rfl).bind fun _ _ => trivial) fun _ _ => by exact trivial
  · trivial
/-- An input draws nothing, reads seeds on the source of the process alone, and keeps this source. -/
theorem avoids_take (armed x) : Avoids (strays a.source) (fun y => ∀ b ∈ y, b.2.source = a.source) (a.take i D l armed x) := by
  have no : Avoids (strays a.source) (fun y => ∀ b ∈ y, b.2.source = a.source) (pure none : Steps G (Option (Word G × Proc G))) := .ret nofun
  have yes {w} {b : Proc G} (e : b.source = a.source) :
    Avoids (strays a.source) (fun y => ∀ b ∈ y, b.2.source = a.source) (pure (some (w, b)) : Steps G (Option (Word G × Proc G))) := .ret fun _ u => by cases u; exact e
  unfold Proc.take
  split
  · exact no
  cases x with
  | first nonces list =>
    dsimp only; split
    swap; · exact no
    refine (avoids_want rfl).bind fun _ _ => ?_
    split
    · exact yes rfl
    exact (avoids_want rfl).bind fun _ _ => (avoids_want rfl).bind fun _ _ => (avoids_inner ..).bind fun _ _ => (avoids_seeds a _).bind fun _ _ =>
      Avoids.bind (avoids_mapM (fun _ => by exact avoids_want (x := .pub _) rfl) _) fun _ _ =>
      Avoids.bind (avoids_mapM (fun _ => (avoids_want (x := .runKey ..) rfl).bind fun _ _ => by exact avoids_want (x := .pub _) rfl) _) fun _ _ => yes rfl
  | reply r handed tags sum list own =>
    dsimp only; split
    swap; · exact no
    refine (avoids_want rfl).bind fun _ _ => ?_
    split
    · exact yes rfl
    have rest (b : Bool) (_ : True) : Avoids (strays a.source) (fun y => ∀ b ∈ y, b.2.source = a.source) (if ¬ b ∨ r.request.1 ≠ [] then a.drop .nothing else do
        let th ← want (.hash (.view a.th r { list with of := only (taggers a.t a.depth) list }))
        let y ← a.inner i D l (← a.coins i r.sid) a.th th 0 (.inr (.reply r handed tags))
        let a := { a with th := th, past := r :: a.past, memory := y.2 }
        match y.1.1 with
        | .sent b => do
          let last := i ∉ a.t.signers ∧ commits a.memory
          let z ← want (.close .view th (taggers a.t a.depth) last (a.bytes i D b (← want (.seeds a.source a.first)) y.1.2))
          pure (some (.sealed z, { a with live := ¬ last }))
        | .complaint j => a.drop (.complaint j)
        | _ => if ready a.memory then pure (some (.nothing, a)) else a.drop .nothing) := by
      split
      · exact yes rfl
      refine (avoids_want rfl).bind fun _ _ => (avoids_coins ..).bind fun _ _ => (avoids_inner ..).bind fun y _ => ?_
      dsimp only
      split
      · exact (avoids_seeds a _).bind fun _ _ => (avoids_want rfl).bind fun _ _ => yes rfl
      · exact yes rfl
      · split <;> exact yes rfl
    dsimp only
    split
    · exact (Avoids.ret trivial).bind rest
    · cases sum
      exacts [(Avoids.ret (a := false) trivial).bind rest, (avoids_want rfl).bind rest]
  | handed marks =>
    dsimp only; split
    exacts [Avoids.bind (avoids_mapM (fun _ => by exact avoids_want (x := .expects ..) rfl) _) fun _ _ => yes rfl, no]
  | stop =>
    dsimp only; split
    swap; · exact no
    unfold Proc.stop; split
    exacts [no, (avoids_seeds a _).bind fun _ _ => Avoids.bind (avoids_mapM (fun _ => by exact avoids_want (x := .runKey ..) rfl) _) fun _ _ =>
      (avoids_want rfl).bind fun _ _ => yes rfl]
  | sign k r =>
    dsimp only; split
    swap; · exact no
    unfold Proc.sign; split
    swap; · exact no
    refine (avoids_want rfl).bind fun _ _ => (avoids_inner ..).bind fun _ _ => .ret fun b e => ?_
    split at e <;> cases e
    rfl
  | online k x tags =>
    dsimp only; unfold Proc.online; split
    swap; · exact no
    split
    exacts [(avoids_want rfl).bind fun _ _ => (avoids_inner ..).bind fun _ _ => yes rfl, no]
  | drop => dsimp only; split; exacts [yes rfl, no]
  | spoil k =>
    refine .ret fun b e => ?_
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
    rfl
  | pass => exact no
theorem avoids_reads (u y) : Avoids (strays u) (fun _ => True) (a.reads i D l y) := by
  cases y with
  | reply y =>
    simp only [Proc.reads]
    split_ifs
    all_goals first | exact trivial | exact (avoids_want (x := .pub _) rfl).bind fun _ _ => trivial
  | _ => exact trivial

/-- Machine i has drawn on the source of each of its processes. -/
def Desk.Drew (d : Desk G V) (i : Party G) (k : Vault G) : Prop := ∀ p, ∀ a ∈ d.procs p, (i, a.source) ∈ k.sources
/-- The draw of a step with the input x and the word w. -/
def drew (x : Command (types G V) ⊕ Order G V) (w : Word G) : List (Party G × Source) :=
  match x, w with | .inr (.start _ _ s _), .nonce _ => [(i, s)] | _, _ => []
variable {a i D l} {d : Desk G V} {k : Vault G}
theorem Desk.Drew.put (h : d.Drew i k) (p) {o : Option (Proc G)} (u : ∀ a ∈ o, (i, a.source) ∈ k.sources) :
    Desk.Drew { d with procs := update d.procs p o } i k := fun p' a m => by
  by_cases c : p' = p
  · subst c; simp only [update_self] at m; exact u a m
  · simp only [update_of_ne c] at m; exact h p' a m
theorem Desk.Drew.mono {k' : Vault G} (h : d.Drew i k) (u : k.sources ⊆ k'.sources) : d.Drew i k' := fun p a m => u (h p a m)
theorem avoids_give {a : Proc G} {p} (h : d.Drew i k) (e : d.procs p = some a) (x) :
    Avoids (strays a.source) (fun y => y.2.Drew i k) (d.give i D l p x) := by
  unfold Desk.give
  rw [e]
  refine (avoids_take ..).bind fun y u => ?_
  split
  exacts [h.put _ fun _ m => by cases m; exact (u _ rfl).symm ▸ h _ _ e, h]
theorem give_none {p} (e : d.procs p = none) (x) : d.give i D l p x = pure ((.nothing, none), d) := by
  unfold Desk.give; rw [e]
/-- A step is the draw of a process that starts, or it draws nothing and reads seeds on no source but one on which the machine has drawn. -/
theorem desk_cases (h : d.Drew i k) (x) : (∃ p t u parts, x = .inr (.start p t u parts) ∧ d.step i D l x =
      (fun y => ((.nonce y, none), { d with procs := update d.procs p (some { t := t, source := u, nonce := y, parts := parts }) })) <$> want (.nonce u)) ∨
    ∃ c : Want G → Bool, (∀ w, c w = false → k.noted i w = k ∧ (k.Refuses i w → i ∈ k.fallen)) ∧
      Avoids c (fun y => y.2.Drew i k ∧ drew i x y.1.1 = []) (d.step i D l x) := by
  have all : ∀ w : Want G, (fun _ => true) w = false → k.noted i w = k ∧ (k.Refuses i w → i ∈ k.fallen) := nofun
  have own {p} {a : Proc G} (e : d.procs p = some a) (w : Want G) (c : strays a.source w = false) : k.noted i w = k ∧ (k.Refuses i w → i ∈ k.fallen) := by
    refine ⟨(by cases w <;> first | rfl | cases c), fun u => u.elim id fun ⟨s, th, e', n⟩ => ?_⟩
    subst e'; exact (n (by rw [show s = a.source by simpa [strays] using c]; exact h _ _ e)).elim
  unfold Desk.step
  split
  · exact .inr ⟨_, all, h, rfl⟩
  · exact .inr ⟨_, all, h, rfl⟩
  · split
    exacts [.inl ⟨_, _, _, _, rfl, rfl⟩, .inr ⟨_, all, h, rfl⟩]
  · refine .inr ⟨_, all, .ret ⟨?_, rfl⟩⟩
    dsimp only; split
    exacts [h.put _ (h _), h]
  · rename_i p x
    cases e : d.procs p with
    | none => rw [give_none e]; exact .inr ⟨_, all, h, rfl⟩
    | some a => exact .inr ⟨_, own e, (avoids_give h e x).mono fun _ u => ⟨u, rfl⟩⟩
  · rename_i p y
    cases e : d.procs p with
    | none => exact .inr ⟨_, all, (Avoids.ret (P := fun _ => True) trivial).bind fun x _ => by rw [give_none e]; exact ⟨h, rfl⟩⟩
    | some a => exact .inr ⟨_, own e, (avoids_reads ..).bind fun x _ => (avoids_give h e x).bind fun _ u => ⟨u, rfl⟩⟩

variable [now : Bad] {g : Tbl G} {guard ideal : Bool} {s : Mid G}
theorem eval_avoids {c : Want G → Bool} {P : α → Prop} {p : Steps G α} (h : Avoids c P p) (hc : ∀ w, c w = false → k.noted i w = k) (e : s.vault = k) :
    P (runs g guard ideal i p s).1 ∧ (runs g guard ideal i p s).2.vault = k := by
  induction p generalizing s with
  | ret a => exact ⟨h, e⟩
  | draw q f ih => exact ih _ (h _) e
  | ask x f ih => rw [runs_ask]; exact ih _ (h.2 _) (by rw [does_vault, e, hc x h.1])
/-- After a step the vault has noted its draw, and nothing else. -/
theorem runs_desk (h : d.Drew i s.vault) (x) : let y := runs g guard ideal i (d.step i D l x) s
    y.1.2.Drew i y.2.vault ∧ y.2.vault = { s.vault with sources := drew i x y.1.1.1 ++ s.vault.sources } := by
  obtain ⟨p, t, u, parts, rfl, e⟩ | ⟨c, hc, v⟩ := desk_cases (D := D) (l := l) h x
  · rw [e]; exact ⟨(h.mono (List.subset_cons_self ..)).put _ fun _ m => by cases m; exact .head _, rfl⟩
  · obtain ⟨⟨a, b⟩, e⟩ := eval_avoids (g := g) (guard := guard) (ideal := ideal) v (fun w u => (hc w u).1) rfl
    exact ⟨e.symm ▸ a, by rw [e, b]; rfl⟩
theorem eval_served {c : Want G → Bool} {P : α → Prop} {p : Steps G α} (h : Avoids c P p)
    (hc : ∀ w, c w = false → k.noted i w = k ∧ (k.Refuses i w → i ∈ k.fallen)) (n : Bad.of k.fallen.toFinset = now) (hi : i ∉ k.fallen) (e : s.vault = k) :
    eval g ((p.via fun w => (.ask (.want i w) .ret : Serving G _)).serve (mid guard ideal) s) = runs g guard ideal i p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q f ih => exact ih _ (h _) e
  | ask x f ih =>
    have : mid guard ideal (.want i x) s = s.want guard ideal i x := by subst e n; exact if_neg fun u => hi ((hc x h.1).2 u)
    rw [runs_ask, ← ih _ (h.2 _) (by rw [does_vault, e, (hc x h.1).1])]
    exact (eval_bind ..).trans (by rw [this]; rfl)
/-- The service answers each call of a step of a standing machine. -/
theorem eval_desk (n : Bad.of s.vault.fallen.toFinset = now) (hi : i ∉ s.vault.fallen) (h : d.Drew i s.vault) (x) :
    eval g (((d.step i D l x).via fun w => (.ask (.want i w) .ret : Serving G _)).serve (mid guard ideal) s) = runs g guard ideal i (d.step i D l x) s := by
  obtain ⟨p, t, u, parts, rfl, e⟩ | ⟨c, hc, v⟩ := desk_cases (D := D) (l := l) h x
  · have : mid guard ideal (.want i (.nonce u)) s = s.want guard ideal i (.nonce u) := by subst n; exact if_neg fun c => c.elim hi nofun
    rw [e]; exact (eval_bind ..).trans (by rw [this]; rfl)
  · exact eval_served v hc n hi rfl
end MoulinMajority.Adaptive.Sealed.OnBytes
