import Graupel.Turns.Crew.Proof.OpenersBox
import Graupel.Turns.Crew.Proof.OpenersCommit
/-! # Graupel by turns: an opener is shown only once its session is open -/
noncomputable section
namespace Graupel.Turns.Crew.Hidden
open Classical Finset Function Common Common.Threshold Common.Hop
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party} {α β γ : Type}

/-! ## One distribution as the image of another -/
def Tied (Rel : α → β → Prop) (p : PMF α) (q : PMF β) : Prop := ∃ φ, p = q.map φ ∧ ∀ y ∈ q.support, Rel (φ y) y
theorem Tied.pure {Rel : α → β → Prop} {a b} (h : Rel a b) : Tied Rel (.pure a) (.pure b) :=
  ⟨fun _ => a, (PMF.pure_map (fun _ => a) b).symm, fun _ m => (PMF.mem_support_pure_iff ..).1 m ▸ h⟩
theorem Tied.left {Rel : α → β → Prop} {Rel' : α → γ → Prop} {p q} (h : Tied Rel p q) (f : β → γ) (e : ∀ a b, Rel a b → Rel' a (f b)) :
    Below' Rel' p (q.map f) := fun G G' le => by
  obtain ⟨φ, rfl, k⟩ := h
  rw [avg_map, avg_map]; exact avg_le_avg fun y m => le _ _ (e _ _ (k y m))
theorem Tied.right {Rel : α → β → Prop} {Rel' : γ → α → Prop} {p q} (h : Tied Rel p q) (f : β → γ) (e : ∀ a b, Rel a b → Rel' (f b) a) :
    Below' Rel' (q.map f) p := fun G G' le => by
  obtain ⟨φ, rfl, k⟩ := h
  rw [avg_map, avg_map]; exact avg_le_avg fun y m => le _ _ (e _ _ (k y m))

/-! ## Code that draws nothing and reads no name -/
def NotName : Cells → Prop | .inr (.inr _) => False | _ => True
def Quiet (p : Here α) : Prop := NoDraw p ∧ Only NotName p
theorem Quiet.pure (a : α) : Quiet (Pure.pure a : Here α) := ⟨trivial, trivial⟩
theorem Quiet.bind {p : Here α} {f : α → Here β} (h : Quiet p) (h' : ∀ a, Quiet (f a)) : Quiet (p >>= f) :=
  ⟨noDraw_bind h.1 fun a => (h' a).1, h.2.bind fun a => (h' a).2⟩
theorem Quiet.map {p : Here α} (f : α → β) (h : Quiet p) : Quiet (f <$> p) := h.bind fun _ => .pure _
theorem Quiet.each {n : ℕ} {f : Fin n → Here α} (h : ∀ i, Quiet (f i)) : Quiet (each n f) :=
  ⟨noDraw_each fun i => (h i).1, only_each fun i => (h i).2⟩
theorem quiet_ora (z) : Quiet (oraCell z) := ⟨noDraw_call _, only_call trivial⟩
theorem quiet_own (z) : Quiet (ownCell z) := ⟨noDraw_call _, only_call trivial⟩
theorem quiet_digest (pk msg) : Quiet (digest (fun y => oraCell (.H y)) pk msg) :=
  (quiet_ora _).bind fun _ => (quiet_ora _).bind fun _ => .pure _
theorem quiet_among {p : Secrets} (D : Finset Party) {f : Party → Code E Key} (h : ∀ j, Quiet ((f j).via (answers F C true p))) :
    Quiet ((among D f).via (answers F C true p)) := by
  rw [among, via_each]
  refine .each fun j => ?_
  split_ifs
  exacts [Hop.via_map .. ▸ (h j).map _, .pure _]
theorem quiet_gate (p : Secrets) (v j k) : Quiet ((gateValue (E := E) p v j k).via (answers F C true p)) := by
  rw [gateValue, via_call]
  show Quiet (if j ∈ C then _ else _)
  split_ifs
  exacts [.pure _, quiet_own _]
theorem quiet_approval (p : Secrets) (rid S μ j k) : Quiet ((approvalValue (E := E) p rid S μ j k).via (answers F C true p)) := by
  rw [approvalValue, via_call]
  show Quiet (if j ∈ C then _ else _)
  split_ifs
  exacts [.pure _, quiet_own _]
theorem quiet_keys (p : Secrets) (x) : Quiet ((maskKeys (E := E) p x).via (answers F C true p)) := by
  rw [maskKeys, Hop.via_bind]
  exact (quiet_among _ fun _ => quiet_gate ..).bind fun _ => Hop.via_map .. ▸ (quiet_among _ fun _ => quiet_approval ..).map _
variable {g : (c : Sealed.Cell (box F Z C)) → c.Ans _} {guard : Bool} {ω : (box F Z C).Ω} {b : List Name}
theorem seen_pull (c : Cells) (h : NotName c) : seen g false c = pull g c := by
  rcases c with (z | c) | z | n
  · cases z <;> rfl
  · rfl
  · rfl
  · exact h.elim
theorem Quiet.left {p : Here α} (h : Quiet p) : fixed (pull g) p = .pure (eval (pull g) p) := fixed_eval _ h.1
theorem Quiet.right {p : Here α} (h : Quiet p) : run g guard ω (up p) b = .pure (eval (pull g) p, b) := by
  rw [up, run_via, only_same h.2 seen_pull, h.left, PMF.pure_map]
theorem fixed_next {Q : Type} {R : Q → Type} {G : (x : Q) → R x} {p : Prog Q R α} {a} (h : fixed G p = .pure a) (f : α → Prog Q R β) :
    fixed G (p >>= f) = fixed G (f a) := by rw [fixed_bind, h, PMF.pure_bind]

/-! ## Graupel's steps at a table -/
variable (F C) in
def olds (G : (c : Cells) → c.Ans) (p : Secrets) (c : Call E) : c.Ans := eval G (answers F C true p (.inl c))
theorem fixed_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (G : (x : Q') → R' x) {f : (x : Q) → Prog Q' R' (R x)}
    (h : ∀ x, NoDraw (f x)) (p : Prog Q R α) : fixed G (p.via f) = fixed (fun x => eval G (f x)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask x k ih => exact (fixed_next (fixed_eval _ (h x)) _).trans (ih _)
theorem noDraw_answers (p : Secrets) (c : Call E) : NoDraw (answers F C true p (.inl c)) := by
  rcases c with z | x | ⟨j, x⟩
  · exact noDraw_call _
  · trivial
  · show NoDraw (if j ∈ C then _ else _)
    split_ifs
    · trivial
    · rcases x with _ | _ | ⟨_, _, u, _⟩
      iterate 2 exact noDraw_call _
      cases u <;> exact noDraw_call _
theorem fixed_other (G : (c : Cells) → c.Ans) (s : State E) (p r x) : fixed G ((step Z s r (.other x)).via (answers F C true p)) =
    (fixed (olds F C G p) (Graupel.step s r x)).map fun y => (.other y.1, y.2) := by
  rw [step, Hop.via_map, fixed_map, old, Proof.Text.via_twice]
  simp only [via_call]
  rw [fixed_via G (noDraw_answers p)]; rfl
theorem olds_same (commit : Bool) (p : Secrets) (c : Call E) (h : NoName c) (h' : commit → NoCommit c) :
    olds F C (seen g commit) p c = olds F C (pull g) p c := by
  rcases c with z | x | ⟨j, x⟩
  · cases z
    case wCommit => cases commit; exacts [rfl, (h' rfl).elim]
    all_goals rfl
  · rfl
  · show Hop.eval _ (if j ∈ C then _ else _) = Hop.eval _ (if j ∈ C then _ else _)
    split_ifs
    · rfl
    · rcases x with _ | _ | ⟨_, _, u, _⟩
      iterate 2 rfl
      cases u <;> first | rfl | exact h.elim
theorem commits {p : Secrets} (h : p.id ∉ C) : Commits (names g) p.id (olds F C (pull g) p) (olds F C (seen g true) p) :=
  ⟨fun c u v => olds_same true p c u fun _ => v, fun _ _ => congrArg (Hop.eval (pull g)) (if_neg h), fun _ _ _ _ => rfl⟩
theorem run_usual (commit : Bool) (r x) (s : State E) : run g guard ω (usual F Z C commit r x s) b =
    (fixed (olds F C (seen g commit) s.secrets) (Graupel.step s r x)).map fun y => ((.other y.1, y.2), b) := by
  rw [usual, run_via, fixed_other, PMF.map_comp]; rfl

/-! ## The invariant -/
variable (C) in
/-- held names the session in which an attempt was opened. -/
structure Inv (p : Party → Secrets) (held : Name → Option Session) (s : Party → State E) (u : Hid) (b : List Name) : Prop where
  secrets : ∀ i, (s i).secrets = p i
  ids : ∀ i, (p i).id = i
  free : ∀ i rid a, Free (s i) rid a → held (i, rid, a) = none
  runs : ∀ i r t rid v μ x kept, (s i).run r = .opened t rid v μ x kept → (∃ a, (kept a).isSome) ∧
    ∀ a, (kept a).isSome → held (i, rid, a) = some ⟨v, i, rid, t.signers, u.signers i r, μ⟩
  shown : ∀ n ∈ b, ∃ x, held n = some x ∧ u.Open C (p n.1).handle x
  flips : ∀ x a, u.flips x a → held (x.party, x.rid, a) = some x
  touched : ∀ x a, (x, a) ∈ u.touched → u.Open C (p x.party).handle x ∨ held (x.party, x.rid, a) = some x
variable {p held} {s : Party → State E} {u : Hid} {i : Party}
theorem Inv.keeps (h : Inv C p held s u b) {s' : State E} (k : Keeps (s i) s') : Inv C p held (update s i s') u b := by
  have at' (j) : Keeps (s j) (update s i s' j) := by
    by_cases e : j = i
    · subst e; rwa [update_self]
    · rw [update_of_ne e]; exact .refl
  exact ⟨fun j => (at' j).secrets.trans (h.secrets j), h.ids, fun j rid a f => h.free j rid a ((at' j).free rid a f),
    fun j r _ _ _ _ _ _ e => let ⟨_, e, k⟩ := (at' j).runs r _ _ _ _ _ _ e
      by simpa only [k] using h.runs j r _ _ _ _ _ _ e, h.shown, h.flips, h.touched⟩
theorem Inv.shows (h : Inv C p held s u b) {b'} (k : ∀ n ∈ b', n ∈ b ∨ ∃ x, held n = some x ∧ u.Open C (p n.1).handle x) :
    Inv C p held s u b' := { h with shown := fun n m => (k n m).elim (h.shown n) id }
theorem Inv.sends (h : Inv C p held s u b) {l} (k : u.sent ⊆ l) : Inv C p held s { u with sent := l } b :=
  { h with shown := fun n m => let ⟨x, e, o⟩ := h.shown n m; ⟨x, e, fun c m => k (o c m)⟩
           touched := fun x a m => (h.touched x a m).imp_left fun o c m => k (o c m) }
theorem Inv.fresh (h : Inv C p held s u b) {t view x kept rid a} (batch : (s i).batch rid = some (.ready t view x kept))
    (m : (kept a).isSome) : held (i, rid, a) = none := h.free i rid a (by unfold Free; rw [batch]; exact m)
theorem Inv.opens (h : Inv C p held s u b) {s₀ t view x kept rid} {I : Finset Attempt} {S μ v r l b' ses} (hs : s i = s₀)
    (batch : s₀.batch rid = some (.ready t view x kept)) (ne : I.Nonempty) (full : ∀ a ∈ I, (kept a).isSome) (sub : u.sent ⊆ l)
    (hx : ses = ⟨v, i, rid, t.signers, S, μ⟩) (mem : ∀ n ∈ b', n ∈ b ∨ ∃ a ∈ I, (ses, a) ∈ u.touched ∧ (i, rid, a) = n) :
    Inv C p (fun n => if n.1 = i ∧ n.2.1 = rid ∧ n.2.2 ∈ I then some ses else held n)
      (update s i ((s₀.put r (.opened t rid v μ x fun a => if a ∈ I then kept a else none)).store rid
        (.ready t view x fun a => if a ∈ I then none else kept a)))
      ⟨update u.signers i (update (u.signers i) r S), l, I.toList.map (ses, ·) ++ u.touched,
        update u.flips ses fun a => u.flips ses a ∨ (ses, a) ∉ u.touched ∧ a ∈ I⟩ b' := by
  subst hs
  have pa : ses.party = i := hx ▸ rfl
  have ri : ses.rid = rid := hx ▸ rfl
  have old {n y} (k : held n = some y) : ¬ (n.1 = i ∧ n.2.1 = rid ∧ n.2.2 ∈ I) := by
    obtain ⟨j, d, a⟩ := n
    rintro ⟨(rfl : j = i), (rfl : d = rid), (m : a ∈ I)⟩
    rw [h.fresh batch (full a m)] at k; cases k
  have grow {hd y} (o : u.Open C hd y) (c) (m : c ∈ needs C hd y) : c ∈ l := sub (o c m)
  have keep {n y} (e : held n = some y) : (if n.1 = i ∧ n.2.1 = rid ∧ n.2.2 ∈ I then some ses else held n) = some y :=
    (if_neg (old e)).trans e
  refine ⟨fun j => ?_, h.ids, fun j d a k => ?_, fun j r' t' d v' μ' x' kept' e => ?_, fun n m => ?_, fun y a k => ?_, fun y a m => ?_⟩
  · by_cases e : j = i
    · subst e; rw [update_self]; exact h.secrets j
    · rw [update_of_ne e]; exact h.secrets j
  · by_cases e : j = i
    swap; · rw [update_of_ne e] at k; exact (if_neg fun w => e w.1).trans (h.free j d a k)
    subst e
    rw [update_self] at k
    unfold Free at k
    by_cases e : d = rid
    · subst e
      rw [show (State.store _ d _).batch d = some _ from update_self ..] at k
      by_cases m : a ∈ I
      · simp [m] at k
      · exact (if_neg fun w => m w.2.2).trans (h.fresh batch (by simpa [m] using k))
    · rw [show (State.store _ rid _).batch d = _ from update_of_ne e ..] at k
      exact (if_neg fun w => e w.2.1).trans (h.free j d a k)
  · by_cases here : j = i ∧ r' = r
    · obtain ⟨rfl, rfl⟩ := here
      rw [update_self] at e
      cases (update_self r' _ (s j).run).symm.trans e
      obtain ⟨a, m⟩ := ne
      refine ⟨⟨a, by simpa [m] using full a m⟩, fun a k => ?_⟩
      have m : a ∈ I := by_contra fun m => by simp [m] at k
      simp [m, hx]
    · have e' : (s j).run r' = .opened t' d v' μ' x' kept' := by
        by_cases w : j = i
        · subst w; rw [update_self] at e; exact (update_of_ne (fun w => here ⟨rfl, w⟩) ..).symm.trans e
        · rwa [update_of_ne w] at e
      have sg : update u.signers i (update (u.signers i) r S) j r' = u.signers j r' := by
        by_cases w : j = i
        · subst w; rw [update_self, update_of_ne fun w => here ⟨rfl, w⟩]
        · rw [update_of_ne w]
      exact (h.runs j r' _ _ _ _ _ _ e').imp_right fun k a m => by dsimp only; rw [sg]; exact keep (k a m)
  · rcases mem n m with k | ⟨a, k, w, rfl⟩
    · obtain ⟨y, e, o⟩ := h.shown n k
      exact ⟨y, keep e, grow o⟩
    · exact ⟨ses, if_pos ⟨rfl, rfl, k⟩, grow (pa ▸ (h.touched _ _ w).resolve_right fun e => old e ⟨pa, ri, k⟩)⟩
  · by_cases e : y = ses
    · subst e
      rcases (congrFun (update_self y _ u.flips) a).mp k with k | k
      exacts [keep (h.flips _ _ k), if_pos ⟨pa, ri, k.2⟩]
    · exact keep (h.flips _ _ ((congrFun (update_of_ne e _ u.flips) a).mp k))
  · rcases List.mem_append.1 m with m | m
    · obtain ⟨a', m, e⟩ := List.mem_map.1 m
      cases e; exact .inr (if_pos ⟨pa, ri, mem_toList.1 m⟩)
    · exact (h.touched y a m).imp grow keep
theorem late_flips (nm : Name → Opener) (ses : Session) (I : Finset Attempt) {kept : ByAttempt (Kept E)} (full : ∀ a ∈ I, (kept a).isSome) :
    update (u.late nm).hides ses (fun a => if (ses, a) ∈ (u.late nm).touched then (u.late nm).hides ses a else
      (if a ∈ I then (kept a).map (named nm ses.party ses.rid a) else none).elim ((u.late nm).hides ses a) (·.opener)) =
    fun y a => if update u.flips ses (fun a => u.flips ses a ∨ (ses, a) ∉ u.touched ∧ a ∈ I) y a then nm (y.party, y.rid, a) else 0 := by
  funext y a
  by_cases e : y = ses
  swap; · simp only [update_of_ne e]; rfl
  subst e
  simp only [update_self, Hid.late]
  by_cases v : (y, a) ∈ u.touched
  · simp [v]
  by_cases m : a ∈ I
  · obtain ⟨k, ek⟩ := Option.isSome_iff_exists.1 (full a m)
    simp [v, m, ek, named]
  · simp [v, m]
theorem fill_update (nm) (s' : State E) : update (fun j => fill nm (s j)) i (fill nm s') = fun j => fill nm (update s i s' j) := by
  funext j
  by_cases e : j = i
  · subst e; simp
  · simp [update_of_ne e]
end Graupel.Turns.Crew.Hidden
