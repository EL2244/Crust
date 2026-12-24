import RimeCapped.Witness.Any.Reads
import RimeCapped.Witness.Any.Numbers
/-! # Rounds of requests: holders and corrupt signers are read alike -/
noncomputable section
namespace RimeCapped.Any.Wit
open Classical Finset Function Common Row RimeCapped.Wit
variable {G : Sharing} {α β : Type} {D : Draws G} {O : Ora D} {key : Key G} {P : Plan G}

/-- The state of the holders and the state of the corrupt signers. -/
abbrev World (G : Sharing) := State G × State G
variable {W W' : World G} {n n' : Fin G.ρ.T}
variable (O key P) in
/-- The caller's code p can give v and lead from W to W'. -/
def Crewed (p : Crew D α) (W : World G) (v : α) (W' : World G) : Prop := Can O.rel ((p W.2).serve (answer D P.a key) W.1) ((v, W'.2), W'.1)
theorem Crewed.pure {b v : α} (c : Crewed O key P (pure b) W v W') : v = b ∧ W' = W := by
  obtain ⟨⟨e, e₂⟩, e₁⟩ : (v = b ∧ W'.2 = W.2) ∧ W'.1 = W.1 := by simpa using (show ((v, W'.2), W'.1) = ((b, W.2), W.1) from c)
  exact ⟨e, Prod.ext e₁ e₂⟩
theorem Crewed.bind {p : Crew D α} {f : α → Crew D β} {v} (c : Crewed O key P (p >>= f) W v W') :
    ∃ b T, Crewed O key P p W b T ∧ Crewed O key P (f b) T v W' := by
  obtain ⟨⟨⟨b, t⟩, u⟩, c, c'⟩ := can_bind.1 (serve_seq (answer D P.a key) (p W.2) (fun r => f r.1 r.2) W.1 ▸ show Can _ _ _ from c)
  exact ⟨b, (u, t), c, c'⟩
theorem Crewed.lift {p : Lead D α} {b v} (k : Reads O p b) (c : Crewed O key P (liftM p) W v W') : v = b ∧ W' = W := by
  obtain ⟨u, c, c'⟩ := can_bind.1 (serve_seq (answer D P.a key) p (fun r => Pure.pure (r, W.2)) W.1 ▸ show Can _ _ _ from c)
  cases k.eq _ _ _ _ c
  exact Crewed.pure (b := b) c'
theorem Crewed.obind {p : OptionT (Crew D) α} {f : α → OptionT (Crew D) β} {o} (c : Crewed O key P (p >>= f).run W o W') :
    (Crewed O key P p.run W none W' ∧ o = none) ∨ ∃ b T, Crewed O key P p.run W (some b) T ∧ Crewed O key P (f b).run T o W' := by
  rw [OptionT.run_bind] at c
  obtain ⟨_ | b, T, c, c'⟩ := Crewed.bind (p := p.run) c
  · obtain ⟨rfl, rfl⟩ := c'.pure; exact .inl ⟨c, rfl⟩
  · exact .inr ⟨b, T, c, c'⟩
theorem Crewed.nbind {b : Option α} {f : α → OptionT (Crew D) β} {o} (c : Crewed O key P (need b >>= f).run W o W') :
    (b = none ∧ o = none ∧ W' = W) ∨ ∃ v, b = some v ∧ Crewed O key P (f v).run W o W' := by
  rcases c.obind with ⟨c, e⟩ | ⟨v, T, c, c'⟩
  · exact .inl ⟨c.pure.1.symm, e, c.pure.2⟩
  · exact .inr ⟨v, c.pure.1.symm, c.pure.2 ▸ c'⟩
theorem Crewed.olift {p : Crew D α} {o} (c : Crewed O key P (liftM p : OptionT (Crew D) α).run W o W') : ∃ b, Crewed O key P p W b W' ∧ o = some b := by
  obtain ⟨u, T, d, e⟩ := Crewed.bind (p := p) (f := fun a => Pure.pure (some a)) c
  obtain ⟨rfl, rfl⟩ := e.pure; exact ⟨_, d, rfl⟩
theorem Crewed.lbind {p : Crew D α} {f : α → OptionT (Crew D) β} {o} (c : Crewed O key P (liftM p >>= f).run W o W') :
    ∃ b T, Crewed O key P p W b T ∧ Crewed O key P (f b).run T o W' := by
  rcases c.obind with ⟨d, -⟩ | ⟨v, T, d, c'⟩ <;> obtain ⟨u, d', ⟨⟩⟩ := d.olift
  exact ⟨_, _, d', c'⟩
theorem Crewed.read {p : Lead D α} {b} {f : α → OptionT (Crew D) β} {o} (k : Reads O p b) (c : Crewed O key P (liftM p >>= f).run W o W') :
    Crewed O key P (f b).run W o W' := by
  obtain ⟨u, T, d, c'⟩ := Crewed.lbind (p := liftM p) c
  obtain ⟨rfl, rfl⟩ := d.lift k
  exact c'
/-- A round whose replies must all come. -/
theorem Crewed.all [Inhabited α] {p : Fin G.ρ.T → Crew D (Option α)} {f : (Fin G.ρ.T → α) → OptionT (Crew D) β} {o}
    (c : Crewed O key P (all D p >>= f).run W o W') : ∃ v T, Crewed O key P (each _ p) W v T ∧
      (((∃ n, v n = none) ∧ o = none ∧ W' = T) ∨ ∃ w, (v = fun n => some (w n)) ∧ Crewed O key P (f w).run T o W') := by
  rw [Wit.all, bind_assoc] at c
  obtain ⟨v, T, d, c'⟩ := c.lbind
  exact ⟨v, _, d, (Crewed.nbind c').imp (fun h => ⟨every_eq_none.1 h.1, h.2⟩) fun ⟨w, e, h⟩ => ⟨w, every_eq_some.1 e, h⟩⟩
theorem Crewed.send {m : Move G} {v} (c : Crewed O key P (send D P n m) W v W') :
    if P.S.at n ∈ G.C.1 then Can O.crew.rel (inside D P.a P.shown m W.2) (v, W'.2) ∧ W'.1 = W.1
    else Can O.rel (answer D P.a key m W.1) (v, W'.1) ∧ W'.2 = W.2 := by
  unfold Crewed Wit.send at c
  split_ifs at c ⊢
  · exact can_byCode c
  · simp only [serve_map, serve_call, can_map, Prod.mk.injEq] at c
    obtain ⟨u, c, ⟨rfl, e⟩, e'⟩ := c
    exact ⟨e' ▸ c, e⟩

/-! ## One request -/
variable (P) in
/-- The state that holds the session of the signer at the place n, the answers and the key that it reads, and a move that it makes. -/
def World.side (W : World G) (n : Fin G.ρ.T) : State G := if P.S.at n ∈ G.C.1 then W.2 else W.1
variable (P) in
def Ora.side (O : Ora D) (n : Fin G.ρ.T) : Ora D := if P.S.at n ∈ G.C.1 then O.crew else O
variable (P) in
def keyOf (key : Key G) (n : Fin G.ρ.T) : Key G := if P.S.at n ∈ G.C.1 then P.shown else key
variable (P) in
def World.move (W : World G) (n : Fin G.ρ.T) (x : Next G) : World G :=
  if P.S.at n ∈ G.C.1 then (W.1, W.2.moved (P.number n) (P.S.at n) x) else (W.1.moved (P.number n) (P.S.at n) x, W.2)
variable (P) in
/-- The signer at the place n has the session u and the books b. -/
def World.Has (W : World G) (n : Fin G.ρ.T) (u : Session G) (b : Books G.ρ) : Prop := Wit.Has (W.side P n) P.t P.gid (P.number n) (P.S.at n) u b
variable {u : Session G} {b : Books G.ρ} {x : Next G}
theorem World.Has.move_self (H : W.Has P n u b) (x : Next G) : (W.move P n x).Has P n x.u x.b := by
  have lt := (List.getElem?_eq_some_iff.1 H.session).1
  unfold World.Has World.side World.move at *
  split_ifs at * <;> exact ⟨H.key, H.gid, List.getElem?_set_self lt, update_self ..⟩
theorem World.Has.move_ne (H : W.Has P n' u b) (ne : n ≠ n') (x : Next G) : (W.move P n x).Has P n' u b := by
  have ne' : P.S.at n' ≠ P.S.at n := (at_injective P.S).ne ne.symm
  unfold World.Has World.side World.move at *
  split_ifs at * with h h' h' <;> first
    | exact H
    | exact ⟨H.key, H.gid, (List.getElem?_set_ne fun e => ne (number_inj (by simp only [h, h']) e)).trans H.session,
        (update_of_ne ne' ..).trans H.books⟩
variable (P) in
/-- What stays in the state of the holders, and the approvals and flags that are new. -/
structure Frame (s s' : State G) (ap : Bytes → Prop) (fl : Flag G → Prop) : Prop where
  (key : s'.key = s.key) (gid : s'.gid = s.gid)
  old : ∀ h < P.first, s'.sessions[h]? = s.sessions[h]?
  books : ∀ l ∉ P.S.honest, s'.books l = s.books l
  approved : ∀ m, m ∈ s'.approved ↔ m ∈ s.approved ∨ ap m
  flags : ∀ f, f ∈ s'.flags ↔ f ∈ s.flags ∨ fl f
section
variable {s s' s'' : State G} {ap ap' : Bytes → Prop} {fl fl' : Flag G → Prop}
theorem Frame.refl (s : State G) : Frame P s s (fun _ => False) fun _ => False := ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, by simp, by simp⟩
theorem Frame.congr (F : Frame P s s' ap fl) (h : ∀ m, ap m ↔ ap' m) (h' : ∀ f, fl f ↔ fl' f) : Frame P s s' ap' fl' :=
  funext (fun m => propext (h m)) ▸ funext (fun m => propext (h' m)) ▸ F
theorem Frame.trans (F : Frame P s s' ap fl) (F' : Frame P s' s'' ap' fl') : Frame P s s'' (fun m => ap m ∨ ap' m) fun f => fl f ∨ fl' f :=
  ⟨F'.key.trans F.key, F'.gid.trans F.gid, fun h k => (F'.old h k).trans (F.old h k), fun l k => (F'.books l k).trans (F.books l k),
    fun m => by rw [F'.approved, F.approved, or_assoc], fun f => by rw [F'.flags, F.flags, or_assoc]⟩
end
theorem frame_move (W : World G) (n x) : Frame P W.1 (W.move P n x).1 (fun m => P.S.at n ∉ G.C.1 ∧ m ∈ x.ap) (fun f => P.S.at n ∉ G.C.1 ∧ f ∈ x.fl) ∧
    (W.move P n x).1.sessions.length = W.1.sessions.length := by
  unfold World.move
  split_ifs with h
  · exact ⟨(Frame.refl _).congr (by simp [h]) (by simp [h]), rfl⟩
  · exact ⟨⟨rfl, rfl, fun k lt => List.getElem?_set_ne (lt.trans_le (le_number h)).ne', fun l k => update_of_ne (by rintro rfl; exact k (mem_honest.2 h)) ..,
      fun m => by simp [State.moved, h, or_comm], fun f => by simp [State.moved, h, or_comm]⟩, List.length_set⟩
variable (O key P) in
/-- From the session u and the books b, the code f gives r and makes the move x at the place n. -/
def Acts (n : Fin G.ρ.T) (f : Crew D α) (u : Session G) (b : Books G.ρ) (r : α) (x : Next G) : Prop :=
  ∀ W v W', W.Has P n u b → Crewed O key P f W v W' → v = r ∧ W' = W.move P n x
theorem acts_send {m : Move G} {r} (hm : ∀ s, inside D P.a P.shown m s = answer D P.a P.shown m s)
    (k : ∀ s, Has s P.t P.gid (P.number n) (P.S.at n) u b →
      Is (O.side P n).rel (answer D P.a (keyOf P key n) m s) (r, s.moved (P.number n) (P.S.at n) x)) : Acts O key P n (send D P n m) u b r x := by
  intro W v W' H c
  have c := c.send
  have k := k _ H
  unfold World.move
  unfold Ora.side keyOf World.side at k
  split_ifs at c k ⊢
  · obtain ⟨e, e'⟩ := Prod.mk.inj (k.eq _ (hm _ ▸ c.1)); exact ⟨e, Prod.ext c.2 e'⟩
  · obtain ⟨e, e'⟩ := Prod.mk.inj (k.eq _ c.1); exact ⟨e, Prod.ext e' c.2⟩
theorem acts_pure (r : α) : Acts O key P n (pure r) u b r ⟨u, b, [], []⟩ := fun W v W' H c => by
  refine c.pure.imp_right fun e => e.trans ?_
  have := Has.moved_self H
  unfold World.move
  unfold World.side at this
  split_ifs at this ⊢ <;> rw [this]

/-! ## Whole rounds -/
variable (P) in
/-- After a round of the moves x. -/
structure Moved (W W' : World G) (x : Fin G.ρ.T → Next G) : Prop where
  has : ∀ n, W'.Has P n (x n).u (x n).b
  frame : Frame P W.1 W'.1 (fun m => ∃ n, P.S.at n ∉ G.C.1 ∧ m ∈ (x n).ap) fun f => ∃ n, P.S.at n ∉ G.C.1 ∧ f ∈ (x n).fl
  length : W'.1.sessions.length = W.1.sessions.length
theorem Crewed.round {f : Fin G.ρ.T → Crew D α} {u : Fin G.ρ.T → Session G} {b : Fin G.ρ.T → Books G.ρ} {r : Fin G.ρ.T → α} {x : Fin G.ρ.T → Next G} {v} (c : Crewed O key P (each _ f) W v W')
    (H : ∀ n, W.Has P n (u n) (b n)) (A : ∀ n, Acts O key P n (f n) (u n) (b n) (r n) (x n)) : v = r ∧ Moved P W W' x := by
  suffices h : ∀ k (e : Fin k → Fin G.ρ.T), Injective e → ∀ W v, (∀ i, W.Has P (e i) (u (e i)) (b (e i))) →
      Crewed O key P (each k fun i => f (e i)) W v W' → (v = fun i => r (e i)) ∧ (∀ i, W'.Has P (e i) (x (e i)).u (x (e i)).b) ∧
        (∀ n u b, (∀ i, e i ≠ n) → W.Has P n u b → W'.Has P n u b) ∧
        Frame P W.1 W'.1 (fun m => ∃ i, P.S.at (e i) ∉ G.C.1 ∧ m ∈ (x (e i)).ap) (fun f => ∃ i, P.S.at (e i) ∉ G.C.1 ∧ f ∈ (x (e i)).fl) ∧
        W'.1.sessions.length = W.1.sessions.length from
    let k := h _ id injective_id W v H c; ⟨k.1, k.2.1, k.2.2.2.1, k.2.2.2.2⟩
  intro k e inj W v H c
  induction k generalizing W with
  | zero =>
    obtain ⟨rfl, rfl⟩ := c.pure
    exact ⟨Subsingleton.elim _ _, fun i => i.elim0, fun _ _ _ _ h => h, (Frame.refl _).congr (by simp) (by simp), rfl⟩
  | succ k ih =>
    obtain ⟨y, T, c₁, c⟩ := c.bind
    obtain ⟨w, T', c₂, c⟩ := c.bind
    obtain ⟨rfl, rfl⟩ := c.pure
    have ne (i : Fin k) : e 0 ≠ e i.succ := inj.ne (Fin.succ_ne_zero i).symm
    obtain ⟨rfl, rfl⟩ := A _ _ _ _ (H 0) c₁
    obtain ⟨rfl, p₁, p₂, p₃, p₄⟩ := ih (fun i => e i.succ) (inj.comp (Fin.succ_injective k)) _ w (fun i => (H i.succ).move_ne (ne i) _) c₂
    exact ⟨Fin.cons_self_tail fun i => r (e i), Fin.cases (p₂ _ _ _ (fun i => (ne i).symm) ((H 0).move_self _)) p₁,
      fun n u b h k => p₂ n u b (fun i => h _) (k.move_ne (h 0) _),
      ((frame_move W _ _).1.trans p₃).congr (fun _ => (Fin.exists_fin_succ (P := fun i => P.S.at (e i) ∉ G.C.1 ∧ _ ∈ (x (e i)).ap)).symm)
        fun _ => (Fin.exists_fin_succ (P := fun i => P.S.at (e i) ∉ G.C.1 ∧ _ ∈ (x (e i)).fl)).symm, p₄.trans (frame_move W _ _).2⟩
/-- What Commit adds for the signer at the place n. -/
def Ora.entry (O : Ora D) (P : Plan G) (tk : Dig) (n : Fin G.ρ.T) : List (Party G × Session G) :=
  ((O.commit (P.S.at n) P.a.2 P.gid tk).map fun r => (P.S.at n, Session.committed r.2)).toList
theorem Crewed.commits {v} (c : Crewed O key P (each _ fun n => Wit.send D P n (.commit (P.S.at n))) W v W') (g₁ : W.1.gid = some P.gid)
    (g₂ : W.2.gid = some P.gid) : ∃ tk : Fin G.ρ.T → Dig, (v = fun n => (O.commit (P.S.at n) P.a.2 P.gid (tk n)).map (·.1)) ∧
      W'.1 = { W.1 with sessions := W.1.sessions ++ ((List.finRange _).filter (P.S.at · ∉ G.C.1)).flatMap fun n => O.entry P (tk n) n } ∧
      W'.2 = { W.2 with sessions := W.2.sessions ++ ((List.finRange _).filter (P.S.at · ∈ G.C.1)).flatMap fun n => O.entry P (tk n) n } := by
  suffices h : ∀ k (e : Fin k → Fin G.ρ.T) (W : World G) v, W.1.gid = some P.gid → W.2.gid = some P.gid →
      Crewed O key P (each k fun i => Wit.send D P (e i) (.commit (P.S.at (e i)))) W v W' →
      ∃ tk : Fin k → Dig, (v = fun i => (O.commit (P.S.at (e i)) P.a.2 P.gid (tk i)).map (·.1)) ∧
      W'.1 = { W.1 with sessions := W.1.sessions ++ ((List.finRange k).filter fun i => P.S.at (e i) ∉ G.C.1).flatMap fun i => O.entry P (tk i) (e i) } ∧
      W'.2 = { W.2 with sessions := W.2.sessions ++ ((List.finRange k).filter fun i => P.S.at (e i) ∈ G.C.1).flatMap fun i => O.entry P (tk i) (e i) } from
    h _ id W v g₁ g₂ c
  intro k e W v g₁ g₂ c
  induction k generalizing W with
  | zero => obtain ⟨rfl, rfl⟩ := c.pure; exact ⟨0, Subsingleton.elim _ _, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨y, T, c₁, c⟩ := c.bind
    obtain ⟨w, T', c₂, c⟩ := c.bind
    obtain ⟨rfl, rfl⟩ := c.pure
    have one : ∃ tk, y = (O.commit (P.S.at (e 0)) P.a.2 P.gid tk).map (·.1) ∧
        T.1 = { W.1 with sessions := W.1.sessions ++ if P.S.at (e 0) ∉ G.C.1 then O.entry P tk (e 0) else [] } ∧
        T.2 = { W.2 with sessions := W.2.sessions ++ if P.S.at (e 0) ∈ G.C.1 then O.entry P tk (e 0) else [] } := by
      have c₁ := c₁.send
      split_ifs at c₁ ⊢ with h
      · simp only [inside, g₂, Option.elim, can_map, Prod.mk.injEq] at c₁
        obtain ⟨⟨o, d, e₁, e₂⟩, e₃⟩ := c₁
        obtain ⟨tk, rfl⟩ := can_commit d
        exact ⟨tk, e₁, by rw [e₃, List.append_nil], by rw [e₂, ← g₂]; rfl⟩
      · simp only [answer, g₁, Option.filter, h, not_false_eq_true, decide_true, if_true, Option.elim, can_map, Prod.mk.injEq] at c₁
        obtain ⟨⟨o, d, e₁, e₂⟩, e₃⟩ := c₁
        obtain ⟨tk, rfl⟩ := can_commit d
        exact ⟨tk, e₁, by rw [e₂, ← g₁]; rfl, by rw [e₃, List.append_nil]⟩
    obtain ⟨tk, rfl, t₁, t₂⟩ := one
    obtain ⟨tks, rfl, p₁, p₂⟩ := ih (fun i => e i.succ) T w (by rw [t₁]; exact g₁) (by rw [t₂]; exact g₂) c₂
    refine ⟨Fin.cons tk tks, funext (Fin.cases rfl fun _ => rfl), ?_, ?_⟩
    · rw [p₁, t₁, List.finRange_succ, List.filter_cons, List.filter_map]
      by_cases h : P.S.at (e 0) ∈ G.C.1 <;> simp [h, List.flatMap_map, Function.comp_def]
    · rw [p₂, t₂, List.finRange_succ, List.filter_cons, List.filter_map]
      by_cases h : P.S.at (e 0) ∈ G.C.1 <;> simp [h, List.flatMap_map, Function.comp_def]
end RimeCapped.Any.Wit
