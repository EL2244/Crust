import Sylvanite.Proof.Math.Passwords.BridgeLin
/-! Single use of sessions that carry their numbers, and how it gives `Lin`. -/
namespace Sylvanite.Pw
open Final
variable {K S SK K₀ SK₀ α β γ ι : Type}

abbrev Sts (S : Type) := List (Option S)
/-- Distinct open sessions. -/
def Own (t : Sts S) (l : List (S × ℕ)) : Prop := (l.map Prod.snd).Nodup ∧ ∀ p ∈ l, t[p.2]? = some (some p.1)

def okStep : ∀ q : Call K (S × ℕ) SK, Sts S → (q.Ans → Sts S → Prop) → Prop
  | .oprf .gen, _, _ => False
  | .oprf (.validate ..), _, _ => False
  | .oprf (.blind ..), t, P => ∀ r : Option (Bytes × S),
      P (r.map fun o => (o.1, o.2, t.length)) (t ++ [r.map Prod.snd])
  | .oprf (.finalize st _), t, P => t[st.2]? = some (some st.1) ∧ ∀ y, P y (t.set st.2 none)
  | _, t, P => ∀ r, P r t

/-- No key is made, and only open sessions are finalized. -/
def Ok (Q : α → Sts S → Prop) : Hon K (S × ℕ) SK α → Sts S → Prop
  | .pure a, t => Q a t
  | .query q k, t => okStep q t fun r t => Ok Q (k r) t
  | .sample _ k, t => ∀ r, Ok Q (k r) t

theorem okStep.mono {q : Call K (S × ℕ) SK} {t} {P P' : q.Ans → Sts S → Prop} (h : okStep q t P)
    (hP : ∀ r t, P r t → P' r t) : okStep q t P' := by
  rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _
  case oprf.gen => exact h
  case oprf.validate => exact h
  case oprf.finalize => exact ⟨h.1, fun y => hP _ _ (h.2 y)⟩
  all_goals exact fun r => hP _ _ (h r)

theorem Ok.bind {Q : α → Sts S → Prop} {Q' : β → Sts S → Prop} {c : Hon K (S × ℕ) SK α} {f t} (h : Ok Q c t)
    (hf : ∀ a t, Q a t → Ok Q' (f a) t) : Ok Q' (c >>= f) t := by
  induction c generalizing t with
  | pure a => exact hf _ _ h
  | query q k ih => exact okStep.mono h fun r t h => ih r h
  | sample p k ih => exact fun r => ih r (h r)

theorem Own.sub {t : Sts S} {l l'} (h : Own t l) (e : l'.Subperm l) : Own t l' :=
  ⟨by obtain ⟨x, p, q⟩ := e; exact (p.map _).nodup_iff.1 (h.1.sublist (q.map _)), fun p hp => h.2 p (e.subset hp)⟩

theorem Own.add {t : Sts S} {l} (h : Own t l) (o) : Own (t ++ [o]) l :=
  ⟨h.1, fun p hp => by
    have := h.2 p hp
    rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.1 this).1]⟩

theorem Own.new {t : Sts S} {l} (h : Own t l) (s) : Own (t ++ [some s]) ((s, t.length) :: l) := by
  refine ⟨List.nodup_cons.2 ⟨fun hm => ?_, h.1⟩, ?_⟩
  · obtain ⟨p, hp, e⟩ := List.mem_map.1 hm
    have := (List.getElem?_eq_some_iff.1 (h.2 p hp)).1
    omega
  · rintro p (_ | ⟨_, hp⟩)
    · simp
    · exact (h.add _).2 p hp

theorem Own.close {t : Sts S} {p l} (h : Own t (p :: l)) : Own (t.set p.2 none) l :=
  ⟨h.1.of_cons, fun x hx => by
    rw [List.getElem?_set_ne]
    · exact h.2 x (.tail _ hx)
    · intro e; exact (List.nodup_cons.1 h.1).1 (List.mem_map.2 ⟨x, hx, e.symm⟩)⟩

/-- The program may finalize the sessions `pre`, and its result `a` holds the sessions `post a`. -/
structure Tr (pre : List (S × ℕ)) (c : Hon K (S × ℕ) SK α) (post : α → List (S × ℕ)) : Prop where
  out : ∀ t fr, Own t (pre ++ fr) → Ok (fun a t' => Own t' (post a ++ fr)) c t

/-- The sessions in a result that may be an error. -/
def orNil (post : α → List β) : Except Err α → List β
  | .ok a => post a
  | .error _ => []

def TrP (pre : List (S × ℕ)) (c : Party K (S × ℕ) SK α) (post : α → List (S × ℕ)) : Prop :=
  Tr pre c.run (orNil post)

/-- Neither uses nor returns sessions. -/
abbrev Calm (c : Hon K (S × ℕ) SK α) : Prop := Tr [] c fun _ => []
abbrev CalmP (c : Party K (S × ℕ) SK α) : Prop := TrP [] c fun _ => []

namespace Tr
theorem pure' {pre} {a : α} {post : α → List (S × ℕ)} (h : (post a).Subperm pre) :
    Tr (K := K) (SK := SK) pre (pure a) post := ⟨fun _ _ o => o.sub ((List.subperm_append_right _).2 h)⟩
/-- `fr` is kept for later. -/
theorem bind {pre pre₁} (fr) {c : Hon K (S × ℕ) SK α} {mid} {f : α → Hon K (S × ℕ) SK β} {post}
    (h : Tr pre₁ c mid) (e : (pre₁ ++ fr).Subperm pre) (hf : ∀ a, Tr (mid a ++ fr) (f a) post) :
    Tr pre (c >>= f) post := ⟨fun t fr' o =>
  (h.out t (fr ++ fr') (o.sub (by rw [← List.append_assoc]; exact (List.subperm_append_right _).2 e))).bind
    fun a t' o' => (hf a).out t' fr' (by rwa [List.append_assoc])⟩
theorem calm_bind {pre} {c : Hon K (S × ℕ) SK α} {f : α → Hon K (S × ℕ) SK β} {post}
    (h : Calm c) (hf : ∀ a, Tr pre (f a) post) : Tr pre (c >>= f) post := bind pre h (.refl _) hf
theorem mono {pre pre'} (fr) {c : Hon K (S × ℕ) SK α} {post post'} (h : Tr pre c post)
    (e : (pre ++ fr).Subperm pre') (e' : ∀ a, (post' a).Subperm (post a ++ fr)) : Tr pre' c post' := by
  simpa using bind fr (f := pure) h e fun a => pure' (e' a)
theorem map {pre pre'} (fr) {c : Hon K (S × ℕ) SK α} {f : α → β} {post post'} (h : Tr pre c post)
    (e : (pre ++ fr).Subperm pre') (e' : ∀ a, (post' (f a)).Subperm (post a ++ fr)) : Tr pre' (f <$> c) post' :=
  bind fr h e fun a => pure' (e' a)
theorem calm_map {pre} {c : Hon K (S × ℕ) SK α} {f : α → β} {post} (h : Calm c)
    (e : ∀ a, (post (f a)).Subperm pre) : Tr pre (f <$> c) post := map pre h (.refl _) e
theorem ite {pre} {p : Prop} [Decidable p] {a b : Hon K (S × ℕ) SK α} {post} (h : p → Tr pre a post)
    (h' : ¬ p → Tr pre b post) : Tr pre (if p then a else b) post := by split_ifs with e; exacts [h e, h' e]
theorem run {pre} {c : Party K (S × ℕ) SK α} {post} (h : TrP pre c post) : Tr pre c.run (orNil post) := h
theorem calm_run {c : Party K (S × ℕ) SK α} (h : CalmP c) : Calm c.run :=
  mono [] h (.refl _) fun a => List.nil_subperm
theorem logged {pre} {c : Hon K (S × ℕ) (Key SK) α} {post} (h : Tr pre c post) (l) :
    Tr pre (c.sim logged l) fun o => post o.1 := by
  refine ⟨fun t fr o => ?_⟩
  have := h.out t fr o
  clear h o
  induction c generalizing t l with
  | pure a => exact this
  | sample p k ih => exact fun r => ih r l t (this r)
  | query q k ih =>
    rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _
    case oprf.gen => exact this
    case oprf.validate => exact this
    case oprf.finalize => exact ⟨this.1, fun y => ih _ _ _ (this.2 y)⟩
    all_goals exact fun r => ih _ _ _ (this r)
theorem coin (p : PMF α) : Calm (Comp.coin p : Hon K (S × ℕ) SK α) := ⟨fun _ _ o _ => o⟩
theorem rand (n) : Calm (Comp.ask (R := Call.Ans) (.rand n) : Hon K (S × ℕ) SK _) := ⟨fun _ _ o _ => o⟩
theorem corrupt (k) : Calm (Comp.ask (R := Call.Ans) (.oprf (.corrupt k)) : Hon K (S × ℕ) SK _) := ⟨fun _ _ o _ => o⟩
theorem elim {pre} (o : Option ι) {a : Hon K (S × ℕ) SK α} {f post} (h : Tr pre a post)
    (h' : ∀ i, Tr pre (f i) post) : Tr pre (o.elim a f) post := by cases o; exacts [h, h' _]
end Tr

namespace TrP
theorem pure' {pre} {a : α} {post : α → List (S × ℕ)} (h : (post a).Subperm pre) :
    TrP (K := K) (SK := SK) pre (pure a) post := Tr.pure' h
theorem calm_pure (a : α) : CalmP (pure a : Party K (S × ℕ) SK α) := pure' (.refl _)
theorem throw' {pre} (e) {post : α → List (S × ℕ)} : TrP (K := K) (SK := SK) pre (throw e) post :=
  Tr.pure' List.nil_subperm
theorem bind {pre pre₁} (fr) {c : Party K (S × ℕ) SK α} {mid} {f : α → Party K (S × ℕ) SK β} {post}
    (h : TrP pre₁ c mid) (e : (pre₁ ++ fr).Subperm pre) (hf : ∀ a, TrP (mid a ++ fr) (f a) post) :
    TrP pre (c >>= f) post :=
  Tr.bind fr h e fun a => by cases a; exacts [Tr.pure' List.nil_subperm, hf _]
theorem calm_bind {pre} {c : Party K (S × ℕ) SK α} {f : α → Party K (S × ℕ) SK β} {post}
    (h : CalmP c) (hf : ∀ a, TrP pre (f a) post) : TrP pre (c >>= f) post := bind pre h (.refl _) hf
/-- The first part uses the sessions and returns none. -/
theorem use_bind {pre} {c : Party K (S × ℕ) SK α} {f : α → Party K (S × ℕ) SK β} {post}
    (h : TrP pre c fun _ => []) (hf : ∀ a, TrP [] (f a) post) : TrP pre (c >>= f) post :=
  bind [] h (by simp [List.Subperm.refl]) hf
theorem mono {pre pre'} {c : Party K (S × ℕ) SK α} {post post'} (h : TrP pre c post)
    (e : pre.Subperm pre') (e' : ∀ a, (post' a).Subperm (post a)) : TrP pre' c post' :=
  Tr.mono [] h (by simpa) fun a => by cases a; exacts [List.nil_subperm, by simpa [orNil] using e' _]
theorem map {pre} {c : Party K (S × ℕ) SK α} {f : α → β} {post post'} (h : TrP pre c post)
    (e' : ∀ a, (post' (f a)).Subperm (post a)) : TrP pre (f <$> c) post' := by
  rw [map_eq_pure_bind]; exact bind [] h (by simp [List.Subperm.refl]) fun a => pure' (by simpa using e' a)
theorem calm_map {c : Party K (S × ℕ) SK α} {f : α → β} (h : CalmP c) : CalmP (f <$> c) := h.map fun _ => .refl _
theorem discard' {c : Party K (S × ℕ) SK α} (h : CalmP c) : CalmP (discard c) := by
  simp only [discard, Functor.mapConst, Function.comp_def]; exact h.calm_map
theorem lift' {pre} {c : Hon K (S × ℕ) SK α} {post} (h : Tr pre c post) : TrP pre (ExceptT.lift c) post :=
  Tr.map [] h (by simp [List.Subperm.refl]) fun _ => by simp [orNil, List.Subperm.refl]
theorem ite {pre} {p : Prop} [Decidable p] {a b : Party K (S × ℕ) SK α} {post} (h : p → TrP pre a post)
    (h' : ¬ p → TrP pre b post) : TrP pre (if p then a else b) post := by split_ifs with e; exacts [h e, h' e]
theorem mapM {f : ι → Party K (S × ℕ) SK α} {pre : ι → List (S × ℕ)} {post} (l : List ι)
    (h : ∀ i, TrP (pre i) (f i) post) : TrP (l.flatMap pre) (l.mapM f) (·.flatMap post) := by
  induction l with
  | nil => exact pure' (.refl _)
  | cons i l ih =>
    rw [List.mapM_cons]
    exact bind _ (h i) (.refl _) fun a => bind (post a) ih List.perm_append_comm.subperm fun _ =>
      pure' List.perm_append_comm.subperm
theorem new_mapM {f : ι → Party K (S × ℕ) SK α} {post} (l : List ι) (h : ∀ i, TrP [] (f i) post) :
    TrP [] (l.mapM f) (·.flatMap post) := (mapM l h).mono (by simp) fun _ => .refl _
theorem calm_mapM {f : ι → Party K (S × ℕ) SK α} (l : List ι) (h : ∀ i, CalmP (f i)) : CalmP (l.mapM f) :=
  (new_mapM l h).mono (.refl _) fun _ => List.nil_subperm
theorem elim {pre} (o : Option ι) {a : Party K (S × ℕ) SK α} {f post} (h : TrP pre a post)
    (h' : ∀ i, TrP pre (f i) post) : TrP pre (o.elim a f) post := by cases o; exacts [h, h' _]
theorem need (e) (o : Option α) : CalmP (need e o : Party K (S × ℕ) SK α) := by
  cases o; exacts [throw' e, calm_pure _]
theorem check (e p) : CalmP (check e p : Party K (S × ℕ) SK _) := .ite (fun _ => calm_pure _) fun _ => throw' e
theorem lift (x : Except Err α) : CalmP (lift x : Party K (S × ℕ) SK α) := Tr.pure' (by cases x <;> exact .refl _)
theorem rand (n) : CalmP (rand n : Party K (S × ℕ) SK _) := lift' (.rand n)
theorem hard (c s y) : CalmP (call (.hard c s y) : Party K (S × ℕ) SK _) := lift' ⟨fun _ _ o _ => o⟩
theorem hash (n l f) : CalmP (hash n l f : Party K (S × ℕ) SK _) := calm_map (lift' ⟨fun _ _ o _ => o⟩)
theorem mask (l f d) : CalmP (mask l f d : Party K (S × ℕ) SK _) :=
  calm_bind (calm_mapM _ fun _ => hash ..) fun _ => calm_pure _
theorem input (p) : CalmP (input p : Party K (S × ℕ) SK _) := hash ..
theorem rw (c k t x y) : CalmP (rw c k t x y : Party K (S × ℕ) SK _) :=
  calm_bind (hash ..) fun _ => calm_bind (hard ..) fun _ => hash ..
theorem enclose (k c s) : CalmP (enclose k c s : Party K (S × ℕ) SK _) :=
  calm_bind (rand _) fun _ => calm_bind (mask ..) fun _ => calm_bind (hash ..) fun _ => calm_pure _
theorem disclose (k c s) : CalmP (disclose k c s : Party K (S × ℕ) SK _) :=
  calm_bind (check ..) fun _ => calm_bind (hash ..) fun _ => calm_bind (check ..) fun _ => mask ..
theorem enrolment (sh k) : CalmP (enrolment sh k : Party K (S × ℕ) SK _) := calm_bind (need ..) fun _ => calm_pure _
theorem spend (r n t f k c q) : CalmP (spend r n t f k c q : Party K (S × ℕ) SK _) :=
  calm_bind (hash ..) fun _ => calm_bind (lift _) fun _ => calm_bind (check ..) fun _ => calm_pure _
theorem ask (sh k t x) : TrP [] (ask sh k t x : Party K (S × ℕ) SK _) fun o => [o.2.1] := by
  refine calm_bind (need ..) fun _ => bind (pre₁ := []) [] (mid := fun r => (r.map Prod.snd).toList) (lift' ?_) (.refl _) fun r => ?_
  · refine ⟨fun t fr o r => ?_⟩
    cases r
    · exact o.add _
    · exact o.new _
  · cases r
    · exact throw' _
    · rename_i r
      show TrP _ (Pw.check .oprf _ >>= fun _ => pure (put32 r.1, r.2, _)) _
      exact calm_bind (check ..) fun _ => pure' (by simp [List.Subperm.refl])
theorem finalize (ps b) : TrP (ps.map Prod.fst) (finalize ps b : Party K (S × ℕ) SK _) fun _ => [] := by
  induction ps generalizing b with
  | nil => exact calm_pure _
  | cons p ps ih =>
    refine calm_bind (check ..) fun _ => bind (pre₁ := [p.1]) (ps.map Prod.fst) (mid := fun _ => []) (lift' ?_) (.refl _)
      fun _ => calm_bind (need ..) fun _ => use_bind (ih _) fun _ => calm_pure _
    exact ⟨fun t fr o => ⟨o.2 _ (.head _), fun _ => o.close⟩⟩
theorem agree (ps b) : TrP (ps.map Prod.fst) (agree ps b : Party K (S × ℕ) SK _) fun _ => [] :=
  use_bind (finalize ..) fun _ => calm_bind (need ..) fun _ => calm_bind (check ..) fun _ => calm_pure _
theorem answers (seen t ws) : CalmP (answers seen t ws : Party K (S × ℕ) SK _) := by
  induction ws with
  | nil => exact calm_pure _
  | cons w ws ih =>
    obtain ⟨sk, req, id, len⟩ := w
    simp only [Pw.answers]
    split
    · exact ih.calm_map
    · refine calm_bind (lift' ⟨fun _ _ o _ => o⟩) fun r => ?_
      cases r
      · exact calm_pure _
      · exact .ite (fun _ => calm_pure _) fun _ => ih.calm_map
theorem evaluate {β} (sh keys seen t asks) {bud} (b : β) (hb : ∀ n c b, CalmP (bud n c b)) :
    CalmP (evaluate sh keys seen t asks bud b : Party K (S × ℕ) SK _) := by
  unfold Pw.evaluate
  refine calm_bind (calm_mapM _ fun a => calm_bind (need ..) fun _ =>
    calm_bind (need ..) fun _ => calm_bind (check ..) fun _ => calm_bind (hash ..) fun _ => calm_pure _) fun w => ?_
  have k : CalmP (Pw.answers seen t w >>= fun o => if o.2 = [] then pure (o.1, o.2, b) else
        bud o.2.length true b >>= fun b => pure (o.1, o.2, b) : Party K (S × ℕ) SK _) :=
    calm_bind (answers ..) fun _ => .ite (fun _ => calm_pure _) fun _ => calm_bind (hb ..) fun _ => calm_pure _
  simp only [pure_bind]
  exact .ite (fun _ => calm_bind (hb ..).discard' fun _ => k) fun _ => k
end TrP

/-! ### From both to `Lin` -/

/-- Keys with their numbers in the lists `l`. -/
abbrev In (l : List (Option K)) := {p : K × ℕ // l[p.2]? = some (some p.1)}

def toReal (ks : List (Option K)) (sks : List (Option SK)) : Maps (In ks) (S × ℕ) (In sks) K S SK :=
  ⟨(·.1.1), Prod.fst, (·.1.1)⟩
def toNum (ks : List (Option K)) (sks : List (Option SK)) : Maps (In ks) (S × ℕ) (In sks) ℕ ℕ ℕ :=
  ⟨(·.1.2), Prod.snd, (·.1.2)⟩

theorem lin_of {ks : List (Option K)} {sks : List (Option SK)} {c₀ : Hon (In ks) (S × ℕ) (In sks) γ}
    {m : γ → α} {m' : γ → β} {c c'} {Q t} (h : Nat' (toReal ks sks) m c₀ c) (h' : Nat' (toNum ks sks) m' c₀ c')
    (ho : Ok Q c₀ t) :
    Lin (fun a b T => ∃ p t', T = ⟨sks, ks, t'⟩ ∧ a = m p ∧ b = m' p ∧ Q p t') ⟨sks, ks, t⟩ c c' := by
  induction c₀ generalizing c c' t with
  | pure a => cases h; cases h'; exact .pure ⟨a, t, rfl, rfl, rfl, ho⟩
  | sample p k ih =>
    obtain ⟨_, rfl, h⟩ := h; obtain ⟨_, rfl, h'⟩ := h'
    exact .sample p fun r => ih r (h r) (h' r) (ho r)
  | query q k ih =>
    obtain ⟨_, rfl, h⟩ := h; obtain ⟨_, rfl, h'⟩ := h'
    rcases q with _ | _ | _ | _ | sk | ⟨sk, _, _⟩ | _ | ⟨ck, _, _⟩ | ⟨st, _⟩
    · exact .block _ fun r => ih r (h r) (h' r) (ho r)
    · exact .rand _ fun r => ih r (h r) (h' r) (ho r)
    · exact .hard _ _ _ fun r => ih r (h r) (h' r) (ho r)
    · exact ho.elim
    · exact .corrupt sk.2 fun r => ih r (h r) (h' r) (ho r)
    · exact .evaluate _ _ sk.2 fun r => ih r (h r) (h' r) (ho r)
    · exact ho.elim
    · exact .blind _ _ ck.2 fun r => by cases r <;> exact ih _ (h _) (h' _) (ho _)
    · exact .finalize _ ho.1 fun r => ih r (h r) (h' r) (ho.2 r)

namespace Lin
variable {Φ : α → β → Tab K S SK → Prop}
theorem bind {δ} {Ψ : γ → δ → Tab K S SK → Prop} {T c c' f f'} (h : Lin Φ T c c')
    (hf : ∀ a b T', Φ a b T' → Lin Ψ T' (f a) (f' b)) : Lin Ψ T (c >>= f) (c' >>= f') := by
  induction h with
  | pure h => exact hf _ _ _ h
  | sample p _ ih => exact .sample p ih
  | block s _ ih => exact .block s ih
  | rand s _ ih => exact .rand s ih
  | hard a b c _ ih => exact .hard a b c ih
  | gen _ ih => exact .gen ih
  | corrupt h _ ih => exact .corrupt h ih
  | evaluate a b h _ ih => exact .evaluate a b h ih
  | validate a b _ ih => exact .validate a b ih
  | blind a b h _ ih => exact .blind a b h ih
  | finalize a h _ ih => exact .finalize a h ih
theorem mono {Ψ : α → β → Tab K S SK → Prop} {T c c'} (h : Lin Φ T c c') (hf : ∀ a b T', Φ a b T' → Ψ a b T') :
    Lin Ψ T c c' := by simpa using h.bind (f := Comp.pure) (f' := Comp.pure) fun a b T' e => .pure (hf a b T' e)
end Lin

/-- Old keys keep their numbers when the lists grow. -/
def In.up {l : List (Option K)} (l' : List (Option K)) (p : In l) : In (l ++ l') :=
  ⟨p.1, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 p.2).1, p.2]⟩
def In.new (l : List (Option K)) (k : K) : In (l ++ [some k]) := ⟨(k, l.length), by simp⟩

/-- A game state that can be renamed and lists its sessions. -/
structure Shaped {G α : Type} {RG : G → Type} (g : Game G RG α) where
  map : ∀ {K St SK K' St' SK'}, Maps K St SK K' St' SK' → g.σ K St SK → g.σ K' St' SK'
  held : ∀ {K St SK}, g.σ K St SK → List St

namespace Shaped
variable {G α : Type} {RG : G → Type} {g : Game G RG α} (Z : Shaped g)

def Rel (s : g.σ K S SK) (s' : g.σ ℕ ℕ ℕ) (T : Tab K S SK) : Prop :=
  ∃ s₀ : g.σ (In T.ks) (S × ℕ) (In T.sks), s = Z.map (toReal _ _) s₀ ∧ s' = Z.map (toNum _ _) s₀ ∧ Own T.sts (Z.held s₀)

/-- A step that makes no key. -/
theorem step (q : G)
    (hn : ∀ {K St SK K' St' SK'} (F : Maps K St SK K' St' SK') s,
      Nat' F (Prod.map id (Z.map F)) (g.step q s) (g.step q (Z.map F s)))
    (ht : ∀ {K S SK} (s : g.σ K (S × ℕ) SK), Tr (Z.held s) (g.step q s) fun o => Z.held o.2)
    {s : g.σ K S SK} {s' T} (h : Z.Rel s s' T) :
    Lin (fun o o' T' => o.1 = o'.1 ∧ Z.Rel o.2 o'.2 T') T (g.step q s) (g.step q s') := by
  obtain ⟨s₀, rfl, rfl, o⟩ := h
  refine (lin_of (hn _ s₀) (hn _ s₀) ((ht s₀).out _ [] (by simpa using o))).mono ?_
  rintro _ _ _ ⟨p, t', rfl, rfl, rfl, o⟩
  exact ⟨rfl, p.2, rfl, rfl, by simpa using o⟩

theorem linear
    (init : ∀ {K S SK}, Lin (K := K) (St := S) (SK := SK) Z.Rel {} g.init g.init)
    (step : ∀ {K S SK} q (s : g.σ K S SK) s' T, Z.Rel s s' T →
      Lin (fun o o' T' => o.1 = o'.1 ∧ Z.Rel o.2 o'.2 T') T (g.step q s) (g.step q s'))
    (tick : ∀ {K St SK K' St' SK'} (F : Maps K St SK K' St' SK') n s, g.tick n (Z.map F s) = Z.map F (g.tick n s))
    (tick' : ∀ {K St SK} n (s : g.σ K St SK), Z.held (g.tick n s) = Z.held s)
    (judge : ∀ {K St SK K' St' SK'} (F : Maps K St SK K' St' SK') a s, g.judge a (Z.map F s) = g.judge a s) :
    g.Linear := fun _ _ _ =>
  ⟨Z.Rel, init, step, fun n _ _ _ ⟨s₀, a, b, o⟩ => ⟨g.tick n s₀, a ▸ tick .., b ▸ tick .., tick' n s₀ ▸ o⟩,
    fun a _ _ _ ⟨s₀, e, e', _⟩ => by rw [e, e', judge, judge]⟩
end Shaped

end Sylvanite.Pw
