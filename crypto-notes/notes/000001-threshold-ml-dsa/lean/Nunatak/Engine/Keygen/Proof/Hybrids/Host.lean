import Nunatak.Engine.Keygen.Proof.Hybrids.Rounds
import Nunatak.Engine.Keygen.Proof.Hybrids.Tie
/-! # Two games, run by run

Two games with other modes and other outer hosts are tied if a relation of runs holds at each run, with a relation of the
outer states beside it, and each step of an honest party and each read of a record keeps them (`Plan`). -/
noncomputable section
namespace Nunatak.Engine.Keygen.Hybrids
open Classical Function Common Common.Channels Nunatak.Protocol
open scoped ENNReal
variable {G : FieldQ} {κ : Kem} {Yb X X' ω τ τ' : Type} {RX : X → Type} {RX' : X' → Type}

/-- Two hosts of games with one host of the oracles. -/
abbrev GSides (G : FieldQ) (κ : Kem) (X : Type) (RX : X → Type) (τ X' : Type) (RX' : X' → Type) (τ' ω : Type) :=
  Sides (Call G κ ⊕ X) (Two Call.Reply RX) (ω × τ) (Call G κ ⊕ X') (Two Call.Reply RX') (ω × τ')
/-- A call of an oracle gives one answer on both sides and keeps the outer states. -/
def Oracles (S : GSides G κ X RX τ X' RX' τ' ω) : Prop := ∀ x w t t',
  S.Tie (fun a u a' u' => a = a' ∧ u.1 = u'.1 ∧ u.2 = t ∧ u'.2 = t') (oracle x) (w, t) (oracle x) (w, t')
theorem oracles_of {S : GSides G κ X RX τ X' RX' τ' ω} {o : (x : Call G κ) → ω → PMF (x.Reply × ω)}
    {g : (y : X) → τ → PMF (RX y × τ)} {g' : (y : X') → τ' → PMF (RX' y × τ')} (hl : S.left = both o g)
    (hr : S.right = both o g') : Oracles S := fun x w t t' Φ Φ' _ e => by
  rw [hl, hr, oracle, oracle, lawWith_call, lawWith_call]
  simp only [both, mean_map]
  exact mean_congr _ fun r _ => e _ _ _ _ ⟨rfl, rfl, rfl, rfl⟩

theorem Oracles.bind {S : GSides G κ X RX τ X' RX' τ' ω} (ho : Oracles S) {β β' : Type} {Rel : β → ω × τ → β' → ω × τ' → Prop}
    {x : Call G κ} {f : x.Reply → GProg G κ X RX β} {f' : x.Reply → GProg G κ X' RX' β'} {w : ω} {t : τ} {t' : τ'}
    (h : ∀ a w, S.Tie Rel (f a) (w, t) (f' a) (w, t')) : S.Tie Rel (oracle x >>= f) (w, t) (oracle x >>= f') (w, t') := by
  refine (ho x w t t').bind ?_
  rintro a ⟨_, _⟩ _ ⟨_, _⟩ ⟨rfl, rfl, rfl, rfl⟩
  exact h _ _

variable (Glob : ℕ → τ → τ' → Prop) (Loc : ℕ → Run G κ Yb → τ → Run G κ Yb → τ' → Prop)
/-- The states of two games are related run by run. -/
def Rel (s : List (Run G κ Yb)) (u : ω × τ) (s' : List (Run G κ Yb)) (u' : ω × τ') : Prop :=
  u.1 = u'.1 ∧ s.length = s'.length ∧ Glob s.length u.2 u'.2 ∧
    ∀ k r r', s[k]? = some r → s'[k]? = some r' → Loc k r u.2 r' u'.2
/-- New outer states keep the relation among `n` runs, at every run but run `k`. -/
def Keeps (n k : ℕ) (t : τ) (t' : τ') (v : τ) (v' : τ') : Prop :=
  Glob n v v' ∧ ∀ j, j ≠ k → j < n → ∀ r r', Loc j r t r' t' → Loc j r v r' v'
variable {Glob Loc}
theorem Keeps.same {n k : ℕ} {t : τ} {t' : τ'} (h : Glob n t t') : Keeps Glob Loc n k t t' t t' := ⟨h, fun _ _ _ _ _ l => l⟩
theorem Keeps.trans {n k : ℕ} {t v z : τ} {t' v' z' : τ'} (a : Keeps Glob Loc n k t t' v v')
    (b : Keeps Glob Loc n k v v' z z') : Keeps Glob Loc n k t t' z z' :=
  ⟨b.1, fun j h₁ h₂ r r' l => b.2 j h₁ h₂ r r' (a.2 j h₁ h₂ r r' l)⟩
theorem Rel.set {s s' : List (Run G κ Yb)} {w : ω} {t : τ} {t' : τ'} (h : Rel Glob Loc s (w, t) s' (w, t')) {k : ℕ}
    {u : ω × τ} {u' : ω × τ'} (e : u.1 = u'.1) {r r' : Run G κ Yb} (l : Loc k r u.2 r' u'.2)
    (kp : Keeps Glob Loc s.length k t t' u.2 u'.2) : Rel Glob Loc (s.set k r) u (s'.set k r') u' := by
  obtain ⟨-, len, -, loc⟩ := h
  refine ⟨e, by simp only [List.length_set, len], by simpa only [List.length_set] using kp.1, fun j a a' ha ha' => ?_⟩
  by_cases c : k = j
  · subst c
    rw [List.getElem?_set_self'] at ha ha'
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 ha
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 ha'
    exact l
  · rw [List.getElem?_set_ne c] at ha ha'
    exact kp.2 j (Ne.symm c) (List.getElem?_eq_some_iff.1 ha).1 a a' (loc j a a' ha ha')
theorem Rel.append {s s' : List (Run G κ Yb)} {w : ω} {t : τ} {t' : τ'} (h : Rel Glob Loc s (w, t) s' (w, t'))
    {v : τ} {v' : τ'} (g : Glob (s.length + 1) v v') {r r' : Run G κ Yb} (l : Loc s.length r v r' v')
    (kp : ∀ j < s.length, ∀ r r', Loc j r t r' t' → Loc j r v r' v') :
    Rel Glob Loc (s ++ [r]) (w, v) (s' ++ [r']) (w, v') := by
  obtain ⟨-, len, -, loc⟩ := h
  refine ⟨rfl, by simp only [List.length_append, len, List.length_singleton], by simpa using g, fun j a a' ha ha' => ?_⟩
  by_cases c : j < s.length
  · rw [List.getElem?_append_left c] at ha
    rw [List.getElem?_append_left (len ▸ c)] at ha'
    exact kp j c a a' (loc j a a' ha ha')
  · have lt := (List.getElem?_eq_some_iff.1 ha).1
    obtain rfl : j = s.length := by simp only [List.length_append, List.length_singleton] at lt; omega
    rw [List.getElem?_concat_length] at ha
    rw [len, List.getElem?_concat_length] at ha'
    cases ha; cases ha'; exact l

theorem third_ne_right {i c : Party} (h : i ≠ c) : third i c ≠ c := by
  revert i c h; decide
/-- The two runs show the adversary one view. -/
def Seen (c : Party) (r r' : Run G κ Yb) : Prop := r'.sent = r.sent ∧ ∀ i, (r'.party i).stage = (r.party i).stage ∧
  (r'.party i).stopped = (r.party i).stopped ∧ (r'.party i).sid = (r.party i).sid ∧ (r'.party i).kept = (r.party i).kept ∧
  ∀ p ≠ c, (r'.party i).keys p = (r.party i).keys p
theorem Seen.of_eq {c : Party} {r r' : Run G κ Yb} (h₁ : r'.sent = r.sent) (h₂ : r'.party = r.party) : Seen c r r' :=
  ⟨h₁, fun _ => by rw [h₂]; exact ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩⟩

variable [Fintype Yb] [Nonempty Yb] (F : Str32 → Name → Yb × KRec G) (c : Party) (expandA : Rho → Mat)
variable (Glob Loc) in
/-- What ties two games apart from the starts of runs. -/
structure Plan (S : GSides G κ X RX τ X' RX' τ' ω) (mode : ℕ → Mode G κ Yb X RX) (mode' : ℕ → Mode G κ Yb X' RX') : Prop where
  oracles : Oracles S
  seen : ∀ {k r t r' t'}, Loc k r t r' t' → Seen c r r'
  step : ∀ {n k r t r' t'} w i bad honest, k < n → Glob n t t' → Loc k r t r' t' → i ≠ c →
    S.Tie (fun a u a' u' => a.1.map (·.1) = a'.1.map (·.1) ∧ u.1 = u'.1 ∧
        Loc k (a.2.after i (r.party i).stage a.1) u.2 (a'.2.after i (r.party i).stage a'.1) u'.2 ∧
        Keeps Glob Loc n k t t' u.2 u'.2)
      (runStep F c expandA (mode k) r i (fun _ => none) (inboxOf c r i bad honest)) (w, t)
      (runStep F c expandA (mode' k) r' i (fun _ => none) (inboxOf c r i bad honest)) (w, t')
  batch : ∀ {n k r t r' t'} w i x, k < n → Glob n t t' → Loc k r t r' t' → i ≠ c → (r.party i).kept.isSome →
    S.Tie (fun a u a' u' => a.1.1 = a'.1.1 ∧ u.1 = u'.1 ∧ Loc k { r with tables := a.2 } u.2 { r' with tables := a'.2 } u'.2 ∧
        Keeps Glob Loc n k t t' u.2 u'.2)
      (valsRec F (mode k).vals ((r.party i).keys c) (r.party i).sid (.inl x) r.tables) (w, t)
      (valsRec F (mode' k).vals ((r'.party i).keys c) (r.party i).sid (.inl x) r'.tables) (w, t')

variable {F c expandA} {S : GSides G κ X RX τ X' RX' τ' ω} {mode : ℕ → Mode G κ Yb X RX} {mode' : ℕ → Mode G κ Yb X' RX'}
theorem Plan.ask (P : Plan Glob Loc F c expandA S mode mode') (x : Call G κ ⊕ Ask G κ Yb) (hx : ∀ ρ, x ≠ .inr (.start ρ))
    {s s' : List (Run G κ Yb)} {u : ω × τ} {u' : ω × τ'} (h : Rel Glob Loc s u s' u') :
    S.Tie (fun a t a' t' => a.1 = a'.1 ∧ Rel Glob Loc a.2 t a'.2 t') (host F c expandA mode x s) u
      (host F c expandA mode' x s') u' := by
  obtain ⟨w, t⟩ := u
  obtain ⟨w', t'⟩ := u'
  obtain rfl : w = w' := h.1
  have get (k : ℕ) : (s[k]? = none ∧ s'[k]? = none) ∨ ∃ r r', s[k]? = some r ∧ s'[k]? = some r' ∧ k < s.length ∧
      Loc k r t r' t' := by
    by_cases c : k < s.length
    · exact .inr ⟨_, _, List.getElem?_eq_getElem c, List.getElem?_eq_getElem (h.2.1 ▸ c), c,
        h.2.2.2 k _ _ (List.getElem?_eq_getElem c) (List.getElem?_eq_getElem (h.2.1 ▸ c))⟩
    · exact .inl ⟨List.getElem?_eq_none (by omega), List.getElem?_eq_none (by have := h.2.1; omega)⟩
  rcases x with x | ρ | ⟨k, i, bad, honest⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩
  · refine (P.oracles x w t t').map ?_
    rintro a ⟨_, _⟩ _ ⟨_, _⟩ ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, h.2⟩
  · exact absurd rfl (hx ρ)
  · rcases get k with ⟨e, e'⟩ | ⟨r, r', e, e', lt, l⟩ <;> simp only [host, e, e']
    · exact .pure ⟨rfl, h⟩
    obtain ⟨sent, v⟩ := P.seen l
    have d : (r'.party i).done = (r.party i).done := by unfold PState.done; rw [(v i).1, (v i).2.1]
    have ib : inboxOf c r' i bad honest = inboxOf c r i bad honest := by
      simp only [inboxOf, sent, (v i).1, (v i).2.2.1, (v (third i c)).2.2.1]
    rw [ib, (v i).1]
    by_cases a : i = c ∨ (r.party i).done
    · rw [if_pos a, if_pos (by rwa [d])]; exact .pure ⟨rfl, h⟩
    · rw [if_neg a, if_neg (by rwa [d])]
      refine (P.step w i bad honest lt h.2.2.1 l fun x => a (.inl x)).bind ?_
      rintro ⟨o, a⟩ u ⟨o', a'⟩ u' ⟨h₁, h₂, h₃, h₄⟩
      refine .pure ⟨?_, h.set h₂ h₃ h₄⟩
      have := congrArg (Option.map (showAll c)) h₁
      rw [Option.map_map, Option.map_map] at this
      exact this
  · refine .pure ⟨?_, h⟩
    rcases get k with ⟨e, e'⟩ | ⟨r, r', e, e', lt, l⟩ <;> simp only [e, e', Option.bind_some]
    rw [((P.seen l).2 i).2.2.2.1]
  · rcases get k with ⟨e, e'⟩ | ⟨r, r', e, e', lt, l⟩ <;> simp only [host, e, e']
    · exact .pure ⟨rfl, h⟩
    obtain ⟨sent, v⟩ := P.seen l
    rw [(v i).2.2.2.1, (v i).2.2.1]
    by_cases a : i = c ∨ p = i ∨ (r.party i).kept.isNone
    · rw [if_pos a, if_pos a]; exact .pure ⟨rfl, h⟩
    rw [if_neg a, if_neg a]
    by_cases b : p = c
    · subst b
      rw [if_pos rfl, if_pos rfl]
      refine (P.batch w i x lt h.2.2.1 l (fun x => a (.inl x)) ?_).bind ?_
      · cases e : (r.party i).kept with
        | none => exact absurd (.inr (.inr (by rw [e]; rfl))) a
        | some _ => rfl
      rintro ⟨o, a⟩ u ⟨o', a'⟩ u' ⟨h₁, h₂, h₃, h₄⟩
      exact .pure ⟨congrArg some h₁, h.set h₂ h₃ h₄⟩
    · rw [if_neg b, if_neg b, (v i).2.2.2.2 p b]; exact .pure ⟨rfl, h⟩
  · refine .pure ⟨?_, h⟩
    rcases get k with ⟨e, e'⟩ | ⟨r, r', e, e', lt, l⟩ <;> simp only [e, e', Option.bind_some, Option.bind_none]
    obtain ⟨-, v⟩ := P.seen l
    by_cases a : i = c
    · simp only [linkOf, a, ne_eq, not_true_eq_false, false_and, if_false]
    · simp only [linkOf, (v i).1, (v i).2.2.1, (v i).2.2.2.2 (third i c) (third_ne_right a)]

/-- Two games tied by a plan and by their starts of runs give the guess one chance. -/
theorem Plan.wins_eq (P : Plan Glob Loc F c expandA S mode mode')
    (start : ∀ ρ s s' w t t', Rel Glob Loc s (w, t) s' (w, t') →
      S.Tie (fun a u a' u' => Rel Glob Loc (s ++ [a]) u (s' ++ [a']) u') (Run.draw ρ) (w, t) (Run.draw ρ) (w, t'))
    (A : Adversary G κ Yb) {s s' : List (Run G κ Yb)} {u : ω × τ} {u' : ω × τ'} (h : Rel Glob Loc s u s' u') :
    wins S.left (Prod.fst <$> A.serve (host F c expandA mode) s) u =
      wins S.right (Prod.fst <$> A.serve (host F c expandA mode') s') u' := by
  refine (Sides.Tie.serve (Inv := Rel Glob Loc) (fun x s u s' u' h => ?_) A h).wins_eq fun _ _ _ _ r => r.1
  by_cases hx : ∀ ρ, x ≠ .inr (.start ρ)
  · exact P.ask x hx h
  · obtain ⟨ρ, rfl⟩ : ∃ ρ, x = .inr (.start ρ) := by simpa using hx
    obtain ⟨w, t⟩ := u
    obtain ⟨w', t'⟩ := u'
    obtain rfl : w = w' := h.1
    exact (start ρ s s' w t t' h).bind fun a _ a' _ r => .pure ⟨rfl, r⟩

/-! ## Modes of runs that have not started -/

variable (F c expandA) in
theorem host_congr {mode₁ mode₂ : ℕ → Mode G κ Yb X RX} (x : Call G κ ⊕ Ask G κ Yb) {s : List (Run G κ Yb)}
    (h : ∀ j < s.length, mode₁ j = mode₂ j) : host F c expandA mode₁ x s = host F c expandA mode₂ x s := by
  rcases x with x | ρ | ⟨k, i, bad, honest⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩
  · rfl
  · rfl
  · simp only [host]
    split
    · rfl
    · rename_i r e; rw [h k (List.getElem?_eq_some_iff.1 e).1]
  · rfl
  · simp only [host]
    split
    · rfl
    · rename_i r e; rw [h k (List.getElem?_eq_some_iff.1 e).1]
  · rfl
omit [Fintype Yb] [Nonempty Yb] in
theorem leaves_seq {Q α β : Type} {R : Q → Type} {P : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β}
    (h : ∀ a, Leaves P (f a)) : Leaves P (p >>= f) := by
  induction p with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask x k ih => exact ih
omit [Fintype Yb] [Nonempty Yb] in
theorem seq_congr_leaves {Q α β : Type} {R : Q → Type} {P : α → Prop} {p : Prog Q R α} (hp : Leaves P p)
    {f g : α → Prog Q R β} (h : ∀ a, P a → f a = g a) : p >>= f = p >>= g := by
  induction p with
  | ret a => exact h a hp
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (hp b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun b => ih b (hp b))
omit [Fintype Yb] [Nonempty Yb] in
/-- The call starts a run. -/
def isStart (x : Call G κ ⊕ Ask G κ Yb) : Bool := x matches .inr (.start _)
variable (F c expandA) in
theorem host_length (mode : ℕ → Mode G κ Yb X RX) (x : Call G κ ⊕ Ask G κ Yb) (s : List (Run G κ Yb)) :
    Leaves (fun r => r.2.length = s.length + (isStart x).toNat) (host F c expandA mode x s) := by
  rcases x with x | ρ | ⟨k, i, bad, honest⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩
  · exact leaves_seq _ fun _ => rfl
  · exact leaves_seq _ fun _ => List.length_append
  · simp only [host]
    split
    · rfl
    · split
      · rfl
      · exact leaves_seq _ fun _ => List.length_set
  · rfl
  · simp only [host]
    split
    · rfl
    · split_ifs
      · rfl
      · exact leaves_seq _ fun _ => List.length_set
      · rfl
  · rfl
variable (F c expandA) in
/-- Modes from run `n` on do not matter to an adversary that starts at most `n` runs. -/
theorem serve_host_congr {mode₁ mode₂ : ℕ → Mode G κ Yb X RX} {n : ℕ} (h : ∀ j < n, mode₁ j = mode₂ j)
    (A : Adversary G κ Yb) {m : ℕ} (hA : A.Calls isStart m) {s : List (Run G κ Yb)}
    (hs : s.length + m ≤ n) : A.serve (host F c expandA mode₁) s = A.serve (host F c expandA mode₂) s := by
  induction A generalizing m s with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (hA b) hs)
  | ask x k ih =>
    show host F c expandA mode₁ x s >>= _ = host F c expandA mode₂ x s >>= _
    rw [host_congr F c expandA x fun j hj => h j (by omega)]
    refine seq_congr_leaves (host_length F c expandA mode₂ x s) fun r hr => ih r.1 (hA.2 r.1) ?_
    have := hA.1
    omega

/-! ## Steps with one program on both sides -/

/-- A step from round 3 on, with the pair keys `K` and `K'`, when the records are tied along an invariant. -/
theorem tie_late (ho : Oracles S) {m : Mode G κ Yb X RX} {m' : Mode G κ Yb X' RX'} {r r' : Run G κ Yb} {i : Party}
    {K K' : Party → Str32} {s : Str64} {Inv : Tables G Yb → τ → Tables G Yb → τ' → Prop}
    (seed : ∀ p w T t T' t', Inv T t T' t' → S.Tie (fun a u a' u' => a.1 = a'.1 ∧ u.1 = u'.1 ∧ Inv a.2 u.2 a'.2 u'.2)
      (answer F c m r i (.seed p (K p) s) T) (w, t) (answer F c m' r' i (.seed p (K' p) s) T') (w, t'))
    {α : Type} (q : Prog (PCall G κ) PCall.Reply α) {w : ω} {T T' : Tables G Yb} {t : τ} {t' : τ'} (h : Inv T t T' t') :
    S.Tie (fun a u a' u' => a.1 = a'.1 ∧ u.1 = u'.1 ∧ Inv a.2 u.2 a'.2 u'.2)
      (q.serve (lateAns F c m r i K s) T) (w, t) (q.serve (lateAns F c m' r' i K' s) T') (w, t') := by
  refine Sides.Tie.serve (Inv := fun T (u : ω × τ) T' (u' : ω × τ') => u.1 = u'.1 ∧ Inv T u.2 T' u'.2) ?_ q ⟨rfl, h⟩
  rintro x T ⟨w, t⟩ T' ⟨_, t'⟩ ⟨rfl, h⟩
  cases x with
  | oracle x =>
    simp only [lateAns, renCall, serve_call, answer_oracle]
    refine (ho x w t t').map ?_
    rintro a ⟨_, _⟩ _ ⟨_, _⟩ ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, h⟩
  | seed p k s' =>
    simp only [lateAns, renCall, serve_call]
    exact seed p w T t T' t' h
  | _ => exact .pure ⟨rfl, rfl, h⟩

/-- A step of a party with one state on both sides, when all answers are tied along an invariant. -/
theorem tie_same {m : Mode G κ Yb X RX} {m' : Mode G κ Yb X' RX'} {r r' : Run G κ Yb} {i : Party}
    {Inv : Tables G Yb → τ → Tables G Yb → τ' → Prop}
    (ans : ∀ x w T t T' t', Inv T t T' t' → S.Tie (fun a u a' u' => a.1 = a'.1 ∧ u.1 = u'.1 ∧ Inv a.2 u.2 a'.2 u'.2)
      (answer F c m r i x T) (w, t) (answer F c m' r' i x T') (w, t'))
    {α : Type} (q : Prog (PCall G κ) PCall.Reply α) {w : ω} {T T' : Tables G Yb} {t : τ} {t' : τ'} (h : Inv T t T' t') :
    S.Tie (fun a u a' u' => a.1 = a'.1 ∧ u.1 = u'.1 ∧ Inv a.2 u.2 a'.2 u'.2)
      (q.serve (answer F c m r i) T) (w, t) (q.serve (answer F c m' r' i) T') (w, t') := by
  refine Sides.Tie.serve (Inv := fun T (u : ω × τ) T' (u' : ω × τ') => u.1 = u'.1 ∧ Inv T u.2 T' u'.2) ?_ q ⟨rfl, h⟩
  rintro x T ⟨w, t⟩ T' ⟨_, t'⟩ ⟨rfl, h⟩
  exact ans x w T t T' t' h
/-- An oracle call of a party keeps an invariant of the tables and the outer states. -/
theorem tie_oracle (ho : Oracles S) {m : Mode G κ Yb X RX} {m' : Mode G κ Yb X' RX'} {r r' : Run G κ Yb} {i : Party}
    {Inv : Tables G Yb → τ → Tables G Yb → τ' → Prop} (x : Call G κ) {w : ω} {T T' : Tables G Yb} {t : τ} {t' : τ'}
    (h : Inv T t T' t') : S.Tie (fun a u a' u' => a.1 = a'.1 ∧ u.1 = u'.1 ∧ Inv a.2 u.2 a'.2 u'.2)
      (answer F c m r i (.oracle x) T) (w, t) (answer F c m' r' i (.oracle x) T') (w, t') := by
  simp only [answer_oracle]
  refine (ho x w t t').map ?_
  rintro a ⟨_, _⟩ _ ⟨_, _⟩ ⟨rfl, rfl, rfl, rfl⟩
  exact ⟨rfl, rfl, h⟩

/-! ## Tables -/

theorem lawWith_lookupRec {Q σ N : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (T : N → Option (Yb × KRec G))
    (x : N) (s : σ) : lawWith h (lookupRec T x) s = (peek T x).map (·, s) := by
  unfold lookupRec peek
  cases T x with
  | some y => simp only [PMF.pure_map]; rfl
  | none => simp only [lawWith_sample_seq, lawWith_pure, PMF.map_comp]; rfl
/-- A table of the game against a random function outside it, with one entry at the points read. -/
theorem tie_lookup {N M : Type} {o : (x : Call G κ) → ω → PMF (x.Reply × ω)} {g : (y : X) → τ → PMF (RX y × τ)}
    (T : N → Option (Yb × KRec G)) (x : N) (U : M → Option (Yb × KRec G)) (y : M) (e : T x = U y) (w : ω) (t : τ) :
    (plainSides o g (tabled (N := M))).Tie
      (fun a u a' u' => a.1 = a' ∧ u = (w, t) ∧ u'.1 = w ∧ Puts T x a.1 a.2 ∧ Puts U y a.1 u'.2)
      (lookupRec T x) (w, t) (outerCall (RX := fun _ => Yb × KRec G) y) (w, U) := fun Φ Φ' _ h => by
  rw [lawWith_lookupRec, outerCall, lawWith_call]
  simp only [plainSides, both, tabled, mean_map]
  cases a : T x with
  | some v =>
    have a' : U y = some v := e ▸ a
    rw [peek_some a, peek_some a', mean_pure, mean_pure]
    exact h _ _ _ _ ⟨rfl, rfl, rfl, ⟨a, fun _ _ => rfl, fun _ b => Option.some.inj (a.symm.trans b)⟩,
      ⟨a', fun _ _ => rfl, fun _ b => Option.some.inj (a'.symm.trans b)⟩⟩
  | none =>
    have a' : U y = none := e ▸ a
    rw [peek_none a, peek_none a', mean_map, mean_map]
    exact mean_congr _ fun v _ => h _ _ _ _ ⟨rfl, rfl, rfl, puts_new a v, puts_new a' v⟩

/-! ## Names of parties -/

omit [Fintype Yb] [Nonempty Yb] in
/-- Each party's state holds its own number. -/
def Named (r : Run G κ Yb) : Prop := ∀ j, (r.party j).me = j
omit [Fintype Yb] [Nonempty Yb] in
theorem Named.after {r : Run G κ Yb} (h : Named r) {i : Party} (s : ℕ) {o : Option (Outbox G κ × PState G κ)}
    (e : ∀ x, o = some x → x.2.me = i) : Named (r.after i s o) := fun j => by
  rcases o with _ | ⟨out, st⟩ <;> simp only [Run.after] <;> by_cases a : j = i
  · rw [a, update_self]; exact h i
  · rw [update_of_ne a]; exact h j
  · rw [a, update_self]; exact e _ rfl
  · rw [update_of_ne a]; exact h j

end Nunatak.Engine.Keygen.Hybrids
