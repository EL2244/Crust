import Sylvanite.Witness.Quantum.PrfTraced
import Sylvanite.Witness.Quantum.Support
/-!
The two searches of `qprf` against an adversary that sends requests. With one key and no honest session, their terms are zero
if the adversary reads no input of H2 or CHECK, whatever it requests and whatever is extracted from its proofs. Where the
second search stops at a request whose check value is hidden, its measurement finds no check input for that request. A client
that finalizes reads H2 and is outside this class.
-/
open ENNReal Function
namespace Sylvanite.Witness.QPrfW
open Final Final.Model Final.Scheme Seeding Bridge Quantum Cost Final.QPrf Suite.QPrf QZero
open Sylvanite.Comp hiding pure
set_option maxRecDepth 8000

section calls
variable {Q : Type} {R : Q → Type} {α γ : Type} {pre : Q → γ → Prop} {step : ∀ q, R q → γ → γ → Prop}

theorem Only.tr {p : Q → Prop} {P : α → Prop} {c : Comp Q R α} (h : Only p c) (a : Always P c) {g}
    (hp : ∀ q, p q → pre q g ∧ ∀ r g', step q r g g' → g' = g) : Tr pre step (fun a g' => P a ∧ g' = g) c g := by
  induction c with
  | pure _ => exact ⟨a, rfl⟩
  | query q k ih => exact ⟨(hp q h.1).1, fun r g' e => (hp q h.1).2 r g' e ▸ ih r (h.2 r) (a r)⟩
  | sample _ k ih => exact fun b m => ih b (h b m) (a b m)

theorem Only.all {p : Q → Prop} (h : ∀ q, p q) (c : Comp Q R α) : Only p c := by
  induction c with
  | pure _ => trivial
  | query q k ih => exact ⟨h q, ih⟩
  | sample _ k ih => exact fun b _ => ih b

theorem Only.toTr {p : Q → Prop} {c : Comp Q R α} (h : Only p c) :
    Tr (fun q (_ : Unit) => p q) (fun _ _ _ _ => True) (fun _ _ => True) c () :=
  (h.tr (any c) fun _ e => ⟨e, fun _ _ _ => rfl⟩).mono fun _ _ _ => trivial

theorem tr_stopAt (w : Q → ℕ) {P} {c : Comp Q R α} {g} (h : Tr pre step P c g) (i) :
    Tr pre step (fun o g' => ∀ x ∈ o, pre x g') (stopAt w c i) g := by
  induction c generalizing i g with
  | pure a => exact nofun
  | sample _ k ih => exact fun b m => ih b (h b m) i
  | query q k ih =>
    unfold Quantum.stopAt
    split
    · exact ⟨h.1, fun r g' e => ih r (h.2 r g' e) i⟩
    · cases i with
      | zero => rintro _ ⟨⟩; exact h.1
      | succ i => exact ⟨h.1, fun r g' e => ih r (h.2 r g' e) i⟩
end calls

/-! ### The server -/

section server
variable {S : Suite} {u : ℕ}

/-- What the check inputs of a session share: key, tag and ciphertext. -/
def stem (x : Sess S u) : Grp S u × S.P.Ct := ((x.i, x.tag), x.ct)

/-- The ghost state holds the stems of the check inputs that the server has read or written. When it hashes for a request, no
session with that stem is hidden; when it hides a session, the stem is new. -/
def fresh : IQ S u → Set (Grp S u × S.P.Ct) → Prop
  | .hc s x _, _ => ∀ y ∈ s.hid, stem y ≠ stem x
  | .hide _ x, g => stem x ∉ g
  | _, _ => True

def meets : ∀ z : IQ S u, IR S u z → Set (Grp S u × S.P.Ct) → Set (Grp S u × S.P.Ct) → Prop
  | .hc _ x _, _, g, g' | .unveil x _, _, g, g' => g' = insert (stem x) g
  | _, _, g, g' => g' = g

/-- The stems of hidden sessions and of the ghost state belong to answered requests. -/
def Answered (s : St S u) (g : Set (Grp S u × S.P.Ct)) : Prop :=
  (∀ x ∈ s.hid, stem x ∈ s.seen.map (·.1)) ∧ ∀ p ∈ g, p ∈ s.seen.map (·.1)

theorem chunks_still (s : St S u) (x g) : Tr fresh meets (fun _ g' => g' = g) (chunks s x) g := by
  refine (Only.tr (p := fun | .sym .. => True | _ => False) ?_ (any _) fun z e => ?_).mono fun _ _ e => e.2
  · unfold chunks; split
    · refine Only.map (only_forFin fun j => ?_) _
      unfold symM; split
      exacts [trivial, (Only.ask trivial).map _]
    · trivial
  · cases z <;> first | exact e.elim | exact ⟨trivial, fun _ _ e => e⟩

theorem settle_answered {s : St S u} {g} (h : Answered s g) :
    Tr fresh meets (fun s' g' => Answered s' g' ∧ s'.seen = s.seen) (settle s) g := by
  have loop : ∀ l : List (Sess S u), (∀ x ∈ l, x ∈ s.hid) → ∀ g, Answered s g → Tr fresh meets (fun _ g' => Answered s g')
      (l.forM fun x => do call (.unveil x (← chunks s x))) g := fun l => by
    induction l with
    | nil => exact fun _ _ e => e
    | cons x l ih =>
      refine fun m g a => Tr.bind (P := fun _ g' => Answered s g') ((chunks_still s x g).bind fun c _ e => ⟨trivial, ?_⟩)
        fun _ g' a => ih (fun y e => m y (.tail _ e)) g' a
      rintro _ _ rfl
      refine ⟨a.1, ?_⟩
      rintro p (rfl | m')
      exacts [a.1 x (m x (.head _)), a.2 p (e ▸ m')]
  exact (loop _ (fun x m => (List.mem_filter.1 m).1) g h).bind fun _ _ a =>
    ⟨⟨fun x m => a.1 x (List.mem_filter.1 m).1, a.2⟩, rfl⟩

theorem reveals_still (p h μ γ l) (s : St S u) (g) :
    Tr fresh meets (fun s' g' => g' = g ∧ s'.hid = s.hid ∧ s'.seen = s.seen) (reveals p h μ γ l s) g := by
  induction l generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons j l ih =>
    unfold reveals; split
    · exact ih s
    refine ⟨trivial, ?_⟩
    rintro v _ rfl
    change Tr _ _ _ (ite _ _ _) _
    split
    · exact ⟨trivial, by rintro _ _ rfl; exact ih { s with rev := _ :: s.rev }⟩
    · exact ih { s with rev := _ :: s.rev }

theorem server_answered (K : Keys S u) (y) {s : St S u} {g} (h : Answered s g) :
    Tr fresh meets (fun o g' => Answered o.2 g') (server K y s) g := by
  cases y with
  | corrupt j => exact (settle_answered (s := { s with cor := j :: s.cor }) h).map fun _ _ e => e.1
  | value j t x =>
    refine Tr.bind (P := fun _ g' => g' = g) ⟨trivial, fun _ _ e => e⟩ ?_
    rintro r _ rfl
    split
    exacts [⟨trivial, by rintro _ _ rfl; exact h⟩, h]
  | eval j t ct w =>
    refine Tr.bind (P := fun _ g' => g' = g) ⟨trivial, fun _ _ e => e⟩ ?_
    rintro r _ rfl
    split
    swap; · exact h
    split
    · exact h
    split
    · exact h
    rename_i new
    refine (reveals_still ..).bind ?_
    rintro s₁ _ ⟨rfl, e₁, e₂⟩
    refine (settle_answered (s := s₁) ⟨e₁ ▸ e₂ ▸ h.1, e₂ ▸ h.2⟩).bind fun s₂ g ⟨a, e⟩ => ?_
    have new : ((j, t), ct) ∉ s₂.seen.map (·.1) := by
      rw [e, e₂]; intro m
      obtain ⟨p, m, e⟩ := List.mem_map.1 m
      simpa [e] using List.lookup_eq_none_iff.1 new p m
    dsimp only
    split
    · exact ⟨fun x m => .tail _ (a.1 x m), fun p m => .tail _ (a.2 p m)⟩
    split
    · refine ⟨fun m => new (a.2 _ m), ?_⟩
      rintro _ _ rfl
      refine ⟨?_, fun p m => .tail _ (a.2 p m)⟩
      rintro x (_ | ⟨_, m⟩)
      exacts [.head _, .tail _ (a.1 x m)]
    · refine (chunks_still ..).bind ?_
      rintro c _ rfl
      refine ⟨fun y m (e : stem y = ((j, t), ct)) => new (e ▸ a.1 y m), ?_⟩
      rintro _ _ rfl
      refine ⟨fun x m => .tail _ (a.1 x m), ?_⟩
      rintro p (rfl | m)
      exacts [.head _, .tail _ (a.2 p m)]

/-- A request with no revealed point and nonzero multipliers in its check slots is hidden. -/
theorem pending_met (j : Fin S.P.nChk) (x : Sess S u) (h : ∀ j, x.μ (S.P.chk j) ≠ 0) : St.Pending {} x := by
  have : ∀ j, St.known {} x j = none := fun j => if_neg (h j)
  exact ⟨nofun, j, this j, fun j _ => this j ▸ nofun⟩
end server

/-! ### The searches -/

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N) {M : Reg Bytes} {u : ℕ}

/-- Neither an input of H2 or CHECK nor a string that encodes one. -/
def Far : TQ C N → Prop
  | .inl b => ∀ x, T.β.dec b = some x → wAim (.inr x.1 : TQ C N) = 0
  | .inr q => wAim (.inr q : TQ C N) = 0

/-- Instruments, and queries and reads of such inputs. -/
def FarOwn : Op (RB Bytes Block) M ⊕ TQ C N → Prop
  | .inl (.act _) => True
  | .inl (.query q) => ∀ w, ∀ b ∈ q.at' w, Far T (.inl b)
  | .inr q => Far T q

theorem far_of {q : TQ C N} (h : wAim q = 0) : Far T q := by
  rcases q with b | q
  · intro x e
    obtain rfl := of_partialInv e
    exact Nat.le_zero.1 ((T.aim_enc x).trans_eq h)
  · exact h

theorem far_outside {q : TQ C N} (h : Far T q) : ∀ c ∈ outside T q, match c with
    | .inl (.h2 ..) | .inl (.hc ..) => False
    | _ => True := by
  have typed : ∀ q : (C.seeding N).Q, wAim (.inr q : TQ C N) = 0 → ∀ c ∈ outside T (.inr q), match c with
      | .inl (.h2 ..) | .inl (.hc ..) => False
      | _ => True := fun q h c hc => by
    rcases q with ((_ | _ | _ | _ | _ | _) | _ | _) | _ <;> cases hc <;> first | exact True.intro | cases h
  rcases q with b | q
  · intro c hc
    obtain ⟨x, e, hd⟩ := Option.bind_eq_some_iff.1 hc
    exact typed x.1 (h x e) c hd
  · exact typed q h

def farW : WF C N u M → Set (Grp (C.suite N) u × P.Ct) → Prop
  | .inl (_, .inl x), _ => FarOwn T x
  | .inl (_, .inr _), _ => True
  | .inr z, g => fresh z g

def meetsW : ∀ x : WF C N u M, WFR x → Set (Grp (C.suite N) u × P.Ct) → Set (Grp (C.suite N) u × P.Ct) → Prop
  | .inl _, _, g, g' => g' = g
  | .inr z, r, g, g' => meets z r g g'

def farF : FQ C N u M → Prop := Sum.elim (FarOwn T) fun _ => True

variable (E : (C.suite N).cl.Thin) (K : Keys (C.suite N) u) (G : Syms (C.suite N) u) (i : Fin u)
  (ρ : ∀ q : (C.seeding N).Q, Comp Bytes (RB Bytes Block) ((C.seeding N).R q))

theorem wired_far {α} {c : FProg C N u M α} (h : Only (farF T) c) :
    Tr (farW T) meetsW (fun _ _ => True) (c.simE (wireF K i) {}) ∅ := by
  refine (Tr.simE (I := fun s _ g => Answered s g) ?_ h.toTr ⟨fun _ m => absurd m List.not_mem_nil, fun _ m => False.elim m⟩).mono fun _ _ _ => trivial
  rintro (x | v | y) s _ g hx a
  · exact ⟨hx, by rintro _ _ rfl _ ⟨⟩; exact ⟨(), trivial, a⟩⟩
  · exact ⟨trivial, by rintro _ _ rfl _ ⟨⟩; exact ⟨(), trivial, a⟩⟩
  · simp only [wireF]; split
    · exact nofun
    · refine (Tr.subst (I := Eq) ?_ (server_answered K y a) rfl).map ?_
      · rintro z g _ hz rfl; exact ⟨hz, fun _ g' e => ⟨g', e, rfl⟩⟩
      · rintro _ _ ⟨_, e, rfl⟩ _ ⟨⟩; exact ⟨(), trivial, e⟩

/-- The stem of a check input under one of the keys. -/
def stemOf : In E u → Option (Grp (C.suite N) u × P.Ct)
  | .inr (some p) => some p.1
  | _ => none

/-- Calls that are no superposition query and touch no check input. -/
def aside : EX T E u M → Prop
  | .inl (.query _) => False
  | .inl (.ap (.ask q)) | .inl (.ap (.prog q _)) | .inl (.peek q) => stemOf E q = none
  | _ => True

theorem of_aside {α} {c : EM T E u M α} {p : α → Prop} (h : Only (aside T E) c) (a : Always p c) (g) :
    Tr (spares (stemOf E)) (marks (stemOf E)) (fun a g' => p a ∧ g' = g) c g := by
  have none : ∀ {q}, stemOf E q = none → addClass (stemOf E) q g = g := fun e => by rw [addClass, e]; rfl
  refine h.tr a ?_
  rintro ((_ | _ | (q | q) | q | _) | _) e
  exacts [⟨trivial, fun _ _ m => m⟩, e.elim, ⟨trivial, fun _ _ m => m.trans (none e)⟩, ⟨trivial, fun _ _ m => m.trans (none e)⟩,
    ⟨trivial, fun _ _ m => m.trans (none e)⟩, ⟨trivial, fun _ _ m => m.1⟩, ⟨trivial, fun _ _ m => m⟩]

theorem strs_aside {α} (p : Comp Bytes (RB Bytes Block) α) : Only (aside T E) (strs (u := u) (M := M) T E p) :=
  (Only.all (p := fun _ => True) (fun _ => trivial) p).subst fun _ _ => by exact ⟨trivial, fun _ => trivial⟩

theorem syms_aside {α} (p : (C.suite N).Sym α) : Only (aside T E) (symsM (u := u) (M := M) T E p) :=
  (Only.all (p := fun _ => True) (fun _ => trivial) p).subst fun _ _ => by exact ⟨trivial, fun _ => trivial⟩

theorem peek_aside (t) : Only (aside T E) (peekT (u := u) (M := M) T E t) := ⟨rfl, fun _ => trivial⟩

theorem given_aside (s) {h : (C.suite N).HQ} (e : wAim (.inr (.inl (.inl h)) : TQ C N) = 0) :
    Only (aside T E) (givenM (M := M) T E K G s h) := by
  have rd : ∀ j, Only (aside T E) ((needs (QR := QR C N) K (.inl h) j).elim (pure none) fun x =>
      (fun r => some (⟨x, r⟩ : Σ x, EntR _ u x)) <$> entryM (M := M) T E x) := fun j => by
    cases needs (QR := QR C N) K (.inl h) j; exacts [trivial, (Only.ask trivial).map _]
  cases h <;> first | exact (rd 0).bind fun _ => (rd 1).bind fun _ => (rd 2).bind fun _ => trivial | cases e

theorem read_aside (s) {q : TQ C N} (h : Far T q) : Only (aside T E) (readE (M := M) T E K G ρ s q) := by
  rcases q with b | (q | q | q) | q
  · refine (strs_aside T E _).bind fun a => ?_
    split
    · rename_i e; exact (given_aside T E K G s (h _ e)).map _
    · cases (carve T.β E).src b; exacts [trivial, (peek_aside ..).map _]
  · exact (given_aside T E K G s h).bind fun o => by cases o; exacts [strs_aside .., trivial]
  · refine Only.map ?_ _
    unfold ProofSys.Thin.tryOwn
    cases E.src q; exacts [(strs_aside ..).map _, (peek_aside ..).map _]
  all_goals exact strs_aside ..

theorem only_simE {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {p : Q' → Prop} {g : ∀ q : Q, σ → Comp Q' R' (Option (R q × σ))} (h : ∀ q s, Only p (g q s))
    (c : Comp Q R α) (s) : Only p (c.simE g s) :=
  (Only.all (p := fun _ => True) (fun _ => trivial) c).simE (I := fun _ => True)
    (fun q s _ _ => ⟨h q s, .of_forall (fun _ _ _ => trivial) _⟩) trivial

theorem check_aside (st ctx π) : Only (aside T E) (E.tryCheck (fun q => strs (u := u) (M := M) T E (ρ (.inl (.inr (.inl q)))))
    (peekT T E) (measT T E) st ctx π) := by
  refine (only_simE (fun q _ => Only.map ?_ _) _ _).bind ?_
  · unfold ProofSys.Thin.tryRead
    cases E.src q; exacts [(strs_aside ..).map _, (peek_aside ..).map _]
  rintro (_ | ⟨_ | _, _⟩)
  exacts [trivial, trivial, ((Only.all (p := fun _ => True) (fun _ => trivial) _).subst fun _ _ => strs_aside ..).bind fun _ =>
    ((Only.ask trivial).map _).map _]

theorem exec_marks (ctx) (x : WF C N u M) (V g g₁) (h : farW T x g) (s : g₁ ⊆ g) :
    Tr (spares (stemOf E)) (marks (stemOf E)) (fun o g₂ => ∃ g', meetsW x o.1 g g' ∧ g₂ ⊆ g') (execF T E K G ρ ctx i x V) g₁ := by
  have still : ∀ {α β} {c : EM T E u M α} {f : α → β}, Only (aside T E) c →
      Tr (spares (stemOf E)) (marks (stemOf E)) (fun _ g₂ => ∃ g', g' = g ∧ g₂ ⊆ g') (f <$> c) g₁ := fun h =>
    (of_aside T E h (any _) g₁).map fun _ _ e => ⟨g, rfl, e.2 ▸ s⟩
  rcases x with ⟨st, ((I | q) | q) | v⟩ | z
  · exact still (Only.ask trivial)
  · refine ⟨fun H w x e => ?_, by rintro _ _ rfl; exact ⟨g, rfl, s⟩⟩
    obtain ⟨b, a, e⟩ := Option.bind_eq_some_iff.1 e
    simp only [overE] at e
    split at e
    · rename_i q _ d
      have := h w b a _ d
      cases q <;> cases this <;> cases e
    · obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 e; rfl
  · exact still (read_aside T E K G ρ st h)
  · exact still (check_aside T E ρ ..)
  cases z with
  | ht => exact still (Only.ask trivial)
  | sym => simp only [execF]; split; exacts [still (syms_aside ..), ⟨g, rfl, s⟩]
  | reveal => exact ⟨g, rfl, s⟩
  | out => exact still (Only.ask trivial)
  | hc => exact ⟨trivial, by rintro _ _ rfl; exact ⟨_, rfl, Set.insert_subset_insert s⟩⟩
  | hide => exact fun _ _ => ⟨g, rfl, s⟩
  | unveil =>
    simp only [execF]; split
    · exact ⟨trivial, by rintro _ _ rfl; exact ⟨_, rfl, Set.insert_subset_insert s⟩⟩
    · exact ⟨_, rfl, s.trans (Set.subset_insert ..)⟩

theorem test_far (s) {q : TQ C N} (h : Far T q) : Only (aside T E) ((outside T q).elim (pure false) (testE (M := M) T E K i s)) ∧
    Always (· = false) ((outside T q).elim (pure false) (testE (M := M) T E K i s)) := by
  cases e : outside T q with
  | none => exact ⟨trivial, rfl⟩
  | some c =>
    have := far_outside T h c e
    rcases c with (_ | _ | _ | _ | _ | _) | _ <;> first | exact this.elim | exact ⟨trivial, rfl⟩

/-- At such a call neither search answers `true`: no hidden session has the stem that the server hashes, and the list has no
check input for the session that it hides. -/
theorem final_far [Subsingleton (Fin u)] (two) {x : WF C N u M} {g g₁} (h : farW T x g) (s : g₁ ⊆ g) :
    Tr (spares (stemOf E)) (marks (stemOf E)) (fun a _ => a = false) (finalE T E K i two x) g₁ := by
  cases two
  · rcases x with ⟨st, ((I | q) | q) | v⟩ | z
    · exact rfl
    · refine ⟨trivial, fun j g _ => ?_⟩
      change Tr _ _ _ (Option.elim (Option.bind _ _) _ _) _
      cases e : q.at' ((Fintype.equivFin M.W).symm j) with
      | none => exact rfl
      | some b =>
        have := test_far (M := M) T E K i st (q := .inl b) (h _ b e)
        exact (of_aside T E this.1 this.2 _).mono fun _ _ e => e.1
    · exact (of_aside T E (test_far T E K i st h).1 (test_far T E K i st h).2 _).mono fun _ _ e => e.1
    · exact rfl
    · cases z <;> try exact rfl
      rename_i st x c
      have : st.sess i x.tag x.ct = none := List.find?_eq_none.2 fun y m e => h y m (by
        simp only [decide_eq_true_eq] at e
        rw [stem, stem, e.2.1, e.2.2, Subsingleton.elim y.i x.i])
      simp only [finalE, testE, hcIn, testHit, this]; exact rfl
  · rcases x with x | z
    · exact rfl
    cases z <;> try exact rfl
    rename_i st y
    simp only [finalE]; split
    swap; · exact rfl
    refine ⟨trivial, ?_⟩
    rintro _ _ ⟨rfl, v, z, rfl⟩
    refine (of_aside T E (syms_aside ..) (any _) _).map fun c _ _ => ?_
    simpa using z (.inr (y.pt c)) _ rfl fun m => h (s m)

theorem adv_far (d) {α} {A : RestS T M α} (h : ∀ ks, Only (Sum.elim (FarOwn T) fun _ => True) (A ks)) (ks sec) :
    Only (farF T) (advF (u := u) T d A ks sec) := by
  refine (Only.forM (fun _ => Only.ask trivial) _).bind fun _ => (h _).subst fun x hx => ?_
  rcases x with x | q
  · exact Only.ask hx
  refine Only.subst (p := fun | .inl (.inr (.inl (.ht ..))) | .inr _ => True | _ => False) (fun y hy => ?_) ?_
  · rcases y with (y | (_ | _ | _ | _ | _ | _) | y) | y <;> first | exact hy.elim | exact Only.ask rfl | exact Only.ask trivial
  · cases q with
    | corrupt j => simp only [transC]; cases pos u ks j; exacts [trivial, (Only.ask trivial).map _]
    | value j t x =>
      simp only [transC]; cases pos u ks j; · trivial
      dsimp only [Option.elim]; split
      exacts [(Only.ask trivial).map _, trivial]
    | eval j t req =>
      simp only [transC]; cases pos u ks j; · trivial
      dsimp only [Option.elim]; split
      swap; · trivial
      refine (Only.ask trivial).bind fun _ => ?_
      split
      swap; · trivial
      refine (Only.ask trivial).bind fun _ => ?_
      split
      exacts [(Only.ask trivial).map _, trivial]
    | _ => trivial

variable (U : Thin C N) (π) {K₁ K₂ : Type} [LinearOrder K₁] [LinearOrder K₂]
  (κ₁ : ∀ u, (regE T U.E (u + 1) M).D ↪ K₁) (κ₂ : ∀ u, domO C N (u + 1) M ↪ K₂) (J : Maker C N)

theorem stops_far {α} {B : RestS T M α} (h : ∀ ks, Only (Sum.elim (FarOwn T) fun _ => True) (B ks)) (V two m) :
    U.stops T π κ₁ κ₂ J 0 B V two m = 0 := by
  refine playWith_zero U fun k L => multi_marked (cls := stemOf U.E) _ _ _ _ ?_ _
  have made : ∀ {β} (c : Comp (Q₂ C N) (R₂ C N) β), Tr (spares (stemOf U.E)) (marks (stemOf U.E)) (fun _ g => g = ∅)
      (c.subst (via₂ fun q => strs (u := 1) (M := M) T U.E (U.read q))) ∅ := fun c =>
    (of_aside T U.E ((Only.all (p := fun _ => True) (fun _ => trivial) c).subst fun q _ => by
      rcases q with _ | _ | _ <;> exact strs_aside ..) (any _) _).mono fun _ _ e => e.2
  refine (made _).bind ?_
  rintro _ _ rfl i -
  refine (made _).bind ?_
  rintro ks _ rfl j -
  refine (Tr.sim (I := fun _ g g₁ => g₁ ⊆ g) (fun x V g g₁ => exec_marks T _ _ _ _ _ _ x V g g₁)
    (tr_stopAt _ (wired_far T _ i (adv_far T _ h _ _)) _) subset_rfl).bind ?_
  rintro ⟨_ | x, V⟩ g₁ ⟨g, e, s⟩
  exacts [rfl, final_far T _ _ _ two (e x rfl) s]

/-! ### The adversaries -/

/-- No honest session. -/
def Direct : Srv → Prop
  | .session .. | .start .. | .finish .. => False
  | _ => True

/-- The calls of an adversary on strings that reads no input of H2 or CHECK and whose calls to the game meet `g`. -/
def Away {G} (g : G → Prop) : ((Qrom M).E ⊕ Bytes) ⊕ G → Prop
  | .inl (.inl o) => FarOwn T (.inl o)
  | .inl (.inr b) => Far T (.inl b)
  | .inr q => g q

theorem own_far {G α} {RG : G → Type} {g : G → Prop} {c : Comp (TQ C N) (TR C N) α} (h : c.Cost wAim 0) :
    Only (Sum.elim (FarOwn T) g) (alone (RG := RG) (Model.hon (M := T.qmodel M) c)) := by
  unfold alone Model.hon
  exact Only.subst (p := FarOwn T) (fun _ e => Only.ask (by exact e))
    (Only.subst (fun _ e => Only.ask (by exact e)) (Only.of_cost (fun _ => far_of T) h))

theorem slim_far {Leak α} {S : Scheme (TQ C N) (TR C N) Leak} {L : S.Last} {X : S.ClientSim} {E : S.Echo X} (z : Sparing wAim L E)
    {D : (T.qmodel M).Adv Srv (Srv.Ans Leak) α} (h : Only (Sum.elim (FarOwn T) Direct) D) (ks) :
    Only (Sum.elim (FarOwn T) fun _ => True) (S.slimRest L X E D ks) := by
  refine (h.sim (fun x s hx => ?_) _).map _
  rcases x with x | q
  · exact Only.map (Only.ask (by exact hx)) _
  cases q with
  | key => trivial
  | corrupt j => simp only [slimCall]; split; exacts [(Only.ask trivial).map _, trivial]
  | upkeep j => simp only [slimCall]; cases s.key j; exacts [trivial, (Only.ask trivial).map _]
  | value j t x => simp only [slimCall]; cases s.key j; exacts [trivial, (Only.ask trivial).map _]
  | check j t x y =>
    simp only [slimCall]; cases s.key j
    exacts [trivial, (Only.ask trivial).bind fun _ => (own_far T (z.verdict ..)).map _]
  | eval j t req =>
    simp only [slimCall]; cases s.key j; · trivial
    dsimp only [Option.elim]
    cases s.replies.lookup _
    exacts [(Only.ask trivial).map _, (own_far T (z.again ..)).map _]
  | _ => exact hx.elim

theorem up_far {G α} {RG : G → Type} {g : G → Prop} {A : (Qrom M).Adv G RG α} (h : Only (Away T g) A) :
    Only (Sum.elim (FarOwn T) g) (upA T.β.lower askStr A) := by
  refine h.subst fun x hx => ?_
  rcases x with (o | b) | q
  all_goals exact Only.ask hx

theorem seeing_away {G α} {RG RG' : G → Type} {g : G → Prop} (φ : ∀ q, RG q → RG' q) {A : (Qrom M).Adv G RG' α}
    (h : Only (Away T g) A) : Only (Away T g) (seeing φ A) := by
  refine h.subst fun x hx => ?_
  rcases x with x | q
  exacts [Only.ask hx, (Only.ask hx).map _]

/-- **Both assumption terms of POPRF are zero** at one key for an adversary, quantum or not, that sends any requests, watches no
honest session and reads no input of H2 or CHECK. -/
theorem prf_asks {Leak} (f : ℕ → Leak) {A : (Qrom M).Adv Srv (Srv.Ans Leak) Bool} (h : Only (Away T Direct) A) (V two m) :
    U.stops T π κ₁ κ₂ J 0 (T.restS (upA T.β.lower askStr (seeing (Srv.relabel f) A))) V two m = 0 :=
  stops_far T U π κ₁ κ₂ J (slim_far T T.sparing (up_far T (seeing_away T _ h))) V two m

/-- No honest session, and none of the victim. -/
def DirectPw : Pw → Prop
  | .srv q => Direct q
  | .enrol _ | .steal .. => True
  | _ => False

/-- The same for passwords. -/
theorem pw_asks {Leak} (f : ℕ → Leak) (g) {A : (Qrom M).Adv Pw (Pw.Ans Leak) Bytes} (h : Only (Away T DirectPw) A)
    (V two m) :
    U.stops T π κ₁ κ₂ J 0 (T.restS (pwPlain T.sim g (upA T.β.lower askStr (seeing (Pw.relabel f) A)))) V two m = 0 := by
  refine stops_far T U π κ₁ κ₂ J (slim_far T T.sparing (((up_far T (seeing_away T _ h)).sim (fun x s hx => ?_) _).map _)) V two m
  rcases x with x | q
  · exact Only.map (Only.ask (by exact hx)) _
  cases q with
  | srv q => exact Only.map (Only.map (Only.ask (by exact hx)) _) _
  | enrol D => simp only [blankVictim, victim]; split; exacts [trivial, fun _ _ => trivial]
  | steal => simp only [blankVictim, victim]; cases s.pw; exacts [trivial, (Only.ask trivial).map _]
  | _ => exact hx.elim

section traces
open Final.QPrfL Leak

theorem told_away {Leak'} {E : View → Comp Bytes (RB Bytes Block) (Leak.Shown → Leak')} (hE : Aimless E)
    {A : (Qrom M).Adv Srv (Srv.Ans Leak') Bool} (h : Only (Away T Direct) A) :
    Only (Away T Direct) (toldFirst E A) := by
  have own : ∀ {β} {c : Comp Bytes (RB Bytes Block) β}, Only (fun b => Far T (.inl b)) c → Only (Away T Direct)
      (alone (RG := Srv.Ans Leak.Shown) (Model.hon (M := Qrom M) c)) := fun h => by
    unfold alone Model.hon
    exact Only.subst (p := fun x => Away T Direct (.inl x)) (fun _ e => Only.ask (by exact e))
      (Only.subst (fun _ e => Only.ask (by exact e)) h)
  have one : ∀ v, Only (fun b => Far T (.inl b)) (E v) := fun v => Only.of_cost (fun b e => far_of T e) (hE v)
  have all : ∀ l : List View, Only (fun b => Far T (.inl b)) (l.mapM E) := fun l => by
    induction l with
    | nil => trivial
    | cons v l ih => rw [List.mapM_cons]; exact (one v).bind fun _ => ih.bind fun _ => trivial
  refine (h.sim (fun x s hx => ?_) _).map _
  rcases x with x | q
  · exact Only.map (Only.ask (by exact hx)) _
  cases q
  case eval => exact (own (one _)).bind fun _ => (Only.ask trivial).map _
  all_goals exact (Only.ask (by exact hx)).bind fun _ => (own (all _)).bind fun _ => trivial

/-- The same with traces, when they are computed without H2 and CHECK (`completeIn_aimless`). -/
theorem traced_asks (L : N.Shows) {Leak'} {E : View → Comp Bytes (RB Bytes Block) (Leak.Shown → Leak')} (hE : Aimless E)
    {A : (Qrom M).Adv Srv (Srv.Ans Leak') Bool} (h : Only (Away T Direct) A) (V two m) :
    U.stops T π κ₁ κ₂ J 0 (prfOn L T (toldFirst E A)) V two m = 0 := by
  refine stops_far T U π κ₁ κ₂ J (fun ks => ?_) V two m
  have look : ∀ s i t n, ((retell T.W).looked s i t n).Cost wAim 0 := fun s i t n => by
    unfold Retell.looked; cases (s.getD i ([], none)).2
    exacts [.pure .., (aim_afterTag ..).map _]
  refine Only.map (Only.sim (fun x s hx => ?_) (slim_far T (sparingL L T) (up_far T (told_away T hE h)) _) _) _
  rcases x with x | q
  · exact Only.map (Only.ask (by exact hx)) _
  cases q with
  | value => exact (own_far T (look ..)).bind fun _ => (Only.ask trivial).map _
  | check => exact (own_far T (look ..)).bind fun _ => (Only.ask trivial).map _
  | _ => exact (Only.ask trivial).map _
end traces

/-! ### The honest client's request -/

theorem far_short {b : Bytes} (h : b.length ≤ 64) : Far T (.inl b) := by
  intro ⟨q, i⟩ e
  obtain rfl := of_partialInv e
  rcases q with ((_ | _ | _ | _ | ⟨kid, _⟩ | ⟨kid, _⟩) | _ | _) | _ <;> try rfl
  all_goals
    refine absurd h (not_le.2 ?_)
    have := length_encD kid
    change 64 < (Hash.frame _ _).length
    simp [Hash.frame, Fips202.length_bytesOfLane]; omega

theorem lower_far {α} {c : (C.seeding N).M α} (h : c.Cost (fun q => wAim (.inr q : TQ C N)) 0) :
    Only (fun b => Far T (.inl b)) ((liftR c : Comp (TQ C N) (TR C N) α).subst T.β.lower) := by
  rw [liftR, subst_subst]
  refine (Only.of_cost (fun _ e => e) h).subst fun q e => ?_
  erw [subst_ask]
  refine Only.map ?_ _
  induction Finset.univ.toList (α := T.β.I q) with
  | nil => trivial
  | cons i l ih =>
    exact ⟨fun x d => by obtain rfl := T.β.enc_inj (of_partialInv d); exact e, fun _ => ih.map _⟩

theorem aim_wBlind (ck t xs rnd) : ((C.seeding N).wBlind T.W ck t xs rnd).Cost (fun q => wAim (.inr q : TQ C N)) 0 := by
  unfold wBlind; split
  swap; · exact .pure ..
  refine Cost.map (.bind' (n := 0) (m := 0) ?_ (fun ts => aim_lift ?_) le_rfl) _
  · exact .bind' (n := 0) (m := 0) (Cost.ask _) (fun _ => .bind' (m := 0) (Suite.cost_forFin (m := 0) fun _ => Cost.ask _)
      (fun _ => Cost.mono (Suite.cost_forFin (m := 0) fun _ => by exact Cost.ask _) (by simp)) (by simp)) le_rfl
  refine .bind' (n := 0) (m := 0) (Cost.ask _) (fun r => ?_) le_rfl
  split
  swap; · exact .pure ..
  refine .bind' (m := 0) (Suite.cost_forFin (m := 0) fun i => (Cost.ask _).map _) (fun r => ?_) (by simp)
  split_ifs
  exacts [.pure .., aim_cl _]

/-- Validate and Blind read no input of H2 or CHECK. -/
theorem start_far (t xs pk ref) : Only (fun b => Far T (.inl b)) (clientStart (Live.spec T) t xs pk ref) := by
  refine Only.bind ?_ fun ⟨_, o⟩ => ?_
  · show Only _ (subst _ (_ <$> _))
    erw [subst_map]
    exact (lower_far T ((aim_wValidate ..).map _)).map _
  cases o; · trivial
  refine Only.map (fun rnd _ => ?_) _
  show Only _ (subst _ (_ <$> _))
  erw [subst_map]
  exact (lower_far T (aim_wBlind T ..)).map _

end Sylvanite.Witness.QPrfW
