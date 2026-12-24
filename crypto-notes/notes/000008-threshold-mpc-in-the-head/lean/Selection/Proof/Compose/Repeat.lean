import Selection.Proof.Threshold.Count
import Selection.Proof.Single.Calls
/-! The distinguisher behind the threshold reduction runs `sel` only on the rows of its sessions. -/
namespace Selection.Repeat
open Faest Scheme Protocol Thr
open Faest.Prog hiding pure bind
variable {α β σ : Type}

/-- Make the same calls, and take the answers from `f`. -/
def pin {O : Sig} (f : (q : O.Q) → O.R q) (p : Prog O α) : Prog O α := p.lift fun q => .query q fun _ => .pure (f q)

theorem pin_atMost {O : Sig} {f : (q : O.Q) → O.R q} {P P' : O.Q → Bool} (hP : ∀ q, P q → P' q) {p : Prog O α} {n}
    (h : p.AtMost P' n) : (pin f p).AtMost P n :=
  h.lift fun q => (Single.atMost_query_pure q _).mono (by have := hP q; grind)

section
variable {S : Scheme} (f : S.Others)

def pinAll (p : Prog S.All α) : Prog S.All α := p.lift (S := S.All) (S' := S.All) fun
  | .other q => .query (.other q) fun _ => .pure (f q)
  | q => ask (S := S.All) q

theorem pinAll_bind (p : Prog S.All α) (k : α → Prog S.All β) :
    pinAll f (p.bind k) = (pinAll f p).bind fun a => pinAll f (k a) := lift_bind ..

theorem pinAll_pure (a : α) : pinAll f (.pure a) = .pure a := rfl

theorem pinAll_others (p : Prog S.O α) : pinAll f (S.others p) = S.others (pin f p) := by
  simp only [pinAll, others, pin, lift_lift]; rfl

theorem pin_lazy (p : Prog S.All α) (c) : pin f (p.simulate S.lazy c) = (pinAll f p).simulate S.lazy c := by
  rw [pin, pinAll, lift_simulate, simulate_lift]
  congr 1; funext q c
  cases q with
  | other => rfl
  | g => rw [simulate_ask]; simp only [lazy]; split <;> rfl
  | last => rw [simulate_ask]; simp only [lazy]; split <;> rfl

theorem pinAll_atMost {P P' : S.O.Q → Bool} (hP : ∀ q, P q → P' q) {p : Prog S.All α} {n}
    (h : p.AtMost (Query.otherIn P') n) : (pinAll f p).AtMost (Query.otherIn P) n :=
  h.lift fun q => by
    cases q with
    | other q =>
      exact (Single.atMost_query_pure (T := S.All) (.other q) _).mono (by have := hP q; simp only [Query.otherIn]; grind)
    | g => exact fun _ => trivial
    | last => exact fun _ => trivial

theorem all_pinAll {Q : α → Prop} {p : Prog S.All α} (h : All Q p) : All Q (pinAll f p) := all_lift _ h

end

theorem atMost_invariant {T T' : Sig} {h : Handler T T' σ} {c c₂ : T.Q → Nat} {p : T'.Q → Bool} (I : Nat → σ → Prop)
    (step : ∀ q s m, I m s → c₂ q ≤ m → (h q s).AtMost p (c q) ∧ All (fun r => I (m - c₂ q) r.2) (h q s))
    {a : Prog T α} {n m : Nat} {s : σ} (h₁ : Cost c a n) (h₂ : Cost c₂ a m) (hs : I m s) :
    (a.simulate h s).AtMost p n := by
  induction a generalizing n m s with
  | pure a => trivial
  | unif j k ih => exact fun i => ih i (h₁ i) (h₂ i) hs
  | query q k ih =>
    have ⟨a, b⟩ := step q s m hs h₂.1
    have := h₁.1
    exact (a.bind_on (m := n - c q) b (f := fun r => (k r.1).simulate h r.2) fun r hr =>
      ih r.1 (h₁.2 r.1) (h₂.2 r.1) hr).mono (n' := n) (by omega)

variable {G : Protocol} {sim : G.S.Simulator} {pk : G.S.PK}

theorem sim_others (x : Prog G.S.O α) (t) : (G.compute (G.S.others x)).simulate (G.S.programming sim pk) t =
    (G.S.others x).bind fun a => .pure (a, t) := by
  rw [compute, others, lift_lift]
  exact simulate_forward' (fun _ => rfl) x

theorem sim_row {t : Programming G.S} {ι μ R} (h : t.book.programmed.lookup (ι, μ) = some R) :
    (G.compute (G.S.row ι μ)).simulate (G.S.programming sim pk) t = .pure (R, t) := by
  have (l : List (Fin G.S.c)) : (G.compute (mapList (β := BitVec G.S.h) (fun ctr => ask (S := G.S.All) (.last ι μ ctr)) l)).simulate
      (G.S.programming sim pk) t = .pure (l.map (R[·]), t) := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      have one : (G.compute (α := BitVec G.S.h) (ask (S := G.S.All) (.last ι μ x))).simulate (G.S.programming sim pk) t =
          .pure (R[x], t) := by
        show (G.S.programming sim pk (.fn (.last ι μ x)) t).bind _ = _
        simp only [programming, callBook, h]; rfl
      simp only [compute] at ih one
      simp only [compute, mapList, lift_bind, simulate_bind, one, pure_bind', ih]; rfl
  simp only [compute] at this
  simp only [compute, row, bind_eq, pure_eq, lift_bind, simulate_bind, this, pure_bind', lift_pure, simulate_pure]
  congr 2; ext i hi; simp

/-- After `Fin` on the session `x`. -/
def after (t : Programming G.S) (j : Nat) (x : G.S.Session) (ι μ : Bits) : Programming G.S :=
  { t with
    sessions := t.sessions.set j none
    book := { signed := μ :: t.book.signed, called := (ι, μ) :: t.book.called
              programmed := ((ι, μ), x.1) :: t.book.programmed, bad := t.book.bad || t.book.called.contains (ι, μ) } }

theorem sim_fin {t : Programming G.S} {j x ι} (μ) (h : t.sessions.getD j none = some x) (hι : G.S.inp x.2.1 x.2.2.1 = .pure ι) :
    G.S.programming sim pk (.fin j μ) t = .pure (some x.2.2, after t j x ι μ) := by
  simp only [programming, h, finBook, hι]; rfl

theorem sim_challenge {t : Programming G.S} {j} {x : G.S.Session} {ι} (μ) (hι : G.S.inp x.2.1 x.2.2.1 = .pure ι) :
    (G.compute (G.S.challenge x.2.1 x.2.2.1 μ)).simulate (G.S.programming sim pk) (after t j x ι μ) =
      (G.S.others (G.S.sel x.1)).bind fun ch => .pure ((x.1, ch), after t j x ι μ) := by
  have h1 := sim_row (sim := sim) (pk := pk) (t := after t j x ι μ) (ι := ι) (μ := μ) (R := x.1) (by simp [after])
  have h2 := sim_others (sim := sim) (pk := pk) (G.S.sel x.1) (after t j x ι μ)
  simp only [compute] at h1 h2
  simp only [compute, challenge, hι, bind_eq, pure_eq, pure_bind', lift_bind, simulate_bind, h1, h2, bind_assoc', lift_pure,
    simulate_pure]

theorem sim_pre {t : Programming G.S} {x l o} (h : t.waiting = x :: l) : G.S.programming sim pk (.pre o) t =
    .pure (x.2.1, { t with waiting := l, sessions := t.sessions ++ [some x] }) := by
  simp only [programming, h]; rfl

variable (Good : G.S.Row → Prop)

/-- Each session without a ticket has a presignature of its own, which is unused. -/
structure Inv (m : Nat) (st : Inner G × Programming G.S) : Prop where
  left : m ≤ st.2.waiting.length
  good : ∀ x ∈ st.2.waiting, Good x.1
  next : st.1.next = st.2.sessions.length
  lt : ∀ sid e, st.1.sessions.lookup sid = some e → e.1 < st.1.next
  inj : ∀ sid e sid' e', st.1.sessions.lookup sid = some e → st.1.sessions.lookup sid' = some e' → e.1 = e'.1 → sid = sid'
  live : ∀ sid e, st.1.sessions.lookup sid = some e → st.1.issued.lookup sid = none →
    ∃ x, st.2.sessions.getD e.1 none = some x ∧ x.2.1 = e.2.1 ∧ Good x.1

abbrev both (sim : G.S.Simulator) (pk : G.S.PK) : Handler G.TicketApi G.S.All (Inner G × Programming G.S) :=
  comp (S := G.TicketApi) (S' := G.S.PreSig) G.inner (G.S.programming sim pk)

variable {Good} {f : G.S.Others} {P P' : G.S.O.Q → Bool} {e : Nat}

theorem step (hP : ∀ q, P q → P' q) (hι : ∀ pub a, ∃ ι, G.S.inp pub a = .pure ι) (hmu : ∀ msg, (G.mu msg).AtMost P' 0)
    (hsel : ∀ R, Good R → (pin f (G.S.sel R)).AtMost P 0)
    (henc : ∀ R, Good R → ∀ pub a μ z, (pin f (G.S.enc pub a μ R z)).AtMost P e) (q : TicketQ G) (st m) (h : Inv Good m st)
    (hm : tickC (fun _ => false) 1 1 0 q ≤ m) :
    (pinAll f (both sim pk q st)).AtMost (Query.otherIn P) (tickC (Query.otherIn P') e 0 0 q) ∧
    All (fun r => Inv Good (m - tickC (fun _ => false) 1 1 0 q) r.2) (both sim pk q st) := by
  obtain ⟨s, t⟩ := st
  have mu (msg) : (G.S.others (pin f (G.mu msg))).AtMost (Query.otherIn P) 0 := Single.atMost_others (pin_atMost hP (hmu msg))
  have same : Inv Good (m - 0) (s, t) := h
  cases q with
  | fn q =>
    simp only [comp, inner, simulate_query, programming, bind_eq, pure_eq, bind_assoc', pure_bind', simulate_pure]
    exact ⟨pinAll_atMost f hP ((Single.atMost_callBook _ q t.book).map _), all_then fun _ => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩⟩
  | redeem => exact ⟨trivial, same⟩
  | presign sid given =>
    simp only [comp, inner]
    split
    · exact ⟨trivial, { h with left := Nat.le_trans (Nat.sub_le ..) h.left }⟩
    next hs =>
    have hl := h.left
    obtain ⟨x, l, hw⟩ := List.exists_cons_of_length_pos (l := t.waiting) (Nat.lt_of_lt_of_le hm hl)
    simp only [simulate_query, sim_pre hw, pure_bind', pure_eq, simulate_pure]
    have hn := h.next
    have hg := h.good
    simp only [hw, List.length_cons, List.mem_cons] at hl hg hn
    refine ⟨trivial, by simp only [tickC]; omega, fun y hy => hg y (.inr hy), by simp [hn], ?_, ?_, ?_⟩
    · intro sid' e'; simp only [lookup_cons]; split
      · rintro ⟨⟩; simp
      · exact fun a => Nat.lt_succ_of_lt (h.lt _ _ a)
    · intro a ea b eb; simp only [lookup_cons]
      have := h.lt a ea; have := h.lt b eb; have := h.inj a ea b eb
      grind
    · intro sid' e'; simp only [lookup_cons]; split
      · rintro ⟨⟩ _; exact ⟨x, by simp [hn], rfl, hg x (.inl rfl)⟩
      · intro a b
        obtain ⟨y, hy, r⟩ := h.live _ _ a b
        have := h.lt _ _ a
        exact ⟨y, by simpa [List.getElem?_append_left (hn ▸ this)] using hy, r⟩
  | sign msg =>
    have hl := h.left
    obtain ⟨x, l, hw⟩ := List.exists_cons_of_length_pos (l := t.waiting) (Nat.lt_of_lt_of_le hm hl)
    obtain ⟨ι, hi⟩ := hι x.2.1 x.2.2.1
    have hn := h.next
    have hg := h.good
    simp only [hw, List.length_cons, List.mem_cons] at hl hg hn
    have hx : ({ t with waiting := l, sessions := t.sessions ++ [some x] } : Programming G.S).sessions.getD s.next none = some x := by
      simp [hn]
    simp only [comp, inner, simulate_query, sim_pre hw, bind_eq, pure_eq, pure_bind', simulate_bind, sim_others, bind_assoc',
      sim_fin _ hx hi, Option.getD_some, sim_challenge _ hi, simulate_pure, pinAll_bind, pinAll_others, pinAll_pure]
    refine ⟨Count.bind0 (mu _) fun _ => Count.bind0 (Single.atMost_others (hsel _ (hg x (.inl rfl)))) fun _ =>
      (Single.atMost_others (henc _ (hg x (.inl rfl)) ..)).map _, all_then fun _ => all_then fun _ => all_then fun _ => ?_⟩
    refine ⟨by simp only [tickC, after]; omega, fun y hy => hg y (.inr hy), by simp [after, hn],
      fun a b c => Nat.lt_succ_of_lt (h.lt a b c), h.inj, fun sid' e' a b => ?_⟩
    obtain ⟨y, hy, r⟩ := h.live _ _ a b
    have := h.lt _ _ a
    refine ⟨y, ?_, r⟩
    simpa [after, List.getElem?_set_ne (Nat.ne_of_gt this), List.getElem?_append_left (hn ▸ this)] using hy
  | ticket sid msg Y =>
    simp only [comp, inner]
    split
    · exact ⟨trivial, same⟩
    · exact ⟨trivial, same⟩
    next j pub given hi hs =>
    obtain ⟨x, hx, rfl, hg⟩ := h.live _ _ hs hi
    obtain ⟨ι, hι⟩ := hι x.2.1 x.2.2.1
    have hv : (vec GF.random G.n : Prog G.S.PreSig (Vector G.K _)).simulate (G.S.programming sim pk) = fun t =>
      (vec GF.random G.n).bind fun a => .pure (a, t) := funext fun _ => simulate_vec rfl _
    simp only [simulate_query, bind_eq, pure_eq, pure_bind', simulate_bind, sim_others, bind_assoc', hv,
      sim_fin _ hx hι, Option.getD_some, sim_challenge _ hι, simulate_pure, pinAll_bind, pinAll_others, pinAll_pure]
    refine ⟨Count.bind0 (mu _) fun _ => Count.bind0 (Single.atMost_others (hsel _ hg)) fun _ =>
      (pinAll_atMost f hP (Count.vec0 Count.random0 _)).map _, all_then fun _ => all_then fun _ => all_then fun _ => ?_⟩
    refine ⟨h.left, h.good, by simpa [after] using h.next, h.lt, h.inj, fun sid' e' a b => ?_⟩
    simp only [lookup_cons] at b
    split at b
    · cases b
    next ne =>
    obtain ⟨y, hy, r⟩ := h.live _ _ a b
    refine ⟨y, ?_, r⟩
    have : j ≠ e'.1 := fun e => ne (h.inj _ _ _ _ hs a e).symm
    simpa [after, List.getElem?_set_ne this] using hy

/-- With the answers of `f`, only the forger, `enc` for the owner and the last verification make calls of the kind `P`. -/
theorem distinguisher_pinned (hP : ∀ q, P q → P' q) (hι : ∀ pub a, ∃ ι, G.S.inp pub a = .pure ι)
    (hmu : ∀ msg, (G.mu msg).AtMost P' 0) (hd : ∀ msg, (G.digest pk msg).AtMost P' 0)
    (hsel : ∀ R, Good R → (pin f (G.S.sel R)).AtMost P 0)
    (henc : ∀ R, Good R → ∀ pub a μ z, (pin f (G.S.enc pub a μ R z)).AtMost P e)
    {v} (hv : ∀ μ σ, (G.S.check pk μ σ).AtMost (Query.otherIn P') v)
    {A : G.Forger} {q} (hA : Bounded (Query.otherIn P') A q) {l : List G.S.Session} (hl : l.length = q.presign + q.sign)
    (hg : ∀ x ∈ l, Good x.1) :
    (pin f (G.S.distinguisher sim (G.reduction A) pk l)).AtMost P (q.fn + e * q.sign + v) := by
  have c1 := outer_cost (sg := e) (pr := 0) (rd := 0) (d := 0) pk (fun _ => Single.atMost_others (hd _)) (top_cost hA pk _ _ _ _) {}
  have c2 := outer_cost (sg := 1) (pr := 1) (rd := 0) (d := 0) pk (fun _ => atMost_false _ _)
    (top_cost (Bounded.none hA) pk _ _ _ _) {}
  have run := atMost_invariant (h := fun q st => pinAll f (both sim pk q st)) (Inv Good)
    (fun q st m h hm => have ⟨a, b⟩ := step hP hι hmu hsel henc q st m h hm; ⟨a, all_pinAll f b⟩) c1 c2
    (s := ({}, { waiting := l })) ⟨by simp [hl, Nat.add_comm], hg, rfl, nofun, nofun, nofun⟩
  have all : (pinAll f (G.S.winOrBad sim (G.reduction A) pk l)).AtMost (Query.otherIn P) (q.fn + e * q.sign + v) := by
    simp only [winOrBad, reduction, bind_eq, pure_eq, simulate_bind, simulate_simulate (S := G.TicketApi) (S' := G.S.PreSig) G.inner, bind_assoc', pure_bind',
      sim_others, simulate_pure, pinAll_bind]
    rw [pinAll, lift_simulate]
    exact (run.bind fun _ => Count.bind0 (pinAll_atMost f hP (Single.atMost_others (hmu _))) fun _ =>
      (pinAll_atMost f hP (hv ..)).map _).mono (n' := q.fn + e * q.sign + v) (by simp)
  have := atMost_simulate₂ (h := G.S.lazy) (p' := P) (c₁ := 1) (c₂ := 0)
    (fun q s => by simpa using Single.atMost_lazy P q s) all all {}
  rw [← pin_lazy] at this
  rw [distinguisher, bind_eq, pin, lift_bind]
  exact (AtMost.map this _).mono (by simp)

end Selection.Repeat
