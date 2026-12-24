import MoulinUnaided.Proof.Whole.Channels.AfterBase
open MoulinUnaided.Box
noncomputable section
namespace MoulinUnaided.Whole.CheckLayer
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {γ σ Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {s s' s'' : State G} {r : ℕ} {j : Party G} {a : PartyRun G}
  {but : ℕ × Party G → Prop}

structure Keeps (but : ℕ × Party G → Prop) (s s' : State G) : Prop where
  pend : ∀ r j, ¬ but (r, j) → (Pend s' r j ↔ Pend s r j)
  member : ∀ r j, ¬ but (r, j) → Pend s r j → s'.place r j = s.place r j
  runs : ∀ r < s.runs.length, s'.runs[r]? = s.runs[r]?
  left : ∀ j, left s' j ≤ left s j
abbrev Same := Keeps (G := G) fun _ => False
theorem Keeps.length (h : Keeps but s s') : s.runs.length ≤ s'.runs.length := by
  by_contra l
  have := h.runs s'.runs.length (by omega)
  rw [List.getElem?_eq_none le_rfl, List.getElem?_eq_getElem (by omega)] at this
  cases this
theorem Same.trans (h : Same s s') (h' : Keeps but s' s'') : Keeps but s s'' :=
  ⟨fun r j b => (h'.pend r j b).trans (h.pend r j id), fun r j b p => (h'.member r j b ((h.pend r j id).2 p)).trans (h.member r j id p),
    fun r l => (h'.runs r (l.trans_le h.length)).trans (h.runs r l), fun j => (h'.left j).trans (h.left j)⟩
theorem same_of (h1 : s'.runs = s.runs) (h2 : s'.place = s.place) (h3 : s'.made = s.made) (h4 : s'.batches = s.batches)
    (h5 : s'.reshares = s.reshares) : Same s s' :=
  ⟨fun _ _ _ => by rw [Pend, Pend, h1, h2], fun _ _ _ _ => by rw [h2], fun _ _ => by rw [h1],
    fun _ => by rw [left, left, h1, h2, h3, h4, h5]⟩
theorem same_refl (s : State G) : Same s s := same_of rfl rfl rfl rfl rfl
structure Shape (s s' : State G) (r : ℕ) (j : Party G) (a : PartyRun G) : Prop where
  (runs : s'.runs = s.runs) (member : s'.place = update s.place r (update (s.place r) j a))
  (made : s'.made = s.made) (batches : s'.batches = s.batches) (hands : s'.reshares = s.reshares)
theorem Shape.self (h : Shape s s' r j a) : s'.place r j = a := by simp [h.member]
theorem Shape.other (h : Shape s s' r j a) {r' j'} (e : (r', j') ≠ (r, j)) : s'.place r' j' = s.place r' j' := by
  simp only [h.member, update_apply, ite_apply]
  split_ifs <;> first | rfl | (subst_vars; exact absurd rfl e) | (subst_vars; rfl)
theorem Shape.more (h : Shape s s' r j a) (l : CheckLayer.more a.stage ≤ CheckLayer.more (s.place r j).stage) (r' j') :
    CheckLayer.more (s'.place r' j').stage ≤ CheckLayer.more (s.place r' j').stage := by
  by_cases e : (r', j') = (r, j)
  · cases e; rw [h.self]; exact l
  · rw [h.other e]
theorem Shape.keeps (h : Shape s s' r j a) (l : CheckLayer.more a.stage ≤ CheckLayer.more (s.place r j).stage) : Keeps (· = (r, j)) s s' :=
  ⟨fun _ _ e => by rw [Pend, Pend, h.runs, h.other e], fun _ _ e _ => h.other e, fun _ _ => by rw [h.runs],
    fun j' => by rw [left, left, h.runs, h.made, h.batches, h.hands]; exact Nat.add_le_add_left (sum_le_sum fun r' _ => h.more l r' j') _⟩
theorem Shape.same (h : Shape s s' r j a) (l : CheckLayer.more a.stage ≤ CheckLayer.more (s.place r j).stage)
    (n : ¬ Waits (s.place r j).stage) (n' : ¬ Waits a.stage) : Same s s' :=
  { h.keeps l with
    pend := fun r' j' _ => if e : (r', j') = (r, j) then by cases e; exact iff_of_false (fun p => n' (h.self ▸ p.2)) fun p => n p.2
      else (h.keeps l).pend r' j' e
    member := fun r' j' _ p => (h.keeps l).member r' j' (fun e => by cases e; exact n p.2) p }
theorem Shape.lt (h : Shape s s' r j a) (l : CheckLayer.more a.stage < CheckLayer.more (s.place r j).stage) (hr : r < s.runs.length) :
    left s' j < left s j := by
  rw [left, left, h.runs, h.made, h.batches, h.hands]
  exact Nat.add_lt_add_left (sum_lt_sum (fun r' _ => h.more l.le r' j) ⟨r, mem_range.2 hr, by rw [h.self]; exact l⟩) _
theorem same_start {u f st} (h1 : s'.runs = s.runs) (h2 : s'.place = s.place) {n : ℕ} (hn : ∀ j, more (st j) ≤ n)
    (hw : ∀ j, ¬ Waits (st j)) (l : 2 * (G.R - s'.made) + (G.B - s'.batches) + 2 * (G.Rh - s'.reshares) + n ≤
      2 * (G.R - s.made) + (G.B - s.batches) + 2 * (G.Rh - s.reshares)) : Same s (s'.start u f st).2 := by
  have old (r) (e : r ≠ s.runs.length) : (s'.start u f st).2.place r = s.place r := by
    simp only [State.start, h1, h2, update_of_ne e]
  have new (j) : ((s'.start u f st).2.place s.runs.length j).stage = if j ∈ G.C then .idle else st j := by
    simp only [State.start, h1, update_self]
  have len : (s'.start u f st).2.runs = s.runs ++ [u] := by simp only [State.start, h1]
  refine ⟨fun r j _ => ?_, fun r j _ p => by rw [old r p.1.ne], fun r l => by rw [len, List.getElem?_append_left l], fun j => ?_⟩
  · by_cases e : r = s.runs.length
    · subst e
      refine iff_of_false (fun p => ?_) fun p => lt_irrefl _ p.1
      have := p.2
      rw [new] at this
      split_ifs at this
      exacts [this, hw j this]
    · rw [Pend, Pend, old r e, len, List.length_append, List.length_singleton]
      exact and_congr_left' (by omega)
  · rw [left, left, len, List.length_append, List.length_singleton, sum_range_succ, new,
      sum_congr rfl fun r hr => by rw [old r (mem_range.1 hr).ne]]
    have : more (if j ∈ G.C then Stage.idle else st j) ≤ n := by split_ifs; exacts [Nat.zero_le _, hn j]
    change 2 * (G.R - s'.made) + (G.B - s'.batches) + 2 * (G.Rh - s'.reshares) + _ ≤ _
    omega
theorem same_made {ρ rid fair held own two} (l : s.made < G.R) : Same s (s.addKeygen ρ rid fair held own two).2 :=
  same_start (n := 2) rfl rfl (fun j => by split_ifs <;> simp [more]) (fun j => by split_ifs <;> exact id) (by simp only [State.keep]; omega)
theorem same_batch {P key A π π' own three} (l : s.batches < G.B) : Same s (s.addBatch P key A π π' own three).2 :=
  same_start (n := 1) rfl rfl (fun j => by split_ifs <;> simp [more]) (fun j => by split_ifs <;> exact id) (by dsimp only; omega)
theorem same_hand {P key ρ rid fair π held own two} (l : s.reshares < G.Rh) : Same s (s.addReshare P key ρ rid fair π held own two).2 :=
  same_start (n := 2) rfl rfl (fun j => by split_ifs <;> simp [more]) (fun j => by split_ifs <;> exact id) (by simp only [State.keep]; omega)
theorem lt_of_make {N x} (e : s.canKeygen N = some x) : s.made < G.R := by
  simp only [State.canKeygen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at e
  obtain ⟨_, -, _, -, e, -⟩ := e; exact e.1
theorem lt_of_batch {P key nb y x} (e : s.canBatch P key nb y = some x) : s.batches < G.B := by
  simp only [State.canBatch, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at e
  obtain ⟨_, -, _, -, e, -⟩ := e; exact e.1
theorem lt_of_hand {P key N x} (e : s.canReshare P key N = some x) : s.reshares < G.Rh := by
  simp only [State.canReshare, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at e
  obtain ⟨_, -, _, -, e, -⟩ := e; exact e.1

def Went (s : State G) (r : ℕ) (j : Party G) (second : Prop) (o : Option (Msg × State G)) : Prop := ∀ z ∈ o, ∃ a, Shape s z.2 r j a ∧
  ¬ Waits (s.place r j).stage ∧ if second ∧ z.1 = .quiet then Waits a.stage ∧ more a.stage < more (s.place r j).stage
    else ¬ Waits a.stage ∧ more a.stage ≤ more (s.place r j).stage
theorem went_none {p} : Went s r j p none := nofun
theorem went_calm {m st} (e : (s.place r j).stage = st) (h : Shape s s' r j a) (n : ¬ Waits st) (n' : ¬ Waits a.stage)
    (l : more a.stage ≤ more st) {p : Prop} (hp : p → m ≠ .quiet) : Went s r j p (some (m, s')) := by
  rintro _ ⟨⟩; exact ⟨a, h, e ▸ n, by rw [if_neg fun c => hp c.1 c.2, e]; exact ⟨n', l⟩⟩
theorem again_took (k : Then G) (yq) : Then.again (k.took yq) = Then.again k := by cases k <;> rfl
theorem went_step (u : Run G) (x : Item G) (hx : ∀ l, x ≠ .coms l) :
    Yields (Went s r j (Before x)) (s.step r j u x) := by
  unfold State.step
  dsimp only
  split
  · next e => exact .pure <| went_calm e (by exact ⟨rfl, rfl, rfl, rfl, rfl⟩) id (by exact id) (by exact le_rfl) (by exact fun _ => nofun)
  · next e => rintro _ ⟨⟩; exact ⟨_, ⟨rfl, rfl, rfl, rfl, rfl⟩, e ▸ id, by rw [if_pos ⟨trivial, rfl⟩, e]; exact ⟨trivial, Nat.one_pos⟩⟩
  · next e => exact .pure <| went_calm e (by exact ⟨rfl, rfl, rfl, rfl, rfl⟩) id (by exact id) (by exact le_rfl) (by exact fun _ => nofun)
  · next e =>
    rintro _ ⟨⟩
    exact ⟨_, ⟨rfl, rfl, rfl, rfl, rfl⟩, e ▸ id, by rw [if_pos ⟨trivial, rfl⟩, e]; exact ⟨trivial, by simp [more, again_took]⟩⟩
  · exact absurd rfl (hx _)
  · next l yq y c k e =>
    refine .ite (fun _ => ?_) fun _ => went_none
    cases k with
    | rho | weights => repeat first | exact .pure <| went_calm e (by exact ⟨rfl, rfl, rfl, rfl, rfl⟩) id (by exact id) (by exact le_rfl) (by exact False.elim) | refine .any fun _ => ?_
    | serve => exact .pure <| went_calm e (by exact ⟨rfl, rfl, rfl, rfl, rfl⟩) id (by exact id) (by exact le_rfl) (by exact False.elim)
    | tee | tie =>
      refine .pure ?_
      split_ifs
      exacts [went_calm e (by exact ⟨rfl, rfl, rfl, rfl, rfl⟩) id (by exact id) (by exact le_rfl) (by exact False.elim), went_none]
  · next e =>
    refine .pure ?_
    split_ifs
    exacts [went_calm e (by exact ⟨rfl, rfl, rfl, rfl, rfl⟩) id (by exact id) (by exact le_rfl) (by exact False.elim), went_none]
  · next e =>
    exact .ite (fun _ => .any fun _ => .pure <| went_calm e (by exact ⟨rfl, rfl, rfl, rfl, rfl⟩) id (by exact id) (by exact le_rfl) (by exact False.elim)) fun _ => went_none
  · next e => exact .pure <| went_calm e (by exact ⟨rfl, rfl, rfl, rfl, rfl⟩) id (by exact id) (by exact le_rfl) (by exact False.elim)
  · exact went_none
theorem went_follow (u : Run G) (L : Seen G) : Yields (Went s r j False) (s.follow r j u L) := by
  unfold State.follow
  split
  · next e => exact .ite (fun _ => .any fun _ => .pure <| went_calm e (by exact ⟨rfl, rfl, rfl, rfl, rfl⟩) id (by exact id) (by exact le_rfl) (by exact False.elim)) fun _ => went_none
  · next e =>
    refine .pure ?_
    split_ifs
    exacts [went_calm e (by exact ⟨rfl, rfl, rfl, rfl, rfl⟩) id (by exact id) (by exact le_rfl) (by exact False.elim), went_none]
  · exact went_none
theorem yields_inRun {P : Option Msg × State G → Prop} {f} (h0 : P (none, s))
    (h : ∀ u ∈ s.runs[r]?, Yields (fun o => ∀ z ∈ o, P (some z.1, z.2)) (f u)) : Yields P (s.inRun r f) := by
  refine .map ?_
  cases e : s.runs[r]? with
  | none => exact h0
  | some u => exact (h u e).mono fun | none, _ => h0 | some z, p => p z rfl
theorem Went.same {p o} (h : Went s r j p o) (hp : ¬ p) : ∀ z ∈ o, Same s z.2 := fun z hz =>
  let ⟨_, a, n, c⟩ := h z hz; let c := (if_neg fun c => hp c.1).mp c; a.same c.2 n c.1
theorem same_unpad {u c b} : ∀ z ∈ s.unpad u c b, Same s z.2 := by
  unfold State.unpad
  split <;> (try split_ifs) <;> rintro _ ⟨⟩ <;> exact same_of rfl rfl rfl rfl rfl
theorem same_turn {u c b x} : Yields (fun o => ∀ z ∈ o, Same s z.2) (s.turn u c b x) := by
  unfold State.turn
  dsimp only
  split
  · refine .any fun _ => .pure ?_
    split_ifs <;> rintro _ ⟨⟩ <;> exact same_of rfl rfl rfl rfl rfl
  all_goals refine .pure ?_; rintro _ ⟨⟩
  all_goals exact same_of rfl rfl rfl rfl rfl
def Quiet : Call G → Prop | .net _ _ y => ¬ Before y ∧ ∀ l, y ≠ .coms l | _ => True
theorem up_calm (x : Call G) (hx : Quiet x) (s : State G) : Yields (fun o => Same s o.2) (Box.answer x s) := by
  have wave {c f} (h : ∀ u b, Yields (fun o => ∀ z ∈ o, Same s z.2) (f u b)) : Yields (fun o => Same s o.2) (s.inRequest c f) := by
    unfold State.inRequest
    cases s.requests[c]?
    exacts [same_refl s, yields_inRun (same_refl s) fun u _ => h u _]
  cases x with
  | ora z => exact .map (.all fun _ => same_refl s)
  | look => exact same_refl s
  | toss ρ v => exact .ite (fun _ => .map (.all fun _ => same_of rfl rfl rfl rfl rfl)) fun _ => same_refl s
  | net r j y =>
    exact yields_inRun (same_refl s) fun u _ => (went_step u y hx.2).mono fun o h => h.same hx.1
  | relay r j L => exact yields_inRun (same_refl s) fun u _ => (went_follow u L).mono fun o h => h.same id
  | turn c y => exact wave fun _ _ => same_turn
  | unpad c => exact wave fun _ _ => same_unpad
  | keygen N =>
    rw [Box.answer]; split
    · next e => exact .any fun _ => .any fun _ => same_made (lt_of_make e)
    · exact same_refl s
  | batch P key nb y =>
    rw [Box.answer]; split
    · next e => exact .any fun _ => .any fun _ => .any fun _ => .any fun _ => same_batch (lt_of_batch e)
    · exact same_refl s
  | reshare P key N =>
    rw [Box.answer]; split
    · next e => exact .any fun _ => .any fun _ => .any fun _ => same_hand (lt_of_hand e)
    · exact same_refl s
def Second (s : State G) (r : ℕ) (j : Party G) (m : Option Msg) (s' : State G) : Prop :=
  if m = some .quiet then ¬ Pend s r j ∧ Pend s' r j ∧ left s' j < left s j ∧ Keeps (· = (r, j)) s s' else Same s s'
theorem up_second {y : Item G} (hy : Before y) (s : State G) :
    Yields (fun o : Option Msg × State G => Second s r j o.1 o.2) (Box.answer (.net r j y) s) := by
  refine yields_inRun ((if_neg nofun).mpr (same_refl s)) fun u hu => (went_step u y (by rintro _ rfl; exact hy)).mono fun o h z hz => ?_
  obtain ⟨a, b, n, c⟩ := h z hz
  have hr := (List.getElem?_eq_some_iff.1 hu).1
  by_cases e : z.1 = .quiet
  · rw [if_pos ⟨hy, e⟩] at c
    exact (if_pos (congrArg some e)).mpr ⟨fun p => n p.2, ⟨b.runs ▸ hr, b.self ▸ c.1⟩, b.lt c.2 hr, b.keeps c.2.le⟩
  · rw [if_neg fun c => e c.2] at c
    exact (if_neg fun c => e (Option.some.inj c)).mpr (b.same c.2 n c.1)
theorem put_self (s : State G) (r j) : s.put r j (s.place r j) = s := by simp [State.put]
theorem up_third (l : Listing G) (s : State G) : (Box.answer (.net r j (.coms l)) s = pure (none, s) ∧ ∀ u ∈ s.runs[r]?,
      Waits (s.place r j).stage → ¬ s.Tagged u.parties r (s.place r j).seen) ∨
    ∃ u ∈ s.runs[r]?, ∃ L y σ k, s.place r j = ⟨L, .coms y σ k⟩ ∧ s.Tagged u.parties r L ∧ ∀ σ',
      Box.answer (.net r j (.coms l)) (s.put r j ⟨L, .coms y σ' k⟩) =
        pure (some (.opening σ'), s.echo r j ⟨.coms l :: L, .opens y l k⟩ σ') := by
  cases hu : s.runs[r]? with
  | none => exact .inl ⟨by simp only [Box.answer, State.inRun, hu]; rfl, nofun⟩
  | some u =>
    rcases ha : s.place r j with ⟨L, st⟩
    by_cases c : Waits st ∧ s.Tagged u.parties r L
    · obtain ⟨w, t⟩ := c
      rcases st with _ | _ | _ | _ | _ | ⟨y, σ, k⟩ | _ | _ | _ | _ | _ | _ <;> try exact w.elim
      refine .inr ⟨u, rfl, L, y, σ, k, rfl, t, fun σ' => ?_⟩
      have e : (s.put r j ⟨L, .coms y σ' k⟩).place r j = ⟨L, .coms y σ' k⟩ := by simp [State.put]
      simp only [Box.answer, State.inRun, show (s.put r j ⟨L, .coms y σ' k⟩).runs = s.runs from rfl, hu, Option.elim_some,
        State.step, e]
      rw [if_pos (by exact t)]
      simp [State.tried, State.echo, State.put]
    · refine .inl ⟨?_, fun _ e w t => by cases e; exact c ⟨w, t⟩⟩
      simp only [Box.answer, State.inRun, hu, Option.elim_some, State.step, ha]
      cases st <;> try rfl
      dsimp only
      rw [if_neg fun t => c ⟨trivial, t⟩]; rfl
theorem echo_third {L y σ k l σ'} (e : s.place r j = ⟨L, .coms y σ k⟩) :
    ¬ Pend (s.echo r j ⟨.coms l :: L, .opens y l k⟩ σ') r j ∧ Keeps (· = (r, j)) s (s.echo r j ⟨.coms l :: L, .opens y l k⟩ σ') :=
  have b : Shape s (s.echo r j ⟨.coms l :: L, .opens y l k⟩ σ') r j _ := ⟨rfl, rfl, rfl, rfl, rfl⟩
  ⟨fun p => by have := p.2; rw [b.self] at this; exact this, b.keeps (by rw [e]; exact le_rfl)⟩

def Only (ok : Q → Prop) : Prog Q R γ → Prop
  | .ret _ => True | .draw _ k => ∀ b, Only ok (k b) | .ask x k => ok x ∧ ∀ b, Only ok (k b)
theorem Only.bind {δ : Type} {ok : Q → Prop} {p : Prog Q R γ} {f : γ → Prog Q R δ} (h : Only ok p) (hf : ∀ a, Only ok (f a)) :
    Only ok (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun b => ih b (h.2 b)⟩
theorem Only.serve {ok : Q → Prop} {Rel : σ → σ → Prop} (refl : ∀ s, Rel s s) (trans : ∀ a b c, Rel a b → Rel b c → Rel a c)
    {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, ok x → Yields (fun o => Rel s o.2) (h x s)) {p : Prog Q R γ}
    (hp : Only ok p) (s : σ) : Yields (fun o => Rel s o.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact refl s
  | draw q k ih => exact fun b => ih b (hp b) s
  | ask x k ih => exact (hh x s hp.1).bind fun o e => (ih o.1 (hp.2 _) o.2).mono fun _ e' => trans _ _ _ e e'
theorem only_translate {x : Ask G} (hx : Calm x) : Only Quiet (Join.translate x) := by
  rcases x with ⟨x, _⟩ | _ | ⟨rid, a, u, out⟩
  · exact ⟨by cases x <;> exact hx, fun _ => trivial⟩
  · exact ⟨trivial, fun _ => trivial⟩
  · simp only [Join.translate]
    split <;> (try split_ifs) <;> first | trivial | exact ⟨trivial, fun _ => trivial⟩
end MoulinUnaided.Whole.CheckLayer
