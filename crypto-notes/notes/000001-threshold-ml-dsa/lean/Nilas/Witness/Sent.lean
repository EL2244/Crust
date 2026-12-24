import Nilas.Statement.Sent
import Nilas.Proof.SentNotes
import Nilas.Witness.Vouches
import Nilas.Witness.Host
/-! # Witnesses for the wins at Answer, at an end with a finished run

`played` runs two parties through the game's host. Each other witness is a fact on the tests at a given end of the game, with an identity scheme that binds nothing and the key vector 0, under which
anyone signs. That end holds one finished run with one Reveal on the message. It is made up for the tests, and no play of the game
reaches it. `Nilas.Witness.Refused` shows through the host that a refused Answer changes nothing in the clause `Few`. -/
noncomputable section
namespace Nilas.Sent.Witness
open Common ShortLived ShortLived.Witness Nilas.Witness Classical Function

theorem fixed_mapM {Q α β : Type} {R : Q → Type} (g : (x : Q) → R x) {f : α → Prog Q R β} (F : α → β) :
    ∀ {l : List α}, (∀ x ∈ l, fixed g (f x) = .pure (F x)) → fixed g (l.mapM f) = .pure (l.map F)
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.mapM_cons, fixed_bind, h x (by simp), fixed_mapM g F fun y hy => h y (List.mem_cons_of_mem x hy),
      PMF.pure_bind, fixed_pure, List.map_cons]

variable (P : Params) (O : (x : Point Unit P.b) → x.Ans) (a : Rho × Mat)
def out0 : Output lax := claim P.T a (zeroAt (fun x => O (.h x)) a (formatted [] []))
def v0 : Vouch := ⟨O (.list ⟨P.T, P.T, 0, List.replicate P.T ()⟩), List.range' 1 P.T, PK.of a 0, ⟨0, 0, []⟩⟩
def mu0 : Bytes := muAt (fun x => O (.h x)) (PK.of a 0) (formatted [] [])

theorem tests0 (h2 : 2 ≤ P.T) (h128 : P.T ≤ 128) : fixed O (tests P lax a (out0 P O a)) = .pure True := by
  have e : ∀ x, fixed O (hashH x : Code Unit P.b Out) = .pure (O (.h x)) := fun _ => rfl
  have pk : ∀ σ, (claim P.T a σ).c.pk a = PK.of a 0 := fun _ => by simp [claim, Certificate.pk, PK.of]
  simp only [tests, out0, pk, fixed_bind]
  rw [fixed_all O (fun x hx => by rw [List.mem_singleton.1 hx]; exact accepts_zero e a _), PMF.pure_bind, fixed_pure]
  congr 1
  refine eq_true ⟨⟨⟨h2, le_rfl, h128, by simp [claim], by simp [claim]⟩, rfl, by simp [claim], List.pairwise_lt_range' .., fun j hj => ?_,
    by simp [claim]⟩, by simp [claim], by simp [claim], by simp⟩
  have := List.mem_range'_1.1 hj; exact ⟨this.1, by simp only [claim]; omega⟩

theorem key0 (j : ℕ) (h1 : 1 ≤ j) (h : j ≤ P.T) : (out0 P O a).L.key j = some () := by
  simp only [out0, claim, Committee.key]; rw [if_neg (by omega), List.getElem?_replicate, if_pos (by omega)]

theorem found0 (h2 : 2 ≤ P.T) (f : ℕ × Prop → Bool) (hf : f (1, True) = true) :
    ∃ x ∈ ((((out0 P O a).c.S.zip (out0 P O a).c.vouches).take P.T).map fun x => (x.1, True)).find? f, x.2 := by
  obtain ⟨t, ht⟩ : ∃ t, P.T = t + 1 := ⟨P.T - 1, by omega⟩
  refine ⟨(1, True), ?_, trivial⟩
  have : (((out0 P O a).c.S.zip (out0 P O a).c.vouches).take P.T) = (1, ()) :: (((List.range' 2 t).zip (List.replicate t ())).take t) := by
    simp only [out0, claim]; rw [ht]; simp [List.range'_succ, List.replicate_succ]
  rw [this]
  simp [List.find?_cons, hf]

theorem late_eval (h2 : 2 ≤ P.T) (h128 : P.T ≤ 128) (g : Leak.Seen P lax) (hk : g.1.keys = [((), ())]) (hc : g.1.corrupt = []) :
    fixed O (Late.wins P lax a (out0 P O a) g) = .pure (Late.Unanswered a g 0 (v0 P O a) (mu0 P O a)) := by
  have e : ∀ x, fixed O (hashH x : Code Unit P.b Out) = .pure (O (.h x)) := fun _ => rfl
  have pk : (out0 P O a).c.pk a = PK.of a 0 := by simp [out0, claim, Certificate.pk, PK.of]
  simp only [Late.wins, fixed_bind, tests0 P O a h2 h128, PMF.pure_bind, G, fixed_call, pk, fixed_digest e]
  rw [fixed_mapM O (fun x : ℕ × Unit => (x.1, True)) (fun x hx => by
    have := List.mem_range'_1.1 (List.of_mem_zip (List.mem_of_mem_take hx)).1
    rw [key0 P O a x.1 this.1 (by omega)]
    simp only [hk, List.map_cons, List.map_nil, List.mem_singleton, if_true]
    rfl)]
  rw [PMF.pure_bind, fixed_pure]
  congr 1
  refine propext ⟨fun ⟨_, _, _, p, k, hp, _, _, h⟩ => ?_, fun h => ⟨trivial, by simp [out0, claim], by simp [out0, claim], 0, ((), ()),
    by simp [hk], by simp [hc], found0 P O a h2 _ (by simp only [decide_eq_true_eq]; exact key0 P O a 1 le_rfl (by omega)), h⟩⟩
  have : p = 0 := by
    rw [hk] at hp; cases p with
    | zero => rfl
    | succ n => simp at hp
  subst this; exact h
theorem count_eval (h2 : 2 ≤ P.T) (h128 : P.T ≤ 128) (g : Leak.Seen P lax) (hk : g.1.keys = [((), ())]) (hc : g.1.corrupt = []) :
    fixed O (Count.wins P lax a (out0 P O a) g) = .pure (Count.Few a g 0 (v0 P O a) (mu0 P O a) 1) := by
  have e : ∀ x, fixed O (hashH x : Code Unit P.b Out) = .pure (O (.h x)) := fun _ => rfl
  have pk : (out0 P O a).c.pk a = PK.of a 0 := by simp [out0, claim, Certificate.pk, PK.of]
  simp only [Count.wins, fixed_bind, tests0 P O a h2 h128, PMF.pure_bind, G, fixed_call, pk, fixed_digest e]
  rw [fixed_mapM O (fun x : ℕ × Unit => (x.1, True)) (fun x hx => by
    have := List.mem_range'_1.1 (List.of_mem_zip (List.mem_of_mem_take hx)).1
    rw [key0 P O a x.1 this.1 (by omega)]
    simp only [hk, List.map_cons, List.map_nil, List.mem_singleton, if_true]
    rfl)]
  rw [PMF.pure_bind, fixed_pure]
  congr 1
  refine propext ⟨fun ⟨_, _, _, p, k, hp, _, _, h⟩ => ?_, fun h => ⟨trivial, by simp [out0, claim], by simp [out0, claim], 0, ((), ()),
    by simp [hk], by simp [hc], found0 P O a h2 _ (by simp only [decide_eq_true_eq]; exact key0 P O a 1 le_rfl (by omega)), h⟩⟩
  have : p = 0 := by
    rw [hk] at hp; cases p with
    | zero => rfl
    | succ n => simp at hp
  subst this; exact h
theorem sent_eval (h2 : 2 ≤ P.T) (h128 : P.T ≤ 128) (g : Noted P lax) (hk : g.1.1.keys = [((), ())]) (hc : g.1.1.corrupt = []) :
    fixed O (wins P lax a (out0 P O a) g) = .pure (Few a g 0 (v0 P O a) (formatted [] []) 1) := by
  have pk : (out0 P O a).c.pk a = PK.of a 0 := by simp [out0, claim, Certificate.pk, PK.of]
  simp only [wins, fixed_bind, tests0 P O a h2 h128, PMF.pure_bind, G, fixed_call, pk]
  rw [fixed_mapM O (fun x : ℕ × Unit => (x.1, True)) (fun x hx => by
    have := List.mem_range'_1.1 (List.of_mem_zip (List.mem_of_mem_take hx)).1
    rw [key0 P O a x.1 this.1 (by omega)]
    simp only [hk, List.map_cons, List.map_nil, List.mem_singleton, if_true]
    rfl)]
  rw [PMF.pure_bind, fixed_pure]
  congr 1
  refine propext ⟨fun ⟨_, _, _, p, k, hp, _, _, h⟩ => ?_, fun h => ⟨trivial, by simp [out0, claim], by simp [out0, claim], 0, ((), ()),
    by simp [hk], by simp [hc], found0 P O a h2 _ (by simp only [decide_eq_true_eq]; exact key0 P O a 1 le_rfl (by omega)), h⟩⟩
  have : p = 0 := by
    rw [hk] at hp; cases p with
    | zero => rfl
    | succ n => simp at hp
  subst this; exact h
theorem base_eval (h2 : 2 ≤ P.T) (h128 : P.T ≤ 128) (g : State P lax) (hk : g.keys = [((), ())]) (hc : g.corrupt = []) :
    fixed O (Nilas.wins P lax a (out0 P O a) g) = .pure (g.approvals 0 (v0 P O a) (formatted [] []) < 1) := by
  have pk : (out0 P O a).c.pk a = PK.of a 0 := by simp [out0, claim, Certificate.pk, PK.of]
  simp only [Nilas.wins, fixed_bind, tests0 P O a h2 h128, PMF.pure_bind, G, fixed_call, pk]
  rw [fixed_mapM O (fun x : ℕ × Unit => (x.1, True)) (fun x hx => by
    have := List.mem_range'_1.1 (List.of_mem_zip (List.mem_of_mem_take hx)).1
    rw [key0 P O a x.1 this.1 (by omega)]
    simp only [hk, List.map_cons, List.map_nil, List.mem_singleton, if_true]
    rfl)]
  rw [PMF.pure_bind, fixed_pure]
  congr 1
  refine propext ⟨fun ⟨_, _, p, k, hp, _, _, h⟩ => ?_, fun h => ⟨trivial, by simp [out0, claim], 0, ((), ()),
    by simp [hk], by simp [hc], found0 P O a h2 _ (by simp only [decide_eq_true_eq]; exact key0 P O a 1 le_rfl (by omega)), h⟩⟩
  have : p = 0 := by
    rw [hk] at hp; cases p with
    | zero => rfl
    | succ n => simp at hp
  subst this; exact h

/-- A run of party 0 that finished on the zero key, passed one Reveal, gave no response, with the given spent nonces. -/
def run0 (spent : List (Nonce P.b)) : Run Unit P.b :=
  ⟨0, ⟨P.T, P.T, 0, List.replicate P.T ()⟩, O (.list ⟨P.T, P.T, 0, List.replicate P.T ()⟩), 1, 0, 0, 0,
    some ⟨List.range' 1 P.T, [], 0, 0, ⟨0, 0, []⟩, 0, fun _ => 0⟩, some 0, fun _ => none, 1, 1, 0, fun _ => 0, spent⟩
def end0 (spent : List (Nonce P.b)) : State P lax :=
  ⟨[((), ())], [], fun ℓ => if ℓ = 0 then some (run0 P O spent) else none, 1, [(0, v0 P O a, formatted [] [])]⟩

/-- One Reveal on the message and no Answer: the test at Answer is won, and Nilas's own test is lost. -/
theorem revealedNotAnswered (h2 : 2 ≤ P.T) (h128 : P.T ≤ 128) :
    fixed O (Late.wins P lax a (out0 P O a) (end0 P O a [], [])) = .pure True ∧
    fixed O (Nilas.wins P lax a (out0 P O a) (end0 P O a [])) = .pure False := by
  rw [late_eval P O a h2 h128 _ rfl rfl, base_eval P O a h2 h128 _ rfl rfl]
  constructor <;> congr 1
  · exact eq_true fun _ => ⟨0, List.not_mem_nil, run0 P O [], rfl, rfl, rfl, fun ⟨_, he, _⟩ => nomatch he⟩
  · exact eq_false (by simp [end0, State.approvals])

/-- One Reveal and one refused Answer: the test on responses is won, and the test on tried Answers is lost. -/
theorem refusedLeavesOpen (h2 : 2 ≤ P.T) (h128 : P.T ≤ 128) (took : ℕ × ℕ → Bytes) :
    let e : Nonce P.b := ⟨0, 0, 0, some ⟨mu0 P O a, 0, [], 0, fun _ => 0⟩⟩
    fixed O (wins P lax a (out0 P O a) ((end0 P O a [e], []), ⟨took, []⟩)) = .pure True ∧
    fixed O (Count.wins P lax a (out0 P O a) (end0 P O a [e], [])) = .pure False := by
  intro e
  rw [sent_eval P O a h2 h128 _ rfl rfl, count_eval P O a h2 h128 _ rfl rfl]
  constructor <;> congr 1
  · exact eq_true fun _ => ⟨0, List.not_mem_nil, ⟨run0 P O [e], rfl, rfl, rfl⟩, one_pos⟩
  · refine eq_false fun h => ?_
    obtain ⟨ℓ, -, r, hr, -, -, lt⟩ := h ⟨0, run0 P O [e], rfl, rfl, rfl⟩
    simp only [end0] at hr
    split_ifs at hr
    cases hr
    simp [Count.tried, run0, e] at lt
/-- **Control:** one response on the message shuts the test on one signature, and a response on another message does not. -/
theorem responseShuts (h2 : 2 ≤ P.T) (h128 : P.T ≤ 128) (took : ℕ × ℕ → Bytes) (spent) (m : Bytes) :
    fixed O (wins P lax a (out0 P O a) ((end0 P O a spent, []), ⟨took, [(0, m)]⟩)) = .pure (m ≠ formatted [] []) := by
  rw [sent_eval P O a h2 h128 _ rfl rfl]
  congr 1
  refine propext ⟨fun h c => ?_, fun c _ => ⟨0, List.not_mem_nil, ⟨run0 P O spent, rfl, rfl, rfl⟩, by simp [c]⟩⟩
  obtain ⟨ℓ, -, ⟨r, hr, -⟩, lt⟩ := h ⟨0, run0 P O spent, rfl, rfl, rfl⟩
  simp only [end0] at hr
  split_ifs at hr with z
  simp [z, c] at lt

/-- The notes after a list of moves with their replies. -/
def notesOf (l : List (Σ x : Move P lax, x.Reply × State P lax)) : Notes :=
  l.foldl (fun N e => note (.inl e.1) e.2.1 N) ⟨fun _ => [], []⟩
/-- **Witness: a played run.** Under any fixed hash functions, the Offers, Opens, Finishes and Commits of two parties and one Reveal
pass through the game's host. Then run 0 has finished on a vouch and its party has one approval in Nilas's own count, while
the clause on responses holds for one signature. After both Reveals and run 0's Answer the notes hold that one response. -/
def Played : Prop := ∀ (P : Params) (O : Oracles Unit P.b) (a : Rho × Mat), P.T = 2 → 0 < P.cap → 2402 ≤ P.B →
  ∃ (l : List (Σ x : Move P lax, x.Reply × State P lax)) (g : State P lax) (p : ℕ) (v : Vouch),
    Runs P O a (startTwo P) l ∧ (∀ e ∈ l, Move.Passed e.1 e.2.1) ∧ (l.take 11).map (·.1.kind) = [1, 1, 2, 2, 4, 4, 3, 3, 5, 5, 6] ∧
    l[8]?.map (·.2.2) = some g ∧ Late.FinishedOn a g p v 0 ∧ 1 ≤ g.approvals p v (formatted [] []) ∧
    Few a ((g, []), notesOf P (l.take 9)) p v (formatted [] []) 1 ∧ (notesOf P (l.take 11)).sent = [(0, formatted [] [])]
theorem played : Played := fun P O a hT hc hB => by
  obtain ⟨l, S, ds, salt, sum, terms, ops, salt', ds', sum', ops', r, g, runs, pass, shape, -⟩ := hostRun P O a hT hc hB
  rcases l with _ | ⟨⟨x1, y1⟩, _ | ⟨⟨x2, y2⟩, _ | ⟨⟨x3, y3⟩, _ | ⟨⟨x4, y4⟩, _ | ⟨⟨x5, y5⟩, _ | ⟨⟨x6, y6⟩, _ | ⟨⟨x7, y7⟩,
    _ | ⟨⟨x8, y8⟩, _ | ⟨⟨x9, y9⟩, _ | ⟨⟨x10, y10⟩, _ | ⟨⟨x11, y11⟩, l⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, reduceCtorEq, and_false] at shape
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := shape
  have ok9 : y9.1.isOk = true := pass ⟨_, y9⟩ (by simp)
  have ok10 : y10.1.isOk = true := pass ⟨_, y10⟩ (by simp)
  have ok11 : y11.1.isOk = true := pass ⟨_, y11⟩ (by simp)
  rcases reveal_effect (P := P) (I := lax) (γ := O) (a := a) (K := keys2) y8.2 0 0 salt' ds' sum' [] [] y9
      (by exact runs.2.2.2.2.2.2.2.2.1) with
    ⟨no, -⟩ | ⟨-, q, q', v, -, e, lg, hv, hp, -⟩
  · exact nomatch no.symm.trans ok9
  have fin : Late.FinishedOn a y9.2 q.p v 0 := ⟨q', by rw [e]; exact update_self .., hp, hv⟩
  refine ⟨_, y9.2, q.p, v, runs, pass, rfl, rfl, fin, by simp [State.approvals, lg], fun _ => ⟨0, List.not_mem_nil, fin, ?_⟩, ?_⟩
  · simp [notesOf, note, ok9]
  · simp [notesOf, note, ok9, ok10, ok11]
end Nilas.Sent.Witness
