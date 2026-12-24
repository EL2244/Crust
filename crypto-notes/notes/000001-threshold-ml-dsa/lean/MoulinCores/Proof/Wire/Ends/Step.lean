import MoulinCores.Proof.Wire.Ends.Invariant

/-! # One step of the book keeps the facts on the desk -/
noncomputable section
namespace MoulinCores.Wire.First.Ends
open Common Common.KeyOnly Finset Function Classical Outer Reader
variable {p : Profile} {R : Rings p} {C : Finset p.Party} {N : Counts} {key : Key} {W W' : Desk R} {V V' : Vault p}
  {y y' : Name → p.Party → Vec 5 Fq} {j : p.Party} {l : Label R}

/-- What a message that a step sends says of the desk before it. -/
def Before (W : Desk R) (j : p.Party) : Label R → Prop
  | .stage a s v => s = p.last → W.book.held j (.kit v.kit) = some .free ∧ ∀ r, W.book.At a.1 r → v.kit.1 = W.pool (r.nonce a.2).1
  | .open a v => W.book.phase j a = some (.releasing, v) ∧ (a, j) ∈ W.checked
  | _ => True
variable (C N) in
/-- A step from one desk to another, with the attempt that it rounds, the message that it sends and the test that it brings. -/
structure Moved (W : Desk R) (V : Vault p) (y : Name → p.Party → Vec 5 Fq) (W' : Desk R) (V' : Vault p) (y' : Name → p.Party → Vec 5 Fq)
    (round : Option Name) (sends : Option (p.Party × Label R)) (test : Option (Name × p.Party × View)) : Prop where
  held : Held C N W' V' y'
  stays : Stays W V y W' V' y'
  change : Change W.book W'.book round (sends.map fun m => (m.1, down m.2))
  same : W'.checked = W.checked ∧ W'.answered = W.answered ∧ W'.deposited = W.deposited
  before : ∀ j l, sends = some (j, l) → Booked l ∧ Before W j l
  test : ∀ a j v, test = some (a, j, v) → round = none ∧ sends = none ∧
    (W'.book.phase j a = none ∨ W'.book.phase j a = some (.releasing, v)) ∧ ∃ v₀, W.book.phase j a = some (.after p.last, v₀) ∧ v.chal = v₀.chal ∧ v.kit = v₀.kit

theorem note_before {x : Call p} (hx : W.Admits N x) (named pool) {B r} (h : Says W.book B x r)
    (e : (W.note named pool B x r).2 = some (j, l)) : Before W j l := by
  cases x with
  | act n x =>
    cases r with
    | none => cases x <;> exact nomatch e
    | some r =>
      cases x with
      | top => cases e; trivial
      | «open» i j' κ =>
        simp only [Desk.note] at e
        split at e
        · next s v ph =>
          cases e
          rintro rfl
          obtain ⟨v₀, r, a, b, c, d⟩ := h v ph
          exact ⟨d ▸ c.1, fun r' hr => d ▸ hx v₀ r' a hr⟩
        · exact nomatch e
      | release i j' =>
        obtain ⟨v, a, b⟩ := h
        simp only [Desk.note, b, Option.map_some] at e
        cases e
        exact ⟨a, hx.1⟩
      | _ => exact nomatch e
  | _ => exact nomatch e
/-- A signer that has opened the last stage and waits for a reply waits for the last one. -/
theorem after_last {B : Book p} (S : B.Sound C) {a s v w} (ph : B.phase j a = some (.after s, v)) (o : B.opens a p.last j = some w) :
    s = p.last ∧ w = v := by
  obtain ⟨-, -, -, x, -, z⟩ := S.phase j a _ _ ph
  obtain rfl : s = p.last := le_antisymm (S.opens a s j v x).1 (not_lt.1 fun h => nomatch (z _ h).symm.trans o)
  exact ⟨rfl, Option.some.inj (o.symm.trans x)⟩
theorem testing_some {B B' : Book p} (S : B.Sound C) {x : Call p} {r a v} (h : Says B B' x r) (e : testing B' x r = some (a, j, v)) (W : Desk R)
    (named pool) : rounds x r = none ∧ (W.note named pool B' x r).2 = none ∧ (B'.phase j a = none ∨ B'.phase j a = some (.releasing, v)) ∧
      ∃ v₀, B.phase j a = some (.after p.last, v₀) ∧ v.chal = v₀.chal ∧ v.kit = v₀.kit := by
  cases x with
  | act n x =>
    cases r with
    | none => cases x <;> exact nomatch e
    | some r =>
      cases x with
      | tell i j' ψ D =>
        obtain ⟨w, o, e⟩ := Option.map_eq_some_iff.1 e
        obtain ⟨s, v₀, ph, same, now⟩ := h
        cases e
        obtain ⟨rfl, rfl⟩ := after_last S ph (same ▸ o)
        exact ⟨rfl, rfl, now rfl, _, ph, rfl, rfl⟩
      | _ => exact nomatch e
  | _ => exact nomatch e

theorem Held.step (ok : p.Ok) (hC : #C ≤ p.f) (k : Held C N W V y) (x : Call p) (hx : W.Admits N x) (named pool) :
    Goes key (fun o V' => let W' := W.note named pool o.2 x o.1
      W'.1.book = o.2 ∧ Moved C N W V y W'.1 V' (noiseAfter V V' y x) (rounds x o.1) W'.2 (testing o.2 x o.1)) (Book.step C N x W.book) V := by
  refine Goes.mono ?_ (((k.kept.step (key := key) ok hC x (admits_base hx) (fun i => (named i).holds) fun _ _ => (0, default, 0)).and
    (goes_of_ends (facts x) V)).and (goes_of_ends (joins x) V))
  rintro ⟨r, B⟩ V' ⟨⟨h, gr, sa⟩, jo⟩
  obtain ⟨e, n₁, n₂, same⟩ := note_stays W named pool B x r
  unfold Stepped at h
  rw [base_note W named pool sa] at h
  obtain ⟨-, k', st, ch⟩ := h
  have bf (j l) (h : (W.note named pool B x r).2 = some (j, l)) := note_before hx named pool sa h
  generalize hW : W.note named pool B x r = W' at *
  have st' : Stays W V y W'.1 V' (noiseAfter V V' y x) := ⟨st, n₁, n₂, e ▸ gr⟩
  have ch' : Change W.book W'.1.book (rounds x r) (W'.2.map fun m => (m.1, down m.2)) := e ▸ ch
  have hs := k.sound
  have old {a j v} (h : W'.1.book.opens a p.last j = some v) : W.book.opens a p.last j = some v ∨ W'.2 = some (j, .stage a p.last v) := by
    refine ((ch'.sent j (.stage a p.last v)).1 h).imp id fun z => ?_
    obtain ⟨⟨j', l⟩, z₁, u⟩ := Option.map_eq_some_iff.1 z
    obtain ⟨u₁, u₂⟩ := Prod.mk.inj u
    rw [z₁, ← u₁, down_inj (l := l) (l' := .stage a p.last v) (note_booked W named pool B x r _ _ (hW ▸ z₁)) trivial u₂]
  have fin {a j v} (h : W.book.opens a p.last j = some v) : W.book.held j (.kit v.kit) ≠ some .free := by
    obtain ⟨-, -, -, -, r', -, -, f⟩ := hs.opens _ _ j v h
    rcases (f rfl).1.2 with z | z | z <;> simp [z]
  refine ⟨e, ⟨k', fun a a' j w w' h h' c => ?_, fun a j v r' ho hr => ?_, fun j n r' ho hr c => ?_⟩, st', ch', same,
    fun j l h => ⟨note_booked W named pool B x r _ _ (hW ▸ h), bf j l h⟩, fun a j v h => ?_⟩
  · rcases old h with z | z <;> rcases old h' with z' | z'
    · exact k.once a a' j w w' z z' c
    · exact (fin z (c ▸ (bf _ _ z' rfl).1)).elim
    · exact (fin z' (c ▸ (bf _ _ z rfl).1)).elim
    · rw [z] at z'; cases z'; rfl
  · obtain ⟨-, -, -, -, r₀, tr, -⟩ := k'.sound.opens a _ j v ho
    obtain rfl := Book.At.unique (B := W'.1.book) hr tr.1
    have pa : W'.1.book.status j a.1 = .passed := k'.sound.opens_passed (a := a) (s := p.last) (j := j) (by rw [show (base W'.1).book.opens a _ j = _ from ho]; simp)
    have pa' : W.book.status j a.1 ≠ .idle := by
      rcases jo j a.1 (by rw [← e, pa]; simp) with z | ⟨rfl, -⟩
      · exact z
      · rcases old ho with z | z
        · rw [hs.opens_passed (a := a) (s := p.last) (j := j) (by simp [z])]; simp
        · rw [← hW] at z; cases r <;> exact nomatch z
    obtain ⟨r₁, hr₁, -⟩ := hs.joined j _ pa'
    obtain rfl := Book.At.unique (B := W'.1.book) hr (st.requests _ _ hr₁)
    obtain ⟨-, -, rn, c₃, -⟩ := hs.carried hr₁ pa' (Request.carries_nonce tr.2.1 tr.2.2)
    rw [n₂ (r'.nonce a.2).1 (at_lt c₃)]
    rcases old ho with z | z
    · exact k.pooled a j v r' z hr₁
    · exact (bf _ _ z rfl).2 r' hr₁
  · rcases jo j n (e ▸ ho) with z | ⟨rfl, rq₀⟩
    · obtain ⟨r₁, hr₁, -⟩ := hs.joined j _ z
      obtain rfl := Book.At.unique (B := W'.1.book) hr (st.requests _ _ hr₁)
      rw [n₂ n (at_lt hr₁)]; exact st'.under (k.crews j n r' z hr₁ c)
    · have rq : W'.1.book.requests = W.book.requests ∧ W'.1.pool = W.pool := ⟨e ▸ rq₀, by rw [← hW]; cases r <;> rfl⟩
      have hr₁ : W.book.At n r' := by unfold Book.At at *; rwa [← rq.1]
      obtain ⟨z, -⟩ := hx r'.crew (by simp [Desk.program, show W.book.requests[n]? = _ from hr₁, c])
      obtain ⟨r₂, a, b⟩ := Option.map_eq_some_iff.1 z
      rw [rq.2, ← (Prod.mk.inj b).2]
      exact st'.under (Book.At.under a)
  · have := testing_some hs sa h W named pool
    rwa [hW, ← e] at this

end MoulinCores.Wire.First.Ends
