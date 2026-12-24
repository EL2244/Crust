import MoulinUnaided.Proof.Box.BaseRows
import MoulinUnaided.Proof.Box.KeyFactCurve
open Common Moulin Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games
variable {G : Setup} (O : Table)

structure View (G : Setup) where (r : ℕ) (u : Run G) (t : Told) (s : Pair) (held : Party G → Held)
def Then.Made (L : Seen G) : Then G → Prop
  | .rho dq .. | .tee _ _ dq _ => ∀ d dw a, L.getLast? = some (.sums d dw a) → dq = shifted a.1 0
  | _ => True
def Then.Took : Then G → Seen G → Prop
  | .tee _ _ _ yq, .opened _ yq' :: _ => yq = yq'
  | _, _ => True
def Stage.Old : Stage G → Prop
  | .made .. | .entered .. | .resharing .. | .sums .. | .coms .. | .opens .. => True
  | _ => False
namespace View
variable (V : View G)
def g : Weights := O (.tie V.u.sid V.t.ω)
def ghost : Ghost := ((modP V.s).1 - V.t.d.v.s.1, V.t.yq - weighed (V.g O) (modP V.s).1, V.t.ω)
def Valid : Auth Fp → Prop := Box.Valid V.u.row V.s V.t
def Holds (L : Seen G) : Prop := V.t.Holds V.Valid V.u L
def dq (a : Mv Fp) : Vec 5 ℤ := shifted a.1 V.t.d.v.s.1
def aim (a : Mv Fp) : Fin 21 → Fq := fun l => (((V.t.yq - a.2) l).valMinAbs - weigh (V.g O) (V.dq a) l : ℤ)
def Shares (dq : Vec 5 ℤ) : Prop := OnCurve V.u.home 0 fun j => (V.held j).2.1 + modq dq
def Safe (a : Mv Fp) : Prop := OnCurve V.u.home (V.aim O a) (fun j => listed (V.g O) (V.held j).2) → V.Shares (V.dq a)
def Curved : Prop := OnCurve V.u.home (-V.t.d) fun j => (V.held j).1
def record (d : Auth Fp) (a : Mv Fp) : StoredShare := match V.u with
  | .keygen of ρ _ => ⟨V.r, of, ρ, rhoOf V.t.ω, reduced V.t.Tz, 0, V.dq a⟩
  | .reshare _ key ρ _ => { key with run := V.r, home := ρ, d := d, dq := V.dq a }
  | .batch _ key => key
def list (L : Seen G) : Listed G := match V.u, L with
  | .keygen .., _ :: _ :: .opened _ yq :: _ | .reshare .., .opens _ yq :: _ => yq
  | _, _ => 0
variable (recs : List (Party G × StoredShare)) (fooled : Prop)
def First (L : Seen G) : Prop := ∀ d dw a, L.getLast? = some (.sums d dw a) →
  (∀ P key ρ x, V.u = .reshare P key ρ x → d.v = V.t.d.v) → fooled ∨ V.Safe O a
def Kept (j : Party G) (L : Seen G) (key : StoredShare) : Prop := ∃ d dw a, L.getLast? = some (.sums d dw a) ∧ key = V.record d a ∧
  (j, key) ∈ recs ∧ V.Valid key.d ∧ (fooled ∨ V.Safe O a) ∧ (j ∈ G.on V.u.home → V.list L j = listed (V.g O) (V.held j).2) ∧
  ∀ l, ∃ f : Polynomial Fq, f.degree < G.t V.u.home ∧ f.eval 0 = V.aim O a l ∧
    ∀ i ∈ G.on V.u.home, f.eval (node Fq (some i)) = V.list L i l
def Staged (j : Party G) (L : Seen G) : Stage G → Prop
  | .sums _ _ k => k.Made L
  | .coms _ _ k => k.Made L ∧ k.Took L
  | .opens _ _ k => k.Made L ∧ k.Took L.tail
  | .listed _ d dq => ∃ x y z dw a, L = [x, y, z, .sums d dw a] ∧ dq = V.dq a ∧ V.Valid d
  | .stored key => V.u.Keying ∧ L.length = 7 ∧ V.Kept O recs fooled j L key
  | _ => True
structure Fine (j : Party G) (b : PartyRun G) : Prop where
  first : V.u.Keying → lead V.u.parties = some j → V.First O fooled b.seen
  old : b.stage.Old → j ∈ V.u.parties
  staged : V.Staged O recs fooled j b.seen b.stage
structure Vouched (j : Party G) (L : Seen G) (x : Option F) : Prop where
  first : lead V.u.parties = some j → V.First O fooled L
  holds : x = none → ∀ l yq c L', L = .opens l yq :: .coms c :: L' → V.Holds L'
  kept : x = none → j ∈ G.on V.u.home → L.length = 7 → ∃ key, V.Kept O recs fooled j L key
structure Done (key : StoredShare) : Prop where
  one : ∃ j, (j, key) ∈ recs
  all : ∀ i ∈ G.on V.u.home \ G.C, (i, key) ∈ recs
  shares : fooled ∨ V.Shares key.dq

variable {O V recs fooled} {recs' : List (Party G × StoredShare)} {fooled' : Prop} {j : Party G} {L : Seen G} {key : StoredShare}
theorem First.mono (h : V.First O fooled L) (f : fooled → fooled') : V.First O fooled' L :=
  fun d dw a e e' => (h d dw a e e').imp_left f
theorem First.cons (h : V.First O fooled L) {x : Item G} (n : ∀ d dw a, x ≠ .sums d dw a) : V.First O fooled (x :: L) := by
  intro d dw a e
  cases L with
  | nil => exact absurd (Option.some.inj e) (n d dw a)
  | cons => exact h d dw a e
variable (c : recs ⊆ recs') (f : fooled → fooled')
include c f
theorem Kept.mono (h : V.Kept O recs fooled j L key) : V.Kept O recs' fooled' j L key :=
  let ⟨d, dw, a, h1, h2, h3, h4, h5, h6⟩ := h; ⟨d, dw, a, h1, h2, c h3, h4, h5.imp_left f, h6⟩
theorem Fine.mono {b : PartyRun G} (h : V.Fine O recs fooled j b) : V.Fine O recs' fooled' j b := by
  refine ⟨fun k l => (h.first k l).mono f, h.old, ?_⟩
  have := h.staged
  cases hs : b.stage <;> rw [hs] at this <;> first | exact this | exact ⟨this.1, this.2.1, this.2.2.mono c f⟩
theorem Vouched.mono {x} (h : V.Vouched O recs fooled j L x) : V.Vouched O recs' fooled' j L x :=
  ⟨fun l => (h.first l).mono f, h.holds, fun a b e => (h.kept a b e).imp fun _ k => k.mono c f⟩
theorem Done.mono (h : V.Done recs fooled key) : V.Done recs' fooled' key :=
  ⟨h.one.imp fun _ a => c a, fun i hi => c (h.all i hi), h.shares.imp_left f⟩
end View
theorem Then.Made.cons {k : Then G} {L : Seen G} (h : k.Made L) {x : Item G} (n : ∀ d dw a, x ≠ .sums d dw a) :
    k.Made (x :: L) := by
  cases L with
  | nil => cases k <;> first | trivial | exact fun d dw a e => absurd (Option.some.inj e) (n d dw a)
  | cons => cases k <;> exact h

structure Book (G : Setup) where (s : State G) (told : ℕ → Told) (key : ℕ → Pair)
def Duo.book (D : Duo G) : Book G := ⟨D.1.s, D.1.told, fun of => (D.holder of).s⟩
def Book.view (B : Book G) (r : ℕ) (u : Run G) : View G := ⟨r, u, B.told r, B.key u.of, B.s.held r⟩
structure Book.Mine (B : Book G) (l : Log) : Prop where
  gens : ∀ of < B.s.made, ∃ ρ x, .keygen of ρ x ∈ B.s.runs
  ghost : ∀ r, ∀ u ∈ B.s.runs[r]?, u.Keying → l.ghost r = some ((B.view r u).ghost O)
  fair : ∀ r ∈ B.s.fair, ∃ u ∈ B.s.runs[r]?, B.s.Hides ∨ (B.view r u).Curved
  member : ∀ r, ∀ u ∈ B.s.runs[r]?, ∀ j, (B.view r u).Fine O B.s.stored l.fooled j (B.s.place r j)
  tags : ∀ x ∈ B.s.tags, ∃ u ∈ B.s.runs[x.2.1]?, u.Keying → (B.view x.2.1 u).Vouched O B.s.stored l.fooled x.1 x.2.2.1 x.2.2.2
  reports : ∀ x ∈ B.s.reports, ∃ u ∈ B.s.runs[x.2.run]?, (B.view x.2.run u).Done B.s.stored l.fooled x.2
  written : ∀ x ∈ B.s.stored, ∃ u ∈ B.s.runs[x.2.run]?, (B.view x.2.run u).Valid x.2.d

variable {O} {B B' : Book G} {l l' : Log}
theorem Book.Mine.next (M : B.Mine O l)
    (runs : ∀ r, ∀ u ∈ B.s.runs[r]?, B'.s.runs[r]? = some u ∧ B'.view r u = B.view r u ∧ l'.ghost r = l.ghost r)
    (coins : B.s.tosses ⊆ B'.s.tosses) (recs : B.s.stored ⊆ B'.s.stored) (fooled : l.fooled → l'.fooled)
    (gens : ∀ of < B'.s.made, of < B.s.made ∨ ∃ ρ x, .keygen of ρ x ∈ B'.s.runs)
    (ghost : ∀ r, ∀ u ∈ B'.s.runs[r]?, B.s.runs[r]? = some u ∨ (u.Keying → l'.ghost r = some ((B'.view r u).ghost O)))
    (fair : ∀ r ∈ B'.s.fair, r ∈ B.s.fair ∨ ∃ u ∈ B'.s.runs[r]?, B'.s.Hides ∨ (B'.view r u).Curved)
    (member : ∀ r, ∀ u ∈ B'.s.runs[r]?, ∀ j, B.s.runs[r]? = some u ∧ B'.s.place r j = B.s.place r j ∨
      (B'.view r u).Fine O B'.s.stored l'.fooled j (B'.s.place r j))
    (tags : ∀ x ∈ B'.s.tags, x ∈ B.s.tags ∨
      ∃ u ∈ B'.s.runs[x.2.1]?, u.Keying → (B'.view x.2.1 u).Vouched O B'.s.stored l'.fooled x.1 x.2.2.1 x.2.2.2)
    (reports : ∀ x ∈ B'.s.reports, x ∈ B.s.reports ∨
      ∃ u ∈ B'.s.runs[x.2.run]?, (B'.view x.2.run u).Done B'.s.stored l'.fooled x.2)
    (written : ∀ x ∈ B'.s.stored, x ∈ B.s.stored ∨ ∃ u ∈ B'.s.runs[x.2.run]?, (B'.view x.2.run u).Valid x.2.d) : B'.Mine O l' where
  gens of h := (gens of h).elim (fun h => let ⟨ρ, x, e⟩ := M.gens of h; let ⟨r, e⟩ := List.getElem?_of_mem e
    ⟨ρ, x, List.mem_of_getElem? (runs r _ e).1⟩) id
  ghost r u e := (ghost r u e).elim (fun e k => by rw [(runs r u e).2.1, (runs r u e).2.2]; exact M.ghost r u e k) id
  fair r h := (fair r h).elim (fun h => let ⟨u, e, y⟩ := M.fair r h
    ⟨u, (runs r u e).1, y.imp (·.mono coins) fun y => (runs r u e).2.1 ▸ y⟩) id
  member r u e j := (member r u e j).elim (fun ⟨e, w⟩ => by
    rw [(runs r u e).2.1, w]; exact (M.member r u e j).mono recs fooled) id
  tags x h := (tags x h).elim (fun h => let ⟨u, e, y⟩ := M.tags x h
    ⟨u, (runs _ u e).1, fun k => (runs _ u e).2.1 ▸ (y k).mono recs fooled⟩) id
  reports x h := (reports x h).elim (fun h => let ⟨u, e, y⟩ := M.reports x h
    ⟨u, (runs _ u e).1, (runs _ u e).2.1 ▸ y.mono recs fooled⟩) id
  written x h := (written x h).elim (fun h => let ⟨u, e, y⟩ := M.written x h; ⟨u, (runs _ u e).1, (runs _ u e).2.1 ▸ y⟩) id
theorem Book.Mine.retell (M : B.Mine O l) {told key} (h : ∀ r, ∀ u ∈ B.s.runs[r]?,
    told r = B.told r ∧ key u.of = B.key u.of ∧ l'.ghost r = l.ghost r) (fooled : l.fooled → l'.fooled) :
    Book.Mine O ⟨B.s, told, key⟩ l' :=
  M.next (fun r u e => ⟨e, by simp only [Book.view, (h r u e).1, (h r u e).2.1], (h r u e).2.2⟩) (fun _ => id) (fun _ => id)
    fooled (fun _ => .inl) (fun _ _ => .inl) (fun _ => .inl) (fun _ _ e _ => .inl ⟨e, rfl⟩) (fun _ => .inl) (fun _ => .inl)
    fun _ => .inl
theorem wrote_at {M M' : ℕ → Party G → PartyRun G} {r j a} (e : M' = update M r (update (M r) j a)) (r' j') :
    r' = r ∧ j' = j ∧ M' r' j' = a ∨ M' r' j' = M r' j' := by
  subst e
  by_cases hr : r' = r
  · subst hr
    by_cases hj : j' = j
    · subst hj; simp
    · simp [hj]
  · simp [hr]
abbrev Book.set (B : Book G) (s : State G) : Book G := ⟨s, B.told, B.key⟩
theorem Book.Mine.wrote (M : B.Mine O l) {s : State G} {r j u a} (e : B.s.runs[r]? = some u) (runs : s.runs = B.s.runs)
    (held : s.held = B.s.held) (made : s.made = B.s.made) (fair : s.fair = B.s.fair) (coins : s.tosses = B.s.tosses)
    (member : s.place = update B.s.place r (update (B.s.place r) j a)) (recs : B.s.stored ⊆ s.stored)
    (fine : (B.view r u).Fine O s.stored l.fooled j a)
    (tags : ∀ x ∈ s.tags, x ∈ B.s.tags ∨ x.2.1 = r ∧ (u.Keying → (B.view r u).Vouched O s.stored l.fooled x.1 x.2.2.1 x.2.2.2))
    (reports : ∀ x ∈ s.reports, x ∈ B.s.reports ∨ x.2.run = r ∧ (B.view r u).Done s.stored l.fooled x.2)
    (written : ∀ x ∈ s.stored, x ∈ B.s.stored ∨ x.2.run = r ∧ (B.view r u).Valid x.2.d) : (B.set s).Mine O l := by
  have view (r u) : (B.set s).view r u = B.view r u := by simp only [Book.view, held]
  refine M.next (fun r u e => ⟨runs ▸ e, view r u, rfl⟩) (coins ▸ fun _ => id) recs id (fun _ h => .inl (made ▸ h))
    (fun _ _ e => .inl (runs ▸ e)) (fun _ h => .inl (fair ▸ h)) (fun r' u' e' j' => ?_)
    (fun x h => (tags x h).imp_right fun ⟨a, b⟩ => ⟨u, by rw [a, runs]; exact e, by rw [view, a]; exact b⟩)
    (fun x h => (reports x h).imp_right fun ⟨a, b⟩ => ⟨u, by rw [a, runs]; exact e, by rw [view, a]; exact b⟩)
    fun x h => (written x h).imp_right fun ⟨a, b⟩ => ⟨u, by rw [a, runs]; exact e, by rw [view, a]; exact b⟩
  have e'' : B.s.runs[r']? = some u' := runs ▸ e'
  rcases wrote_at member r' j' with ⟨rfl, rfl, w⟩ | w
  · cases e.symm.trans e''
    exact .inr (by rw [view]; exact w ▸ fine)
  · exact .inl ⟨e'', w⟩
theorem Book.Mine.quiet (M : B.Mine O l) {s : State G} (runs : s.runs = B.s.runs) (held : s.held = B.s.held)
    (made : s.made = B.s.made) (fair : s.fair = B.s.fair) (coins : B.s.tosses ⊆ s.tosses) (member : s.place = B.s.place)
    (recs : s.stored = B.s.stored) (reports : s.reports = B.s.reports)
    (tags : ∀ x ∈ s.tags, x ∈ B.s.tags ∨ ∃ P key, B.s.runs[x.2.1]? = some (.batch P key)) : (B.set s).Mine O l :=
  M.next (fun r u e => ⟨runs ▸ e, by simp only [Book.view, held], rfl⟩) coins (recs ▸ fun _ => id) id
    (fun _ h => .inl (made ▸ h)) (fun _ _ e => .inl (runs ▸ e)) (fun _ h => .inl (fair ▸ h))
    (fun r _ e j => .inl ⟨runs ▸ e, congrFun₂ member r j⟩)
    (fun x h => (tags x h).imp_right fun ⟨_, _, e⟩ => ⟨_, runs ▸ e, False.elim⟩) (fun _ h => .inl (reports ▸ h))
    fun _ h => .inl (recs ▸ h)
end MoulinUnaided.Box
