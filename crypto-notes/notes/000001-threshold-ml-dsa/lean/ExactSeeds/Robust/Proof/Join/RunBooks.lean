import ExactSeeds.Robust.Proof.Join.RunRules
/-! # The books of the reduction give the same names, requests and tests as those of the party -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Runs
open Classical Finset Function Common Setup
open Robust.Proof (challenges_eq)

section Books
variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {books books' : List J.Book}
theorem books_mapM {α β : Type} {f : α → Option β} : ∀ {l : List α} {l' : List β}, l.mapM f = some l' → ∀ y ∈ l', ∃ x, f x = some y
  | [], _, h => by cases h; simp
  | x :: l, _, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨y, e, l', e', rfl⟩ := h
    exact List.forall_mem_cons.2 ⟨⟨x, e⟩, books_mapM e'⟩
theorem item_lt {x y} (e : item books x = some y) : y.1 < books.length := by
  obtain ⟨n, f, rfl⟩ := Option.map_eq_some_iff.1 e
  exact (List.findIdx?_eq_some_iff_getElem.1 f).1
theorem own_lt {r : G.Named} {q} (e : own books r = some q) : ∀ y ∈ q.attempts ++ q.gates, y.1 < books.length := by
  simp only [own, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨l, e, l', e', rfl⟩ := e
  intro y k
  obtain ⟨x, e⟩ := (List.mem_append.1 k).elim (books_mapM e y) (books_mapM e' y)
  exact item_lt e
theorem items_lt {l : List (G.Dg × ℕ)} {l'} (e : l.mapM (item books) = some l') : ∀ y ∈ l', y.1 < books.length :=
  fun y k => let ⟨_, e⟩ := books_mapM e y k; item_lt e

/-- The books hold the same requests, and the same results but for points. -/
abbrev Copies (books books' : List J.Book) : Prop :=
  List.Forall₂ (fun B B' : J.Book => B'.out.map hollowOut = B.out.map hollowOut ∧ B'.req = B.req) books books'
theorem digest_eq {B B' : J.Book} (e : B'.out.map hollowOut = B.out.map hollowOut) :
    B'.out.map (J.digest ·.digest) = B.out.map (J.digest ·.digest) := by
  simpa only [Option.map_map, comp_def, hollowOut] using congrArg (Option.map (J.digest ·.digest)) e
theorem copies_get {α β : Type} {P : α → β → Prop} {l l'} (h : List.Forall₂ P l l') (n : ℕ) : Option.Rel P l[n]? l'[n]? := by
  induction h generalizing n with
  | nil => exact .none
  | cons r _ ih => cases n; exacts [.some r, ih _]
theorem Copies.symm (h : Copies books books') : Copies books' books := (h.imp fun _ _ e => ⟨e.1.symm, e.2.symm⟩).flip
theorem Copies.item (h : Copies books books') : item books' = item books := by
  have : byDigest books' = byDigest books := by
    funext g
    unfold byDigest
    induction h with
    | nil => rfl
    | cons e _ ih => simp only [List.findIdx?_cons, digest_eq e.1, ih]
  funext x
  simp only [Setup.item, this]
theorem Copies.mem {ρ : Rule} (h : Copies books books') (n : Notes (G := G)) : mem (ρ := ρ) books' n = mem books n := by
  have r : books'.map (·.req) = books.map (·.req) := by
    induction h with
    | nil => rfl
    | cons e _ ih => simp only [List.map_cons, e.2, ih]
  have d (b : ℕ) : books'[b]?.bind (·.out.map (J.digest ·.digest)) = books[b]?.bind (·.out.map (J.digest ·.digest)) := by
    have := copies_get h b
    generalize books[b]? = o, books'[b]? = o' at this
    cases this with
    | some e => exact digest_eq e.1
    | none => rfl
  simp only [Setup.mem, r, d]
theorem Copies.admits (h : Copies books books') {x l} (k : Admits books x l) : Admits books' x l := fun c w t n => by
  rw [h.mem] at n
  obtain ⟨b, hb, B, hB, o, ho, y, hy, e⟩ := k c w t n
  have := copies_get h b
  rw [show books[b]? = some B from hB] at this
  generalize q : books'[b]? = o' at this
  cases this with | @some _ B' r =>
  have r := r.1
  rw [show B.out = some o from ho, Option.map_some, Option.map_eq_some_iff] at r
  obtain ⟨o', ho', r⟩ := r
  refine ⟨b, hb, B', q, o', ho', y, hy, fun z => e ?_⟩
  have := congrArg (fun o => o.held (Setup.ring c) (y, J.slot t)) r
  simpa only [hollowOut, z, Option.map_none, eq_comm (a := none), Option.map_eq_none_iff] using this
end Books

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {a : Rho × Mat} {s : Pair}
  {hid : G.Streams} {u : Left J h a} {v : Right J h a}

theorem closed_ceased {p : (J a.2).Party} : Closed H a s p ↔ ∀ y ∈ p.mind.runs, Ceased (hints H a s) y := by
  refine forall₂_congr fun y _ => imp_congr_right fun _ => ?_
  rw [challenges_eq (hash := LowerBounds.Exact.fixedHash H) (H := H) (hH := fun _ => rfl)]
  exact ⟨fun k b => k _ b rfl, fun k c b e => by obtain rfl := Prog.ret.inj e; exact k b⟩

variable (R : Rel H s u v) (i : G.H)
include R
theorem rel_copies : Copies (u.1.st.party i).books (v.1.books i) := (R.party i).books.imp fun _ _ e => e.2.2.2.2
theorem rel_item : item (v.1.books i) = item (u.1.st.party i).books := (rel_copies R i).item
theorem rel_own : own (v.1.books i) = own (u.1.st.party i).books := by
  funext r
  simp only [own, rel_item R i]
theorem rel_admits : Admits (v.1.books i) = Admits (u.1.st.party i).books :=
  funext₂ fun _ _ => propext ⟨(rel_copies R i).symm.admits, (rel_copies R i).admits⟩
theorem rel_mem : mem (ρ := noRule) (v.1.books i) (v.1.notes i) = mem (u.1.st.party i).books (u.1.st.party i).notes := by
  rw [(R.party i).notes, (rel_copies R i).mem]
theorem rel_ready : RunReady H a s (v.1.number i) ((u.1.st.party i).books.map (·.req)) i (u.1.st.party i).mind v.2.1.2.1 := by
  have b := R.party i
  refine ⟨by simpa only [List.length_map] using b.minds, fun n r e => ?_, closed_ceased.1 (R.closed i)⟩
  simp only [List.getElem?_map, Option.map_eq_some_iff] at e
  obtain ⟨B, e, rfl⟩ := e
  refine ⟨(b.record n B e).2.2.1, fun y l => ?_⟩
  have := (b.usable.carried n B e).2 y l
  exact ⟨(eq_or_ne _ n).elim le_of_eq fun k => (this.1 k).1.le, (eq_or_ne _ n).elim le_of_eq fun k => (this.2 k).1.le⟩
theorem rel_views : Views H a s (v.1.number i) i (mem (u.1.st.party i).books (u.1.st.party i).notes)
    (mem (u.1.st.party i).books (u.1.st.party i).notes) v.2.1.1 := by
  refine ⟨fun au => ((R.party i).tasks au).imp ?_, R.walked i, (R.party i).ended, R.shut i⟩
  rintro (_ | y) (_ | y') t
  exacts [.none, t.elim, t.elim, .some t]
end ExactSeeds.Robust.Join.Proof.Runs
