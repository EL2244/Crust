import ExactSeeds.Robust.Proof.Join.BatchMove
/-! # The two games stay side by side when one party changes its memory -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Items
open Classical Finset Function Common Setup
open RobustTools (Extra)
open Shares (Rg Wire)
open Engine (front parties memory)
open LowerBounds.Exact (law)
open Batching
open SlotBatch.Joined.Proof.Ending (coupled_support coupled_then coupled_left coupled_map_left under_keeps_left under_keeps_right kept'
  law_leaves pure_inj forall₂_get forall₂_set get_set map_set_same)

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {E : Rho → Mat}
  {cap : ℕ} {a : Rho × Mat} {s : Pair} {hid : G.Streams}

/-- The rules of the ideal game. -/
abbrev ideal (J : Mat → Setup Γ G) (h : ∀ A, (J A).D.Sound) (H : Bytes → Out) (E : Rho → Mat) (cap : ℕ) (a : Rho × Mat) (s : Pair) :=
  memory (G := G) (R := Two (World.plain H E).R (Engine.Hash.Ans (G := G))) (rule J h) cap (fun z => pure (H z)) a s
/-- An ask that the ideal game answers with no draw. -/
theorem right_ask {c k} {x : G.Ask (rule J h)} {f : G.Answer (rule J h) → (J a.2).Answers c × Clerk J h a.2} {y o y'}
    (e : clerk (.plain H E) (a, image a.2 s) c k = f <$> ask J h (.plain H E) x)
    (e' : front (fun z => call (R := Two (World.plain H E).R (Engine.Hash.Ans (G := G))) (Sum.inl z))
      (fun z => call (R := Two (World.plain H E).R Engine.Hash.Ans) (Sum.inr z)) (fun z => pure (H z)) (a, image a.2 s)
      (parties (rule J h) cap (fun z => call (R := Two (World.plain H E).R Engine.Hash.Ans) (Sum.inr z)) (fun z => pure (H z)) a s hid)
      (.inr x) y = pure (o, y')) (z) :
    right J h H E cap a s hid c (k, y, z) = .pure ((f o).1, (f o).2, y', z) := by
  have b : below J h H E cap a s hid (.inr x) (y, z) = .pure (o, y', z) :=
    (congrArg (fun p => (lawWith _ p z).map _) e').trans (PMF.pure_map _ _)
  simp only [right, under, e, lawWith_map, ask, lawWith_call, b, PMF.pure_map]
/-- The same for an ask that passes on to the rules, where the public memory becomes `m'`. -/
theorem right_pass {c : (J a.2).Ask} {v : Right J h a} (x : Robust.Ask Γ (rule J h)) {k' m' o st'}
    (e : clerk (.plain H E) (a, image a.2 s) (.inr c) v.1 = (fun y => (Answer.of (J a.2) y, k')) <$> ask J h (.plain H E) (.plain x))
    (e' : ∀ up o', front (R₀ := (World.plain H E).R) up o' (fun z => pure (H z)) (a, image a.2 s)
      (parties (rule J h) cap o' (fun z => pure (H z)) a s hid) (.inr (.plain x)) v.2.1 = (fun y => (.plain y.1, m', y.2)) <$>
        ((fun r => (r.1, r.2, v.2.1.2.2)) <$> ideal J h H E cap a s x v.2.1.2.1))
    (w : ideal J h H E cap a s x v.2.1.2.1 = pure (o, st')) :
    right J h H E cap a s hid (.inr c) v = .pure (.of _ (.plain o), k', (m', st', v.2.1.2.2), v.2.2) :=
  right_ask e (by rw [e', w]; rfl) _

theorem beside_digest {d k x i p} (b : Beside (J := J) (h := h) (a := a) d k x i p) (g : G.Dg) :
    byDigest (k.books i) g = byDigest p.books g := by
  have := b.books
  generalize p.books = l, k.books i = l' at this
  induction this with
  | nil => rfl
  | @cons B B' l l' r _ ih =>
    have e : B'.out.map (fun o => (J a.2).digest o.digest) = B.out.map fun o => (J a.2).digest o.digest := by
      simpa [Option.map_map, Function.comp_def, hollowOut] using
        congrArg (Option.map fun o => (J a.2).digest o.digest) r.2.2.2.2.1
    simp only [byDigest, List.findIdx?_cons, e] at ih ⊢
    rw [ih]
theorem beside_item {d k x i p} (b : Beside (J := J) (h := h) (a := a) d k x i p) (y : G.Dg × ℕ) :
    Setup.item (k.books i) y = Setup.item p.books y := by simp only [Setup.item, beside_digest b]
theorem item_lt {J : Setup Γ G} {books : List J.Book} {y x} (e : Setup.item books y = some x) : x.1 < books.length := by
  obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 e
  exact (List.findIdx?_eq_some_iff_findIdx_eq.1 hn).1

theorem views_set {φ} {m : G.Mem noRule} {l l'} (n : ℕ) (w : Views φ m l l') : Views φ m (l.set n none) (l'.set n none) :=
  forall₂_set w n trivial
theorem views_none {φ} {m : G.Mem noRule} {l l'} (w : Views φ m l l') : Views φ m (l.map fun _ => none) (l'.map fun _ => none) := by
  induction w with
  | nil => exact .nil
  | cons _ _ ih => exact .cons trivial ih

/-- Party `i` changes its memory, its notes and its waits, and the ideal game changes the same and its marks. -/
theorem rel_put {u : Left J h a} {v : Right J h a} (r : Rel H s u v) (i : G.H) {mind : Local Γ} {n : Notes (G := G)}
    {waits : G.H → ℕ → Bool} {notes : G.H → Notes (G := G)} {tasks ended trail} {ss : Robust.State Γ (Held (rule J h))}
    (keep : ss.batches = v.2.1.2.1.batches ∧ ss.values = v.2.1.2.1.values ∧ ss.count = v.2.1.2.1.count)
    (others : ∀ j, j ≠ i → ss.party j = v.2.1.2.1.party j ∧ (∀ au, tasks au j = v.2.1.1.tasks au j) ∧ ended j = v.2.1.1.ended j ∧
      waits j = v.1.waits j ∧ notes j = v.1.notes j)
    (minds : Minds (v.1.number i) (u.1.st.party i).books.length mind (ss.party i))
    (wait : ∀ b, waits i b = true ↔ mind.joined b = some true)
    (fewer : ∀ b, mind.joined b = some true → (u.1.st.party i).mind.joined b = some true) (note : notes i = n)
    (views : ∀ au, Views (v.1.number i) (mem (u.1.st.party i).books (u.1.st.party i).notes) (n.tasks au) (tasks au i))
    (closes : Closes (v.1.number i) (mem (u.1.st.party i).books (u.1.st.party i).notes) n.ended (ended i))
    (walked : ∀ au, (∀ o ∈ n.tasks au, ∀ y ∈ o, Walked H a s y) ∧ ∀ o ∈ tasks au i, ∀ y ∈ o, Walked H a s y)
    (shut : (∀ z ∈ n.ended, Ending H a s z) ∧ ∀ z ∈ ended i, Ending H a s z) :
    let st := u.1.st.put i { u.1.st.party i with mind := mind, notes := n }
    (∀ j, Usable (st.party j)) → (∀ j, Closed H a s (st.party j)) → (∀ m ∈ ss.signed, st.Signed m) →
    (∀ y ∈ ss.given, st.Given H a s y.1 y.2) →
    Rel H s ({ u.1 with st := st }, u.2) ({ v.1 with waits := waits, notes := notes },
      ({ v.2.1.1 with tasks := tasks, ended := ended, trail := trail }, ss, v.2.1.2.2), v.2.2) := by
  intro st usable closed signed given
  obtain ⟨k, ⟨m, y, t⟩, z⟩ := v
  obtain ⟨_, _, _, party, _, _, _, _, _, _⟩ := ss
  obtain ⟨rfl, rfl, rfl⟩ := keep
  have own : st.party i = { u.1.st.party i with mind := mind, notes := n } := update_self ..
  have away {j} (c : j ≠ i) : st.party j = u.1.st.party j := update_of_ne c ..
  refine { r with
    desks := { r.desks with }, party := fun j => ?_, closed := closed, walked := fun j au => ?_, signed := signed, given := given
    shut := fun j => ?_ }
  · have b := r.party j
    by_cases c : j = i
    · subst c
      have q := usable j
      show Beside _ _ _ _ (st.party j)
      rw [own] at q ⊢
      exact { b with
        waits := wait, notes := note, minds := minds, usable := q
        record := fun b' B hB =>
          let ⟨h1, h2, h3, h4, h5, h6, h7⟩ := b.record b' B hB
          ⟨h1, h2, h3, h4, h5, fun w => h6 (fewer b' w), h7⟩
        tasks := fun au => views_keep (views au) rfl fun _ _ => rfl
        ended := closes_keep closes rfl fun _ _ => rfl }
    · obtain ⟨e1, e2, e3, e4, e5⟩ := others j c
      show Beside _ _ _ _ (st.party j)
      rw [away c]
      exact { b with
        waits := fun b' => by simpa only [e4] using b.waits b'
        notes := e5.trans b.notes
        minds := (show Minds (k.number j) _ _ (party j) from (show party j = y.party j from e1) ▸ b.minds)
        tasks := fun au => (show Views (k.number j) _ _ (tasks au j) from e2 au ▸ b.tasks au)
        ended := (show Closes (k.number j) _ _ (ended j) from e3 ▸ b.ended) }
  · show (∀ o ∈ (st.party j).notes.tasks au, _) ∧ ∀ o ∈ tasks au j, _
    by_cases c : j = i
    · subst c
      rw [own]
      exact walked au
    · rw [away c, (others j c).2.1]
      exact r.walked j au
  · show (∀ o ∈ (st.party j).notes.ended, _) ∧ ∀ o ∈ ended j, _
    by_cases c : j = i
    · subst c
      rw [own]
      exact shut
    · rw [away c, (others j c).2.2.1]
      exact r.shut j
end ExactSeeds.Robust.Join.Proof.Items
