import ExactSeeds.SlotBatch.Proof.Joined.Rules
import ExactSeeds.SlotBatch.Proof.Joined.UsableGrows
/-! # The two games stay side by side when one party changes its memory -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open SlotRuns.Engine (front parties)
open Protocol (Local)

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {E : Rho → Mat}
  {C : Finset G.H} {cap : ℕ} {a : Rho × Mat} {s : Pair} {hid : G.Streams}

theorem left_pure {c st o st'} (e : host H C a s (moved C hid) c st = pure (o, st')) (z) :
    left J h H C a s hid c (st, z) = .pure (o, st', z) := by
  simp only [left, under, e, lawWith_pure, PMF.pure_map]
theorem right_ask {c k} {x : G.Ask (rule J h)} {f : G.Answer (rule J h) → (J a.2).Answers c × Clerk J h a.2} {y o y'}
    (e : clerk (.plain H E) c k = f <$> ask J h (.plain H E) x)
    (e' : front (fun z => call (R := Two (World.plain H E).R (Engine.Hash.Ans (G := G))) (Sum.inl z))
      (fun z => call (R := Two (World.plain H E).R Engine.Hash.Ans) (Sum.inr z)) (fun z => pure (H z)) (a, image a.2 s)
      (parties (rule J h) C cap (fun z => pure (H z)) a s hid) (.inr x) y = pure (o, y')) (z) :
    right J h H E C cap a s hid c (k, y, z) = .pure ((f o).1, (f o).2, y', z) := by
  have b : below J h H E C cap a s hid (.inr x) (y, z) = .pure (o, y', z) :=
    (congrArg (fun p => (lawWith _ p z).map _) e').trans (PMF.pure_map _ _)
  simp only [right, under, e, lawWith_map, ask, lawWith_call, b, PMF.pure_map]
theorem right_pure {c k o k'} (e : clerk (.plain H E) c k = pure (o, k')) (z) :
    right J h H E C cap a s hid c (k, z) = .pure (o, k', z) := by
  simp only [right, under, e, lawWith_pure, PMF.pure_map]

namespace Beside
variable {t d k x i p} (b : Beside (J := J) (h := h) (a := a) C t d k x i p)
include b
theorem digest (g : G.Dg) : byDigest (k.books i) g = byDigest p.books g := by
  have := b.books
  generalize p.books = l, k.books i = l', k.number i = φ at this
  induction this with
  | nil => rfl
  | @cons B B' l l' r _ ih =>
    have e : B'.out.map (fun o => (J a.2).digest o.digest) = B.out.map fun o => (J a.2).digest o.digest := by
      simpa [Option.map_map, Function.comp_def, hollowOut] using
        congrArg (Option.map fun o => (J a.2).digest o.digest) r.2.2.2.1
    simp only [byDigest, List.findIdx?_cons, e] at ih ⊢
    rw [ih]
theorem item (y : G.Dg × ℕ) : Setup.item (k.books i) y = Setup.item p.books y := by simp only [Setup.item, b.digest]
theorem holds : Holds (k.number i) p.mem.reqs x.2 := fun n r e => by
  obtain ⟨B, hB, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans e)
  refine ⟨(b.record n B hB).2.2.1, fun y hy => ?_⟩
  have := (b.usable.carried n B hB).2 y hy
  constructor <;> by_contra c
  · have := (this.1 (by omega)).1; omega
  · have := (this.2 (by omega)).1; omega
theorem minds' : Minds (k.number i) p.mem.reqs.length p.mind (x.2.party i) := by simpa [Party.mem] using b.minds
end Beside
theorem item_lt {J : Setup Γ G} {books : List J.Book} {y x} (e : Setup.item books y = some x) : x.1 < books.length := by
  obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 e
  exact (List.findIdx?_eq_some_iff_findIdx_eq.1 hn).1

/-- The relation between the open views of a party in the two games. -/
abbrev Views (φ : ℕ → ℕ) (t : Vec 6 Fq) (m : G.Mem noRule) : List (Option (Bool × G.Sight)) → List (Option (Bool × G.Sight)) → Prop :=
  List.Forall₂ fun u u' => match u, u' with
    | some u, some u' => u'.1 = u.1 ∧ Sights φ t m u.2 u'.2
    | none, none => True
    | _, _ => False
theorem Sights.mem {φ t} {m m' : G.Mem noRule} {u u' : G.Sight} (h : Sights φ t m u u') (r : m'.reqs = m.reqs)
    (d : m'.digest = m.digest) : Sights φ t m' u u' :=
  ⟨h.req, h.plan, h.same, h.seen, fun a x e => by simpa only [Engine.Mem.tag, r, d] using h.names a x e, h.gate⟩

/-- Party `i` changes its memory, its views and its waits, and the ideal game changes the same and its marks. -/
theorem Rel.put {u : Left J h a} {v : Right J h a} (r : Rel H C s u v) (i : G.H) {mind : Local Γ.N} {sights}
    {runs : G.H → List (Option (Bool × G.Sight))} {waits : G.H → ℕ → Bool} {ss : Protocol.State Γ.N (Held (rule J h))} {T : Tape G}
    (keep : ss.batches = v.2.1.2.batches ∧ ss.values = v.2.1.2.values ∧ ss.count = v.2.1.2.count)
    (others : ∀ j, j ≠ i → ss.party j = v.2.1.2.party j ∧ runs j = v.2.1.1.runs j ∧ waits j = v.1.waits j)
    (minds : Minds (v.1.number i) (u.1.party i).books.length mind (ss.party i))
    (wait : ∀ n, waits i n = true ↔ mind.joined n = some true)
    (fewer : ∀ n, mind.joined n = some true → (u.1.party i).mind.joined n = some true)
    (views : Views (v.1.number i) (image a.2 s) (u.1.party i).mem sights (runs i))
    (walked : (∀ o ∈ sights, ∀ y ∈ o, Walked H a s y.2) ∧ ∀ o ∈ runs i, ∀ y ∈ o, Walked H a s y.2) :
    let st := u.1.put i { u.1.party i with mind := mind, sights := sights }
    (∀ j, Usable (st.party j)) → (∀ j, Closed H a s (st.party j)) → (∀ m ∈ ss.signed, st.Signed C m) →
    (∀ y ∈ ss.given, st.Given H C a s y.1 y.2) →
    Rel H C s (st, T, u.2.2) ({ v.1 with waits := waits }, ({ v.2.1.1 with runs := runs }, ss), T, ()) := by
  intro st usable closed signed given
  obtain ⟨k, ⟨m, y⟩, z⟩ := v
  obtain ⟨_, _, _, party, _, _, _, _, _, _⟩ := ss
  obtain ⟨rfl, rfl, rfl⟩ := keep
  refine ⟨rfl, r.tidy, { r.desks with }, r.known, fun j => ?_, r.key, r.named, closed, fun j => ?_, signed, given⟩
  · have b := r.party j
    by_cases c : j = i
    · subst c
      have e : st.party j = { u.1.party j with mind := mind, sights := sights } := update_self ..
      have q := usable j
      rw [e] at q ⊢
      exact ⟨b.salts, wait, b.books, fun n B hB =>
        let ⟨h1, h2, h3, h4, h5, h6, h7⟩ := b.record n B hB
        ⟨h1, h2, h3, h4, h5, fun w => h6 (fewer n w), h7⟩, b.joined, minds, views.imp fun
          | some _, some _, w => ⟨w.1, w.2.mem rfl rfl⟩
          | none, none, _ => trivial, q⟩
    · have e : st.party j = u.1.party j := update_of_ne c ..
      obtain ⟨e1, e2, e3⟩ := others j c
      rw [e]
      exact ⟨b.salts, fun n => by simpa only [e3] using b.waits n, b.books, b.record, b.joined,
        (show Minds (k.number j) _ _ (party j) from (show party j = y.party j from e1) ▸ b.minds),
        (show Views (k.number j) _ _ _ (runs j) from e2 ▸ b.sights), b.usable⟩
  · by_cases c : j = i
    · subst c
      have e : st.party j = { u.1.party j with mind := mind, sights := sights } := update_self ..
      rw [e]
      exact walked
    · have e : st.party j = u.1.party j := update_of_ne c ..
      rw [e]
      simpa only [(others j c).2.1] using r.walked j
end ExactSeeds.SlotBatch.Joined.Proof
