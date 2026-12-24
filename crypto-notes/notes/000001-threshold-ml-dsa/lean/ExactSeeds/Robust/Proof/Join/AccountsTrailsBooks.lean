import ExactSeeds.Robust.Proof.Join.AccountsDefs
import ExactSeeds.Robust.Proof.Join.AccountsTrailsFront
/-! The rules of one party on joined batches, and how its store moves with its books. -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Acc
open Classical Finset Function Common Setup
open ExactSeeds.Robust.Proof (challenges_eq)
open ExactSeeds.Robust.Proof.Setup (Agree)
open ExactSeeds.Robust.Proof.Acc (Soft leaves_when)
open ExactSeeds.Proof (leaves_all leaves_bind leaves_then leaves_mono leaves_map)
open Shares (Rg Wire)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {H : Bytes → Out} {a : Rho × Mat} {s : Pair} {i : G.H}

/-! ## Joined batches -/

/-- No batch begins to wait. -/
def Less (p p' : Local Γ) : Prop := ∀ b, p'.joined b = some true → p.joined b = some true
theorem joined_act (p : Local Γ) (n x y) : (p.act n x y).joined = p.joined := by
  unfold Local.act
  split <;> rfl
theorem less_soft {y} (q : Soft y) (reqs) (p : Local Γ) : Leaves (fun r => Less p r.2) (rules (J := J) H a s i reqs y p) := by
  have put {st : Robust.State Γ (Held noRule)} (e : ∀ j, st.party j = p) {j p'} (k : Less p p') : Less p (update st.party j p' i) := by
    by_cases c : i = j
    · subst c; rwa [update_self]
    · rewrite [update_of_ne c, e]; exact fun _ => id
  have sets (r) (st : Robust.State Γ (Held noRule)) (k : Less p (st.party i)) : Leaves (fun z => Less p (z.party i))
      (settle Γ noRule (trueValues (Q := J.Inner) (R := J.Told) Γ.N noRule Γ.σ a.2 s) r st) := by
    unfold settle
    generalize r.attempts = as
    induction as generalizing st with
    | nil => exact k
    | cons x as ih =>
      rw [List.foldlM_cons]
      split_ifs
      · exact ih { st with settled := update st.settled x (some r.msg), signed := r.msg :: st.signed } k
      · exact ih _ k
  refine leaves_map (P := fun r => Less p (r.2.party i)) ?_ fun _ => id
  generalize e : ({ Robust.State.start (Held.empty noRule) with batches := reqs.map (⟨·, true, false, false⟩), party := fun _ => p } :
    Robust.State Γ (Held noRule)) = st
  have e : ∀ j, st.party j = p := fun j => by rw [← e]
  have no : Less p (st.party i) := by rewrite [e]; exact fun _ => id
  cases y with
  | name | join | go | top | look | audited | spoil | verdict => exact q.elim
  | approve j msg => exact put e fun _ => by rw [e]; exact id
  | start j r =>
    simp only [Engine.memory, Robust.host]
    refine leaves_when (fun _ => leaves_when (fun _ => leaves_map (sets _ _ ?_) fun _ => id) fun _ => ?_) fun _ => no
    all_goals exact put e fun _ => by rw [e]; exact id
  | reply j n x =>
    simp only [Engine.memory, challenges_eq _ fun _ => rfl, pure_bind]; split
    · split
      all_goals exact put e fun _ => by simp only [joined_act, e]; exact id
    · exact no
  | audit j l => exact leaves_when (fun _ => put e fun _ => by rw [e]; exact id) fun _ => no
  | closeRun j n =>
    simp only [Engine.memory, Robust.host]; split
    · exact leaves_when (fun _ => put e fun _ => by rw [e]; exact id) fun _ => no
    · exact no
  | closeAttempt j x => exact leaves_when (fun _ => put e fun _ => by rw [e]; exact id) fun _ => no
  | drop j k x => exact leaves_when (fun _ => put e fun _ => by rw [e]; exact id) fun _ => no
  | restart j =>
    refine put e fun b => ?_
    rw [e]
    cases p.joined b <;> simp
theorem join_rule (reqs b) (p : Local Γ) : Leaves (fun r => r.1 = .done → i ∉ G.corrupt ∧ r.2.joined = update p.joined b (some true))
    (rules (J := J) H a s i reqs (.join i b) p) := by
  refine leaves_map (P := fun r => r.1 = .done → i ∉ G.corrupt ∧ (r.2.party i).joined = update p.joined b (some true)) ?_ fun _ => id
  simp only [Engine.memory, Robust.host]
  split
  · exact leaves_when (fun k _ => ⟨k.1, by simp only [update_self]⟩) fun _ => nofun
  · exact nofun
theorem verdict_rule {reqs : List (BatchReq Γ.N)} {b} (l : b < reqs.length) (ready) {p : Local Γ} (hi : i ∉ G.corrupt) :
    Leaves (fun r => Less p r.2 ∧ r.2.joined b ≠ some true) (rules (J := J) H a s i reqs (.verdict i b ready) p) := by
  refine leaves_map (P := fun r => Less p (r.2.party i) ∧ (r.2.party i).joined b ≠ some true) ?_ fun _ => id
  simp only [Engine.memory, Robust.host, List.getElem?_map, List.getElem?_eq_getElem l, Option.map_some]
  refine leaves_when (fun _ => ?_) fun k => ⟨fun _ => id, fun c => k ⟨hi, c, by simp⟩⟩
  refine ⟨fun c => ?_, by simp [Local.verdict]⟩
  by_cases q : c = b <;> simp [Local.verdict, q]
theorem start_rule (reqs r) (p : Local Γ) : Leaves (fun z => z.1 = .done → i ∉ G.corrupt ∧ r.attempts ≠ [] ∧ r.attempts.Nodup ∧ r.gates ≠ [])
    (rules (J := J) H a s i reqs (.start i r) p) := by
  refine leaves_map (P := fun z => z.1 = .done → i ∉ G.corrupt ∧ r.attempts ≠ [] ∧ r.attempts.Nodup ∧ r.gates ≠ []) ?_ fun _ => id
  simp only [Engine.memory, Robust.host]
  exact leaves_when (fun k => leaves_all (fun _ _ => ⟨k.1, k.2.2.2.1, k.2.2.2.2.1, k.2.2.2.2.2.2.1.1⟩) _) fun _ => nofun
theorem audit_rule (reqs l) (p : Local Γ) : Leaves (fun z => z.1 = .done → ∃ x : Local Γ, x.MayAudit l)
    (rules (J := J) H a s i reqs (.audit i l) p) := by
  refine leaves_map (P := fun z => z.1 = .done → ∃ x : Local Γ, x.MayAudit l) ?_ fun _ => id
  exact leaves_when (fun k _ => ⟨_, k.2⟩) fun _ => nofun

/-! ## Books -/

variable {books books' : List J.Book}
/-- The party is ready on the batch. -/
def Rdy (books : List J.Book) (b : ℕ) : Prop := ∃ (B : J.Book) (o : J.E.Result), books[b]? = some B ∧ B.out = some o
def Seen (books : List J.Book) (g : G.Dg) : Prop := byDigest books g ≠ none
/-- Two ready batches have one digest. -/
def Both (books : List J.Book) : Prop := ∃ (b b' : ℕ) (B B' : J.Book) (o o' : J.E.Result), b ≠ b' ∧
  books[b]? = some B ∧ books[b']? = some B' ∧ B.out = some o ∧ B'.out = some o' ∧ o.digest = o'.digest
/-- Ready batches stay as they are. -/
def Later (books books' : List J.Book) : Prop := ∀ (b : ℕ) (B : J.Book) o, books[b]? = some B → B.out = some o → books'[b]? = some B
theorem Later.refl : Later books books := fun _ _ _ e _ => e
theorem Later.rdy (k : Later books books') {b} (r : Rdy books b) : Rdy books' b := let ⟨B, o, e, f⟩ := r; ⟨B, o, k b B o e f, f⟩
theorem Later.both (k : Later books books') (r : Both books) : Both books' :=
  let ⟨b, b', B, B', o, o', n, e, e', f, f', d⟩ := r; ⟨b, b', B, B', o, o', n, k _ _ _ e f, k _ _ _ e' f', f, f', d⟩
theorem later_append (B) : Later books (books ++ [B]) := fun _ _ _ e _ =>
  (List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1).trans e
theorem later_set {b} (n : ¬ Rdy books b) (B') : Later books (books.set b B') := fun c B o e f => by
  rw [List.getElem?_set_ne (by rintro rfl; exact n ⟨B, o, e, f⟩), e]
theorem found {g b} (e : byDigest books g = some b) : ∃ B o, books[b]? = some B ∧ B.out = some o ∧ J.digest o.digest = g := by
  obtain ⟨l, k, -⟩ := List.findIdx?_eq_some_iff_getElem.1 e
  obtain ⟨o, f, d⟩ := Option.map_eq_some_iff.1 (of_decide_eq_true k)
  exact ⟨_, o, List.getElem?_eq_getElem l, f, d⟩
theorem seen_of {b : ℕ} {B : J.Book} {o : J.E.Result} (e : books[b]? = some B) (f : B.out = some o) : Seen books (J.digest o.digest) := fun c => by
  have := List.findIdx?_eq_none_iff.1 c B (List.mem_of_getElem? e)
  simp [f] at this
theorem Later.digest (k : Later books books') (n : ¬ Both books') {g b} (e : byDigest books g = some b) : byDigest books' g = some b := by
  obtain ⟨B, o, h₁, h₂, rfl⟩ := found e
  obtain ⟨b', e'⟩ := Option.ne_none_iff_exists'.1 (seen_of (k _ _ _ h₁ h₂) h₂)
  obtain ⟨B', o', h₃, h₄, d⟩ := found e'
  by_cases c : b' = b
  · rwa [c] at e'
  · exact (n ⟨b', b, B', B, o', o, c, h₃, k _ _ _ h₁ h₂, h₄, h₂, J.digest.injective d⟩).elim
theorem Later.seen (k : Later books books') {g} (r : Seen books g) : Seen books' g := by
  obtain ⟨b, e⟩ := Option.ne_none_iff_exists'.1 r
  obtain ⟨B, o, h₁, h₂, rfl⟩ := found e
  exact seen_of (k _ _ _ h₁ h₂) h₂
theorem Later.label (k : Later books books') (n : ¬ Both books') {g} (r : Seen books g) : label books' g = label books g := by
  obtain ⟨b, e⟩ := Option.ne_none_iff_exists'.1 r
  obtain ⟨B, o, h₁, h₂, -⟩ := found e
  simp only [Setup.label, e, k.digest n e, Option.bind_some, h₁, k _ _ _ h₁ h₂]
/-- The store moves only where no view on ready batches reads it. -/
theorem Later.agree (fits : G.Fits) (k : Later books books') (n : ¬ Both books') (key t) {u : G.Sight}
    (p : One.Names (X := runs H a s fits) (Rdy books) (Seen books) u) :
    Agree (X := runs H a s fits) u (Engine.store (points books key) (labelled books t) i) (Engine.store (points books' key) (labelled books' t) i) := by
  refine ⟨fun b l => ⟨fun c w r => ?_, ?_, fun x => ?_⟩, rfl, rfl⟩
  · show points books key c w = points books' key c w
    rcases r.1 with e | ⟨x, hx, e⟩
    · simp only [points, e]
    · obtain ⟨B, o, h₁, h₂⟩ := (p b l).1 x hx
      simp only [points, e, h₁, k _ _ _ h₁ h₂]
  · simp only [Engine.store, labelled, k.label n (p b l).2]
  · simp only [Engine.store, labelled, k.label n (p b l).2]
/-- The first view of a run that the party admits reads ready batches only. -/
theorem names_first (fits : G.Fits) {r : G.Named} {x : Request Γ} (e : own books r = some x) (ad : Admits books x r.lays) (gs : x.gates ≠ [])
    (n : Notes (G := G)) (g) : One.Names (X := runs H a s fits) (Rdy books) (Seen books) ((mem (ρ := noRule) books n).first x r.lays g) := by
  have it {y : G.Dg × ℕ} {z : Name} (k : item books y = some z) : Rdy books z.1 := by
    obtain ⟨b, h₁, rfl⟩ := Option.map_eq_some_iff.1 k
    obtain ⟨B, o, h₂, h₃, -⟩ := found h₁
    exact ⟨B, o, h₂, h₃⟩
  simp only [own, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨as, e₁, gs', e₂, rfl⟩ := e
  intro b (l : b < as.length)
  obtain ⟨_, -, at'⟩ := Robust.Proof.mem_of_mapM e₁ _ (List.getElem_mem l)
  have nm : ∀ n g, (((mem (ρ := noRule) books n).first ⟨r.msg, r.O, as, gs', r.slot, r.gateSlot⟩ r.lays g).seen b).name = as[b] := fun _ _ => by
    simp only [Engine.Mem.first, List.getElem?_eq_getElem l, Option.getD_some]
  have long {w : Wire .long} {c} (t : Touches { ((mem (ρ := noRule) books Notes.start).first ⟨r.msg, r.O, as, gs', r.slot, r.gateSlot⟩ r.lays
      (Classical.arbitrary _)).seen b with gate := gs'.getD 0 default } .long (.release 0) w) (o : ∀ y k, w ≠ .gate y k)
      (d : Shares.Wire.batch .long w = some c) : Rdy books c := by
    obtain ⟨c', h₁, B, h₂, o', h₃, -⟩ := ad .long w _ ⟨b, l, .release 0, .inr ⟨0, List.length_pos_of_ne_nil gs, rfl, rfl, t,
      fun ⟨k, q⟩ => (o _ k (eq_of_heq (Sigma.mk.inj q).2)).elim⟩⟩
    obtain rfl : c = c' := Option.some.inj (d.symm.trans h₁)
    exact ⟨B, o', h₂, h₃⟩
  refine ⟨fun y hy => ?_, ?_⟩
  · rcases List.mem_cons.1 hy with rfl | hy
    · rw [nm]; exact it at'
    rcases List.mem_cons.1 hy with rfl | hy
    · exact long (w := .kept _ 0) (.inl ⟨0, rfl⟩) nofun rfl
    rcases List.mem_cons.1 hy with rfl | hy
    · exact long (w := .fresh _ 0) (.inr ⟨0, rfl⟩) nofun rfl
    · obtain ⟨_, -, k⟩ := Robust.Proof.mem_of_mapM e₂ _ hy
      exact it k
  · obtain ⟨B, o, h₂, h₃⟩ := it at'
    have := seen_of h₂ h₃
    simpa only [Engine.Mem.first, List.getElem?_eq_getElem l, Option.map_some, Option.getD_some, Engine.Mem.tag, mem, h₂, Option.bind_some, h₃] using this
end ExactSeeds.Robust.Join.Proof.Acc
