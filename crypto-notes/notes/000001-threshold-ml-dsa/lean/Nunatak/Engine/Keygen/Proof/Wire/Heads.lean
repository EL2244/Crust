import Nunatak.Engine.Keygen.Statement.Wire
import Nunatak.Engine.Keygen.Proof.Sound.Rounds
import Nunatak.Engine.Keygen.Proof.Hybrids.Late
/-! # What a step takes and sends

The general facts on a step's input (`Took`) and output (`Gave`), from its parts: the test of the senders, each message
taken, and the list of bodies sent. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Wire
open Classical Function Common Nunatak.Protocol Sound
variable {G : FieldQ} {κ : Kem} {τ : (x : PCall G κ) → x.Reply → Prop} {st st' st₁ st₂ : PState G κ} {r : ℕ}
  {ib out : Outbox G κ} {a b j : Party} {B B' : Body G}

/-- Whether a body is due between two roles. -/
def dueAt (r : ℕ) (a b : Role) : Bool :=
  a ≠ b ∧ (r = 2 ∧ a ≠ 2 ∨ r = 3 ∧ (a = 2 ∨ b = 2) ∨ r = 4 ∧ a ≠ 2 ∧ b ≠ 2 ∨ r = 5 ∧ a ≠ 0 ∨ r = 6 ∧ a = 0 ∨ r = 7 ∧ a ≠ 0 ∨ r = 8)
theorem due_isSome (ρ : Roles) (r : ℕ) (i j : Party) : (due ρ r i j).isSome = dueAt r (ρ.symm i) (ρ.symm j) := by
  unfold due dueAt
  by_cases e : i = j
  · simp [e]
  have e' : ρ.symm i ≠ ρ.symm j := fun h => e (ρ.symm.injective h)
  rw [if_neg e]
  generalize ρ.symm i = a at *
  generalize ρ.symm j = b at *
  split <;> (try split_ifs) <;> simp_all
/-- The step took the input `ib` of round `r`: a message from each party that owes one, each a body with the heads that the
party expects, which it keeps. -/
def Took (τ : (x : PCall G κ) → x.Reply → Prop) (st : PState G κ) (r : ℕ) (ib : Outbox G κ) (st' : PState G κ) : Prop :=
  ∀ j, j ≠ st.me → ((ib j).isSome ↔ (due st.roles r j st.me).isSome) ∧ (ib j = none → st'.got r j = st.got r j) ∧
    ∀ m, ib j = some m → ∃ hd b, m = .body hd b ∧ Ok τ (headsFrom (st.keep r j b) r j) hd ∧ st'.got r j = some b
/-- The step gave the output `out` of round `r`: a message to each party that is owed one, each a due body with the heads
of the new state. -/
def Gave (τ : (x : PCall G κ) → x.Reply → Prop) (st' : PState G κ) (r : ℕ) (out : Outbox G κ) : Prop :=
  ∀ j, j ≠ st'.me → ((out j).isSome ↔ (due st'.roles r st'.me j).isSome) ∧
    ∀ m, out j = some m → ∃ hd b, m = .body hd b ∧ Due st'.roles r st'.me j b ∧ Ok τ (st'.headsTo r j) hd

/-- The digest of the dealing among the heads of a message from the party in role `a`. -/
def deltaOf (st : PState G κ) (a : Role) : PProg G κ (Option Str64) := if a = 0 then pure none else some <$> st.delta a
/-- The digests among the heads of a message that carries a final of the proof `o`, if any. -/
def chainOf (st : PState G κ) (o : Option (Fin 3)) : PProg G κ (Option (Fin 6 → Str64)) :=
  o.elim (pure none) fun p => some <$> st.myDigests p
theorem headsFrom_eq (st : PState G κ) (r : ℕ) (j : Party) : headsFrom st r j = (do
    pure (← deltaOf st (st.roles.symm j), ← chainOf st (finalOf r (st.roles.symm j) st.role))) := by
  unfold headsFrom deltaOf chainOf
  dsimp only
  split_ifs <;> cases finalOf r (st.roles.symm j) st.role <;> rfl
theorem headsTo_eq (st : PState G κ) (r : ℕ) (j : Party) : st.headsTo r j = (do
    pure (← deltaOf st st.role, ← chainOf st (finalOf r st.role (st.roles.symm j)))) := by
  unfold PState.headsTo deltaOf chainOf
  split_ifs <;> cases finalOf r st.role (st.roles.symm j) <;> rfl
theorem take_heads (h : Ok τ (st.take r j ib) (B, st')) :
    ∃ hd, ib j = some (.body hd B) ∧ Ok τ (headsFrom (st.keep r j B) r j) hd ∧ st' = st.keep r j B := by
  have e := take_eq h
  unfold PState.take at h
  split at h
  next hd b hb =>
    have : Ok τ (need (∀ lv, b.levels = some lv → LevelsFit lv.1 lv.2) >>= fun _ => headsFrom (st.keep r j b) r j >>= fun x =>
        need (hd = x) >>= fun _ => pure (b, st.keep r j b)) (B, st') := by
      refine cast (congrArg (Ok τ · _) ?_) h
      unfold headsFrom
      dsimp only [PState.keep, PState.role]
      split_ifs <;> split <;> simp_all
    simp only [ok_bind, ok_pure, ok_need] at this
    obtain ⟨_, -, x, hx, _, rfl, h⟩ := this
    cases h
    exact ⟨_, hb, hx, rfl⟩
  next => simp at h
theorem myDigests_keep {p : Fin 3} (h : (if p = 2 then 3 else 2) ≠ r) (j : Party) (B : Body G) :
    (st.keep r j B).myDigests p = st.myDigests p := by
  have e (i : Party) : (st.keep r j B).body (if p = 2 then 3 else 2) i = st.body (if p = 2 then 3 else 2) i := by
    simp only [PState.body, PState.keep, update_of_ne h]
  fin_cases p <;> simp only [Fin.reduceFinMk, Fin.reduceEq, if_true, if_false] at e <;>
    simp only [PState.myDigests, e] <;> rfl
theorem finalOf_round {a b : Role} {p : Fin 3} (h : finalOf r a b = some p) : (if p = 2 then 3 else 2) ≠ r := by
  unfold finalOf at h
  split_ifs at h with h1 h2 h3 <;> cases h <;> simp [h1, *]
theorem chain_keep (a b : Role) (j : Party) (B : Body G) :
    chainOf (st.keep r j B) (finalOf r a b) = chainOf st (finalOf r a b) := by
  cases e : finalOf r a b with
  | none => rfl
  | some p => simp only [chainOf, Option.elim_some, myDigests_keep (finalOf_round e)]
/-- The heads on a party's message do not read the body of another party in that round. -/
theorem headsFrom_keep (hj : j ≠ st.me) (ha : a ≠ j) :
    headsFrom ((st.keep r a B').keep r j B) r j = headsFrom (st.keep r j B) r j := by
  have e (n : ℕ) : ((st.keep r a B').keep r j B).body n j = (st.keep r j B).body n j := by
    by_cases h : n = r
    · simp only [PState.body, PState.keep, h, update_self]
    · simp only [PState.body, PState.keep, update_of_ne h]
  have ne : st.roles.symm st.me ≠ st.roles.symm j := fun h => hj (st.roles.symm.injective h).symm
  have d : ((st.keep r a B').keep r j B).delta (st.roles.symm j) = (st.keep r j B).delta (st.roles.symm j) := by
    unfold PState.delta
    have r₁ : ((st.keep r a B').keep r j B).role = st.roles.symm st.me := rfl
    have r₂ : (st.keep r j B).role = st.roles.symm st.me := rfl
    have j₁ : ((st.keep r a B').keep r j B).roles (st.roles.symm j) = j := st.roles.apply_symm_apply j
    have j₂ : (st.keep r j B).roles (st.roles.symm j) = j := st.roles.apply_symm_apply j
    rw [r₁, r₂, j₁, j₂, e]
    by_cases z : st.roles.symm st.me = 0
    · simp only [z, true_or, if_true]; rfl
    · simp only [z, ne, or_self, if_false]
  rw [headsFrom_eq, headsFrom_eq]
  show (deltaOf _ (st.roles.symm j) >>= fun δ => chainOf _ (finalOf r (st.roles.symm j) st.role) >>= _) =
    (deltaOf _ (st.roles.symm j) >>= fun δ => chainOf _ (finalOf r (st.roles.symm j) st.role) >>= _)
  rw [deltaOf, deltaOf, d, chain_keep, chain_keep, chain_keep]

theorem took_none (e : ∀ j, j ≠ st.me → ((ib j).isSome ↔ j ∈ ([] : List Party)))
    (d : ∀ j, dueAt r j st.role = false) (g : st'.got = st.got) : Took τ st r ib st' := fun j hj => by
  have n : ib j = none := by simpa using e j hj
  refine ⟨?_, fun _ => by rw [g], fun m hm => by rw [n] at hm; cases hm⟩
  rw [due_isSome, n, show st.roles.symm st.me = st.role from rfl, d]; rfl
theorem took_one {x : Role} (e : ∀ j, j ≠ st.me → ((ib j).isSome ↔ j ∈ [st.roles x]))
    (d : ∀ j, dueAt r j st.role ↔ j = x) (t : Ok τ (st.take r (st.roles x) ib) (B, st₁)) (g : st'.got = st₁.got) :
    Took τ st r ib st' := fun j hj => by
  obtain ⟨hd, h₁, h₂, rfl⟩ := take_heads t
  have e := e j hj
  rw [List.mem_singleton] at e
  refine ⟨?_, fun n => ?_, fun m hm => ?_⟩
  · rw [due_isSome, e, show st.roles.symm st.me = st.role from rfl, d, Equiv.symm_apply_eq]
  · have : j ≠ st.roles x := fun z => by rw [z, h₁] at n; cases n
    simp only [g, PState.keep, update_self, update_of_ne this]
  · obtain rfl : j = st.roles x := e.1 (by rw [hm]; rfl)
    exact ⟨hd, B, Option.some.inj (hm.symm.trans h₁), h₂, by simp only [g, PState.keep, update_self]⟩
theorem took_two (ne : a ≠ b) (e : ∀ j, j ≠ st.me → ((ib j).isSome ↔ j ∈ [a, b]))
    (d : ∀ j, j ≠ st.me → (dueAt r (st.roles.symm j) st.role ↔ j = a ∨ j = b)) (t : Ok τ (st.take r a ib) (B, st₁))
    (t' : Ok τ (st₁.take r b ib) (B', st₂)) (g : st'.got = st₂.got) : Took τ st r ib st' := fun j hj => by
  obtain ⟨hd, h₁, h₂, rfl⟩ := take_heads t
  obtain ⟨hd', h₁', h₂', rfl⟩ := take_heads t'
  have e := e j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at e
  refine ⟨?_, fun n => ?_, fun m hm => ?_⟩
  · rw [due_isSome, e, show st.roles.symm st.me = st.role from rfl, d j hj]
  · have x : j ≠ a := fun z => by rw [z, h₁] at n; cases n
    have y : j ≠ b := fun z => by rw [z, h₁'] at n; cases n
    simp only [g, PState.keep, update_self, update_of_ne x, update_of_ne y]
  · rcases e.1 (by rw [hm]; rfl) with rfl | rfl
    · exact ⟨hd, B, Option.some.inj (hm.symm.trans h₁), h₂, by simp only [g, PState.keep, update_self, update_of_ne ne]⟩
    · rw [headsFrom_keep hj ne] at h₂'
      exact ⟨hd', B', Option.some.inj (hm.symm.trans h₁'), h₂', by simp only [g, PState.keep, update_self]⟩

theorem ok_mapM_all {γ δ : Type} {f : γ → PProg G κ δ} {l : List γ} {s : List δ} (h : Ok τ (l.mapM f) s) :
    ∀ x ∈ l, ∃ y ∈ s, Ok τ (f x) y := by
  induction l generalizing s with
  | nil => simp
  | cons x l ih =>
    simp only [List.mapM_cons, ok_bind, ok_pure] at h
    obtain ⟨a, ha, r', hr, rfl⟩ := h
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact ⟨a, by simp, ha⟩
    · obtain ⟨y, hy, h⟩ := ih hr z hz; exact ⟨y, by simp [hy], h⟩
theorem sendWith_some {ms : List (Party × Body G)} (h : Ok τ (st.sendWith r ms) out) (hm : (j, B) ∈ ms) : (out j).isSome := by
  simp only [PState.sendWith, ok_bind, ok_pure] at h
  obtain ⟨hs, h, rfl⟩ := h
  obtain ⟨y, hy, h⟩ := ok_mapM_all h _ hm
  simp only [ok_bind, ok_pure] at h
  obtain ⟨hd, -, rfl⟩ := h
  simp only [Option.isSome_map, List.find?_isSome]
  exact ⟨_, hy, by simp⟩
theorem gave_none (d : ∀ j, dueAt r st.role j = false) : Gave τ st r fun _ => none := fun j _ =>
  ⟨by rw [due_isSome, show st.roles.symm st.me = st.role from rfl, d]; rfl, nofun⟩
theorem gave_of {ms : List (Party × Body G)} (h : Ok τ (st.sendWith r ms) out)
    (all : ∀ j, j ≠ st.me → dueAt r st.role (st.roles.symm j) → ∃ B, (j, B) ∈ ms)
    (fit : ∀ j B, j ≠ st.me → (j, B) ∈ ms → Due st.roles r st.me j B) : Gave τ st r out := fun j hj => by
  refine ⟨⟨fun s => ?_, fun s => ?_⟩, fun m hm => ?_⟩
  · obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 s
    obtain ⟨B, hd, h₁, -, -⟩ := ok_sendWith h hm
    rw [(fit j B hj h₁).1]; rfl
  · rw [due_isSome] at s
    obtain ⟨B, hB⟩ := all j hj s
    exact sendWith_some h hB
  · obtain ⟨B, hd, h₁, rfl, h₂⟩ := ok_sendWith h hm
    exact ⟨hd, B, rfl, fit j B hj h₁, h₂⟩
theorem post_prove (p : Fin 3) (u l₁ v l₂ : ℕ → Fq) (δ : Str64) (stmt : Dealt ⊕ ModPair) :
    Post (fun o => LevelsFit p o.1) (st.prove p u l₁ v l₂ δ stmt) := by
  unfold PState.prove
  repeat' first
    | with_reducible refine Post.bind fun _ => ?_
    | with_reducible refine Post.pure ?_
    | split
  intro i k hk
  fin_cases i <;> exact if_neg (not_lt.2 hk)
theorem post_tOpening (ext : Over) (A : Mat) (j : Party) :
    Post (fun y => y.isLeft = decide (st.me = j + 1)) (st.tOpening ext A j) := by
  unfold PState.tOpening
  refine Post.bind fun _ => ?_
  split
  · exact Post.pure (by simp [*])
  · intro τ y h
    simp only [ok_bind, ok_map] at h
    obtain ⟨_, -, _, -, rfl⟩ := h
    simp [*]

end Nunatak.Engine.Keygen.Wire
